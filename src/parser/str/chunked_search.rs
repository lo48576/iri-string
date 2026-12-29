//! Chunked search optimized for speed.

/// Size of a `u64`.
///
/// This should be equal to the length of `haystack`.
const CHUNK_SIZE: usize = 8;

/// Find a byte (needle) in the `splatted_needles` from the fixed-length `chunk`.
///
/// Each element of `splatted_needles` should have repeated bytes of the same 8-bit value.
/// For example, it might be `[0x_1a1a_1a1a_1a1a_1a1a, 0x_7f7f_7f7f_7f7f_7f7f]`.
///
/// Intended only for use by [`find_byte()`].
#[inline]
#[must_use]
fn find_byte_from_chunk<const SCAN_FORWARD: bool, const NUM_NEEDLES: usize>(
    chunk: [u8; CHUNK_SIZE],
    // Each u64 element is filled with the corresponding needle.
    splatted_needles: &[u64; NUM_NEEDLES],
) -> Option<usize> {
    // The chunk stored into a single u64 in reversed order. The first byte to
    // be checked in the chunk should be stored as the least significant byte.
    let reversed_chunk: u64 = if SCAN_FORWARD {
        // The first byte should be the less significant byte.
        u64::from_le_bytes(chunk)
    } else {
        // The last byte should be the less significant byte.
        u64::from_be_bytes(chunk)
    };
    // Make the byte `0` if a byte in the reversed chunk is equal to the needle.
    let bitdiffs: [u64; NUM_NEEDLES] = splatted_needles.map(|splatted| splatted ^ reversed_chunk);
    // A byte array with unmatched less significant bytes zeroed and the least
    // significant matched byte having the most significant bit set.
    //
    // * `(x-1) & !x` sets only the bits that was trailing zeros, and unsets
    //   other bits. If all bits are 0, all the bits in the result will be
    //   set. Therefore, the most significant bit of the variable is only
    //   set when `x` is 0.
    // * If a less significant byte was 0 and `x-1` causes a borrow, the
    //   more significant bytes will be `x-1-1` because of the borrow.
    //   However, this does not affect the correctness of the result thanks to
    //   the endianness.
    // * Remember that `reversed_chunk` stores the first `u8` as the least
    //   significant byte and the last `u8` as the most significant byte when
    //   `SCAN_FORWARD` is `true`. (And in contrast, the first `u8` will be the
    //   most significant byte of the `reversed_chunk` if `SCAN_FORWARD` is
    //   `false`.) If we get the least significant byte equal to the needle, the
    //   remaining bytes (i.e., the more significant bytes in `reversed_chunk`)
    //   does not matter.
    let least_matched_byte_flagged = bitdiffs
        .iter()
        .map(|&bitdiff| bitdiff.wrapping_sub(0x_0101_0101_0101_0101_u64) & !bitdiff)
        .reduce(|x, y| x | y)
        .expect("bitdiffs is `[u64; NUM_NEEDLES]` and NUM_NEEDLES should be non-zero")
        & 0x_8080_8080_8080_8080_u64;
    if least_matched_byte_flagged != 0 {
        // `raw_offset` is the offset of a least significant byte inside
        // `reversed_chunk` where the most significant bit is set.
        //
        // Divisor here (i.e., `8`) is the number of bits in a byte, not CHUNK_SIZE.
        let raw_offset = least_matched_byte_flagged.trailing_zeros() as usize / 8;
        // `reversed_chunk` might be reversed from the original `chunk`,
        // so also reverse the index if necessary.
        let offset = if SCAN_FORWARD {
            raw_offset
        } else {
            CHUNK_SIZE - 1 - raw_offset
        };
        debug_assert!(
            splatted_needles
                .iter()
                .any(|&splatted| splatted as u8 == chunk[offset]),
            "chunk[offset] should be a needle"
        );
        return Some(offset);
    }
    None
}

/// Find the first needle from the byte slice (haystack).
///
/// `find_byte(haystack, needles) is semantically equivalent to
/// `haystack.iter().position(|b| needles.contains(b))`, but this function is
/// optimized using SWAR (SIMD Within A Register) technique.
#[inline]
#[must_use]
pub(super) fn find_byte<const NUM_NEEDLES: usize>(
    haystack: &[u8],
    needles: [u8; NUM_NEEDLES],
) -> Option<usize> {
    /// Scan direction. `true` for forward, `false` for backward.
    const SCAN_DIRECTION_FORWARD: bool = true;

    if haystack.len() < CHUNK_SIZE {
        // Search naively since `haystack` is not long enough to do a chunked search.
        return haystack.iter().position(|b| needles.contains(b));
    }

    // Each u64 element is filled with the corresponding needle.
    let splatted_needles: [u64; NUM_NEEDLES] =
        needles.map(|needle| u64::from_ne_bytes([needle; CHUNK_SIZE]));

    // Split the haystack into chunks and run the chunked search for each chunk.
    let mut chunks = haystack.chunks_exact(CHUNK_SIZE);
    // TODO: `<[T]>::as_chunks()` is stable since Rust 1.88.0.
    for (chunk_i, chunk) in chunks.by_ref().enumerate() {
        // TODO: `<[T]>::as_array()` is stable since Rust 1.93.0.
        let chunk: [u8; CHUNK_SIZE] = chunk
            .try_into()
            .expect("the chunk is created by `chunks_exact(CHUNK_SIZE)`");
        if let Some(inside_chunk_offset) =
            find_byte_from_chunk::<SCAN_DIRECTION_FORWARD, NUM_NEEDLES>(chunk, &splatted_needles)
        {
            return Some(chunk_i * CHUNK_SIZE + inside_chunk_offset);
        }
    }
    if chunks.remainder().is_empty() {
        // All bytes of the haystack was covered by the chunks.
        return None;
    }

    // Run the chunked search once for the remainder.
    debug_assert!(
        haystack.len() >= CHUNK_SIZE,
        "should have escaped by early return if haystack is shorter than CHUNK_SIZE"
    );
    let tail_offset = haystack.len() - CHUNK_SIZE;
    // Note that this chunk may be overlapping with the last checked chunk.
    // This is intentional to prefer chunked find to the naive loop.
    // TODO: `<[T]>::last_chunk()` is stable since Rust 1.77.0.
    // TODO: `<[T]>::as_array()` is stable since Rust 1.93.0.
    let chunk: [u8; CHUNK_SIZE] = haystack[tail_offset..]
        .try_into()
        .expect("the chunk is created from CHUNK_SIZE-bytes slice");
    find_byte_from_chunk::<SCAN_DIRECTION_FORWARD, NUM_NEEDLES>(chunk, &splatted_needles)
        .map(|inside_chunk_offset| tail_offset + inside_chunk_offset)
}

/// Find the last needle from the byte slice (haystack).
///
/// `rfind_byte(haystack, needles)` is semantically equivalent to
/// `haystack.iter().rposition(|b| needles.contains(b))`, but this function is
/// optimized using SWAR (SIMD Within A Register) technique.
#[inline]
#[must_use]
pub(super) fn rfind_byte<const NUM_NEEDLES: usize>(
    haystack: &[u8],
    needles: [u8; NUM_NEEDLES],
) -> Option<usize> {
    /// Scan direction. `true` for forward, `false` for backward.
    const SCAN_DIRECTION_BACKWARD: bool = false;

    if haystack.len() < CHUNK_SIZE {
        // Search naively since `haystack` is not long enough to do a chunked search.
        return haystack.iter().rposition(|b| needles.contains(b));
    }

    // Each u64 element is filled with the corresponding needle.
    let splatted_needles: [u64; NUM_NEEDLES] =
        needles.map(|needle| u64::from_ne_bytes([needle; CHUNK_SIZE]));

    // Split the haystack into chunks and run the chunked search for each chunk.
    let mut chunks = haystack.rchunks_exact(CHUNK_SIZE);
    // TODO: `<[T]>::as_rchunks()` is stable since Rust 1.88.0.
    for (chunk_i, chunk) in chunks.by_ref().enumerate() {
        // TODO: `<[T]>::as_array()` is stable since Rust 1.93.0.
        let chunk: [u8; CHUNK_SIZE] = chunk
            .try_into()
            .expect("the chunk is created by `rchunks_exact(CHUNK_SIZE)`");
        if let Some(inside_chunk_offset) =
            find_byte_from_chunk::<SCAN_DIRECTION_BACKWARD, NUM_NEEDLES>(chunk, &splatted_needles)
        {
            let chunk_offset = haystack.len() - (chunk_i + 1) * CHUNK_SIZE;
            return Some(chunk_offset + inside_chunk_offset);
        }
    }
    if chunks.remainder().is_empty() {
        // All bytes of the haystack was covered by the chunks.
        return None;
    }

    // Run the chunked search once for the remainder.
    debug_assert!(
        haystack.len() >= CHUNK_SIZE,
        "should have escaped by early return if haystack is shorter than CHUNK_SIZE"
    );
    // Note that this chunk may be overlapping with the last checked chunk.
    // This is intentional to prefer chunked find to the naive loop.
    // TODO: `<[T]>::first_chunk()` is stable since Rust 1.77.0.
    // TODO: `<[T]>::as_array()` is stable since Rust 1.93.0.
    let chunk: [u8; CHUNK_SIZE] = haystack[..CHUNK_SIZE]
        .try_into()
        .expect("the chunk is created from CHUNK_SIZE-bytes slice");
    find_byte_from_chunk::<SCAN_DIRECTION_BACKWARD, NUM_NEEDLES>(chunk, &splatted_needles)
}

#[cfg(test)]
mod tests {
    use super::*;

    // TODO: `std::range::Range` is stable since Rust 1.96.0.
    use core::ops::Range;

    /// The number of haystacks to test.
    const ITER_COUNT: usize = 1 << 16;
    /// The range of haystack length to test.
    ///
    /// * 0: No need to test empty haystack again and again, so this is excluded.
    /// * 1--7: Not long enough to do a chunked search. Only runs naive search.
    /// * 8: Runs a search with single chunk
    /// * 9--15: Runs two searches with overlapping two chunks.
    /// * 16: Runs two searches with non-overlapping two chunks.
    /// * 17--24: Runs three searches with three chunks.
    /// * 25--32: Runs four searches with four chunks.
    /// * 33: Runs five searches with five chunks.
    ///
    /// No specific reasons for choosing 33 as the max, but note that too short
    /// haystacks will have very low hit rate with the random needle.
    const HAYSTACK_LEN_RANGE: Range<usize> = 1..34;

    /// `xorshift64*` PRNG.
    ///
    /// See <https://www.jstatsoft.org/v08/i14/paper> and
    /// <https://arxiv.org/abs/1402.6246>.
    struct Xorshift64Star(u64);
    impl Default for Xorshift64Star {
        fn default() -> Self {
            Self(88172645463325252)
        }
    }
    impl Xorshift64Star {
        /// Generates a random `u64` value.
        fn gen_u64(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            self.0 = x;
            x.wrapping_mul(2685821657736338717)
        }
    }

    /// An iterator that emits random bytes.
    #[derive(Default)]
    struct RandomBytes {
        rng: Xorshift64Star,
        buf: u64,
    }
    impl RandomBytes {
        /// Generates a random byte.
        fn gen(&mut self) -> u8 {
            if self.buf == 0 {
                // Fill the buffer because it is empty.
                self.buf = self.rng.gen_u64();
            }
            let result = (self.buf >> 56) as u8;
            self.buf <<= 8;
            result
        }
        /// Generates a random `u64` value.
        fn gen_u64(&mut self) -> u64 {
            let mut buf = [0u8; 8];
            buf.fill_with(|| self.gen());
            // Not using native endian to make the result platform-independent.
            u64::from_le_bytes(buf)
        }
        /// Generates a random `usize` value inside the range.
        fn gen_usize_in(&mut self, range: Range<usize>) -> usize {
            let random_max = range.end - range.start;
            // Using modulo may make the result biased when `random_max` is not
            // a power of two, but a small bias here is acceptable.
            //
            // Using `u64` here to make the result platform-independent.
            let random = (self.gen_u64() % (random_max as u64)) as usize;
            range.start + random
        }
    }

    /// Fills the buffer with random bytes with the random length within the range.
    fn random_array<'a>(
        buf: &'a mut [u8],
        rng: &mut RandomBytes,
        len_range: Range<usize>,
    ) -> &'a mut [u8] {
        assert!(
            buf.len() >= (len_range.end - 1),
            "the buffer should have enough capacity"
        );
        assert!(len_range.end >= len_range.start);
        let len = rng.gen_usize_in(len_range);
        let result = &mut buf[..len];
        result.fill_with(|| rng.gen());
        result
    }

    /// Checks the correctness of `find_byte` or `rfind_byte`.
    ///
    /// Compares the results of `find_byte` or `rfind_byte` with the
    /// corresponding naive implementations.
    fn test_find_n<const SCAN_FORWARD: bool, const NUM_NEEDLES: usize>() {
        let mut rng = RandomBytes::default();
        let mut buf = [0_u8; HAYSTACK_LEN_RANGE.end - 1];
        for _ in 0..ITER_COUNT {
            let haystack = random_array(&mut buf, &mut rng, HAYSTACK_LEN_RANGE);
            let mut needles = [0u8; NUM_NEEDLES];
            needles.fill_with(|| rng.gen());
            if SCAN_FORWARD {
                assert_eq!(
                    find_byte(haystack, needles),
                    haystack.iter().position(|b| needles.contains(b)),
                    "haystack={haystack:02x?}, needles={needles:02x?}"
                );
            } else {
                assert_eq!(
                    rfind_byte(haystack, needles),
                    haystack.iter().rposition(|b| needles.contains(b)),
                    "haystack={haystack:02x?}, needles={needles:02x?}"
                );
            }
        }
    }

    /// Checks the correctness of `find_byte` or `rfind_byte`.
    ///
    /// Compares the results of `find_byte` or `rfind_byte` with the
    /// corresponding naive implementations, with the needles all chosen
    /// from the haystack.
    fn test_find_with_guaranteed_needles_n<const SCAN_FORWARD: bool, const NUM_NEEDLES: usize>() {
        let mut rng = RandomBytes::default();
        let mut buf = [0_u8; HAYSTACK_LEN_RANGE.end - 1];
        for _ in 0..ITER_COUNT {
            let haystack = random_array(&mut buf, &mut rng, HAYSTACK_LEN_RANGE);
            let needles = {
                let mut needle_indices = [0; NUM_NEEDLES];
                needle_indices.fill_with(|| rng.gen_usize_in(0..haystack.len()));
                needle_indices.map(|i| haystack[i])
            };
            if SCAN_FORWARD {
                assert_eq!(
                    find_byte(haystack, needles).expect("needles are chosen from the haystack"),
                    haystack
                        .iter()
                        .position(|b| needles.contains(b))
                        .expect("needles are chosen from the haystack"),
                    "haystack={haystack:02x?}, needles={needles:02x?}"
                );
            } else {
                assert_eq!(
                    rfind_byte(haystack, needles).expect("needles are chosen from the haystack"),
                    haystack
                        .iter()
                        .rposition(|b| needles.contains(b))
                        .expect("needles are chosen from the haystack"),
                    "haystack={haystack:02x?}, needles={needles:02x?}"
                );
            }
        }
    }

    #[test]
    fn find1() {
        test_find_n::<true, 1>();
        test_find_with_guaranteed_needles_n::<true, 1>();
    }

    #[test]
    fn find2() {
        test_find_n::<true, 2>();
        test_find_with_guaranteed_needles_n::<true, 2>();
    }

    #[test]
    fn find3() {
        test_find_n::<true, 3>();
        test_find_with_guaranteed_needles_n::<true, 3>();
    }

    #[test]
    fn find4() {
        test_find_n::<true, 4>();
        test_find_with_guaranteed_needles_n::<true, 4>();
    }

    #[test]
    fn rfind1() {
        test_find_n::<false, 1>();
        test_find_with_guaranteed_needles_n::<false, 1>();
    }

    #[test]
    fn rfind2() {
        test_find_n::<false, 2>();
        test_find_with_guaranteed_needles_n::<false, 2>();
    }
}
