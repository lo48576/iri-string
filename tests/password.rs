//! Tests for password masking and removal.

#[cfg(feature = "alloc")]
extern crate alloc;

#[macro_use]
mod utils;

#[cfg(all(feature = "alloc", not(feature = "std")))]
use alloc::string::ToString;

use iri_string::types::IriReferenceStr;
#[cfg(feature = "alloc")]
use iri_string::types::IriReferenceString;

/// IRI references with userinfo but without password (i.e., without a colon).
const NO_PASSWORD: &[&str] = &[
    "http://user@example.com/",
    "http://@example.com/",
    "http://%41@example.com/",
    "http://\u{03B1}@example.com/",
    "//user@example.com",
];

#[test]
fn replace_password_without_password() {
    for iri in NO_PASSWORD.iter().copied() {
        let masked = IriReferenceStr::new(iri)
            .expect("should be valid IRI reference")
            .mask_password();
        assert_eq_display!(masked, iri);
        assert_eq_display!(masked.replace_password("****"), iri, "iri={iri:?}");
    }
}

#[cfg(feature = "alloc")]
#[test]
fn remove_password_inline_without_password() {
    for iri in NO_PASSWORD.iter().copied() {
        let mut s = IriReferenceString::try_from(iri).expect("should be valid IRI reference");
        s.remove_password_inline();
        assert_eq!(s, iri);

        let mut s = IriReferenceString::try_from(iri).expect("should be valid IRI reference");
        s.remove_nonempty_password_inline();
        assert_eq!(s, iri);
    }
}
