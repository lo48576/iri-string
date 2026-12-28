//! Test cases for issues reported on GitHub.

#[macro_use]
mod utils;

use iri_string::types::UriReferenceStr;

mod issue_17 {
    use super::*;

    #[test]
    fn ipv6_literal_authority_host() {
        let uri = UriReferenceStr::new("//[::1]").expect("valid relative URI");
        let authority = uri
            .authority_components()
            .expect("the URI has authority `[::1]`");
        assert_eq!(authority.host(), "[::1]");
    }

    #[test]
    fn extra_trailing_colon_in_ipv6_literal() {
        assert!(UriReferenceStr::new("//[::1:]").is_err());
    }

    #[test]
    fn ipvfuture_literal_capital_v() {
        assert!(UriReferenceStr::new("//[v0.0]").is_ok());
        assert!(UriReferenceStr::new("//[V0.0]").is_ok());
    }

    #[test]
    fn ipvfuture_empty_part() {
        assert!(
            UriReferenceStr::new("//[v0.]").is_err(),
            "address should not be empty"
        );
        assert!(
            UriReferenceStr::new("//[v.0]").is_err(),
            "version should not be empty"
        );
        assert!(
            UriReferenceStr::new("//[v.]").is_err(),
            "neither address nor version should be empty"
        );
    }
}

mod issue_36 {
    use super::*;

    #[cfg(feature = "alloc")]
    use iri_string::format::ToDedicatedString;
    use iri_string::types::UriAbsoluteStr;

    // "/.//.".resolve_against("a:/")
    // => "a:" + remove_dot_segments("/.//.")
    //
    // STEP     OUTPUT BUFFER   INPUT BUFFER
    //  1 :                     /.//.
    //  2B:                     //.
    //  2E:     /               /.
    //  2B:     /               /
    //  2E:     //
    //  (see RFC 3986 section 5.2.4 for this notation.)
    //
    // => "a://"
    //
    // However, this is invalid since it should be semantically
    // `<scheme="a">:<path="//">` but this string will be parsed as
    // `<scheme="a">://<path="">`. So, `./` should be inserted to break
    // `//` at the beginning of the path part.
    #[test]
    fn abnormal_resolution() {
        let base = UriAbsoluteStr::new("a:/").expect("valid absolute URI");
        {
            let relative = UriReferenceStr::new("/.//.").expect("valid relative URI");
            let result = relative.resolve_against(base);

            assert!(
                result.ensure_rfc3986_normalizable().is_err(),
                "strict RFC 3986 resolution should fail for base={:?}, ref={:?}",
                base,
                relative
            );
            assert_eq_display!(
                result,
                "a:/.//",
                "resolution result will be modified using serialization by WHATWG URL Standard"
            );
        }
        {
            let relative = UriReferenceStr::new(".//.").expect("valid relative URI");
            let result = relative.resolve_against(base);

            assert!(
                result.ensure_rfc3986_normalizable().is_err(),
                "strict RFC 3986 resolution should fail for base={:?}, ref={:?}",
                base,
                relative
            );
            assert_eq_display!(
                result,
                "a:/.//",
                "resolution result will be modified using serialization by WHATWG URL Standard"
            );
        }
    }

    #[test]
    fn abnormal_normalization() {
        let uri = UriAbsoluteStr::new("a:/.//.").expect("valid absolute URI");

        let normalized = uri.normalize();
        assert!(
            normalized.ensure_rfc3986_normalizable().is_err(),
            "strict RFC 3986 normalization should fail for uri={:?}",
            uri
        );
        assert_eq_display!(
            normalized,
            "a:/.//",
            "normalization result will be modified using serialization by WHATWG URL Standard"
        );

        #[cfg(feature = "alloc")]
        {
            assert!(
                !normalized.to_dedicated_string().is_normalized_rfc3986(),
                "not normalizable by strict RFC 3986 algorithm"
            );
        }
    }

    #[test]
    fn abnormal_normalization2() {
        {
            let uri = UriAbsoluteStr::new("a:/bar//.").expect("valid absolute URI");
            assert_eq_display!(uri.normalize(), "a:/bar//");
        }
        {
            let uri = UriAbsoluteStr::new("a:/bar/..//.").expect("valid absolute URI");
            assert_eq_display!(
                uri.normalize(),
                "a:/.//",
                "normalization result will be modified using serialization by WHATWG URL Standard"
            );
        }
        {
            let uri = UriAbsoluteStr::new("a:/.//bar/.").expect("valid absolute URI");
            assert_eq_display!(
                uri.normalize(),
                "a:/.//bar/",
                "normalization result will be modified using serialization by WHATWG URL Standard"
            );
        }
        {
            let uri = UriAbsoluteStr::new("a:/././././././foo/./.././././././././././/.")
                .expect("valid absolute URI");
            assert_eq_display!(
                uri.normalize(),
                "a:/.//",
                "normalization result will be modified using serialization by WHATWG URL Standard"
            );
        }
    }

    #[test]
    fn normalization_pct_triplet_loss() {
        let uri = UriAbsoluteStr::new("a://%92%99").expect("valid absolute URI");
        assert_eq_display!(uri.normalize(), "a://%92%99");
        // Other problems are found during fixing this bug. The test cases for
        // them have been added to generic test case data source.
    }
}

/// <https://github.com/lo48576/iri-string/pull/46>
#[cfg(feature = "alloc")]
mod issue_46 {
    use iri_string::types::{UriFragmentStr, UriRelativeString};

    #[test]
    fn set_fragment_to_relative() {
        let mut uri =
            UriRelativeString::try_from("//user:password@example.com/path?query#frag.old")
                .expect("valid relative URI");
        assert_eq!(uri, "//user:password@example.com/path?query#frag.old");
        assert_eq!(uri.fragment_str(), Some("frag.old"));

        uri.set_fragment(None);
        assert_eq!(uri, "//user:password@example.com/path?query");
        assert_eq!(uri.fragment(), None);

        let frag_new = UriFragmentStr::new("frag-new").expect("valid URI fragment");
        uri.set_fragment(Some(frag_new));
        assert_eq!(uri.fragment_str(), Some("frag-new"));
    }
}

/// <https://github.com/lo48576/iri-string/issues/48>
mod issue_48 {
    use super::*;

    use iri_string::types::IriStr;

    #[test]
    fn percent_decode_invalid_utf8() {
        let s = "a:%F9%A8%8E%80";
        let iri = IriStr::new(s).expect("valid URI with percent encoded invalid UTF-8 bytes");
        assert_eq_display!(
            iri.normalize(),
            s,
            "percent-encoded invalid UTF-8 bytes should be left as is without being decoded"
        );
    }
}

/// <https://github.com/lo48576/iri-string/issues/62>
mod issue_62 {
    use iri_string::types::IriAbsoluteStr;
    #[cfg(feature = "alloc")]
    use iri_string::types::IriAbsoluteString;

    /// Any fragment (including empty one) should be rejected for an absolute IRI.
    #[test]
    fn invalid_absolute_iri_with_empty_fragment() {
        assert!(IriAbsoluteStr::new("foo:#").is_err());
        assert!(IriAbsoluteStr::new("foo:?#").is_err());
        assert!(IriAbsoluteStr::new("foo:?baz#").is_err());

        assert!(IriAbsoluteStr::new("foo:bar#").is_err());
        assert!(IriAbsoluteStr::new("foo:bar?#").is_err());
        assert!(IriAbsoluteStr::new("foo:bar?baz#").is_err());

        assert!(IriAbsoluteStr::new("foo://bar#").is_err());
        assert!(IriAbsoluteStr::new("foo://bar?baz#").is_err());
        assert!(IriAbsoluteStr::new("foo://bar:9876#").is_err());
        assert!(IriAbsoluteStr::new("foo://bar:9876?baz#").is_err());
        assert!(IriAbsoluteStr::new("foo://127.0.0.1#").is_err());
        assert!(IriAbsoluteStr::new("foo://127.0.0.1?bar#").is_err());
        assert!(IriAbsoluteStr::new("foo://[::1]#").is_err());
        assert!(IriAbsoluteStr::new("foo://[::1]?bar#").is_err());

        assert!(IriAbsoluteStr::new("foo://bar/#").is_err());
        assert!(IriAbsoluteStr::new("foo://bar/?#").is_err());
        assert!(IriAbsoluteStr::new("foo://bar/?baz#").is_err());
        assert!(IriAbsoluteStr::new("foo://bar/baz#").is_err());
        assert!(IriAbsoluteStr::new("foo://bar/baz?qux#").is_err());
        assert!(IriAbsoluteStr::new("foo://bar/baz?qux?quux#").is_err());

        #[cfg(feature = "alloc")]
        assert!("foo:#".parse::<IriAbsoluteString>().is_err());
    }
}

/// fix(types): don't panic in RiString::replace_host*() with a fragment
///
/// <https://github.com/lo48576/iri-string/pull/67>
//
// Host replacement is only available for allocated string types.
#[cfg(feature = "alloc")]
mod issue_67 {
    use iri_string::types::{IriString, UriString};

    #[test]
    fn replace_host_with_fragment() {
        let mut iri =
            IriString::try_from("https://example.com/path?query#frag").expect("valid IRI");
        assert_eq!(iri.replace_host("www.example.com"), Some("www.example.com"));
        assert_eq!(iri, "https://www.example.com/path?query#frag");

        let mut uri =
            UriString::try_from("https://example.com/path?query#frag").expect("valid URI");
        assert_eq!(uri.replace_host("www.example.com"), Some("www.example.com"));
        assert_eq!(uri, "https://www.example.com/path?query#frag");
    }

    #[test]
    fn replace_host_reg_name_with_fragment() {
        // U+03B1: GREEK SMALL LETTER ALPHA
        let mut iri = IriString::try_from("https://\u{03B1}.example.com/#frag").expect("valid IRI");
        assert_eq!(
            iri.replace_host_reg_name("xn--mxa.example.com"),
            Some("xn--mxa.example.com")
        );
        assert_eq!(iri, "https://xn--mxa.example.com/#frag");

        let mut uri = UriString::try_from("https://192.0.2.1/#frag").expect("valid URI");
        assert_eq!(
            uri.replace_host_reg_name("example.com"),
            None,
            "IPv4 address is not a reg-name"
        );
        assert_eq!(uri, "https://192.0.2.1/#frag");
    }

    #[test]
    fn replace_host_without_authority_with_fragment() {
        let mut iri = IriString::try_from("foo:/path#frag").expect("valid IRI");
        assert_eq!(iri.replace_host("example.com"), None);
        assert_eq!(iri, "foo:/path#frag");
    }
}

/// fix(mask_password): treat userinfo without a colon as having no password
///
/// <https://github.com/lo48576/iri-string/pull/68>
mod issue_68 {
    use super::*;

    use iri_string::types::IriReferenceStr;
    #[cfg(feature = "alloc")]
    use iri_string::types::IriReferenceString;

    /// IRI references with userinfo but without password (i.e., without a colon).
    const ABSENT_PASSWORD: &[&str] = &[
        "http://user@example.com/",
        "http://@example.com/",
        "http://%41@example.com/",
        "http://\u{03B1}@example.com/",
        "//user@example.com",
    ];

    #[test]
    fn replace_absent_password() {
        for iri in ABSENT_PASSWORD.iter().copied() {
            let masked = IriReferenceStr::new(iri)
                .expect("should be valid IRI reference")
                .mask_password();
            assert_eq_display!(masked, iri);
            assert_eq_display!(masked.replace_password("****"), iri, "iri={iri:?}");
        }
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn remove_absent_password_inline() {
        for iri in ABSENT_PASSWORD.iter().copied() {
            let mut s = IriReferenceString::try_from(iri).expect("should be valid IRI reference");
            s.remove_password_inline();
            assert_eq!(s, iri);

            let mut s = IriReferenceString::try_from(iri).expect("should be valid IRI reference");
            s.remove_nonempty_password_inline();
            assert_eq!(s, iri);
        }
    }
}

/// <https://github.com/lo48576/iri-string/issues/69>
#[cfg(feature = "alloc")]
mod issue_69 {
    use iri_string::types::{UriAbsoluteStr, UriReferenceStr};

    #[test]
    fn long_paths_with_trailing_dot_segments() {
        let segments = "a/".repeat(200_000);
        let base = UriAbsoluteStr::new("http://example.com/base/file").expect("valid base URI");

        for (leading_slash, tail, expected_segments) in [
            ("", ".", segments.as_str()),
            ("", "..", &segments[2..]),
            ("/", ".", segments.as_str()),
        ] {
            let path = format!("{leading_slash}{segments}{tail}");
            let absolute = format!("scheme:{path}");
            let uri = UriAbsoluteStr::new(&absolute).expect("valid absolute URI");
            assert_eq!(
                uri.normalize().to_string(),
                format!("scheme:{leading_slash}{expected_segments}")
            );

            let reference = UriReferenceStr::new(&path).expect("valid URI reference");
            let base_dir = if leading_slash.is_empty() {
                "base/"
            } else {
                ""
            };
            assert_eq!(
                reference.resolve_against(base).to_string(),
                format!("http://example.com/{base_dir}{expected_segments}")
            );
        }
    }
}

/// fix(percent_encode): keep bytes around stray percents in WHATWG decoding
///
/// <https://github.com/lo48576/iri-string/pull/73>
mod issue_73 {
    use iri_string::percent_encode::decode::{decode_whatwg_bytes, DecodedFragment};

    /// Checks the decoded bytes and string for each `(raw, decoded)` pair.
    fn assert_decoded(raw: &str, expected: &str) {
        let decoded = decode_whatwg_bytes(raw.as_bytes());

        // Test the non-allocating iterator.
        {
            let mut expected_rest = expected.as_bytes();
            for frag in decoded.bytes_fragments() {
                let buf: [u8; 1];
                let bytes = match frag {
                    DecodedFragment::Direct(bytes) => bytes,
                    DecodedFragment::DecodedByte(byte) => {
                        buf = [byte];
                        &buf[..]
                    }
                    DecodedFragment::StrayPercent => b"%",
                };
                expected_rest = match expected_rest.strip_prefix(bytes) {
                    Some(rest) => rest,
                    None => panic!(
                        "`expected_rest` ({expected_rest:02x?}) is expected to start \
                         with {bytes:02x?}: raw={raw:?}, expected={expected:?}"
                    ),
                };
            }
            assert!(
                expected_rest.is_empty(),
                "raw={raw:?}, expected={expected:?}"
            );
        }

        // Test the allocating functions.
        #[cfg(feature = "alloc")]
        {
            assert_eq!(decoded.into_bytes(), expected.as_bytes(), "raw={raw:?}");
            assert_eq!(
                decoded.into_string().as_deref(),
                Ok(expected),
                "raw={raw:?}"
            );
        }
    }

    #[test]
    fn stray_percent_before_first_triplet() {
        const CASES: &[(&str, &str)] = &[
            ("100% hello%20world", "100% hello world"),
            ("%%41", "%A"),
            ("a%zz%41", "a%zzA"),
            ("%4%41b", "%4Ab"),
        ];
        for &(raw, expected) in CASES {
            assert_decoded(raw, expected);
        }
    }

    #[test]
    fn stray_percent_after_first_triplet() {
        const CASES: &[(&str, &str)] = &[
            ("%41%", "A%"),
            ("%41%zz", "A%zz"),
            ("%41%%42", "A%B"),
            ("%20100% off", " 100% off"),
        ];
        for &(raw, expected) in CASES {
            assert_decoded(raw, expected);
        }
    }
}
