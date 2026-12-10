//! Tests for in-place host replacement.

#[cfg(feature = "alloc")]
use iri_string::types::{IriString, UriString};

#[cfg(feature = "alloc")]
#[test]
fn replace_host_with_fragment() {
    let mut iri = IriString::try_from("https://example.com/path?query#frag").expect("valid IRI");
    assert_eq!(iri.replace_host("www.example.com"), Some("www.example.com"));
    assert_eq!(iri, "https://www.example.com/path?query#frag");

    let mut uri = UriString::try_from("https://example.com/path?query#frag").expect("valid URI");
    assert_eq!(uri.replace_host("www.example.com"), Some("www.example.com"));
    assert_eq!(uri, "https://www.example.com/path?query#frag");
}

#[cfg(feature = "alloc")]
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

#[cfg(feature = "alloc")]
#[test]
fn replace_host_without_authority_with_fragment() {
    let mut iri = IriString::try_from("foo:/path#frag").expect("valid IRI");
    assert_eq!(iri.replace_host("example.com"), None);
    assert_eq!(iri, "foo:/path#frag");
}
