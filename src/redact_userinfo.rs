//! Userinfo redaction.

use core::fmt::{self, Write as _};
use core::ops::Range;

#[cfg(feature = "alloc")]
use alloc::collections::TryReserveError;

use crate::components::AuthorityComponents;
#[cfg(feature = "alloc")]
use crate::format::ToDedicatedString;
use crate::parser::str::find;
use crate::spec::Spec;
use crate::types::{RiAbsoluteStr, RiReferenceStr, RiRelativeStr, RiStr};
#[cfg(feature = "alloc")]
use crate::types::{RiAbsoluteString, RiReferenceString, RiRelativeString, RiString};

/// Userinfo redaction level.
///
/// Any of the redaction does not change the IRI string type, and IRIs remain
/// valid after redacted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Redaction {
    /// No redaction.
    ///
    /// IRIs won't be modified and will be emitted as is.
    NoRedaction,
    /// Redact the password content, but leaves the presence of password component.
    ///
    /// * `user:password@host` will be redacted to `user:@host`.
    /// * `user@host` may be redacted to `user@host`.
    PasswordContent,
    /// Redact the password content and presence, but leaves the user part in userinfo component.
    ///
    /// * `user:password@host` will be redacted to `user@host`.
    PasswordPresence,
    /// Redact the userinfo content, but leaves the presence of userinfo component.
    ///
    /// * `user:password@host` will be redacted to `@host`.
    /// * `user@host` will be redacted to `@host`.
    UserinfoContent,
    /// Entirely removes the userinfo component and the following `@` delimiter.
    ///
    /// * `user:password@host` will be redacted to `host`.
    /// * `user@host` will be redacted to `host`.
    UserinfoPresence,
}

impl Redaction {
    /// Returns the range to omit.
    ///
    /// This method guarantees that the IRI remains valid and also has the same
    /// type after the returned range is removed.
    #[must_use]
    pub(crate) fn range_to_omit<S: Spec>(self, iri: &RiReferenceStr<S>) -> Option<Range<usize>> {
        /// Returns the range to omit including the delimiter.
        ///
        /// Spec-agnostic internal implementation.
        fn get_range_including_delimiter(
            iri: &str,
            userinfo: &str,
            omit_only_password: bool,
        ) -> Option<Range<usize>> {
            let content_offset = if omit_only_password {
                // Userinfo without a colon has no password.
                find(userinfo.as_bytes(), b':')?
            } else {
                // Omit from the beginning of the userinfo.
                0
            };
            // Offset of the `authority` compontent (excluding the preceding
            // `//`). Note that the `authority` component is guaranteed to exist
            // because a `userinfo` is given.
            // +2: `"//".len()`.
            let userinfo_start = find(iri.as_bytes(), b'/')
                .expect("`authority` component must be prefixed with `//`")
                + 2;
            debug_assert!(iri[(userinfo_start - 2)..].starts_with("//"));
            let start = userinfo_start + content_offset;
            let end = userinfo_start + userinfo.len();
            Some(start..end)
        }

        let omit_only_password = match self {
            Self::NoRedaction => return None,
            Self::PasswordContent | Self::PasswordPresence => true,
            Self::UserinfoContent | Self::UserinfoPresence => false,
        };

        let authority_components = AuthorityComponents::from_iri(iri)?;
        let userinfo = authority_components.userinfo()?;
        // If `get_omission_range` returns `None`, there is nothing to omit.
        let Range {
            start: outer_start,
            end: outer_end,
        } = get_range_including_delimiter(iri.as_str(), userinfo, omit_only_password)?;
        let range = match self {
            Self::NoRedaction => unreachable!("should already have returned None"),
            // +1: exclude the `:` delimiter leading the password.
            Self::PasswordContent => (outer_start + 1)..outer_end,
            Self::PasswordPresence => outer_start..outer_end,
            Self::UserinfoContent => outer_start..outer_end,
            // +1: exclude the `@` delimiter following the userinfo.
            Self::UserinfoPresence => outer_start..(outer_end + 1),
        };
        Some(range)
    }
}

/// A wrapper of an IRI string to redact the userinfo component.
#[derive(Clone, Copy)]
pub struct Redacted<'a, T: ?Sized> {
    /// IRI reference.
    iri_ref: &'a T,
    /// Redaction level.
    redaction: Redaction,
}

impl<'a, T: ?Sized> Redacted<'a, T> {
    /// Creates a new `Redacted` object.
    #[inline]
    #[must_use]
    pub(crate) fn new(iri_ref: &'a T, redaction: Redaction) -> Self {
        Self { iri_ref, redaction }
    }
}

/// Implements traits for `Redacted`.
macro_rules! impl_redacted {
    ($borrowed:ident, $owned:ident) => {
        impl<'a, S: Spec> Redacted<'a, $borrowed<S>> {
            /// Returns the range to omit.
            ///
            /// This method guarantees that the IRI remains valid and also has
            /// the same type after the returned range is removed.
            /// This is a guarantee inherited from `Redaction::range_to_omit()`.
            #[inline]
            #[must_use]
            pub(crate) fn range_to_omit(&self) -> Option<Range<usize>> {
                self.redaction.range_to_omit(self.iri_ref.as_ref())
            }
        }

        impl<S: Spec> fmt::Display for Redacted<'_, $borrowed<S>> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                match self.range_to_omit() {
                    Some(omission_range) => {
                        let iri_ref = self.iri_ref.as_str();
                        f.write_str(&iri_ref[..omission_range.start])?;
                        f.write_str(&iri_ref[omission_range.end..])
                    }
                    None => f.write_str(self.iri_ref.as_str()),
                }
            }
        }

        impl<S: Spec> fmt::Debug for Redacted<'_, $borrowed<S>> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_char('<')?;
                fmt::Display::fmt(self, f)?;
                f.write_char('>')
            }
        }

        #[cfg(feature = "alloc")]
        impl<S: Spec> ToDedicatedString for Redacted<'_, $borrowed<S>> {
            type Target = $owned<S>;

            fn try_to_dedicated_string(&self) -> Result<Self::Target, TryReserveError> {
                let mut s = alloc::string::String::new();
                let iri_ref = self.iri_ref.as_str();
                if let Some(omission_range) = self.range_to_omit() {
                    s.try_reserve(iri_ref.len() - (omission_range.end - omission_range.start))?;
                    s.push_str(&iri_ref[..omission_range.start]);
                    s.push_str(&iri_ref[omission_range.end..]);
                } else {
                    // Not doing `self.iri_ref.to_owned()` since this panics on
                    // allocation falure.
                    s.try_reserve(iri_ref.len())?;
                    s.push_str(iri_ref);
                };
                // SAFETY: IRI remains valid and the type does not change by the redaction.
                let iri = unsafe {
                    <$owned<S>>::new_unchecked_justified(
                        s,
                        "the IRI string and its type remains valid after the redaction",
                    )
                };
                Ok(iri)
            }
        }
    };
}

impl_redacted!(RiReferenceStr, RiReferenceString);
impl_redacted!(RiStr, RiString);
impl_redacted!(RiAbsoluteStr, RiAbsoluteString);
impl_redacted!(RiRelativeStr, RiRelativeString);

#[cfg(test)]
mod tests {
    use super::*;

    use core::fmt;

    use crate::format::{eq_str_display, write_to_slice};
    use crate::types::{IriAbsoluteStr, IriReferenceStr, IriRelativeStr, IriStr};

    const BUF_CAPACITY: usize = 128;

    /// Userinfo values to test.
    ///
    /// `Option<(user, Option<password>)>`
    const USERINFO_CASES: &[Option<(&str, Option<&str>)>] = &[
        None,
        Some(("", None)),
        Some(("user", None)),
        Some(("", Some("password"))),
        Some(("user", Some("password"))),
        Some(("colon%3Aat%4auser", None)),
        Some(("", Some("colon%3Aat%4apassword"))),
        Some(("colon%3Aat%4auser", Some("colon%3Aat%4apassword"))),
    ];

    /// String to be used after the authority.
    const AFTER_AUTHORITY: &str = "example.com:80/foo:bar@baz/qux";
    /// Combinations of strings to be used before the "//" and after the authority.
    const PREFIX_SUFFIX: &[(&str, &str)] = &[
        ("", ""),
        ("", AFTER_AUTHORITY),
        ("http:", ""),
        ("http:", AFTER_AUTHORITY),
    ];
    /// Possible redaction levels.
    const REDACTION_LEVELS: &[Redaction] = &[
        Redaction::NoRedaction,
        Redaction::PasswordContent,
        Redaction::PasswordPresence,
        Redaction::UserinfoContent,
        Redaction::UserinfoPresence,
    ];

    #[derive(Debug, Clone, Copy)]
    struct DisplayIriParts<'a> {
        prefix: &'a str,
        userinfo: Option<(&'a str, Option<&'a str>)>,
        suffix: &'a str,
    }
    impl fmt::Display for DisplayIriParts<'_> {
        /// Writes `{prefix}//{userinfo}{suffix}`.
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str(self.prefix)?;
            f.write_str("//")?;
            if let Some((user, password)) = self.userinfo {
                f.write_str(user)?;
                if let Some(password) = password {
                    f.write_char(':')?;
                    f.write_str(password)?;
                }
                f.write_char('@')?;
            }
            f.write_str(self.suffix)
        }
    }

    macro_rules! define_test_composed_and_redacted {
        ($name:ident, $ty_slice:ident) => {
            fn $name(parts: DisplayIriParts<'_>, redaction: Redaction) {
                let mut buf_iri = [0u8; BUF_CAPACITY];
                let mut buf_compose = [0u8; BUF_CAPACITY];

                let iri = write_to_slice(&mut buf_iri[..], &parts)
                    .expect("`BUF_CAPACITY` should be large enough for various IRIs");
                let iri: &$ty_slice =
                    <$ty_slice>::new(&iri[..]).expect("the composed IRI should be valid");

                // Implementation to test.
                let redacted = iri.redact_userinfo(redaction);
                // Expected value.
                let composed: &str = {
                    let redacted_userinfo =
                        parts.userinfo.and_then(|(user, password)| match redaction {
                            Redaction::NoRedaction => Some((user, password)),
                            Redaction::PasswordContent => Some((user, password.map(|_| ""))),
                            Redaction::PasswordPresence => Some((user, None)),
                            Redaction::UserinfoContent => Some(("", None)),
                            Redaction::UserinfoPresence => None,
                        });
                    let redacted_parts = DisplayIriParts {
                        userinfo: redacted_userinfo,
                        ..parts
                    };
                    write_to_slice(&mut buf_compose[..], &redacted_parts)
                        .expect("`BUF_CAPACITY` should be large enough for various IRIs")
                };

                assert!(
                    eq_str_display(composed, &redacted),
                    "parts={parts:?}, composed={composed:?}, redacted={redacted}"
                );
            }
        };
    }
    define_test_composed_and_redacted!(test_composed_and_redacted_reference, IriReferenceStr);
    define_test_composed_and_redacted!(test_composed_and_redacted_normal, IriStr);
    define_test_composed_and_redacted!(test_composed_and_redacted_absolute, IriAbsoluteStr);
    define_test_composed_and_redacted!(test_composed_and_redacted_relative, IriRelativeStr);

    #[test]
    fn iri_reference() {
        for (prefix, suffix) in PREFIX_SUFFIX {
            for &userinfo in USERINFO_CASES {
                let parts = DisplayIriParts {
                    prefix,
                    userinfo,
                    suffix,
                };
                for &redaction in REDACTION_LEVELS {
                    test_composed_and_redacted_reference(parts, redaction);
                }
            }
        }
    }

    #[test]
    fn iri_normal() {
        for (prefix, suffix) in PREFIX_SUFFIX {
            if prefix.is_empty() {
                // Not applicable for an (absolute) IRI.
                continue;
            }
            for &userinfo in USERINFO_CASES {
                let parts = DisplayIriParts {
                    prefix,
                    userinfo,
                    suffix,
                };
                for &redaction in REDACTION_LEVELS {
                    test_composed_and_redacted_normal(parts, redaction);
                }
            }
        }
    }

    #[test]
    fn iri_absolute() {
        for (prefix, suffix) in PREFIX_SUFFIX {
            if prefix.is_empty() {
                // Not applicable for an absolute IRI.
                continue;
            }
            for &userinfo in USERINFO_CASES {
                let parts = DisplayIriParts {
                    prefix,
                    userinfo,
                    suffix,
                };
                for &redaction in REDACTION_LEVELS {
                    test_composed_and_redacted_absolute(parts, redaction);
                }
            }
        }
    }

    #[test]
    fn iri_relative() {
        for (prefix, suffix) in PREFIX_SUFFIX {
            if !prefix.is_empty() {
                // Not applicable for a relative IRI.
                continue;
            }
            for &userinfo in USERINFO_CASES {
                let parts = DisplayIriParts {
                    prefix,
                    userinfo,
                    suffix,
                };
                for &redaction in REDACTION_LEVELS {
                    test_composed_and_redacted_relative(parts, redaction);
                }
            }
        }
    }
}
