//! Shared semantics for the OWL 2 / XSD string datatype family.
//!
//! OWL literals must already belong to the lexical space of their datatype.
//! Consequently, XSD's `whiteSpace` facet describes how an XML Schema host
//! obtains the lexical form; it does not make leading spaces or tabs valid in
//! an OWL `xsd:token` literal. The regular languages below are the published
//! XSD value and lexical spaces after that preprocessing step.

use super::Datatype;
use super::pattern::XsdPattern;
use std::sync::OnceLock;

/// True for the seven XSD string datatypes in the OWL 2 datatype map.
#[must_use]
pub fn is_xsd_string_datatype(datatype: &Datatype) -> bool {
    matches!(
        datatype,
        Datatype::String
            | Datatype::NormalizedString
            | Datatype::Token
            | Datatype::Language
            | Datatype::Name
            | Datatype::NcName
            | Datatype::NmToken
    )
}

/// The additional regular-language restriction imposed by a derived XSD
/// string datatype. `xsd:string` itself has no restriction beyond XML
/// characters, which the checker and pattern automata enforce separately.
pub(super) fn builtin_pattern(datatype: &Datatype) -> Option<XsdPattern> {
    static NORMALIZED_STRING: OnceLock<XsdPattern> = OnceLock::new();
    static TOKEN: OnceLock<XsdPattern> = OnceLock::new();
    static LANGUAGE: OnceLock<XsdPattern> = OnceLock::new();
    static NAME: OnceLock<XsdPattern> = OnceLock::new();
    static NCNAME: OnceLock<XsdPattern> = OnceLock::new();
    static NMTOKEN: OnceLock<XsdPattern> = OnceLock::new();

    let (slot, source) = match datatype {
        Datatype::NormalizedString => (&NORMALIZED_STRING, r"[^\n\r\t]*"),
        // Empty token values are permitted. A nonempty token has no leading
        // or trailing space and exactly one U+0020 between non-space runs.
        Datatype::Token => (&TOKEN, r"([^\n\r\t ]+( [^\n\r\t ]+)*)?"),
        Datatype::Language => (&LANGUAGE, r"[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*"),
        Datatype::Name => (&NAME, r"\i\c*"),
        Datatype::NcName => (&NCNAME, r"[\i-[:]][\c-[:]]*"),
        Datatype::NmToken => (&NMTOKEN, r"\c+"),
        _ => return None,
    };
    Some(
        slot.get_or_init(|| {
            XsdPattern::compile(source)
                .unwrap_or_else(|error| panic!("invalid built-in XSD string pattern: {error}"))
        })
        .clone(),
    )
}

pub(super) fn is_valid_lexical(datatype: &Datatype, lexical: &str) -> bool {
    builtin_pattern(datatype).is_none_or(|pattern| pattern.is_match(lexical))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalized_string_and_token_languages_match_xsd_value_spaces() {
        assert!(is_valid_lexical(&Datatype::NormalizedString, " a  b "));
        assert!(!is_valid_lexical(&Datatype::NormalizedString, "a\tb"));

        for valid in ["", "a", "a b", "éclair"] {
            assert!(is_valid_lexical(&Datatype::Token, valid), "{valid:?}");
        }
        for invalid in [" a", "a ", "a  b", "a\nb", "a\tb", "a\rb"] {
            assert!(!is_valid_lexical(&Datatype::Token, invalid), "{invalid:?}");
        }
    }

    #[test]
    fn named_string_languages_follow_the_xsd_builtin_patterns() {
        for valid in ["en", "en-US", "abcdefgh-12345678"] {
            assert!(is_valid_lexical(&Datatype::Language, valid), "{valid:?}");
        }
        for invalid in ["", "englishxx-US", "en_US", "en-"] {
            assert!(
                !is_valid_lexical(&Datatype::Language, invalid),
                "{invalid:?}"
            );
        }

        assert!(is_valid_lexical(&Datatype::Name, ":part-2"));
        assert!(!is_valid_lexical(&Datatype::Name, "2part"));
        assert!(is_valid_lexical(&Datatype::NcName, "part-2"));
        assert!(!is_valid_lexical(&Datatype::NcName, ":part"));
        assert!(is_valid_lexical(&Datatype::NmToken, "2:part"));
        assert!(!is_valid_lexical(&Datatype::NmToken, ""));
    }

    #[test]
    fn builtin_automata_match_an_independent_bounded_language_oracle() {
        let alphabet = ['a', 'Z', '0', ':', '-', ' ', '\t'];
        let mut words = vec![String::new()];
        let mut frontier = vec![String::new()];
        for _ in 0..4 {
            frontier = frontier
                .iter()
                .flat_map(|prefix| {
                    alphabet.iter().map(move |character| {
                        let mut word = prefix.clone();
                        word.push(*character);
                        word
                    })
                })
                .collect();
            words.extend(frontier.iter().cloned());
        }

        let is_name_start = |character: char| character.is_ascii_alphabetic() || character == ':';
        let is_name_char = |character: char| {
            character.is_ascii_alphanumeric() || matches!(character, ':' | '-' | '.')
        };
        for word in words {
            let chars = word.chars().collect::<Vec<_>>();
            let normalized = !word.contains(['\t', '\n', '\r']);
            let token = normalized
                && !word.starts_with(' ')
                && !word.ends_with(' ')
                && !word.contains("  ");
            let language = word.split('-').enumerate().all(|(index, part)| {
                !part.is_empty()
                    && part.len() <= 8
                    && part.chars().all(|character| {
                        if index == 0 {
                            character.is_ascii_alphabetic()
                        } else {
                            character.is_ascii_alphanumeric()
                        }
                    })
            }) && !word.is_empty();
            let name = chars.first().is_some_and(|first| is_name_start(*first))
                && chars
                    .iter()
                    .skip(1)
                    .all(|character| is_name_char(*character));
            let ncname = chars
                .first()
                .is_some_and(|first| first.is_ascii_alphabetic())
                && chars.iter().skip(1).all(|character| {
                    character.is_ascii_alphanumeric() || matches!(character, '-' | '.')
                });
            let nmtoken =
                !chars.is_empty() && chars.iter().all(|character| is_name_char(*character));

            for (datatype, expected) in [
                (Datatype::NormalizedString, normalized),
                (Datatype::Token, token),
                (Datatype::Language, language),
                (Datatype::Name, name),
                (Datatype::NcName, ncname),
                (Datatype::NmToken, nmtoken),
            ] {
                assert_eq!(
                    is_valid_lexical(&datatype, &word),
                    expected,
                    "datatype={datatype:?}, word={word:?}"
                );
            }
        }
    }
}
