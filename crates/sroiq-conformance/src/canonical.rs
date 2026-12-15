//! Canonical fixture format used in `corpus/<entry>/expected.txt`.
//!
//! See `corpus/README.md` for the textual specification. This module owns the
//! Rust-side data type, parser, and serializer. Round-tripping
//! parse → serialize must be byte-identical for any well-formed input.

use std::collections::BTreeSet;
use std::fmt;
use std::path::Path;
use std::str::FromStr;

/// Whether the ontology is consistent.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Consistency {
    Consistent,
    Inconsistent,
}

impl fmt::Display for Consistency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Consistent => "consistent",
            Self::Inconsistent => "inconsistent",
        })
    }
}

/// Canonical reasoning facts for a single ontology.
///
/// Sets are `BTreeSet` so iteration order is automatically lexical, which is
/// what the canonical format requires. `Eq` implementations therefore compare
/// the same two reasonings as equal regardless of the insertion order they
/// were built up in.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct CanonicalFacts {
    pub consistency: Consistency,
    pub unsatisfiable: BTreeSet<String>,
    pub subsumptions: BTreeSet<(String, String)>,
    pub realization: BTreeSet<(String, String)>,
}

impl Default for CanonicalFacts {
    fn default() -> Self {
        Self {
            consistency: Consistency::Consistent,
            unsatisfiable: BTreeSet::new(),
            subsumptions: BTreeSet::new(),
            realization: BTreeSet::new(),
        }
    }
}

impl CanonicalFacts {
    pub fn new(consistency: Consistency) -> Self {
        Self {
            consistency,
            ..Self::default()
        }
    }

    /// Serialize to the canonical text form. Round-trips with [`parse`].
    pub fn render(&self) -> String {
        let mut s = String::new();
        s.push_str("[consistency]\n");
        s.push_str(&format!("{}\n", self.consistency));
        s.push('\n');

        s.push_str("[unsatisfiable]\n");
        for c in &self.unsatisfiable {
            s.push_str(c);
            s.push('\n');
        }
        s.push('\n');

        s.push_str("[subsumptions]\n");
        for (sub, sup) in &self.subsumptions {
            s.push_str(sub);
            s.push(' ');
            s.push_str(sup);
            s.push('\n');
        }
        s.push('\n');

        s.push_str("[realization]\n");
        for (cls, ind) in &self.realization {
            s.push_str(cls);
            s.push(' ');
            s.push_str(ind);
            s.push('\n');
        }
        s
    }

    pub fn parse_file(path: &Path) -> Result<Self, ParseError> {
        let raw = std::fs::read_to_string(path)
            .map_err(|e| ParseError::Io(path.display().to_string(), e))?;
        Self::from_str(&raw)
    }
}

/// Parse error variants. Line numbers are 1-based.
#[derive(Debug)]
pub enum ParseError {
    Io(String, std::io::Error),
    UnexpectedSection { line: usize, found: String },
    MissingSection(&'static str),
    BadConsistency { line: usize, found: String },
    BadPair { line: usize, found: String },
    BadName { line: usize, found: String },
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(path, err) => write!(f, "io error reading {path}: {err}"),
            Self::UnexpectedSection { line, found } => {
                write!(f, "line {line}: unexpected section header `{found}`")
            }
            Self::MissingSection(name) => write!(f, "missing section [{name}]"),
            Self::BadConsistency { line, found } => write!(
                f,
                "line {line}: expected `consistent` or `inconsistent`, got `{found}`"
            ),
            Self::BadPair { line, found } => {
                write!(f, "line {line}: expected `<name> <name>`, got `{found}`")
            }
            Self::BadName { line, found } => {
                write!(f, "line {line}: empty or malformed name `{found}`")
            }
        }
    }
}

impl std::error::Error for ParseError {}

impl FromStr for CanonicalFacts {
    type Err = ParseError;

    fn from_str(input: &str) -> Result<Self, Self::Err> {
        let mut facts = CanonicalFacts::default();
        let mut current: Option<&'static str> = None;
        let mut consistency_seen = false;
        let mut sections_seen: BTreeSet<&'static str> = BTreeSet::new();

        for (i, raw_line) in input.lines().enumerate() {
            let lineno = i + 1;
            let line = raw_line.trim();
            // Skip blank lines and comments — they only delimit sections.
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if let Some(stripped) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                let section = match stripped {
                    "consistency" => "consistency",
                    "unsatisfiable" => "unsatisfiable",
                    "subsumptions" => "subsumptions",
                    "realization" => "realization",
                    _ => {
                        return Err(ParseError::UnexpectedSection {
                            line: lineno,
                            found: stripped.to_string(),
                        });
                    }
                };
                current = Some(section);
                sections_seen.insert(section);
                continue;
            }

            match current {
                Some("consistency") => {
                    facts.consistency = match line {
                        "consistent" => Consistency::Consistent,
                        "inconsistent" => Consistency::Inconsistent,
                        other => {
                            return Err(ParseError::BadConsistency {
                                line: lineno,
                                found: other.to_string(),
                            });
                        }
                    };
                    consistency_seen = true;
                }
                Some("unsatisfiable") => {
                    if line.contains(char::is_whitespace) {
                        return Err(ParseError::BadName {
                            line: lineno,
                            found: line.to_string(),
                        });
                    }
                    facts.unsatisfiable.insert(line.to_string());
                }
                Some("subsumptions") => {
                    let pair = parse_pair(line, lineno)?;
                    facts.subsumptions.insert(pair);
                }
                Some("realization") => {
                    let pair = parse_pair(line, lineno)?;
                    facts.realization.insert(pair);
                }
                None => {
                    return Err(ParseError::UnexpectedSection {
                        line: lineno,
                        found: line.to_string(),
                    });
                }
                _ => unreachable!(),
            }
        }

        if !consistency_seen {
            return Err(ParseError::MissingSection("consistency"));
        }
        for required in ["unsatisfiable", "subsumptions", "realization"] {
            if !sections_seen.contains(required) {
                return Err(ParseError::MissingSection(match required {
                    "unsatisfiable" => "unsatisfiable",
                    "subsumptions" => "subsumptions",
                    "realization" => "realization",
                    _ => unreachable!(),
                }));
            }
        }

        Ok(facts)
    }
}

fn parse_pair(line: &str, lineno: usize) -> Result<(String, String), ParseError> {
    let mut it = line.split_whitespace();
    let a = it.next();
    let b = it.next();
    let extra = it.next();
    match (a, b, extra) {
        (Some(a), Some(b), None) if !a.is_empty() && !b.is_empty() => {
            Ok((a.to_string(), b.to_string()))
        }
        _ => Err(ParseError::BadPair {
            line: lineno,
            found: line.to_string(),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_default_facts() {
        let facts = CanonicalFacts::default();
        let rendered = facts.render();
        let parsed: CanonicalFacts = rendered.parse().unwrap();
        assert_eq!(facts, parsed);
    }

    #[test]
    fn round_trip_populated_facts() {
        let mut facts = CanonicalFacts::new(Consistency::Consistent);
        facts.unsatisfiable.insert("Foo".into());
        facts.subsumptions.insert(("A".into(), "B".into()));
        facts.subsumptions.insert(("B".into(), "C".into()));
        facts.realization.insert(("Person".into(), "alice".into()));
        let rendered = facts.render();
        let parsed: CanonicalFacts = rendered.parse().unwrap();
        assert_eq!(facts, parsed);
    }

    #[test]
    fn parse_canonical_example() {
        let input = "\
[consistency]
consistent

[unsatisfiable]

[subsumptions]
A B
B C

[realization]
Person alice
Person bob
";
        let facts: CanonicalFacts = input.parse().unwrap();
        assert_eq!(facts.consistency, Consistency::Consistent);
        assert!(facts.unsatisfiable.is_empty());
        assert_eq!(facts.subsumptions.len(), 2);
        assert!(
            facts
                .subsumptions
                .contains(&("A".to_string(), "B".to_string()))
        );
        assert!(
            facts
                .subsumptions
                .contains(&("B".to_string(), "C".to_string()))
        );
        assert_eq!(facts.realization.len(), 2);
    }

    #[test]
    fn parse_inconsistent_collapses_other_sections() {
        let input = "\
[consistency]
inconsistent

[unsatisfiable]

[subsumptions]

[realization]
";
        let facts: CanonicalFacts = input.parse().unwrap();
        assert_eq!(facts.consistency, Consistency::Inconsistent);
    }

    #[test]
    fn parse_rejects_unknown_section() {
        let input = "\
[consistency]
consistent

[mystery]
foo
";
        let err = input.parse::<CanonicalFacts>().unwrap_err();
        assert!(matches!(err, ParseError::UnexpectedSection { .. }));
    }

    #[test]
    fn parse_rejects_bad_consistency_value() {
        let input = "\
[consistency]
maybe

[unsatisfiable]

[subsumptions]

[realization]
";
        let err = input.parse::<CanonicalFacts>().unwrap_err();
        assert!(matches!(err, ParseError::BadConsistency { .. }));
    }

    #[test]
    fn parse_rejects_malformed_pair() {
        let input = "\
[consistency]
consistent

[unsatisfiable]

[subsumptions]
only-one-token

[realization]
";
        let err = input.parse::<CanonicalFacts>().unwrap_err();
        assert!(matches!(err, ParseError::BadPair { .. }));
    }

    #[test]
    fn parse_requires_consistency_section() {
        let input = "\
[unsatisfiable]

[subsumptions]

[realization]
";
        let err = input.parse::<CanonicalFacts>().unwrap_err();
        assert!(matches!(err, ParseError::MissingSection("consistency")));
    }

    #[test]
    fn realistic_alc_toy_round_trip() {
        let facts: CanonicalFacts = include_str!("../../../corpus/alc-toy/expected.txt")
            .parse()
            .expect("alc-toy expected.txt is well-formed");
        assert_eq!(facts.consistency, Consistency::Consistent);
        assert!(facts.subsumptions.contains(&(
            "http://sroiq-corpus/alc-toy#A".to_string(),
            "http://sroiq-corpus/alc-toy#B".to_string()
        )));
        assert!(facts.realization.contains(&(
            "http://sroiq-corpus/alc-toy#A".to_string(),
            "http://sroiq-corpus/alc-toy#alice".to_string()
        )));
    }
}
