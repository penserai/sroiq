//! Deterministic branch-heavy OFN families for agenda policy qualification.

use std::fmt::Write as _;
use std::str::FromStr;

/// Expected complete consistency result of a generated family.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Expected {
    Sat,
    LateUnsat,
}

impl Expected {
    fn label(self) -> &'static str {
        match self {
            Self::Sat => "sat",
            Self::LateUnsat => "late-unsat",
        }
    }
}

impl FromStr for Expected {
    type Err = &'static str;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        match value {
            "sat" => Ok(Self::Sat),
            "late-unsat" => Ok(Self::LateUnsat),
            _ => Err("expected result must be sat or late-unsat"),
        }
    }
}

/// Render a source with exactly `original_individuals` named individuals.
///
/// Each four-name gadget asserts `a ∈ {b,c}`, `r(a,target)`, and
/// `¬r(b,target)`. Trying `a=b` therefore clashes and retries `a=c`. In the
/// late-UNSAT variant only the final gadget also asserts `¬r(c,target)`, so all
/// earlier retry points must be traversed before the last choice is exhausted.
pub fn render(original_individuals: usize, expected: Expected) -> Result<String, String> {
    if original_individuals < 12 || !original_individuals.is_multiple_of(4) {
        return Err("ORIGINAL_NAMES must be a multiple of 4 and at least 12".into());
    }
    let gadgets = original_individuals / 4;
    let mut source = String::with_capacity(gadgets.saturating_mul(640));
    writeln!(
        source,
        "Prefix(:=<urn:sroiq:agenda-branch:{}:{}:>)",
        expected.label(),
        original_individuals
    )
    .unwrap();
    writeln!(source, "Ontology(").unwrap();
    writeln!(source, " Declaration(ObjectProperty(:r))").unwrap();
    for index in 0..gadgets {
        for name in ["a", "b", "c", "target"] {
            writeln!(source, " Declaration(NamedIndividual(:{name}{index}))").unwrap();
        }
        writeln!(
            source,
            " ClassAssertion(ObjectUnionOf(ObjectOneOf(:b{index}) ObjectOneOf(:c{index})) :a{index})"
        )
        .unwrap();
        writeln!(
            source,
            " ObjectPropertyAssertion(:r :a{index} :target{index})"
        )
        .unwrap();
        writeln!(
            source,
            " NegativeObjectPropertyAssertion(:r :b{index} :target{index})"
        )
        .unwrap();
        if expected == Expected::LateUnsat && index + 1 == gadgets {
            writeln!(
                source,
                " NegativeObjectPropertyAssertion(:r :c{index} :target{index})"
            )
            .unwrap();
        }
    }
    writeln!(source, ")").unwrap();
    Ok(source)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_sources_are_deterministic_parseable_and_exactly_sized() {
        for names in [12, 512, 1_024, 2_048] {
            for expected in [Expected::Sat, Expected::LateUnsat] {
                let first = render(names, expected).unwrap();
                assert_eq!(first, render(names, expected).unwrap());
                assert_eq!(first.matches("Declaration(NamedIndividual").count(), names);
                sroiq_io::ofn::parse(&first).unwrap();
            }
        }
    }

    #[test]
    fn only_the_late_unsat_final_gadget_forbids_both_choices() {
        let sat = render(12, Expected::Sat).unwrap();
        let unsat = render(12, Expected::LateUnsat).unwrap();
        assert!(!sat.contains("NegativeObjectPropertyAssertion(:r :c"));
        assert_eq!(
            unsat
                .matches("NegativeObjectPropertyAssertion(:r :c")
                .count(),
            1
        );
        assert!(unsat.contains("NegativeObjectPropertyAssertion(:r :c2 :target2)"));
    }

    #[test]
    fn invalid_sizes_fail_closed() {
        for names in [0, 8, 13, 510] {
            assert!(render(names, Expected::Sat).is_err());
        }
    }

    #[test]
    fn committed_scaled_sources_match_the_generator_byte_for_byte() {
        let corpus = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join("corpus/agenda-branch-scaled");
        for names in [512, 1_024, 2_048] {
            for expected in [Expected::Sat, Expected::LateUnsat] {
                let path = corpus.join(format!("{}-{names}.ofn", expected.label()));
                assert_eq!(
                    std::fs::read_to_string(path).unwrap(),
                    render(names, expected).unwrap()
                );
            }
        }
    }
}
