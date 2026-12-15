//! Deterministic counting/NI family for agenda policy qualification.

use std::fmt::Write as _;

/// Render a consistent source with exactly `original_individuals` named
/// individuals.
///
/// Each active two-name counting gadget starts an unbounded `s`-chain of `A` nodes
/// whose every member points through `r` at the named target. The inverse `r`
/// maximum at that nominal forces NI conversion into two persistent fresh
/// roots. The active gadget count is `original_individuals / 64`, scaling from
/// 8 to 32 without crossing the established complete-search iteration limit.
/// Four names form a nominal choice whose first option clashes and whose second
/// option succeeds after exact agenda restoration. Remaining names are declared
/// source individuals, not aliases or generated tableau nodes.
pub fn render(original_individuals: usize) -> Result<String, String> {
    if original_individuals < 512 || !original_individuals.is_multiple_of(512) {
        return Err("ORIGINAL_NAMES must be a multiple of 512 and at least 512".into());
    }
    let gadgets = original_individuals / 64;
    let padding = original_individuals - gadgets * 2 - 4;
    let mut source = String::with_capacity(gadgets.saturating_mul(640));
    writeln!(
        source,
        "Prefix(:=<urn:sroiq:agenda-counting:sat:{original_individuals}:>)"
    )
    .unwrap();
    writeln!(source, "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)").unwrap();
    writeln!(source, "Ontology(").unwrap();
    for index in 0..gadgets {
        writeln!(source, " Declaration(Class(:A{index}))").unwrap();
        writeln!(source, " Declaration(ObjectProperty(:s{index}))").unwrap();
        writeln!(source, " Declaration(ObjectProperty(:r{index}))").unwrap();
        writeln!(source, " Declaration(NamedIndividual(:o{index}))").unwrap();
        writeln!(source, " Declaration(NamedIndividual(:a{index}))").unwrap();
        writeln!(
            source,
            " SubClassOf(:A{index} ObjectSomeValuesFrom(:s{index} :A{index}))"
        )
        .unwrap();
        writeln!(
            source,
            " SubClassOf(:A{index} ObjectSomeValuesFrom(:r{index} ObjectOneOf(:o{index})))"
        )
        .unwrap();
        writeln!(
            source,
            " ClassAssertion(ObjectMaxCardinality(2 ObjectInverseOf(:r{index}) owl:Thing) :o{index})"
        )
        .unwrap();
        writeln!(source, " ClassAssertion(:A{index} :a{index})").unwrap();
    }
    writeln!(source, " Declaration(ObjectProperty(:choiceRole))").unwrap();
    for name in ["choice", "left", "right", "target"] {
        writeln!(source, " Declaration(NamedIndividual(:{name}))").unwrap();
    }
    for index in 0..padding {
        writeln!(source, " Declaration(NamedIndividual(:padding{index}))").unwrap();
    }
    writeln!(
        source,
        " ClassAssertion(ObjectUnionOf(ObjectOneOf(:left) ObjectOneOf(:right)) :choice)"
    )
    .unwrap();
    writeln!(
        source,
        " ObjectPropertyAssertion(:choiceRole :choice :target)"
    )
    .unwrap();
    writeln!(
        source,
        " NegativeObjectPropertyAssertion(:choiceRole :left :target)"
    )
    .unwrap();
    writeln!(source, ")").unwrap();
    Ok(source)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_sources_are_deterministic_parseable_and_exactly_sized() {
        for names in [512, 1_024, 2_048] {
            let first = render(names).unwrap();
            assert_eq!(first, render(names).unwrap());
            assert_eq!(first.matches("Declaration(NamedIndividual").count(), names);
            sroiq_io::ofn::parse(&first).unwrap();
        }
    }

    #[test]
    fn invalid_sizes_fail_closed() {
        for names in [0, 64, 511, 513, 768] {
            assert!(render(names).is_err());
        }
    }

    #[test]
    fn committed_scaled_sources_match_the_generator_byte_for_byte() {
        let corpus = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join("corpus/agenda-counting-scaled");
        for names in [512, 1_024, 2_048] {
            let path = corpus.join(format!("sat-{names}.ofn"));
            assert_eq!(
                std::fs::read_to_string(path).unwrap(),
                render(names).unwrap()
            );
        }
    }
}
