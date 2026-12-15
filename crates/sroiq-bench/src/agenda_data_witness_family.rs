//! Deterministic symbolic data-witness family for agenda policy qualification.

use std::fmt::Write as _;

const REJECTED_VALUES_PER_GADGET: usize = 8;

/// Render a consistent source with exactly `original_individuals` named
/// individuals.
///
/// Each active gadget gives `a` an unbounded non-negative-integer key witness
/// and gives one disjointly typed peer the keys 0 through 7.  Trying those
/// values merges `a` with the peer through `HasKey`, clashes on `Left`/`Right`,
/// records a certified value rejection, and eventually extends the retained
/// symbolic witness search to the model value 8.  A four-name nominal choice
/// surrounds the witness work with a live reversible-agenda branch: its first
/// option clashes and its second succeeds.  The active gadget count is
/// `original_individuals / 64`; remaining names are source declarations.
pub fn render(original_individuals: usize) -> Result<String, String> {
    if original_individuals < 512 || !original_individuals.is_multiple_of(512) {
        return Err("ORIGINAL_NAMES must be a multiple of 512 and at least 512".into());
    }
    let gadgets = original_individuals / 64;
    let active_names = gadgets * 2 + 4;
    let padding = original_individuals
        .checked_sub(active_names)
        .expect("the validated family size contains every active name");
    let mut source = String::with_capacity(gadgets.saturating_mul(2_000));
    writeln!(
        source,
        "Prefix(:=<urn:sroiq:agenda-data-witness:sat:{original_individuals}:>)"
    )
    .unwrap();
    writeln!(source, "Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)").unwrap();
    writeln!(source, "Ontology(").unwrap();
    writeln!(source, " Declaration(Class(:Keyed))").unwrap();
    writeln!(source, " Declaration(Class(:Left))").unwrap();
    writeln!(source, " Declaration(Class(:Right))").unwrap();
    writeln!(source, " Declaration(Class(:Loop))").unwrap();
    writeln!(source, " Declaration(ObjectProperty(:step))").unwrap();
    writeln!(source, " DisjointClasses(:Left :Right)").unwrap();
    writeln!(
        source,
        " SubClassOf(:Loop ObjectSomeValuesFrom(:step :Loop))"
    )
    .unwrap();
    for index in 0..gadgets {
        writeln!(source, " Declaration(DataProperty(:key{index}))").unwrap();
        writeln!(source, " Declaration(NamedIndividual(:a{index}))").unwrap();
        writeln!(source, " Declaration(NamedIndividual(:peer{index}))").unwrap();
        writeln!(source, " HasKey(:Keyed () (:key{index}))").unwrap();
        writeln!(source, " ClassAssertion(:Keyed :a{index})").unwrap();
        writeln!(source, " ClassAssertion(:Left :a{index})").unwrap();
        writeln!(source, " ClassAssertion(:Loop :a{index})").unwrap();
        writeln!(
            source,
            " ClassAssertion(DataSomeValuesFrom(:key{index} xsd:nonNegativeInteger) :a{index})"
        )
        .unwrap();
        writeln!(source, " ClassAssertion(:Keyed :peer{index})").unwrap();
        writeln!(source, " ClassAssertion(:Right :peer{index})").unwrap();
        for value in 0..REJECTED_VALUES_PER_GADGET {
            writeln!(
                source,
                " DataPropertyAssertion(:key{index} :peer{index} \"{value}\"^^xsd:integer)"
            )
            .unwrap();
        }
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
            assert_eq!(first.matches(" HasKey(").count(), names / 64);
            assert_eq!(first.matches(" DataPropertyAssertion(").count(), names / 8);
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
            .join("corpus/agenda-data-witness-scaled");
        for names in [512, 1_024, 2_048] {
            let path = corpus.join(format!("sat-{names}.ofn"));
            assert_eq!(
                std::fs::read_to_string(path).unwrap(),
                render(names).unwrap()
            );
        }
    }
}
