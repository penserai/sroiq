use sroiq_io::ofn;
use sroiq_syntax::{Axiom, Concept, IndividualName, Ontology};

fn parse(body: &str) -> Ontology {
    ofn::parse(&format!("Prefix(:=<urn:anonymous:>) Ontology({body})"))
        .expect("standard anonymous individuals must parse")
}

fn asserted_individuals(ontology: &Ontology) -> Vec<IndividualName> {
    ontology
        .axioms()
        .filter_map(|(_, axiom)| match axiom {
            Axiom::ClassAssertion(_, individual) => Some(*individual),
            _ => None,
        })
        .collect()
}

#[test]
fn repeated_bare_and_legacy_wrapped_labels_share_one_anonymous_identity() {
    let ontology = parse(
        "ClassAssertion(:A _:supportProbe)
         ClassAssertion(:B _:supportProbe)
         ClassAssertion(:C AnonymousIndividual(_:supportProbe))
         ClassAssertion(:D _:other)",
    );
    let individuals = asserted_individuals(&ontology);
    assert_eq!(individuals[0], individuals[1]);
    assert_eq!(individuals[0], individuals[2]);
    assert_ne!(individuals[0], individuals[3]);
    assert_eq!(ontology.interner().individual_count(), 2);
    for individual in individuals {
        assert!(ontology.interner().is_anonymous_individual(individual));
        assert!(!ontology.interner().is_named_individual(individual));
    }
}

#[test]
fn anonymous_labels_never_alias_named_iris_in_either_insertion_order() {
    for body in [
        "ClassAssertion(:A _:b0) ClassAssertion(:B <b0>) ClassAssertion(:C <_:b0>)",
        "ClassAssertion(:B <b0>) ClassAssertion(:C <_:b0>) ClassAssertion(:A _:b0)",
    ] {
        let ontology = parse(body);
        let individuals = asserted_individuals(&ontology);
        assert_eq!(ontology.interner().individual_count(), 3);
        let anonymous: Vec<_> = individuals
            .iter()
            .copied()
            .filter(|i| ontology.interner().is_anonymous_individual(*i))
            .collect();
        assert_eq!(anonymous.len(), 1);
        for iri in ["b0", "_:b0"] {
            let named = ontology.interner().get_individual(iri).unwrap();
            assert!(ontology.interner().is_named_individual(named));
            assert_ne!(named, anonymous[0]);
        }
    }
}

#[test]
fn bare_labels_work_in_property_nominal_and_has_value_positions() {
    let ontology = parse(
        "ClassAssertion(:A _:a)
         ClassAssertion(:B _:b)
         ObjectPropertyAssertion(:r _:a _:b)
         NegativeObjectPropertyAssertion(:s _:b _:a)
         ClassAssertion(ObjectOneOf(_:a) _:b)
         ClassAssertion(ObjectHasValue(:r _:b) _:a)
         DataPropertyAssertion(:p _:a \"value\")
         SameIndividual(_:a AnonymousIndividual(_:a))",
    );
    let individuals = asserted_individuals(&ontology);
    let (a, b) = (individuals[0], individuals[1]);
    assert_eq!(ontology.interner().individual_count(), 2);
    let axioms: Vec<_> = ontology.axioms().map(|(_, axiom)| axiom).collect();
    assert!(
        matches!(axioms[2], Axiom::ObjectPropertyAssertion(_, from, to) if *from == a && *to == b)
    );
    assert!(
        matches!(axioms[3], Axiom::NegativeObjectPropertyAssertion(_, from, to) if *from == b && *to == a)
    );
    assert!(
        matches!(axioms[4], Axiom::ClassAssertion(Concept::Or(parts), subject) if parts == &[Concept::Nominal(a)] && *subject == b)
    );
    assert!(
        matches!(axioms[5], Axiom::ClassAssertion(Concept::Exists(_, filler), subject) if filler.as_ref() == &Concept::Nominal(b) && *subject == a)
    );
    assert!(matches!(axioms[6], Axiom::DataPropertyAssertion(_, subject, _) if *subject == a));
    assert!(matches!(axioms[7], Axiom::SameIndividual(parts) if parts == &[a, a]));
}

#[test]
fn bare_labels_accept_the_identifier_lexer_boundary_and_reject_malformed_labels() {
    for label in ["a", "_", "0", "9a", "some.node-1", "a-"] {
        let ontology = parse(&format!("ClassAssertion(:A _:{label})"));
        let individual = asserted_individuals(&ontology)[0];
        assert!(ontology.interner().is_anonymous_individual(individual));
        assert_eq!(
            ontology.interner().resolve_individual(individual),
            Some(label)
        );
    }
    for label in ["", ".a", "a.", "-a", ":a", "a:b"] {
        let source = format!("Prefix(:=<urn:anonymous:>) Ontology(ClassAssertion(:A _:{label}))");
        let errors = ofn::parse(&source).expect_err("malformed bare blank label must fail");
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("blank-node"))
        );
    }
    assert!(ofn::parse("Ontology(ClassAssertion(<urn:A> AnonymousIndividual(_:)))").is_err());
    // Compatibility for labels emitted by the historical wrapper writer.
    let ontology = parse("ClassAssertion(:A AnonymousIndividual(_:__sroiq:individual:0))");
    assert!(
        ontology
            .interner()
            .is_anonymous_individual(asserted_individuals(&ontology)[0])
    );
}

#[test]
fn non_ascii_node_labels_remain_outside_the_current_identifier_lexer() {
    // These labels are valid in the full SPARQL nodeID grammar. This bounded
    // repair does not broaden the existing ASCII identifier lexer to Unicode.
    for label in ["é", "aé", "节点"] {
        let source = format!("Prefix(:=<urn:anonymous:>) Ontology(ClassAssertion(:A _:{label}))");
        assert!(
            ofn::parse(&source).is_err(),
            "Unicode lexer boundary: {label}"
        );
    }
}
