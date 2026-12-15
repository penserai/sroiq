use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn disjunctive_disjointness_case(exclude_second_alternative: bool) -> Ontology {
    let mut ontology = Ontology::new();
    let trigger = ontology.interner_mut().intern_concept("urn:test:Trigger");
    let fixed = ontology.interner_mut().intern_concept("urn:test:Fixed");
    let first = ontology.interner_mut().intern_concept("urn:test:First");
    let second = ontology.interner_mut().intern_concept("urn:test:Second");
    let subject = ontology
        .interner_mut()
        .intern_individual("urn:test:subject");

    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(trigger),
        Concept::or([Concept::Named(first), Concept::Named(second)]),
    ));
    ontology.add_axiom(Axiom::DisjointClasses(vec![
        Concept::Named(fixed),
        Concept::Named(first),
    ]));
    if exclude_second_alternative {
        ontology.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(fixed),
            Concept::Named(second),
        ]));
    }
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(trigger), subject));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(fixed), subject));
    ontology
}

#[test]
fn every_named_disjunct_runs_absorbed_disjointness_hooks() {
    assert_eq!(
        AlchReasoner::new(disjunctive_disjointness_case(true))
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn branch_retry_preserves_the_available_disjunct_model() {
    assert_eq!(
        AlchReasoner::new(disjunctive_disjointness_case(false))
            .unwrap()
            .check_consistency(),
        Consistency::Consistent
    );
}
