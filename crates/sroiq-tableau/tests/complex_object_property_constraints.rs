use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency};

fn finite_range_case(exclude_b: bool) -> Ontology {
    let mut ontology = Ontology::new();
    let r = ontology.interner_mut().intern_role("urn:test:r");
    let a = ontology.interner_mut().intern_individual("urn:test:a");
    let b = ontology.interner_mut().intern_individual("urn:test:b");
    let x = ontology.interner_mut().intern_individual("urn:test:x");
    let y = ontology.interner_mut().intern_individual("urn:test:y");

    ontology.add_axiom(Axiom::ObjectPropertyRange(
        Role::Atomic(r),
        Concept::or([Concept::Nominal(a), Concept::Nominal(b)]),
    ));
    ontology.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, y));
    ontology.add_axiom(Axiom::DifferentIndividuals(vec![y, a]));
    if exclude_b {
        ontology.add_axiom(Axiom::DifferentIndividuals(vec![y, b]));
    }
    ontology
}

fn finite_domain_case() -> Ontology {
    let mut ontology = Ontology::new();
    let r = ontology.interner_mut().intern_role("urn:test:r");
    let a = ontology.interner_mut().intern_individual("urn:test:a");
    let b = ontology.interner_mut().intern_individual("urn:test:b");
    let x = ontology.interner_mut().intern_individual("urn:test:x");
    let y = ontology.interner_mut().intern_individual("urn:test:y");

    ontology.add_axiom(Axiom::ObjectPropertyDomain(
        Role::Atomic(r),
        Concept::or([Concept::Nominal(a), Concept::Nominal(b)]),
    ));
    ontology.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, y));
    ontology.add_axiom(Axiom::DifferentIndividuals(vec![x, a, b]));
    ontology
}

#[test]
fn complex_finite_range_closes_when_every_nominal_is_excluded() {
    assert_eq!(
        AlchReasoner::new(finite_range_case(true))
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn complex_finite_range_preserves_an_available_nominal_model() {
    assert_eq!(
        AlchReasoner::new(finite_range_case(false))
            .unwrap()
            .check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn complex_domain_is_applied_to_the_edge_source() {
    assert_eq!(
        AlchReasoner::new(finite_domain_case())
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}
