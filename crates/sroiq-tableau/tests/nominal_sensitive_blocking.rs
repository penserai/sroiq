use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency};

fn spy_point_case(maximum_predecessors: u32) -> Ontology {
    let mut ontology = Ontology::new();
    let unsatisfiable = ontology
        .interner_mut()
        .intern_concept("urn:test:Unsatisfiable");
    let r = ontology.interner_mut().intern_role("urn:test:r");
    let p = ontology.interner_mut().intern_role("urn:test:p");
    let inverse_p = ontology.interner_mut().intern_role("urn:test:inverseP");
    let spy = ontology.interner_mut().intern_individual("urn:test:spy");
    let subject = ontology
        .interner_mut()
        .intern_individual("urn:test:subject");

    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(unsatisfiable),
        Concept::at_least(3, Role::Atomic(r), Concept::Top),
    ));
    ontology.add_axiom(Axiom::InverseObjectProperties(
        Role::Atomic(p),
        Role::Atomic(inverse_p),
    ));
    ontology.add_axiom(Axiom::ClassAssertion(Concept::Top, spy));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Top,
        Concept::exists(Role::Atomic(p), Concept::Nominal(spy)),
    ));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::at_most(maximum_predecessors, Role::Atomic(inverse_p), Concept::Top),
        spy,
    ));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::Named(unsatisfiable),
        subject,
    ));
    ontology
}

#[test]
fn fixed_nominal_edges_cannot_be_satisfied_by_blocker_copying() {
    assert_eq!(
        AlchReasoner::new(spy_point_case(2))
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn raising_the_inverse_bound_preserves_a_finite_countermodel() {
    assert_eq!(
        AlchReasoner::new(spy_point_case(3))
            .unwrap()
            .check_consistency(),
        Consistency::Consistent
    );
}
