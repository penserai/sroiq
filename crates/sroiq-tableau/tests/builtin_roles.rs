use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency, ForallMode, ReasonerSession};

#[test]
fn universal_restrictions_reach_disconnected_and_new_nodes() {
    for mode in [
        ForallMode::FullBfs,
        ForallMode::Incremental,
        ForallMode::CrossCheck,
    ] {
        for fresh in [false, true] {
            let mut o = Ontology::new();
            let c = Concept::Named(o.interner_mut().intern_concept("C"));
            let r = Role::Atomic(o.interner_mut().intern_role("r"));
            let a = o.interner_mut().intern_individual("a");
            let b = o.interner_mut().intern_individual("b");
            o.add_axiom(Axiom::ClassAssertion(
                Concept::Forall(Role::Top, Box::new(c.clone())),
                a,
            ));
            let negative = Concept::not(c);
            o.add_axiom(Axiom::ClassAssertion(
                if fresh {
                    Concept::exists(r, negative)
                } else {
                    negative
                },
                b,
            ));
            assert_eq!(
                AlchReasoner::new(o)
                    .unwrap()
                    .with_forall_mode(mode)
                    .check_consistency(),
                Consistency::Inconsistent
            );
        }
    }
}

#[test]
fn bottom_property_has_no_asserted_or_existential_edges() {
    for existential in [false, true] {
        let mut o = Ontology::new();
        let r = Role::Atomic(
            o.interner_mut()
                .intern_role("http://www.w3.org/2002/07/owl#bottomObjectProperty"),
        );
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        o.add_axiom(if existential {
            Axiom::ClassAssertion(Concept::exists(r, Concept::Top), a)
        } else {
            Axiom::ObjectPropertyAssertion(r, a, b)
        });
        assert_eq!(
            ReasonerSession::from_ontology(o)
                .unwrap()
                .check_consistency(),
            Consistency::Inconsistent
        );
    }
}

#[test]
fn universal_existence_can_reuse_an_unconnected_domain_element() {
    let mut o = Ontology::new();
    let c = Concept::Named(o.interner_mut().intern_concept("C"));
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    o.add_axiom(Axiom::ClassAssertion(c.clone(), b));
    o.add_axiom(Axiom::ClassAssertion(Concept::exists(Role::Top, c), a));
    assert_eq!(
        ReasonerSession::from_ontology(o)
            .unwrap()
            .check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn universal_property_cannot_be_negatively_asserted() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    o.add_axiom(Axiom::NegativeObjectPropertyAssertion(Role::Top, a, b));
    assert_eq!(
        ReasonerSession::from_ontology(o)
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}
