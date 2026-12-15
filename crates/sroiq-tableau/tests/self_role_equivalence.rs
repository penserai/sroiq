//! Role loops and ObjectHasSelf denote exactly the same condition.
use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::{AlchReasoner, Consistency, ReasonerSession};

#[test]
fn asserted_loops_entail_self_for_both_role_orientations() {
    let mut ontology = Ontology::new();
    let role = Role::Atomic(ontology.interner_mut().intern_role("likes"));
    let peter = ontology.interner_mut().intern_individual("Peter");
    ontology.add_axiom(Axiom::ObjectPropertyAssertion(role, peter, peter));
    let session = ReasonerSession::from_ontology(ontology).unwrap();
    for query_role in [role, role.invert()] {
        assert!(
            session
                .is_instance_of(peter, &Concept::has_self(query_role))
                .unwrap()
        );
    }
}

#[test]
fn loop_self_clashes_preserve_both_input_premises_in_either_assertion_order() {
    for inverse in [false, true] {
        for denial_first in [false, true] {
            let mut ontology = Ontology::new();
            let role = Role::Atomic(ontology.interner_mut().intern_role("r"));
            let a = ontology.interner_mut().intern_individual("a");
            let mut axioms = [
                Axiom::ObjectPropertyAssertion(role, a, a),
                Axiom::ClassAssertion(
                    Concept::not(Concept::has_self(if inverse {
                        role.invert()
                    } else {
                        role
                    })),
                    a,
                ),
            ];
            if denial_first {
                axioms.reverse();
            }
            ontology.extend_axioms(axioms);
            assert_eq!(
                AlchReasoner::new(ontology.clone())
                    .unwrap()
                    .check_consistency(),
                Consistency::Inconsistent
            );
            let explanation = sroiq_tableau::services::explain_inconsistency(&ontology)
                .unwrap()
                .unwrap();
            assert_eq!(
                explanation.used_axioms(),
                ontology.axioms().map(|(id, _)| id).collect()
            );
            assert!(explanation.render().contains("SelfRoleIntroduction"));
            for (removed, _) in ontology.axioms() {
                let mut subset = Ontology::with_interner(ontology.interner().clone());
                subset.extend_axioms(
                    ontology
                        .axioms()
                        .filter(|(id, _)| *id != removed)
                        .map(|(_, axiom)| axiom.clone()),
                );
                assert_eq!(
                    AlchReasoner::new(subset).unwrap().check_consistency(),
                    Consistency::Consistent
                );
            }
        }
    }
}

#[test]
fn equality_and_role_inclusions_create_self_memberships() {
    for shape in 0..3 {
        let mut ontology = Ontology::new();
        let r = Role::Atomic(ontology.interner_mut().intern_role("r"));
        let s = Role::Atomic(ontology.interner_mut().intern_role("s"));
        let a = ontology.interner_mut().intern_individual("a");
        let b = ontology.interner_mut().intern_individual("b");
        let query_role = match shape {
            0 => {
                ontology.add_axiom(Axiom::ObjectPropertyAssertion(r, a, b));
                ontology.add_axiom(Axiom::SameIndividual(vec![a, b]));
                r
            }
            1 => {
                ontology.add_axiom(Axiom::ObjectPropertyAssertion(r, a, a));
                ontology.add_axiom(Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s));
                s
            }
            _ => {
                ontology.add_axiom(Axiom::ObjectPropertyAssertion(r, a, a));
                ontology.add_axiom(Axiom::InverseObjectProperties(r, s));
                s
            }
        };
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        assert!(
            session
                .is_instance_of(a, &Concept::has_self(query_role))
                .unwrap(),
            "shape={shape}"
        );
        assert!(
            session
                .is_instance_of(a, &Concept::has_self(query_role.invert()))
                .unwrap(),
            "inverse shape={shape}"
        );
    }
}

#[test]
fn inverse_self_assertions_expand_to_atomic_loops_and_negative_self_clashes() {
    let mut ontology = Ontology::new();
    let role = Role::Atomic(ontology.interner_mut().intern_role("r"));
    let a = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::ClassAssertion(Concept::has_self(role.invert()), a));
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::has_self(role)),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn a_branch_local_loop_does_not_make_self_membership_an_entailment() {
    let mut ontology = Ontology::new();
    let role = Role::Atomic(ontology.interner_mut().intern_role("r"));
    let c = ontology.interner_mut().intern_concept("C");
    let a = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::or([Concept::has_self(role), Concept::Named(c)]),
        a,
    ));
    let session = ReasonerSession::from_ontology(ontology).unwrap();
    for _ in 0..2 {
        assert!(!session.is_instance_of(a, &Concept::has_self(role)).unwrap());
        assert!(
            !session
                .is_instance_of(a, &Concept::has_self(role.invert()))
                .unwrap()
        );
        assert_eq!(session.check_consistency(), Consistency::Consistent);
    }
}
