use sroiq_syntax::datatype::Literal;
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency};

#[test]
fn ground_nominal_and_self_literals_obey_complements() {
    for nominal in [false, true] {
        for reverse in [false, true] {
            let mut o = Ontology::new();
            let a = o.interner_mut().intern_individual("a");
            let b = o.interner_mut().intern_individual("b");
            let r = Role::Atomic(o.interner_mut().intern_role("r"));
            let positive = if nominal {
                Concept::Nominal(b)
            } else {
                Concept::HasSelf(r)
            };
            let negative = Concept::not(positive.clone());
            for concept in [positive.clone(), negative.clone()] {
                let mut one = Ontology::with_interner(o.interner().clone());
                one.add_axiom(Axiom::ClassAssertion(concept, a));
                assert_eq!(
                    AlchReasoner::new(one).unwrap().check_consistency(),
                    Consistency::Consistent
                );
            }
            for concept in if reverse {
                [negative, positive]
            } else {
                [positive, negative]
            } {
                o.add_axiom(Axiom::ClassAssertion(concept, a));
            }
            assert_eq!(
                AlchReasoner::new(o).unwrap().check_consistency(),
                Consistency::Inconsistent
            );
        }
    }
}

#[test]
fn ground_inverse_self_implies_the_atomic_self_edge() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_individual("a");
    let r = o.interner_mut().intern_role("r");
    o.add_axiom(Axiom::ClassAssertion(Concept::HasSelf(Role::Inverse(r)), a));
    o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
        Role::Atomic(r),
        a,
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn named_body_matches_retain_equality_premises() {
    for shape in 0..4 {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let c = o.interner_mut().intern_concept("C");
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        let p = o.interner_mut().intern_data_property("p");
        let value = Literal::int_literal("0");
        let (positive, negative) = match shape {
            0 => (
                Axiom::ClassAssertion(Concept::Named(c), a),
                Axiom::ClassAssertion(Concept::not(Concept::Named(c)), b),
            ),
            1 => (
                Axiom::ObjectPropertyAssertion(r, a, a),
                Axiom::NegativeObjectPropertyAssertion(r, b, b),
            ),
            2 => (
                Axiom::DataPropertyAssertion(p, a, value.clone()),
                Axiom::NegativeDataPropertyAssertion(p, b, value),
            ),
            _ => (
                Axiom::ClassAssertion(Concept::HasSelf(r), a),
                Axiom::NegativeObjectPropertyAssertion(r, a, b),
            ),
        };
        o.add_axiom(positive);
        o.add_axiom(Axiom::SameIndividual(vec![a, b]));
        o.add_axiom(negative);
        let mut reasoner = AlchReasoner::new(o.clone()).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "shape={shape}"
        );
        let proof = sroiq_tableau::services::explain_inconsistency(&o)
            .unwrap()
            .unwrap();
        assert_eq!(
            proof.used_axioms(),
            o.axioms().map(|(id, _)| id).collect(),
            "shape={shape}"
        );
        for (removed, _) in o.axioms() {
            let mut subset = Ontology::with_interner(o.interner().clone());
            for (id, axiom) in o.axioms() {
                if id != removed {
                    subset.add_axiom(axiom.clone());
                }
            }
            assert_eq!(
                AlchReasoner::new(subset).unwrap().check_consistency(),
                Consistency::Consistent
            );
        }
    }
}

#[test]
fn negative_object_assertion_retries_key_merge() {
    for inverse in [false, true] {
        for self_restriction in [false, true] {
            let mut o = Ontology::new();
            let a = o.interner_mut().intern_individual("a");
            let b = o.interner_mut().intern_individual("b");
            let keyed = o.interner_mut().intern_concept("Keyed");
            let key = o.interner_mut().intern_data_property("key");
            let rn = o.interner_mut().intern_role("r");
            let r = if inverse {
                Role::Inverse(rn)
            } else {
                Role::Atomic(rn)
            };
            o.add_axiom(Axiom::HasKey(Concept::Named(keyed), vec![], vec![key]));
            for individual in [a, b] {
                o.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), individual));
            }
            if self_restriction {
                o.add_axiom(Axiom::ClassAssertion(Concept::HasSelf(r), a));
            } else {
                o.add_axiom(Axiom::ObjectPropertyAssertion(r, a, a));
            }
            o.add_axiom(Axiom::NegativeObjectPropertyAssertion(r, b, b));
            o.add_axiom(Axiom::DataPropertyAssertion(
                key,
                b,
                Literal::int_literal("0"),
            ));
            o.add_axiom(Axiom::ClassAssertion(
                Concept::DataSomeValuesFrom(
                    key,
                    sroiq_syntax::datatype::DataRange::OneOf(vec![
                        Literal::int_literal("0"),
                        Literal::int_literal("1"),
                    ]),
                ),
                a,
            ));
            let mut reasoner = AlchReasoner::new(o).unwrap();
            assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
            let node = reasoner.tableau.abox.node_for_individual(a).unwrap();
            let peer = reasoner.tableau.abox.node_for_individual(b).unwrap();
            assert_ne!(node, peer, "negative assertion must reject key merge");
            let value = reasoner
                .tableau
                .interner
                .intern_data_value(&Literal::int_literal("1"));
            assert!(reasoner.tableau.index.contains_data(node, key, value));
        }
    }
}
