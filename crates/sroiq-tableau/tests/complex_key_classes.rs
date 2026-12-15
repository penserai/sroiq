use sroiq_syntax::datatype::Literal;
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency};

#[test]
fn arbitrary_key_classes_enforce_equality_with_original_axiom_provenance() {
    for shape in 0..4 {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let target = o.interner_mut().intern_individual("target");
        let c = o.interner_mut().intern_concept("C");
        let d = o.interner_mut().intern_concept("D");
        let p = o.interner_mut().intern_data_property("p");
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        let key_class = match shape {
            0 => Concept::and([Concept::Named(c), Concept::Named(d)]),
            1 => Concept::not(Concept::Named(c)),
            2 => Concept::exists(r, Concept::Named(c)),
            _ => Concept::Top,
        };
        o.add_axiom(Axiom::HasKey(key_class.clone(), vec![], vec![p]));
        for individual in [a, b] {
            if shape == 2 {
                o.add_axiom(Axiom::ObjectPropertyAssertion(r, individual, target));
            } else if shape != 3 {
                o.add_axiom(Axiom::ClassAssertion(key_class.clone(), individual));
            }
            o.add_axiom(Axiom::DataPropertyAssertion(
                p,
                individual,
                Literal::int_literal("0"),
            ));
        }
        if shape == 2 {
            o.add_axiom(Axiom::ClassAssertion(Concept::Named(c), target));
        }
        o.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
        assert_eq!(
            AlchReasoner::new(o.clone()).unwrap().check_consistency(),
            Consistency::Inconsistent,
            "shape={shape}"
        );
        let proof = sroiq_tableau::services::explain_inconsistency(&o)
            .unwrap()
            .unwrap();
        assert_eq!(
            proof.used_axioms(),
            o.axioms().map(|(id, _)| id).collect(),
            "shape={shape}: {}",
            proof.render()
        );
        for (removed, _) in o.axioms() {
            let mut subset = Ontology::with_interner(o.interner().clone());
            subset.extend_axioms(
                o.axioms()
                    .filter(|(id, _)| *id != removed)
                    .map(|(_, ax)| ax.clone()),
            );
            assert_eq!(
                AlchReasoner::new(subset).unwrap().check_consistency(),
                Consistency::Consistent,
                "removed={removed:?} shape={shape}"
            );
        }
    }
}

#[test]
fn complex_keys_keep_anonymous_subjects_outside_named_scope() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let c = o.interner_mut().intern_concept("C");
    let d = o.interner_mut().intern_concept("D");
    let p = o.interner_mut().intern_data_property("p");
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let key = Concept::and([Concept::Named(c), Concept::Named(d)]);
    o.add_axiom(Axiom::HasKey(key.clone(), vec![], vec![p]));
    o.add_axiom(Axiom::ClassAssertion(key.clone(), a));
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        a,
        Literal::int_literal("0"),
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::exists(
            r,
            Concept::and([
                key,
                Concept::data_has_value(p, Literal::int_literal("0")),
                Concept::not(Concept::Nominal(a)),
            ]),
        ),
        b,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn branch_sensitive_key_membership_and_retraction_preserve_cloned_answers() {
    use sroiq_tableau::ReasonerSession;
    use sroiq_tableau::precondition::AboxDelta;
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let c = o.interner_mut().intern_concept("C");
    let d = o.interner_mut().intern_concept("D");
    let safe = o.interner_mut().intern_concept("Safe");
    let p = o.interner_mut().intern_data_property("p");
    let key = Concept::and([Concept::Named(c), Concept::Named(d)]);
    o.add_axiom(Axiom::HasKey(key.clone(), vec![], vec![p]));
    o.add_axiom(Axiom::ClassAssertion(key.clone(), a));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Or(vec![key.clone(), Concept::Named(safe)]),
        b,
    ));
    for individual in [a, b] {
        o.add_axiom(Axiom::DataPropertyAssertion(
            p,
            individual,
            Literal::int_literal("0"),
        ));
    }
    o.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    assert!(session.is_instance_of(b, &Concept::Named(safe)).unwrap());
    let before = session.clone();
    let (fresh,) = {
        let v = session.intern_concepts(&["Fresh"]);
        (v[0],)
    };
    let forced = Axiom::ClassAssertion(key, b);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![forced.clone()],
            removes: vec![],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![forced],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(session.is_instance_of(b, &Concept::Named(safe)).unwrap());
    assert!(!session.is_instance_of(b, &Concept::Named(fresh)).unwrap());
    assert!(before.is_instance_of(b, &Concept::Named(safe)).unwrap());
    let hierarchy = session.classify().unwrap();
    assert_eq!(hierarchy.concepts, vec![c, d, safe, fresh]);
}
