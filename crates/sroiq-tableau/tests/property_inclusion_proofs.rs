use sroiq_syntax::datatype::Literal;
use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};
use sroiq_tableau::{AlchReasoner, Consistency};

fn check_explanation(o: &Ontology, allowed_steps: &[&str]) {
    let proof = sroiq_tableau::services::explain_inconsistency(o)
        .unwrap()
        .unwrap();
    assert_eq!(proof.used_axioms(), o.axioms().map(|(id, _)| id).collect());
    let rendered = proof.render();
    assert!(
        allowed_steps.iter().any(|step| rendered.contains(step)),
        "expected a source-attributed inclusion or path step: {rendered}"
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
            Consistency::Consistent,
            "removing necessary premise {removed:?} must restore consistency"
        );
    }
}

#[test]
fn data_inclusion_chain_retains_assertion_and_each_inclusion() {
    for equivalent in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let q = o.interner_mut().intern_data_property("q");
        let r = o.interner_mut().intern_data_property("r");
        let a = o.interner_mut().intern_individual("a");
        for axiom in [
            Axiom::DataPropertyAssertion(p, a, Literal::int_literal("0")),
            if equivalent {
                Axiom::EquivalentDataProperties(vec![p, q])
            } else {
                Axiom::SubDataPropertyOf(p, q)
            },
            Axiom::SubDataPropertyOf(q, r),
            Axiom::NegativeDataPropertyAssertion(r, a, Literal::int_literal("0")),
        ] {
            o.add_axiom(axiom);
        }
        check_explanation(&o, &["PropertyInclusion"]);
    }
}

#[test]
fn object_inclusion_chain_retains_assertion_and_each_inclusion() {
    let mut o = Ontology::new();
    let p = Role::Atomic(o.interner_mut().intern_role("p"));
    let q = Role::Atomic(o.interner_mut().intern_role("q"));
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    for axiom in [
        Axiom::ObjectPropertyAssertion(p, a, b),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(p), q),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(q), r),
        Axiom::NegativeObjectPropertyAssertion(r, a, b),
    ] {
        o.add_axiom(axiom);
    }
    // The universal counterexample may now close directly through the role
    // automaton before materialized superedges reach the negative assertion.
    // Both proof routes must retain exactly the necessary source axioms, and
    // removing every one still has to restore consistency (checked above).
    check_explanation(&o, &["PropertyInclusion", "AutomatonStep"]);
}

#[test]
fn a_derived_data_conflict_can_backtrack() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let safe = o.interner_mut().intern_concept("Safe");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::SubDataPropertyOf(p, q));
    o.add_axiom(Axiom::NegativeDataPropertyAssertion(
        q,
        a,
        Literal::int_literal("0"),
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Or(vec![
            Concept::DataSomeValuesFrom(
                p,
                sroiq_syntax::datatype::DataRange::OneOf(vec![Literal::int_literal("0")]),
            ),
            Concept::Named(safe),
        ]),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn a_derived_object_conflict_can_backtrack() {
    for reverse in [false, true] {
        let mut o = Ontology::new();
        let p = Role::Atomic(o.interner_mut().intern_role("p"));
        let q = Role::Atomic(o.interner_mut().intern_role("q"));
        let safe = o.interner_mut().intern_concept("Safe");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let mut alternatives = vec![
            Concept::exists(p, Concept::Nominal(b)),
            Concept::Named(safe),
        ];
        if reverse {
            alternatives.reverse();
        }
        o.add_axiom(Axiom::SubObjectPropertyOf(SubRoleExpression::Role(p), q));
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(q, a, b));
        o.add_axiom(Axiom::ClassAssertion(Concept::Or(alternatives), a));
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn mixed_key_exclusion_retains_derived_object_and_data_witnesses() {
    use sroiq_syntax::datatype::{DataRange, Datatype};
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let child_q = o.interner_mut().intern_data_property("child_q");
    let trigger = o.interner_mut().intern_data_property("trigger");
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let child_r = Role::Atomic(o.interner_mut().intern_role("child_r"));
    let keyed = o.interner_mut().intern_concept("Keyed");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let c = o.interner_mut().intern_individual("c");
    for axiom in [
        Axiom::HasKey(Concept::Named(keyed), vec![r], vec![p, q]),
        Axiom::ClassAssertion(Concept::Named(keyed), a),
        Axiom::ClassAssertion(Concept::Named(keyed), b),
        Axiom::DifferentIndividuals(vec![a, b]),
        Axiom::ObjectPropertyAssertion(r, a, c),
        Axiom::ObjectPropertyAssertion(child_r, b, c),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(child_r), r),
        Axiom::DataPropertyAssertion(q, a, Literal::int_literal("1")),
        Axiom::DataPropertyAssertion(child_q, b, Literal::int_literal("1")),
        Axiom::SubDataPropertyOf(child_q, q),
        Axiom::DataPropertyAssertion(p, b, Literal::int_literal("0")),
        Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(p, DataRange::OneOf(vec![Literal::int_literal("0")])),
            a,
        ),
    ] {
        o.add_axiom(axiom);
    }
    let required: Vec<_> = o.axioms().map(|(id, _)| id).collect();
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(trigger, DataRange::Datatype(Datatype::Integer)),
        a,
    ));
    let proof = sroiq_tableau::services::explain_inconsistency(&o)
        .unwrap()
        .unwrap();
    let used = proof.used_axioms();
    for required in required {
        assert!(
            used.contains(&required),
            "omitted key premise {required:?}: {used:?}"
        );
    }
    let mut cited = Ontology::with_interner(o.interner().clone());
    for (id, axiom) in o.axioms() {
        if used.contains(&id) {
            cited.add_axiom(axiom.clone());
        }
    }
    assert_eq!(
        AlchReasoner::new(cited).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn cyclic_nary_data_equivalence_retains_a_sufficient_explanation() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let r = o.interner_mut().intern_data_property("r");
    let a = o.interner_mut().intern_individual("a");
    for axiom in [
        Axiom::EquivalentDataProperties(vec![p, q, r]),
        Axiom::DataPropertyAssertion(p, a, Literal::int_literal("0")),
        Axiom::NegativeDataPropertyAssertion(r, a, Literal::int_literal("0")),
    ] {
        o.add_axiom(axiom);
    }
    check_explanation(&o, &["PropertyInclusion"]);
}
