use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency};

#[test]
fn a_peer_outside_the_key_class_does_not_forbid_its_value() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let trigger = o.interner_mut().intern_data_property("trigger");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let keyed = o.interner_mut().intern_concept("Keyed");
    o.add_axiom(Axiom::HasKey(Concept::Named(keyed), vec![], vec![p]));
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), a));
    o.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        b,
        Literal::int_literal("0"),
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, DataRange::OneOf(vec![Literal::int_literal("0")])),
        a,
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(trigger, DataRange::Datatype(Datatype::Integer)),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn one_matching_component_does_not_exclude_a_multi_property_key_value() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let keyed = o.interner_mut().intern_concept("Keyed");
    o.add_axiom(Axiom::HasKey(Concept::Named(keyed), vec![], vec![p, q]));
    for individual in [a, b] {
        o.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), individual));
    }
    o.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        b,
        Literal::int_literal("0"),
    ));
    o.add_axiom(Axiom::DataPropertyAssertion(
        q,
        b,
        Literal::int_literal("1"),
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, DataRange::OneOf(vec![Literal::int_literal("0")])),
        a,
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(q, DataRange::Datatype(Datatype::Integer)),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

// A small independent model: choose different objects for unshared role
// fillers and different integers for unshared q values. Equality is forced
// exactly when both class memberships and all key components coincide.
#[test]
fn mixed_key_conditions_match_128_explicit_models() {
    for flags in 0..128 {
        let peer_class = flags & 1 != 0;
        let shared_object = flags & 2 != 0;
        let shared_data = flags & 4 != 0;
        let unbounded_target = flags & 8 != 0;
        let hierarchy = flags & 16 != 0;
        let alias = flags & 32 != 0;
        let reverse = flags & 64 != 0;
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let child = o.interner_mut().intern_data_property("child");
        let q = o.interner_mut().intern_data_property("q");
        let trigger = o.interner_mut().intern_data_property("trigger");
        let role = Role::Atomic(o.interner_mut().intern_role("r"));
        let keyed = o.interner_mut().intern_concept("Keyed");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let c = o.interner_mut().intern_individual("c");
        let d = o.interner_mut().intern_individual("d");
        let alias_a = o.interner_mut().intern_individual("alias_a");
        let mut axioms = vec![
            Axiom::HasKey(Concept::Named(keyed), vec![role], vec![p, q]),
            Axiom::ClassAssertion(Concept::Named(keyed), a),
            Axiom::DifferentIndividuals(vec![if alias { alias_a } else { a }, b]),
            Axiom::ObjectPropertyAssertion(role, a, c),
            Axiom::ObjectPropertyAssertion(role, b, if shared_object { c } else { d }),
            Axiom::DataPropertyAssertion(q, a, Literal::int_literal("1")),
            Axiom::DataPropertyAssertion(
                q,
                b,
                Literal::int_literal(if shared_data { "1" } else { "2" }),
            ),
            Axiom::DataPropertyAssertion(p, b, Literal::int_literal("0")),
            Axiom::ClassAssertion(
                Concept::DataSomeValuesFrom(
                    if hierarchy { child } else { p },
                    if unbounded_target {
                        DataRange::Datatype(Datatype::Integer)
                    } else {
                        DataRange::OneOf(vec![Literal::int_literal("0")])
                    },
                ),
                a,
            ),
            Axiom::ClassAssertion(
                Concept::DataSomeValuesFrom(trigger, DataRange::Datatype(Datatype::Integer)),
                a,
            ),
        ];
        if peer_class {
            axioms.push(Axiom::ClassAssertion(Concept::Named(keyed), b));
        }
        if hierarchy {
            axioms.push(Axiom::SubDataPropertyOf(child, p));
        }
        if alias {
            axioms.push(Axiom::SameIndividual(vec![a, alias_a]));
        }
        if reverse {
            axioms.reverse();
        }
        for axiom in axioms {
            o.add_axiom(axiom);
        }
        let inconsistent = peer_class && shared_object && shared_data && !unbounded_target;
        if flags == 7 {
            let proof = sroiq_tableau::services::explain_inconsistency(&o)
                .unwrap()
                .unwrap();
            let used = proof.used_axioms();
            for (id, _) in o.axioms().filter(|(id, _)| id.as_u32() != 9) {
                assert!(
                    used.contains(&id),
                    "key conflict omitted premise {id:?}: {used:?}"
                );
            }
        }
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            if inconsistent {
                Consistency::Inconsistent
            } else {
                Consistency::Consistent
            },
            "flags={flags}"
        );
    }
}

#[test]
fn merged_data_explanation_retains_the_equality_axiom() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    for axiom in [
        Axiom::FunctionalDataProperty(p),
        Axiom::DataPropertyAssertion(p, a, Literal::int_literal("0")),
        Axiom::DataPropertyAssertion(p, b, Literal::int_literal("1")),
        Axiom::SameIndividual(vec![a, b]),
    ] {
        o.add_axiom(axiom);
    }
    let proof = sroiq_tableau::services::explain_inconsistency(&o)
        .unwrap()
        .unwrap();
    assert_eq!(proof.used_axioms(), o.axioms().map(|(id, _)| id).collect());
}

#[test]
fn key_class_choice_can_backtrack_without_leaking_exclusions() {
    for reverse in [false, true] {
        let mut o = Ontology::new();
        let keyed = o.interner_mut().intern_concept("Keyed");
        let safe = o.interner_mut().intern_concept("Safe");
        let p = o.interner_mut().intern_data_property("p");
        let trigger = o.interner_mut().intern_data_property("trigger");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let mut alternatives = vec![Concept::Named(keyed), Concept::Named(safe)];
        if reverse {
            alternatives.reverse();
        }
        for axiom in [
            Axiom::HasKey(Concept::Named(keyed), vec![], vec![p]),
            Axiom::ClassAssertion(Concept::Named(keyed), a),
            Axiom::ClassAssertion(Concept::Or(alternatives), b),
            Axiom::DifferentIndividuals(vec![a, b]),
            Axiom::DataPropertyAssertion(p, b, Literal::int_literal("0")),
            Axiom::ClassAssertion(
                Concept::DataSomeValuesFrom(p, DataRange::OneOf(vec![Literal::int_literal("0")])),
                a,
            ),
            Axiom::ClassAssertion(
                Concept::DataSomeValuesFrom(trigger, DataRange::Datatype(Datatype::Integer)),
                a,
            ),
        ] {
            o.add_axiom(axiom);
        }
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}
