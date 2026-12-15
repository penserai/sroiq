use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency, ReasonerSession};

fn integers() -> DataRange {
    DataRange::Datatype(Datatype::Integer)
}

fn bounded(facet: Facet, value: &str) -> DataRange {
    DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![(facet, Literal::int_literal(value))],
    }
}

#[test]
fn functional_siblings_choose_their_shared_unbounded_value_jointly() {
    for swap in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let q = o.interner_mut().intern_data_property("q");
        let r = o.interner_mut().intern_data_property("r");
        let a = o.interner_mut().intern_individual("a");
        o.add_axiom(Axiom::SubDataPropertyOf(p, r));
        o.add_axiom(Axiom::SubDataPropertyOf(q, r));
        o.add_axiom(Axiom::FunctionalDataProperty(r));
        for (property, lower) in if swap {
            [(p, "1001"), (q, "1000")]
        } else {
            [(p, "1000"), (q, "1001")]
        } {
            o.add_axiom(Axiom::ClassAssertion(
                Concept::DataSomeValuesFrom(property, bounded(Facet::MinInclusive, lower)),
                a,
            ));
        }
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn disjoint_unbounded_minima_receive_distinct_joint_witnesses() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::DisjointDataProperties(vec![p, q]));
    for property in [p, q] {
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataMinCardinality(3, property, integers()),
            a,
        ));
    }
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn equality_components_intersect_ranges_transitively_before_choosing() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let r = o.interner_mut().intern_data_property("r");
    let f = o.interner_mut().intern_data_property("f");
    let g = o.interner_mut().intern_data_property("g");
    let a = o.interner_mut().intern_individual("a");
    for (sub, sup) in [(p, f), (q, f), (q, g), (r, g)] {
        o.add_axiom(Axiom::SubDataPropertyOf(sub, sup));
    }
    for property in [f, g] {
        o.add_axiom(Axiom::FunctionalDataProperty(property));
    }
    for (property, range) in [
        (p, bounded(Facet::MinInclusive, "1000")),
        (q, integers()),
        (r, bounded(Facet::MaxInclusive, "0")),
    ] {
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(property, range),
            a,
        ));
    }
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn an_active_maximum_one_unifies_sibling_value_variables() {
    for (swap, qualifier) in [false, true].into_iter().flat_map(|swap| {
        [Datatype::RdfsLiteral, Datatype::Integer]
            .into_iter()
            .map(move |qualifier| (swap, qualifier))
    }) {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let q = o.interner_mut().intern_data_property("q");
        let r = o.interner_mut().intern_data_property("r");
        let a = o.interner_mut().intern_individual("a");
        for property in [p, q] {
            o.add_axiom(Axiom::SubDataPropertyOf(property, r));
        }
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataMaxCardinality(1, r, DataRange::Datatype(qualifier)),
            a,
        ));
        for (property, lower) in if swap {
            [(p, "1001"), (q, "1000")]
        } else {
            [(p, "1000"), (q, "1001")]
        } {
            o.add_axiom(Axiom::ClassAssertion(
                Concept::DataSomeValuesFrom(property, bounded(Facet::MinInclusive, lower)),
                a,
            ));
        }
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn equality_and_disjointness_conflicts_are_proved_without_guessing() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let r = o.interner_mut().intern_data_property("r");
    let a = o.interner_mut().intern_individual("a");
    for property in [p, q] {
        o.add_axiom(Axiom::SubDataPropertyOf(property, r));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(property, integers()),
            a,
        ));
    }
    o.add_axiom(Axiom::FunctionalDataProperty(r));
    o.add_axiom(Axiom::DisjointDataProperties(vec![p, q]));
    let proof = sroiq_tableau::services::explain_inconsistency(&o)
        .unwrap()
        .unwrap();
    assert_eq!(proof.used_axioms(), o.axioms().map(|(id, _)| id).collect());
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn negative_aliases_and_existing_disjoint_values_constrain_unknown_values() {
    for use_disjoint in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let q = o.interner_mut().intern_data_property("q");
        let a = o.interner_mut().intern_individual("a");
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(p, integers()),
            a,
        ));
        let zero = Literal::typed("0.0", Datatype::Decimal);
        if use_disjoint {
            o.add_axiom(Axiom::DisjointDataProperties(vec![p, q]));
            o.add_axiom(Axiom::DataPropertyAssertion(q, a, zero));
        } else {
            o.add_axiom(Axiom::NegativeDataPropertyAssertion(p, a, zero));
        }
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn one_variable_cannot_belong_to_disjoint_superproperties() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::SubDataPropertyOf(p, q));
    o.add_axiom(Axiom::DisjointDataProperties(vec![p, q]));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, integers()),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn a_joint_model_value_does_not_become_an_entailed_instance() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    let zero = o.interner_mut().intern_concept("HasZero");
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(zero),
        Concept::DataHasValue(p, Literal::int_literal("0")),
    ]));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, integers()),
        a,
    ));
    let session = ReasonerSession::from_ontology(o).unwrap();
    assert!(!session.is_instance_of(a, &Concept::Named(zero)).unwrap());
    assert!(
        !session
            .is_instance_of(a, &Concept::DataHasValue(p, Literal::int_literal("0")))
            .unwrap()
    );
}

#[test]
fn finite_key_choices_still_retry_beside_an_unbounded_requirement() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("key");
    let q = o.interner_mut().intern_data_property("unbounded");
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let keyed = o.interner_mut().intern_concept("Keyed");
    o.add_axiom(Axiom::HasKey(Concept::Named(keyed), vec![], vec![p]));
    for individual in [a, b] {
        o.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), individual));
    }
    o.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        b,
        Literal::int_literal("0"),
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            p,
            DataRange::OneOf(vec![Literal::int_literal("0"), Literal::int_literal("1")]),
        ),
        a,
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(q, integers()),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn a_joint_conflict_preserves_an_enclosing_class_alternative() {
    for reverse in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let q = o.interner_mut().intern_data_property("q");
        let r = o.interner_mut().intern_data_property("r");
        let a = o.interner_mut().intern_individual("a");
        let safe = o.interner_mut().intern_concept("Safe");
        for property in [p, q] {
            o.add_axiom(Axiom::SubDataPropertyOf(property, r));
        }
        o.add_axiom(Axiom::FunctionalDataProperty(r));
        o.add_axiom(Axiom::DisjointDataProperties(vec![p, q]));
        let mut alternatives = vec![
            Concept::And(vec![
                Concept::DataSomeValuesFrom(p, integers()),
                Concept::DataSomeValuesFrom(q, integers()),
            ]),
            Concept::Named(safe),
        ];
        if reverse {
            alternatives.reverse();
        }
        o.add_axiom(Axiom::ClassAssertion(Concept::Or(alternatives), a));
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn negative_assertion_exclusions_keep_the_nominal_merge_dependency() {
    for reverse in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let q = o.interner_mut().intern_data_property("q");
        let r = o.interner_mut().intern_data_property("r");
        let first = o.interner_mut().intern_individual("first");
        let second = o.interner_mut().intern_individual("second");
        let (a, b) = if reverse {
            (second, first)
        } else {
            (first, second)
        };
        let safe = o.interner_mut().intern_concept("Safe");
        for property in [p, q] {
            o.add_axiom(Axiom::SubDataPropertyOf(property, r));
        }
        o.add_axiom(Axiom::FunctionalDataProperty(r));
        o.add_axiom(Axiom::DataPropertyAssertion(
            q,
            a,
            Literal::int_literal("0"),
        ));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(p, integers()),
            a,
        ));
        o.add_axiom(Axiom::NegativeDataPropertyAssertion(
            p,
            b,
            Literal::typed("0.0", Datatype::Decimal),
        ));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::Or(vec![Concept::Nominal(b), Concept::Named(safe)]),
            a,
        ));
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn joint_tableau_constraints_agree_with_independent_property_interpretations() {
    let range = |mask| {
        DataRange::OneOf(
            (0..3)
                .filter(|v| mask & (1 << v) != 0)
                .map(|v| Literal::int_literal(v.to_string()))
                .collect(),
        )
    };
    let mut checked = 0;
    for p_mask in 1..8u32 {
        for q_mask in 1..8u32 {
            for p_min in 1..=2 {
                for q_min in 1..=2 {
                    for flags in 0..4 {
                        for reverse in [false, true] {
                            let functional = flags & 1 != 0;
                            let disjoint = flags & 2 != 0;
                            let expected = (0..8u32).any(|p_set| {
                                (0..8u32).any(|q_set| {
                                    p_set & !p_mask == 0
                                        && q_set & !q_mask == 0
                                        && p_set.count_ones() >= p_min
                                        && q_set.count_ones() >= q_min
                                        && (!functional || (p_set | q_set).count_ones() <= 1)
                                        && (!disjoint || p_set & q_set == 0)
                                })
                            });
                            let mut o = Ontology::new();
                            let p = o.interner_mut().intern_data_property("p");
                            let q = o.interner_mut().intern_data_property("q");
                            let r = o.interner_mut().intern_data_property("r");
                            let unbounded = o.interner_mut().intern_data_property("unbounded");
                            let a = o.interner_mut().intern_individual("a");
                            let mut axioms = vec![
                                Axiom::SubDataPropertyOf(p, r),
                                Axiom::SubDataPropertyOf(q, r),
                                Axiom::ClassAssertion(
                                    Concept::DataMinCardinality(p_min, p, range(p_mask)),
                                    a,
                                ),
                                Axiom::ClassAssertion(
                                    Concept::DataMinCardinality(q_min, q, range(q_mask)),
                                    a,
                                ),
                                Axiom::ClassAssertion(
                                    Concept::DataSomeValuesFrom(unbounded, integers()),
                                    a,
                                ),
                            ];
                            if functional {
                                axioms.push(Axiom::FunctionalDataProperty(r));
                            }
                            if disjoint {
                                axioms.push(Axiom::DisjointDataProperties(vec![p, q]));
                            }
                            if reverse {
                                axioms.reverse();
                            }
                            for axiom in axioms {
                                o.add_axiom(axiom);
                            }
                            assert_eq!(
                                AlchReasoner::new(o).unwrap().check_consistency(),
                                if expected {
                                    Consistency::Consistent
                                } else {
                                    Consistency::Inconsistent
                                },
                                "masks={p_mask},{q_mask}, minima={p_min},{q_min}, flags={flags}, reverse={reverse}"
                            );
                            checked += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 1568);
}
