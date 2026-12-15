use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency, ReasonerSession};

fn enumeration(mask: u32) -> DataRange {
    DataRange::OneOf(
        (0..3)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| Literal::int_literal(i.to_string()))
            .collect(),
    )
}

#[test]
fn all_enumeration_alternatives_are_explored() {
    for forbidden in [1, 3] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let a = o.interner_mut().intern_individual("a");
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(p, enumeration(3)),
            a,
        ));
        for value in 0..2 {
            if forbidden & (1 << value) != 0 {
                o.add_axiom(Axiom::NegativeDataPropertyAssertion(
                    p,
                    a,
                    Literal::int_literal(value.to_string()),
                ));
            }
        }
        let expected = if forbidden == 3 {
            Consistency::Inconsistent
        } else {
            Consistency::Consistent
        };
        assert_eq!(AlchReasoner::new(o).unwrap().check_consistency(), expected);
    }
}

#[test]
fn intersected_enumerations_and_alias_exhaustion_are_decided() {
    for k in [1, 2] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let a = o.interner_mut().intern_individual("a");
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataMinCardinality(
                k,
                p,
                DataRange::OneOf(vec![
                    Literal::int_literal("1"),
                    Literal::typed("+01", Datatype::Int),
                    Literal::typed("1.0", Datatype::Decimal),
                    Literal::int_literal("2"),
                ]),
            ),
            a,
        ));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataAllValuesFrom(p, enumeration(5)),
            a,
        ));
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            if k == 1 {
                Consistency::Consistent
            } else {
                Consistency::Inconsistent
            }
        );
    }
}

#[test]
fn functional_subproperties_share_a_value_across_type_aliases() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let r = o.interner_mut().intern_data_property("r");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::FunctionalDataProperty(r));
    o.add_axiom(Axiom::SubDataPropertyOf(p, r));
    o.add_axiom(Axiom::SubDataPropertyOf(q, r));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, enumeration(3)),
        a,
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            q,
            DataRange::OneOf(vec![Literal::typed("1.0", Datatype::Decimal)]),
        ),
        a,
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn finite_choice_does_not_become_an_entailed_label() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    let zero = o.interner_mut().intern_concept("HasZero");
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(zero),
        Concept::DataHasValue(p, Literal::int_literal("0")),
    ]));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(p, enumeration(3)),
        a,
    ));
    let session = ReasonerSession::from_ontology(o).unwrap();
    assert!(!session.is_instance_of(a, &Concept::Named(zero)).unwrap());
}

#[test]
fn negative_assertions_and_disjointness_use_numeric_value_identity() {
    for disjoint in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let q = o.interner_mut().intern_data_property("q");
        let a = o.interner_mut().intern_individual("a");
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(
                p,
                DataRange::OneOf(vec![Literal::typed("+01", Datatype::Int)]),
            ),
            a,
        ));
        if disjoint {
            o.add_axiom(Axiom::DisjointDataProperties(vec![p, q]));
            o.add_axiom(Axiom::DataPropertyAssertion(
                q,
                a,
                Literal::typed("1.0", Datatype::Decimal),
            ));
        } else {
            o.add_axiom(Axiom::NegativeDataPropertyAssertion(
                p,
                a,
                Literal::typed("1.0", Datatype::Decimal),
            ));
        }
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Inconsistent
        );
    }
}

#[test]
fn exhausting_child_data_choices_preserves_an_outer_class_alternative() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    let choice = Concept::DataSomeValuesFrom(p, enumeration(3));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::Or(vec![
            choice,
            Concept::DataHasValue(p, Literal::int_literal("2")),
        ]),
        a,
    ));
    o.add_axiom(Axiom::NegativeDataPropertyAssertion(
        p,
        a,
        Literal::int_literal("0"),
    ));
    o.add_axiom(Axiom::NegativeDataPropertyAssertion(
        p,
        a,
        Literal::int_literal("1"),
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn data_domain_clash_keeps_the_edge_decision_dependency() {
    for reverse in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let a = o.interner_mut().intern_individual("a");
        let domain = o.interner_mut().intern_concept("Domain");
        let alternative = o.interner_mut().intern_concept("Alternative");
        let mut choices = vec![
            Concept::DataSomeValuesFrom(p, enumeration(1)),
            Concept::Named(alternative),
        ];
        if reverse {
            choices.reverse();
        }
        o.add_axiom(Axiom::ClassAssertion(Concept::Or(choices), a));
        o.add_axiom(Axiom::DataPropertyDomain(p, Concept::Named(domain)));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::Not(Box::new(Concept::Named(domain))),
            a,
        ));
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent
        );
    }
}

#[test]
fn finite_value_alternatives_survive_key_equality_and_distinct_individuals() {
    for mask in [2, 6] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("key");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let class = o.interner_mut().intern_concept("Keyed");
        o.add_axiom(Axiom::HasKey(Concept::Named(class), vec![], vec![p]));
        o.add_axiom(Axiom::ClassAssertion(Concept::Named(class), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::Named(class), b));
        o.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
        o.add_axiom(Axiom::DataPropertyAssertion(
            p,
            b,
            Literal::typed("1.0", Datatype::Decimal),
        ));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(p, enumeration(mask)),
            a,
        ));
        if mask == 2 {
            let proof = sroiq_tableau::services::explain_inconsistency(&o)
                .unwrap()
                .expect("the forced key collision has an explanation");
            // All six axioms are necessary: the key, both memberships,
            // both value requirements, and the explicit inequality.
            assert_eq!(proof.used_axioms(), o.axioms().map(|(id, _)| id).collect());
        }
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            if mask == 2 {
                Consistency::Inconsistent
            } else {
                Consistency::Consistent
            }
        );
    }
}

#[test]
fn finite_datatype_tableau_agrees_with_independent_set_models() {
    // Enumerate all interpretations of p(a,*) and q(a,*) over {0,1,2}.
    // Their shared superproperty r has no reason to contain extra values.
    // This oracle uses only bit-set cardinalities, not reasoner helpers.
    let mut checked = 0;
    for p_range in 1u32..8 {
        for q_range in 1u32..8 {
            for p_min in 1..=2 {
                for maximum in 1..=3 {
                    for disjoint in [false, true] {
                        for reversed in [false, true] {
                            let satisfiable = (0u32..8).any(|p_values| {
                                (0u32..8).any(|q_values| {
                                    (p_values & p_range).count_ones() >= p_min
                                        && (q_values & q_range).count_ones() >= 1
                                        && (p_values | q_values).count_ones() <= maximum
                                        && (!disjoint || p_values & q_values == 0)
                                })
                            });
                            let mut o = Ontology::new();
                            let p = o.interner_mut().intern_data_property("p");
                            let q = o.interner_mut().intern_data_property("q");
                            let r = o.interner_mut().intern_data_property("r");
                            let a = o.interner_mut().intern_individual("a");
                            let mut axioms = vec![
                                Axiom::SubDataPropertyOf(p, r),
                                Axiom::SubDataPropertyOf(q, r),
                                Axiom::ClassAssertion(
                                    Concept::DataMinCardinality(p_min, p, enumeration(p_range)),
                                    a,
                                ),
                                Axiom::ClassAssertion(
                                    Concept::DataSomeValuesFrom(q, enumeration(q_range)),
                                    a,
                                ),
                                Axiom::ClassAssertion(
                                    Concept::DataMaxCardinality(maximum, r, enumeration(7)),
                                    a,
                                ),
                                Axiom::DataPropertyRange(r, enumeration(7)),
                            ];
                            if disjoint {
                                axioms.push(Axiom::DisjointDataProperties(vec![p, q]));
                            }
                            if reversed {
                                axioms.reverse();
                            }
                            for axiom in axioms {
                                o.add_axiom(axiom);
                            }
                            let expected = if satisfiable {
                                Consistency::Consistent
                            } else {
                                Consistency::Inconsistent
                            };
                            assert_eq!(
                                AlchReasoner::new(o).unwrap().check_consistency(),
                                expected,
                                "p={p_range:03b}, q={q_range:03b}, min={p_min}, max={maximum}, disjoint={disjoint}, reversed={reversed}"
                            );
                            checked += 1;
                        }
                    }
                }
            }
        }
    }
    assert_eq!(checked, 1176);
}
