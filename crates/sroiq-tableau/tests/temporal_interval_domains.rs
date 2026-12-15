//! Temporal interval domains through tableau rules and incremental sessions.

use sroiq_syntax::datatype::constraints::finite_value_eq;
use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, DataPropertyName, IndividualName, Ontology};
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::{AlchReasoner, Consistency, ReasonerSession};

fn timestamp(value: &str) -> Literal {
    Literal::typed(value, Datatype::DateTime)
}

fn interval(base: Datatype, lower: (Facet, &str), upper: (Facet, &str)) -> DataRange {
    DataRange::Restriction {
        base,
        facets: vec![(lower.0, timestamp(lower.1)), (upper.0, timestamp(upper.1))],
    }
}

fn point(value: &str) -> DataRange {
    interval(
        Datatype::DateTime,
        (Facet::MinInclusive, value),
        (Facet::MaxInclusive, value),
    )
}

fn difference(left: DataRange, right: DataRange) -> DataRange {
    DataRange::Intersection(vec![left, DataRange::Complement(Box::new(right))])
}

fn minimum_ontology(range: DataRange, count: u32) -> (Ontology, DataPropertyName, IndividualName) {
    let mut ontology = Ontology::new();
    let property = ontology.interner_mut().intern_data_property("p");
    let individual = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(count, property, range),
        individual,
    ));
    (ontology, property, individual)
}

fn minimum(range: DataRange, count: u32) -> Consistency {
    AlchReasoner::new(minimum_ontology(range, count).0)
        .unwrap()
        .check_consistency()
}

#[test]
fn temporal_interval_capacity_controls_existentials_and_minima() {
    let empty = interval(
        Datatype::DateTime,
        (Facet::MinExclusive, "2026-09-19T00:00:00Z"),
        (Facet::MaxInclusive, "2026-09-19T00:00:00Z"),
    );
    assert_eq!(minimum(empty, 1), Consistency::Inconsistent);
    let local = point("2026-09-19T00:00:00");
    assert_eq!(minimum(local.clone(), 1), Consistency::Consistent);
    assert_eq!(minimum(local, 2), Consistency::Inconsistent);
    let zoned = point("2026-09-19T00:00:00Z");
    assert_eq!(minimum(zoned.clone(), 3), Consistency::Consistent);
    // The exact finite capacity must reject this without constructing 1,682
    // vertices, beyond the joint solver's ordinary variable budget.
    let exhausted = minimum_ontology(zoned, 1682).0;
    assert_eq!(
        AlchReasoner::new(exhausted.clone())
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
    assert!(
        sroiq_tableau::explain_inconsistency(&exhausted)
            .unwrap()
            .is_some()
    );
}

#[test]
fn mixed_timezone_boundaries_refute_only_the_impossible_subspace() {
    let range = interval(
        Datatype::DateTime,
        (Facet::MinInclusive, "2026-09-19T00:00:00Z"),
        (Facet::MaxInclusive, "2026-09-20T04:00:00Z"),
    );
    assert_eq!(minimum(range.clone(), 3), Consistency::Consistent);
    assert_eq!(
        minimum(
            difference(range, DataRange::Datatype(Datatype::DateTimeStamp)),
            1
        ),
        Consistency::Inconsistent
    );
}

#[test]
fn arbitrary_precision_stamp_witnesses_survive_reification_into_the_abox() {
    let range = interval(
        Datatype::DateTimeStamp,
        (
            Facet::MinExclusive,
            "2026-09-19T00:00:00.123456789012345678901Z",
        ),
        (
            Facet::MaxExclusive,
            "2026-09-19T00:00:00.123456789012345678902Z",
        ),
    );
    let (mut ontology, property, individual) = minimum_ontology(range.clone(), 3);
    ontology.add_axiom(Axiom::DataPropertyRange(property, range.clone()));
    let mut reasoner = AlchReasoner::new(ontology).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    assert!(reasoner.search_profile().symbolic_data_solves > 0);
    let node = reasoner
        .tableau
        .abox
        .node_for_individual(individual)
        .unwrap();
    let values: Vec<_> = reasoner
        .tableau
        .index
        .data_values_for(node, property)
        .map(|(value, _)| reasoner.tableau.interner.resolve_literal(*value).unwrap())
        .collect();
    assert!(values.len() >= 3);
    for value in &values {
        assert_eq!(
            range.satisfies(value, &reasoner.compiled.registry),
            Ok(true)
        );
        assert_eq!(
            DataRange::Datatype(Datatype::DateTimeStamp)
                .satisfies(value, &reasoner.compiled.registry),
            Ok(true)
        );
    }
    for left in 0..values.len() {
        for right in left + 1..values.len() {
            assert_eq!(
                finite_value_eq(values[left], values[right], &reasoner.compiled.registry),
                Ok(false)
            );
        }
    }
}

#[test]
fn negative_assertions_exclude_values_by_offset_identity() {
    for (lexical, outcome) in [
        ("2026-09-19T00:00:00", Consistency::Inconsistent),
        ("2026-09-19T00:00:00Z", Consistency::Consistent),
    ] {
        let (mut ontology, property, individual) = minimum_ontology(point(lexical), 1);
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
            property,
            individual,
            timestamp(lexical),
        ));
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            outcome
        );
    }

    let (mut ontology, property, individual) = minimum_ontology(point("2026-09-19T00:00:00Z"), 2);
    let forbidden = [
        "2026-09-19T00:00:00Z",
        "2026-09-19T01:00:00+01:00",
        "2026-09-18T23:00:00-01:00",
    ]
    .map(timestamp);
    for value in &forbidden {
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
            property,
            individual,
            value.clone(),
        ));
    }
    let mut reasoner = AlchReasoner::new(ontology).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    let node = reasoner
        .tableau
        .abox
        .node_for_individual(individual)
        .unwrap();
    for (value, _) in reasoner.tableau.index.data_values_for(node, property) {
        let value = reasoner.tableau.interner.resolve_literal(*value).unwrap();
        for excluded in &forbidden {
            assert_eq!(
                finite_value_eq(value, excluded, &reasoner.compiled.registry),
                Ok(false)
            );
        }
    }
}

#[test]
fn functionality_intersects_local_and_zoned_domains_without_equating_them() {
    for same_space in [false, true] {
        let (mut ontology, property, individual) =
            minimum_ontology(point("2026-09-19T00:00:00"), 1);
        ontology.add_axiom(Axiom::FunctionalDataProperty(property));
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(
                property,
                point(if same_space {
                    "2026-09-19T00:00:00"
                } else {
                    "2026-09-19T00:00:00Z"
                }),
            ),
            individual,
        ));
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            if same_space {
                Consistency::Consistent
            } else {
                Consistency::Inconsistent
            }
        );
    }
}

#[test]
fn qualified_stamp_maximum_preserves_distinct_timezone_absent_values() {
    let range = DataRange::Union(vec![
        point("2026-09-19T00:00:00Z"),
        point("2026-09-19T00:00:00"),
        point("2026-09-20T00:00:00"),
    ]);
    for bound in [0, 1] {
        let (mut ontology, property, individual) = minimum_ontology(range.clone(), 3);
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataMaxCardinality(
                bound,
                property,
                DataRange::Datatype(Datatype::DateTimeStamp),
            ),
            individual,
        ));
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            if bound == 0 {
                Consistency::Inconsistent
            } else {
                Consistency::Consistent
            }
        );
    }
}

#[test]
fn boolean_domains_and_negative_assertions_follow_an_independent_two_point_oracle() {
    let values = ["2026-09-19T00:00:00", "2026-09-20T00:00:00"];
    let universe = DataRange::Union(values.iter().map(|value| point(value)).collect());
    for mask in 0u32..4 {
        for forbidden in 0u32..4 {
            let excluded = DataRange::Union(
                values
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| mask & (1 << index) == 0)
                    .map(|(_, value)| point(value))
                    .collect(),
            );
            let range = difference(universe.clone(), excluded);
            let (mut ontology, property, individual) = minimum_ontology(range, 1);
            for (index, value) in values.iter().enumerate() {
                if forbidden & (1 << index) != 0 {
                    ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
                        property,
                        individual,
                        timestamp(value),
                    ));
                }
            }
            assert_eq!(
                AlchReasoner::new(ontology).unwrap().check_consistency(),
                if mask & !forbidden == 0 {
                    Consistency::Inconsistent
                } else {
                    Consistency::Consistent
                },
                "mask={mask:02b}, forbidden={forbidden:02b}"
            );
        }
    }
}

#[test]
fn incremental_negative_assertions_invalidate_temporal_witnesses_and_restore_models() {
    let local = "2026-09-19T00:00:00";
    let (ontology, property, individual) = minimum_ontology(point(local), 1);
    let mut session = ReasonerSession::from_ontology(ontology).unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    let before = session.clone();
    let negative = Axiom::NegativeDataPropertyAssertion(property, individual, timestamp(local));
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![negative.clone()],
            removes: vec![],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    assert_eq!(before.check_consistency(), Consistency::Consistent);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![negative],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(
        session
            .is_instance_of(
                individual,
                &Concept::DataHasValue(property, timestamp(local))
            )
            .unwrap()
    );
}

#[test]
fn invalid_or_unsupported_temporal_facets_never_become_clashes() {
    for (base, facet, bound) in [
        (
            Datatype::DateTime,
            Facet::MinInclusive,
            timestamp("2026-02-30T00:00:00Z"),
        ),
        (
            Datatype::DateTimeStamp,
            Facet::MinInclusive,
            timestamp("2026-09-19T00:00:00"),
        ),
        (
            Datatype::DateTime,
            Facet::Length,
            Literal::int_literal("20"),
        ),
    ] {
        assert_eq!(
            minimum(
                DataRange::Restriction {
                    base,
                    facets: vec![(facet, bound)]
                },
                1
            ),
            Consistency::Unknown
        );
    }
}
