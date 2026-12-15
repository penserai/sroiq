//! Datatype value-space regressions (EVALUATION_2026-06.md §5.1):
//! OWL 2 datatype semantics are value-based, not type-tag-based. Each
//! test here returned the WRONG verdict before the fixes.

use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{Consistency, compute_reasoning_summary};

/// `"5"^^xsd:int` IS in `xsd:integer`'s value space — the pre-fix
/// exact-type comparison recorded a `ClashKind::Datatype` here and
/// reported a consistent ontology inconsistent.
#[test]
fn derived_integer_type_satisfies_base_range() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let alice = o.interner_mut().intern_individual("alice");
    o.add_axiom(Axiom::DataPropertyRange(
        p,
        DataRange::Datatype(Datatype::Integer),
    ));
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        alice,
        Literal::typed("5", Datatype::Int),
    ));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(
        summary.consistency,
        Consistency::Consistent,
        "5 (an xsd:int) is in xsd:integer's value space"
    );
}

/// And the genuinely violating case must still clash.
#[test]
fn out_of_range_value_still_clashes() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let alice = o.interner_mut().intern_individual("alice");
    o.add_axiom(Axiom::DataPropertyRange(
        p,
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![(Facet::MinInclusive, Literal::typed("10", Datatype::Integer))],
        },
    ));
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        alice,
        Literal::typed("5", Datatype::Int),
    ));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(summary.consistency, Consistency::Inconsistent);
}

/// `"1"^^xsd:int` and `"1"^^xsd:integer` denote ONE value — the
/// pre-fix same-type-only dedup counted two and produced a false
/// `≤1` clash.
#[test]
fn cross_type_equal_values_count_once_toward_at_most() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let alice = o.interner_mut().intern_individual("alice");
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        alice,
        Literal::typed("1", Datatype::Int),
    ));
    o.add_axiom(Axiom::DataPropertyAssertion(
        p,
        alice,
        Literal::typed("1", Datatype::Integer),
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataMaxCardinality(1, p, DataRange::Datatype(Datatype::RdfsLiteral)),
        alice,
    ));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(
        summary.consistency,
        Consistency::Consistent,
        "two spellings of the value 1 must count once toward ≤1"
    );
}

/// `∃P.(xsd:integer[≥5 ≤3])` is unsatisfiable — the pre-fix witness
/// picker failed silently and reported Consistent.
#[test]
fn empty_integer_range_existential_is_inconsistent() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let alice = o.interner_mut().intern_individual("alice");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            p,
            DataRange::Restriction {
                base: Datatype::Integer,
                facets: vec![
                    (Facet::MinInclusive, Literal::typed("5", Datatype::Integer)),
                    (Facet::MaxInclusive, Literal::typed("3", Datatype::Integer)),
                ],
            },
        ),
        alice,
    ));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(summary.consistency, Consistency::Inconsistent);
}

/// `≥3 P.xsd:boolean` is unsatisfiable (only two boolean values) — the
/// pre-fix picker break-out reported Consistent.
#[test]
fn at_least_over_too_small_range_is_inconsistent() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let alice = o.interner_mut().intern_individual("alice");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(3, p, DataRange::Datatype(Datatype::Boolean)),
        alice,
    ));
    let summary = compute_reasoning_summary(&o).expect("summary");
    assert_eq!(summary.consistency, Consistency::Inconsistent);
}
