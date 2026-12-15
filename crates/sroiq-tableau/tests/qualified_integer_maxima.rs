use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn integer() -> DataRange {
    DataRange::Datatype(Datatype::Integer)
}
fn lower(value: &str) -> DataRange {
    DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![(Facet::MinInclusive, Literal::int_literal(value))],
    }
}

#[test]
fn qualified_maximum_one_couples_unbounded_siblings() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let r = o.interner_mut().intern_data_property("r");
    let a = o.interner_mut().intern_individual("a");
    for property in [p, q] {
        o.add_axiom(Axiom::SubDataPropertyOf(property, r));
    }
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataMaxCardinality(1, r, DataRange::Datatype(Datatype::NonNegativeInteger)),
        a,
    ));
    for (property, value) in [(p, "1000"), (q, "1001")] {
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(property, lower(value)),
            a,
        ));
    }
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn maximum_two_shares_values_across_three_unbounded_siblings() {
    let mut o = Ontology::new();
    let properties: Vec<_> = ["p", "q", "s"]
        .map(|s| o.interner_mut().intern_data_property(s))
        .into();
    let r = o.interner_mut().intern_data_property("r");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataMaxCardinality(2, r, integer()),
        a,
    ));
    for (property, value) in properties.into_iter().zip(["1000", "1001", "1002"]) {
        o.add_axiom(Axiom::SubDataPropertyOf(property, r));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(property, lower(value)),
            a,
        ));
    }
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn three_disjoint_siblings_cannot_fit_under_a_maximum_two() {
    let mut o = Ontology::new();
    let properties: Vec<_> = ["p", "q", "s"]
        .map(|s| o.interner_mut().intern_data_property(s))
        .into();
    let r = o.interner_mut().intern_data_property("r");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::DisjointDataProperties(properties.clone()));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataMaxCardinality(2, r, integer()),
        a,
    ));
    for property in properties {
        o.add_axiom(Axiom::SubDataPropertyOf(property, r));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(property, integer()),
            a,
        ));
    }
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn integer_witnesses_can_leave_a_qualified_range() {
    for decimal in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let a = o.interner_mut().intern_individual("a");
        let (base, lo, hi) = if decimal {
            (
                Datatype::Decimal,
                Literal::typed("1000.5", Datatype::Decimal),
                Literal::typed("1002.5", Datatype::Decimal),
            )
        } else {
            (
                Datatype::Integer,
                Literal::int_literal("1001"),
                Literal::int_literal("1002"),
            )
        };
        let range = DataRange::Restriction {
            base,
            facets: vec![(Facet::MinInclusive, lo), (Facet::MaxInclusive, hi)],
        };
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataMaxCardinality(1, p, range),
            a,
        ));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataMinCardinality(3, p, lower("1001")),
            a,
        ));
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            Consistency::Consistent,
            "decimal={decimal}"
        );
    }
}
