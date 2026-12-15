use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

const HUGE: &str = "100000000000000000000000000000000000000000000000000";
const HUGE_NEXT: &str = "100000000000000000000000000000000000000000000000001";

fn interval(lo: &str, hi: &str) -> DataRange {
    DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![
            (Facet::MinInclusive, Literal::int_literal(lo)),
            (Facet::MaxInclusive, Literal::int_literal(hi)),
        ],
    }
}

fn difference(left: DataRange, right: DataRange) -> DataRange {
    DataRange::Intersection(vec![left, DataRange::Complement(Box::new(right))])
}

fn minimum(range: DataRange, k: u32) -> Consistency {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(k, p, range),
        a,
    ));
    AlchReasoner::new(o).unwrap().check_consistency()
}

#[test]
fn large_integer_assertions_and_decimal_aliases_share_a_value() {
    for different in [false, true] {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        let a = o.interner_mut().intern_individual("a");
        o.add_axiom(Axiom::FunctionalDataProperty(p));
        o.add_axiom(Axiom::DataPropertyRange(
            p,
            DataRange::Datatype(Datatype::Integer),
        ));
        o.add_axiom(Axiom::DataPropertyAssertion(
            p,
            a,
            Literal::int_literal(HUGE),
        ));
        o.add_axiom(Axiom::DataPropertyAssertion(
            p,
            a,
            Literal::typed(
                format!("{}.0", if different { HUGE_NEXT } else { HUGE }),
                Datatype::Decimal,
            ),
        ));
        assert_eq!(
            AlchReasoner::new(o).unwrap().check_consistency(),
            if different {
                Consistency::Inconsistent
            } else {
                Consistency::Consistent
            }
        );
    }
}

#[test]
fn wide_range_differences_have_exact_cardinality() {
    for k in [1, 2, 3, 301] {
        let range = difference(interval("0", HUGE), interval("2", HUGE));
        assert_eq!(
            minimum(range, k),
            if k <= 2 {
                Consistency::Consistent
            } else {
                Consistency::Inconsistent
            }
        );
    }
    // The result itself exceeds the enumeration budget of 256 values.
    let range = difference(interval("0", HUGE), interval("300", HUGE));
    assert_eq!(minimum(range, 301), Consistency::Inconsistent);
}

#[test]
fn empty_complemented_intervals_are_refuted_without_witness_search() {
    let range = difference(interval("0", "100000"), interval("0", "100000"));
    assert_eq!(minimum(range, 1), Consistency::Inconsistent);
}

#[test]
fn unbounded_integer_holes_provide_arbitrarily_large_distinct_witnesses() {
    let range = difference(
        DataRange::Datatype(Datatype::Integer),
        interval(&format!("-{HUGE}"), HUGE),
    );
    assert_eq!(minimum(range, 3), Consistency::Consistent);
}

#[test]
fn complemented_singleton_uses_exhaustive_negative_assertion_checks() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            p,
            difference(
                interval("0", HUGE),
                interval("0", "99999999999999999999999999999999999999999999999999"),
            ),
        ),
        a,
    ));
    o.add_axiom(Axiom::NegativeDataPropertyAssertion(
        p,
        a,
        Literal::typed(format!("{HUGE}.0"), Datatype::Decimal),
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn an_integer_complement_still_contains_noninteger_values() {
    assert_eq!(
        minimum(
            DataRange::Complement(Box::new(DataRange::Datatype(Datatype::Integer))),
            1
        ),
        Consistency::Consistent
    );
    // A finite cover remains a separate constructive path for the same fact.
    let range = DataRange::Intersection(vec![
        DataRange::Complement(Box::new(DataRange::Datatype(Datatype::Integer))),
        DataRange::OneOf(vec![Literal::string_literal("still a value")]),
    ]);
    assert_eq!(minimum(range, 1), Consistency::Consistent);
}

#[test]
fn symbolic_tableau_choices_agree_with_independent_set_models() {
    // A huge interval minus its tail and excluded points denotes a subset
    // of {0,1,2}. The oracle uses only bit-set cardinalities, independently
    // of the solver, literal equality helpers, and range membership code.
    let mut checked = 0;
    for mask in 1u32..8 {
        for k in 1..=3 {
            for forbidden in 0u32..8 {
                for reversed in [false, true] {
                    let mut o = Ontology::new();
                    let p = o.interner_mut().intern_data_property("p");
                    let a = o.interner_mut().intern_individual("a");
                    let excluded = DataRange::OneOf(
                        (0..3)
                            .filter(|i| mask & (1 << i) == 0)
                            .map(|i| Literal::int_literal(i.to_string()))
                            .collect(),
                    );
                    let range = difference(
                        interval("0", HUGE),
                        DataRange::Union(vec![interval("3", HUGE), excluded]),
                    );
                    let mut axioms = vec![Axiom::ClassAssertion(
                        Concept::DataMinCardinality(k, p, range),
                        a,
                    )];
                    for value in 0..3 {
                        if forbidden & (1 << value) != 0 {
                            axioms.push(Axiom::NegativeDataPropertyAssertion(
                                p,
                                a,
                                Literal::typed(format!("{value}.0"), Datatype::Decimal),
                            ));
                        }
                    }
                    if reversed {
                        axioms.reverse();
                    }
                    for axiom in axioms {
                        o.add_axiom(axiom);
                    }
                    let expected = if (mask & !forbidden).count_ones() >= k {
                        Consistency::Consistent
                    } else {
                        Consistency::Inconsistent
                    };
                    assert_eq!(
                        AlchReasoner::new(o).unwrap().check_consistency(),
                        expected,
                        "mask={mask:03b}, min={k}, forbidden={forbidden:03b}, reversed={reversed}"
                    );
                    checked += 1;
                }
            }
        }
    }
    assert_eq!(checked, 336);
}
