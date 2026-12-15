use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn language(tag: &str) -> Literal {
    Literal::typed(
        "hello",
        Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"),
    )
    .with_lang(tag)
}
fn values() -> [Literal; 4] {
    [
        Literal::typed("true", Datatype::Boolean),
        language("en"),
        Literal::string_literal("hello"),
        Literal::typed("1.5", Datatype::Decimal),
    ]
}
fn qualifier(kind: usize) -> DataRange {
    match kind {
        0 => DataRange::Datatype(Datatype::RdfsLiteral),
        1 => DataRange::Datatype(Datatype::Integer),
        2 => DataRange::Union(vec![
            DataRange::Datatype(Datatype::Integer),
            DataRange::Datatype(language("en").datatype),
        ]),
        _ => DataRange::Complement(Box::new(DataRange::OneOf(values()[..2].to_vec()))),
    }
}
fn model(mask: u32, minimum: u32, bound: u32, kind: usize) -> Ontology {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let r = o.interner_mut().intern_data_property("r");
    let extra = o.interner_mut().intern_data_property("extra");
    let a = o.interner_mut().intern_individual("a");
    for sub in [p, extra] {
        o.add_axiom(Axiom::SubDataPropertyOf(sub, r));
    }
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(minimum, p, DataRange::Datatype(Datatype::Integer)),
        a,
    ));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::DataMaxCardinality(bound, r, qualifier(kind)),
        a,
    ));
    for (i, value) in values().into_iter().enumerate() {
        if mask & (1 << i) != 0 {
            o.add_axiom(Axiom::DataPropertyAssertion(extra, a, value));
        }
    }
    for (bit, alias) in [
        (1, Literal::typed("1", Datatype::Boolean)),
        (2, language("EN")),
        (8, Literal::typed("1.50", Datatype::Decimal)),
    ] {
        if mask & bit != 0 {
            o.add_axiom(Axiom::DataPropertyAssertion(r, a, alias));
        }
    }
    o
}

#[test]
fn fixed_foreign_values_consume_only_their_qualified_capacity() {
    for mask in 0u32..16 {
        for minimum in 1..=3 {
            for bound in 0..=5 {
                for (kind, qualified_mask) in [15, 0, 2, 12].into_iter().enumerate() {
                    let expected = minimum + (mask & qualified_mask).count_ones() <= bound;
                    let actual = AlchReasoner::new(model(mask, minimum, bound, kind))
                        .unwrap()
                        .check_consistency();
                    assert_eq!(
                        actual,
                        if expected {
                            Consistency::Consistent
                        } else {
                            Consistency::Inconsistent
                        },
                        "mask={mask} minimum={minimum} bound={bound} qualifier={kind}"
                    );
                }
            }
        }
    }
}

#[test]
fn foreign_disjoint_partner_does_not_disable_functional_integer_siblings() {
    let mut o = Ontology::new();
    let p = o.interner_mut().intern_data_property("p");
    let q = o.interner_mut().intern_data_property("q");
    let r = o.interner_mut().intern_data_property("r");
    let extra = o.interner_mut().intern_data_property("extra");
    let a = o.interner_mut().intern_individual("a");
    for (property, lower) in [(p, "1000"), (q, "1001")] {
        o.add_axiom(Axiom::SubDataPropertyOf(property, r));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(
                property,
                DataRange::Restriction {
                    base: Datatype::Integer,
                    facets: vec![(Facet::MinInclusive, Literal::int_literal(lower))],
                },
            ),
            a,
        ));
    }
    o.add_axiom(Axiom::FunctionalDataProperty(r));
    o.add_axiom(Axiom::DisjointDataProperties(vec![r, extra]));
    o.add_axiom(Axiom::DataPropertyAssertion(extra, a, language("en")));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Consistent
    );
}

#[test]
fn explicit_functionality_cannot_share_integer_and_foreign_values() {
    let mut o = model(2, 1, 5, 0);
    let r = o.interner().get_data_property("r").unwrap();
    o.add_axiom(Axiom::FunctionalDataProperty(r));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn conditional_foreign_capacity_is_retracted_on_backjump() {
    for reverse in [false, true] {
        let mut o = model(0, 2, 2, 0);
        let extra = o.interner().get_data_property("extra").unwrap();
        let a = o.interner().get_individual("a").unwrap();
        let safe = o.interner_mut().intern_concept("Safe");
        let mut alternatives = vec![
            Concept::DataHasValue(extra, language("en")),
            Concept::Named(safe),
        ];
        if reverse {
            alternatives.reverse();
        }
        o.add_axiom(Axiom::ClassAssertion(Concept::Or(alternatives), a));
        let session = sroiq_tableau::ReasonerSession::from_ontology(o).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.is_instance_of(a, &Concept::Named(safe)).unwrap());
    }
}

#[test]
fn fixed_value_addition_and_removal_recompute_capacity() {
    use sroiq_tableau::precondition::AboxDelta;
    let o = model(0, 2, 2, 0);
    let extra = o.interner().get_data_property("extra").unwrap();
    let a = o.interner().get_individual("a").unwrap();
    // The current delta API accepts class assertions, including DataHasValue.
    let assertion = Axiom::ClassAssertion(Concept::DataHasValue(extra, language("en")), a);
    let mut session = sroiq_tableau::ReasonerSession::from_ontology(o).unwrap();
    let before = session.clone();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![assertion.clone()],
            removes: vec![],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    assert_eq!(before.check_consistency(), Consistency::Consistent);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![assertion],
        })
        .unwrap();
    assert_eq!(session.check_consistency(), Consistency::Consistent);
}

#[test]
fn uncertified_fixed_values_still_return_unknown() {
    let mut o = model(0, 2, 2, 0);
    let extra = o.interner().get_data_property("extra").unwrap();
    let a = o.interner().get_individual("a").unwrap();
    o.add_axiom(Axiom::DataPropertyAssertion(
        extra,
        a,
        Literal::typed("x", Datatype::Custom("urn:unsupported".into())),
    ));
    assert_eq!(
        AlchReasoner::new(o).unwrap().check_consistency(),
        Consistency::Unknown
    );
}
