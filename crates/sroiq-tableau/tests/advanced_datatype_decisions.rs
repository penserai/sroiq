use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn existential(range: DataRange, negative_zero: bool) -> Consistency {
    let mut ontology = Ontology::new();
    let property = ontology.interner_mut().intern_data_property("p");
    let subject = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(property, range),
        subject,
    ));
    if negative_zero {
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
            property,
            subject,
            Literal::typed("0", Datatype::UnsignedInt),
        ));
    }
    AlchReasoner::new(ontology).unwrap().check_consistency()
}

#[test]
fn inclusive_datetime_endpoint_supplies_an_exact_witness() {
    let endpoint = Literal::typed("2008-07-08T20:44:11.656+01:00", Datatype::DateTime);
    let range = DataRange::Restriction {
        base: Datatype::DateTime,
        facets: vec![
            (Facet::MinInclusive, endpoint.clone()),
            (Facet::MaxInclusive, endpoint),
        ],
    };
    assert_eq!(existential(range, false), Consistency::Consistent);
}

#[test]
fn no_float_exists_strictly_between_adjacent_binary32_values() {
    let range = DataRange::Restriction {
        base: Datatype::Float,
        facets: vec![
            (Facet::MinExclusive, Literal::typed("0.0", Datatype::Float)),
            (
                Facet::MaxExclusive,
                Literal::typed("1.401298464324817e-45", Datatype::Float),
            ),
        ],
    };
    assert_eq!(existential(range, false), Consistency::Inconsistent);
}

#[test]
fn owl_real_filters_float_infinity_and_respects_unsigned_aliases() {
    let range = DataRange::Intersection(vec![
        DataRange::Datatype(Datatype::OwlReal),
        DataRange::OneOf(vec![
            Literal::typed("-INF", Datatype::Float),
            Literal::int_literal("0"),
        ]),
    ]);
    assert_eq!(existential(range.clone(), false), Consistency::Consistent);
    assert_eq!(existential(range, true), Consistency::Inconsistent);
}
