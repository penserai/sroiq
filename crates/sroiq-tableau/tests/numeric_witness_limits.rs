use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn decimal_minimum(facet: Facet, bound: i128, minimum: u32) -> Consistency {
    let mut ontology = Ontology::new();
    let property = ontology.interner_mut().intern_data_property("p");
    let individual = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(
            minimum,
            property,
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![(facet, Literal::typed(bound.to_string(), Datatype::Decimal))],
            },
        ),
        individual,
    ));
    AlchReasoner::new(ontology).unwrap().check_consistency()
}

#[test]
fn exclusive_bounds_outside_machine_integers_have_exact_dense_witnesses() {
    // Dense arithmetic constructs values beyond either machine endpoint
    // without incrementing an i128 or rounding an open bound.
    for (facet, bound) in [
        (Facet::MinExclusive, i128::MAX),
        (Facet::MaxExclusive, i128::MIN),
    ] {
        assert_eq!(decimal_minimum(facet, bound, 1), Consistency::Consistent);
    }
}

#[test]
fn inclusive_machine_boundary_keeps_the_valid_witness() {
    // The boundary itself is a valid decimal witness. Generating further
    // candidates must not overflow before this candidate can be validated.
    assert_eq!(
        decimal_minimum(Facet::MinInclusive, i128::MAX, 1),
        Consistency::Consistent
    );
}

#[test]
fn dense_range_supplies_multiple_values_beyond_machine_boundaries() {
    // This range contains infinitely many decimals; witness construction is
    // independent of the old machine-sized integer candidate loop.
    assert_eq!(
        decimal_minimum(Facet::MinInclusive, i128::MAX, 2),
        Consistency::Consistent
    );
}
