use sroiq_syntax::datatype::constraints::finite_value_eq;
use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{Axiom, Concept, Ontology};
use sroiq_tableau::{AlchReasoner, Consistency};

fn language_datatype() -> Datatype {
    Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString")
}

fn minimum(datatype: Datatype, count: u32) -> (Consistency, u64) {
    minimum_range(DataRange::Datatype(datatype), count)
}

fn minimum_range(range: DataRange, count: u32) -> (Consistency, u64) {
    let mut ontology = Ontology::new();
    let property = ontology.interner_mut().intern_data_property("p");
    let individual = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(count, property, range),
        individual,
    ));
    let mut reasoner = AlchReasoner::new(ontology).unwrap();
    let outcome = reasoner.check_consistency();
    (outcome, reasoner.search_profile().symbolic_data_solves)
}

fn length_range(datatype: Datatype, facet: Facet, value: u64) -> DataRange {
    DataRange::Restriction {
        base: datatype,
        facets: vec![(facet, Literal::int_literal(value.to_string()))],
    }
}

fn pattern_range(datatype: Datatype, pattern: &str) -> DataRange {
    DataRange::Restriction {
        base: datatype,
        facets: vec![(Facet::Pattern, Literal::string_literal(pattern))],
    }
}

#[test]
fn large_nonnumeric_minima_are_constructed_symbolically() {
    for datatype in [
        Datatype::String,
        Datatype::NormalizedString,
        Datatype::Token,
        Datatype::Language,
        Datatype::Name,
        Datatype::NcName,
        Datatype::NmToken,
        language_datatype(),
        Datatype::Float,
        Datatype::Double,
        Datatype::DateTime,
        Datatype::AnyUri,
        Datatype::HexBinary,
        Datatype::Base64Binary,
        Datatype::XmlLiteral,
    ] {
        let (outcome, solves) = minimum(datatype.clone(), 12);
        assert_eq!(outcome, Consistency::Consistent, "datatype={datatype:?}");
        assert!(
            solves > 0,
            "datatype={datatype:?} bypassed the symbolic solver"
        );
    }
    assert_eq!(minimum(Datatype::Boolean, 3).0, Consistency::Inconsistent);
}

#[test]
fn derived_string_languages_drive_tableau_cardinality_exactly() {
    let empty_token = length_range(Datatype::Token, Facet::Length, 0);
    assert_eq!(
        minimum_range(empty_token.clone(), 1).0,
        Consistency::Consistent
    );
    assert_eq!(minimum_range(empty_token, 2).0, Consistency::Inconsistent);

    let one_ncname = pattern_range(Datatype::NcName, "a|:");
    assert_eq!(
        minimum_range(one_ncname.clone(), 1).0,
        Consistency::Consistent
    );
    assert_eq!(minimum_range(one_ncname, 2).0, Consistency::Inconsistent);

    let colonized_name = DataRange::Intersection(vec![
        DataRange::Complement(Box::new(DataRange::Datatype(Datatype::NcName))),
        DataRange::Datatype(Datatype::Name),
    ]);
    assert_eq!(minimum_range(colonized_name, 3).0, Consistency::Consistent);

    let impossible = DataRange::Intersection(vec![
        DataRange::Datatype(Datatype::NcName),
        DataRange::Complement(Box::new(DataRange::Datatype(Datatype::Name))),
    ]);
    assert_eq!(minimum_range(impossible, 1).0, Consistency::Inconsistent);
}

fn string_siblings(disjoint: bool, maximum: Option<u32>) -> Ontology {
    let mut ontology = Ontology::new();
    let properties = ["p", "q", "s"].map(|name| ontology.interner_mut().intern_data_property(name));
    let super_property = ontology.interner_mut().intern_data_property("r");
    let individual = ontology.interner_mut().intern_individual("a");
    for property in properties {
        ontology.add_axiom(Axiom::SubDataPropertyOf(property, super_property));
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(property, DataRange::Datatype(Datatype::String)),
            individual,
        ));
    }
    if disjoint {
        ontology.add_axiom(Axiom::DisjointDataProperties(properties.to_vec()));
    }
    if let Some(bound) = maximum {
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataMaxCardinality(
                bound,
                super_property,
                DataRange::Datatype(Datatype::RdfsLiteral),
            ),
            individual,
        ));
    }
    ontology
}

#[test]
fn functionality_disjointness_and_qualified_maxima_share_one_string_network() {
    let mut functional = string_siblings(false, None);
    let super_property = functional.interner().get_data_property("r").unwrap();
    functional.add_axiom(Axiom::FunctionalDataProperty(super_property));
    assert_eq!(
        AlchReasoner::new(functional).unwrap().check_consistency(),
        Consistency::Consistent
    );

    let mut impossible = string_siblings(true, None);
    let super_property = impossible.interner().get_data_property("r").unwrap();
    impossible.add_axiom(Axiom::FunctionalDataProperty(super_property));
    assert_eq!(
        AlchReasoner::new(impossible).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
    assert_eq!(
        AlchReasoner::new(string_siblings(true, Some(2)))
            .unwrap()
            .check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn negative_assertions_drive_infinite_string_continuation() {
    let mut ontology = Ontology::new();
    let property = ontology.interner_mut().intern_data_property("p");
    let individual = ontology.interner_mut().intern_individual("a");
    ontology.add_axiom(Axiom::ClassAssertion(
        Concept::DataMinCardinality(8, property, DataRange::Datatype(Datatype::String)),
        individual,
    ));
    let excluded = (0..24)
        .map(|index| Literal::string_literal(format!("sroiq-{index}")))
        .collect::<Vec<_>>();
    for value in &excluded {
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
    let values = reasoner
        .tableau
        .index
        .data_values_for(node, property)
        .map(|(value, _)| reasoner.tableau.interner.resolve_literal(*value).unwrap())
        .collect::<Vec<_>>();
    assert!(values.len() >= 8);
    assert!(values.iter().all(|value| excluded.iter().all(|blocked| {
        finite_value_eq(value, blocked, &reasoner.compiled.registry) == Ok(false)
    })));
}

fn aliases(left: Literal, right: Literal, disjoint: bool) -> Consistency {
    let mut ontology = Ontology::new();
    let first = ontology.interner_mut().intern_data_property("p");
    let second = if disjoint {
        ontology.interner_mut().intern_data_property("q")
    } else {
        first
    };
    let individual = ontology.interner_mut().intern_individual("a");
    if disjoint {
        ontology.add_axiom(Axiom::DisjointDataProperties(vec![first, second]));
    } else {
        ontology.add_axiom(Axiom::FunctionalDataProperty(first));
    }
    ontology.add_axiom(Axiom::DataPropertyAssertion(first, individual, left));
    ontology.add_axiom(Axiom::DataPropertyAssertion(second, individual, right));
    AlchReasoner::new(ontology).unwrap().check_consistency()
}

#[test]
fn binary_carriers_and_temporal_offsets_are_distinct_through_tableau_rules() {
    for (left, right) in [
        (
            Literal::typed("00FF", Datatype::HexBinary),
            Literal::typed("AP8=", Datatype::Base64Binary),
        ),
        (
            Literal::typed("2026-09-16T12:00:00Z", Datatype::DateTime),
            Literal::typed("2026-09-16T05:00:00-07:00", Datatype::DateTimeStamp),
        ),
    ] {
        assert_eq!(
            aliases(left.clone(), right.clone(), false),
            Consistency::Inconsistent,
            "distinct values violate functionality: {left:?} and {right:?}"
        );
        assert_eq!(
            aliases(left.clone(), right.clone(), true),
            Consistency::Consistent,
            "distinct values may inhabit disjoint properties: {left:?} and {right:?}"
        );
    }
}

#[test]
fn ieee_signed_zeroes_are_distinct_through_tableau_rules() {
    for datatype in [Datatype::Float, Datatype::Double] {
        let positive_zero = Literal::typed("+0.0", datatype.clone());
        let negative_zero = Literal::typed("-0.0", datatype.clone());
        assert_eq!(
            aliases(positive_zero.clone(), negative_zero.clone(), false),
            Consistency::Inconsistent,
            "functional properties cannot merge signed zeroes for {datatype:?}"
        );
        assert_eq!(
            aliases(positive_zero, negative_zero, true),
            Consistency::Consistent,
            "signed zeroes may inhabit disjoint properties for {datatype:?}"
        );
    }
}

#[test]
fn nonnumeric_length_cardinalities_are_decided_in_the_tableau() {
    for datatype in [
        Datatype::String,
        Datatype::AnyUri,
        Datatype::HexBinary,
        Datatype::Base64Binary,
    ] {
        assert_eq!(
            minimum_range(length_range(datatype.clone(), Facet::Length, 0), 2).0,
            Consistency::Inconsistent,
            "length zero has one {datatype:?} value"
        );
        let (outcome, solves) = minimum_range(length_range(datatype.clone(), Facet::Length, 3), 12);
        assert_eq!(outcome, Consistency::Consistent, "datatype={datatype:?}");
        assert!(solves > 0, "datatype={datatype:?} bypassed the network");
    }

    let contradictory = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![
            (Facet::MinLength, Literal::int_literal("3")),
            (Facet::MaxLength, Literal::int_literal("2")),
        ],
    };
    assert_eq!(minimum_range(contradictory, 1).0, Consistency::Inconsistent);
}

#[test]
fn negative_assertions_can_exhaust_a_binary_length_domain() {
    fn with_exclusions(excluded: usize) -> Consistency {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let individual = ontology.interner_mut().intern_individual("a");
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(
                property,
                length_range(Datatype::HexBinary, Facet::Length, 1),
            ),
            individual,
        ));
        for value in 0..excluded {
            ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
                property,
                individual,
                Literal::typed(format!("{value:02X}"), Datatype::HexBinary),
            ));
        }
        AlchReasoner::new(ontology).unwrap().check_consistency()
    }

    assert_eq!(with_exclusions(255), Consistency::Consistent);
    assert_eq!(with_exclusions(256), Consistency::Inconsistent);
}

#[test]
fn regular_language_capacity_is_decided_in_the_tableau() {
    for datatype in [Datatype::String, Datatype::AnyUri] {
        let finite = pattern_range(datatype.clone(), "a|b");
        assert_eq!(
            minimum_range(finite.clone(), 2).0,
            Consistency::Consistent,
            "datatype={datatype:?}"
        );
        assert_eq!(
            minimum_range(finite, 3).0,
            Consistency::Inconsistent,
            "datatype={datatype:?}"
        );
    }

    let impossible = DataRange::Restriction {
        base: Datatype::String,
        facets: vec![
            (Facet::Pattern, Literal::string_literal("[a-z]+")),
            (Facet::Length, Literal::int_literal("0")),
        ],
    };
    assert_eq!(minimum_range(impossible, 1).0, Consistency::Inconsistent);
}
