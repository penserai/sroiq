use sroiq_conformance::{canonical::Consistency, canonical_facts_from_ontology};

#[test]
fn independent_finite_requirements_do_not_disable_integer_completion() {
    for extra in [
        r#"DataOneOf("hello"@en "hello"@fr)"#,
        "<http://www.w3.org/2001/XMLSchema#boolean>",
        r#"DataOneOf("hello" "world")"#,
    ] {
        for inconsistent in [false, true] {
            let name = if inconsistent {
                "joint-integer-functional-disjoint"
            } else {
                "joint-integer-functional"
            };
            let original = std::fs::read_to_string(sroiq_conformance::ofn_path(name)).unwrap();
            let at = original.rfind(')').unwrap();
            let source = format!(
                "{} ClassAssertion(DataSomeValuesFrom(:extra {extra}) :a)\n)",
                &original[..at]
            );
            let parsed = sroiq_io::ofn::parse(&source).unwrap();
            let result = canonical_facts_from_ontology(&parsed).unwrap();
            assert_eq!(
                result.consistency,
                if inconsistent {
                    Consistency::Inconsistent
                } else {
                    Consistency::Consistent
                },
                "{extra} {name}"
            );
        }
    }
}

fn with_extra(extra: &str) -> sroiq_syntax::Ontology {
    let original =
        std::fs::read_to_string(sroiq_conformance::ofn_path("joint-integer-functional")).unwrap();
    let at = original.rfind(')').unwrap();
    sroiq_io::ofn::parse(&format!("{} {extra}\n)", &original[..at])).unwrap()
}

#[test]
fn independent_finite_models_match_a_value_set_oracle() {
    // Integer siblings always have a common value >= 1001. The separate
    // finite property needs k values remaining after its explicit exclusions.
    for allowed in 1u32..8 {
        for forbidden in 0u32..8 {
            for minimum in 1..=3 {
                for reverse in [false, true] {
                    let literals = [r#""hello"@en"#, r#""hello"@fr"#, r#""hello""#];
                    let mut values: Vec<_> = literals
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| allowed & (1 << i) != 0)
                        .map(|(_, v)| *v)
                        .collect();
                    if allowed & 1 != 0 {
                        values.push(r#""hello"@EN"#);
                    }
                    if reverse {
                        values.reverse();
                    }
                    let mut extra = format!(
                        "ClassAssertion(DataMinCardinality({minimum} :extra DataOneOf({})) :a)",
                        values.join(" ")
                    );
                    for (i, value) in literals.iter().enumerate() {
                        if forbidden & (1 << i) != 0 {
                            extra.push_str(&format!(
                                " NegativeDataPropertyAssertion(:extra :a {value})"
                            ));
                        }
                    }
                    let ontology = with_extra(&extra);
                    let actual = sroiq_tableau::AlchReasoner::new(ontology)
                        .unwrap()
                        .check_consistency();
                    assert_eq!(
                        actual,
                        if (allowed & !forbidden).count_ones() >= minimum {
                            sroiq_tableau::Consistency::Consistent
                        } else {
                            sroiq_tableau::Consistency::Inconsistent
                        },
                        "allowed={allowed} forbidden={forbidden} minimum={minimum} reverse={reverse}"
                    );
                }
            }
        }
    }
}

#[test]
fn unsupported_requirements_remain_incomplete_while_language_is_constructive() {
    let unsupported = "ClassAssertion(DataSomeValuesFrom(:extra <urn:unsupported-datatype>) :a)";
    assert!(matches!(
        canonical_facts_from_ontology(&with_extra(unsupported)),
        Err(sroiq_tableau::ReasonerError::IncompleteReasoning)
    ));
    let language = "ClassAssertion(DataSomeValuesFrom(:extra <http://www.w3.org/1999/02/22-rdf-syntax-ns#langString>) :a)";
    assert_eq!(
        canonical_facts_from_ontology(&with_extra(language))
            .unwrap()
            .consistency,
        Consistency::Consistent
    );
    let impossible = r#"ClassAssertion(DataSomeValuesFrom(:extra DataOneOf("hello"@en)) :a)
NegativeDataPropertyAssertion(:extra :a "hello"@EN)"#;
    assert_eq!(
        canonical_facts_from_ontology(&with_extra(impossible))
            .unwrap()
            .consistency,
        Consistency::Inconsistent
    );
}

#[test]
fn rejected_integer_branch_does_not_poison_a_foreign_alternative() {
    for reverse in [false, true] {
        let integer = "ObjectIntersectionOf(DataSomeValuesFrom(:p xsd:integer) DataSomeValuesFrom(:q xsd:integer))";
        let foreign = r#"DataSomeValuesFrom(:extra DataOneOf("hello"@en))"#;
        let branches = if reverse {
            format!("{foreign} {integer}")
        } else {
            format!("{integer} {foreign}")
        };
        let source = format!(
            r#"Prefix(:=<urn:mixed-rollback:>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>) Ontology(
SubDataPropertyOf(:p :r) SubDataPropertyOf(:q :r)
FunctionalDataProperty(:r) DisjointDataProperties(:p :q)
ClassAssertion(ObjectUnionOf({branches}) :a)
ClassAssertion(DataSomeValuesFrom(:other xsd:boolean) :a))"#
        );
        let parsed = sroiq_io::ofn::parse(&source).unwrap();
        assert_eq!(
            canonical_facts_from_ontology(&parsed).unwrap().consistency,
            Consistency::Consistent
        );
    }
}

#[test]
fn mixed_reference_fixtures_match_fresh_expectations() {
    for name in [
        "mixed-integer-functional",
        "mixed-integer-disjoint",
        "mixed-integer-finite-clash",
    ] {
        let source = std::fs::read_to_string(sroiq_conformance::ofn_path(name)).unwrap();
        let parsed = sroiq_io::ofn::parse(&source).unwrap();
        let expected = sroiq_conformance::canonical::CanonicalFacts::parse_file(
            &sroiq_conformance::expected_path(name),
        )
        .unwrap();
        assert_eq!(
            canonical_facts_from_ontology(&parsed).unwrap(),
            expected,
            "{name}"
        );
    }
}

#[test]
fn mixed_requirements_on_a_shared_functional_superproperty_still_clash() {
    let extra = r#"SubDataPropertyOf(:extra :r)
ClassAssertion(DataSomeValuesFrom(:extra DataOneOf("hello"@en "hello"@fr)) :a)"#;
    assert_eq!(
        canonical_facts_from_ontology(&with_extra(extra))
            .unwrap()
            .consistency,
        Consistency::Inconsistent
    );
}
