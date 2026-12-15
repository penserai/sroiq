use sroiq_conformance::{
    canonical::CanonicalFacts, canonical_facts_from_ontology, expected_path, ofn_path,
};

#[test]
fn language_exclusions_and_qualifiers_preserve_integer_completion() {
    for name in [
        "language-integer-negative",
        "language-integer-qualified",
        "language-integer-negative-clash",
    ] {
        let source = std::fs::read_to_string(ofn_path(name)).unwrap();
        let expected = CanonicalFacts::parse_file(&expected_path(name)).unwrap();
        let parsed = sroiq_io::ofn::parse(&source).unwrap();
        assert_eq!(
            canonical_facts_from_ontology(&parsed).unwrap(),
            expected,
            "{name}"
        );
    }
}

#[test]
fn language_only_requirements_use_the_carrier_neutral_domain() {
    let source = r#"Prefix(:=<urn:projection:>) Ontology(
ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/1999/02/22-rdf-syntax-ns#langString>) :a))"#;
    let parsed = sroiq_io::ofn::parse(source).unwrap();
    assert_eq!(
        canonical_facts_from_ontology(&parsed).unwrap().consistency,
        sroiq_conformance::canonical::Consistency::Consistent
    );
}

#[test]
fn adjudicated_qualified_union_cannot_admit_two_integers_under_maximum_one() {
    let name = "reference-diagnostics/language-integer-qualified-clash";
    let source = std::fs::read_to_string(ofn_path(name)).unwrap();
    let parsed = sroiq_io::ofn::parse(&source).unwrap();
    let result = canonical_facts_from_ontology(&parsed).unwrap();
    // The qualified set contains every integer, so its maximum one
    // contradicts the minimum two even without counting any language values.
    assert_eq!(
        result.consistency,
        sroiq_conformance::canonical::Consistency::Inconsistent
    );
    assert_eq!(
        result,
        CanonicalFacts::parse_file(&expected_path(name)).unwrap()
    );
}
