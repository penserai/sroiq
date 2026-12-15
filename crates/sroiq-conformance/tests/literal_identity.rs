use sroiq_conformance::{
    canonical::CanonicalFacts, canonical_facts_from_ontology, expected_path, ofn_path,
};

#[test]
fn escaped_string_length_uses_decoded_characters() {
    let source = std::fs::read_to_string(ofn_path("escaped-string-length")).unwrap();
    let parsed = sroiq_io::ofn::parse(&source).unwrap();
    let expected = CanonicalFacts::parse_file(&expected_path("escaped-string-length")).unwrap();
    assert_eq!(canonical_facts_from_ontology(&parsed).unwrap(), expected);
    let wrong_length = source.replace("\"5\"", "\"4\"");
    let parsed = sroiq_io::ofn::parse(&wrong_length).unwrap();
    assert_ne!(canonical_facts_from_ontology(&parsed).unwrap(), expected);
}

#[test]
fn distinct_language_values_do_not_become_plain_strings() {
    // Dropping tags previously turned this satisfiable input into a clash.
    let source = r#"Prefix(:=<urn:literal:>) Ontology(
DataPropertyAssertion(:p :a "hello"@en)
NegativeDataPropertyAssertion(:p :a "hello"))"#;
    let parsed = sroiq_io::ofn::parse(source).unwrap();
    let result = canonical_facts_from_ontology(&parsed).unwrap();
    assert_eq!(
        result.consistency,
        sroiq_conformance::canonical::Consistency::Consistent
    );
}

#[test]
fn concrete_language_datatype_membership_is_decided() {
    let source = r#"Prefix(:=<urn:literal:>) Ontology(
DataPropertyAssertion(:p :a "hello"@en)
DataPropertyRange(:p <http://www.w3.org/1999/02/22-rdf-syntax-ns#langString>))"#;
    let parsed = sroiq_io::ofn::parse(source).unwrap();
    assert_eq!(
        canonical_facts_from_ontology(&parsed).unwrap().consistency,
        sroiq_conformance::canonical::Consistency::Consistent
    );
}

#[test]
fn literal_identity_regressions_match_reference_fixtures() {
    for name in [
        "language-distinct-negative",
        "language-case-negative",
        "language-enumeration-clash",
        "language-minimum-alias",
        "language-finite-retry",
        "escaped-string-membership",
    ] {
        let source = std::fs::read_to_string(ofn_path(name)).unwrap();
        let parsed = sroiq_io::ofn::parse(&source).unwrap();
        let expected = CanonicalFacts::parse_file(&expected_path(name)).unwrap();
        assert_eq!(
            canonical_facts_from_ontology(&parsed).unwrap(),
            expected,
            "{name}"
        );
    }
}

#[test]
fn unbounded_language_witness_generation_is_constructive() {
    let source = r#"Prefix(:=<urn:literal:>) Ontology(
ClassAssertion(DataSomeValuesFrom(:p <http://www.w3.org/1999/02/22-rdf-syntax-ns#langString>) :a))"#;
    let parsed = sroiq_io::ofn::parse(source).unwrap();
    assert_eq!(
        canonical_facts_from_ontology(&parsed).unwrap().consistency,
        sroiq_conformance::canonical::Consistency::Consistent
    );
}
