use sroiq_conformance::{
    canonical::CanonicalFacts, canonical_facts_from_ontology, expected_path, ofn_path,
};
use sroiq_tableau::{AlchReasoner, Consistency, ReasonerError};

#[test]
fn builtin_data_and_complex_key_fixtures_match_independent_expectations() {
    for name in [
        "bottom-data-assertion",
        "reference-diagnostics/bottom-data-alias",
        "bottom-data-vacuous",
        "reference-diagnostics/complex-key-intersection",
        "complex-key-complement",
        "complex-key-intersection-named-equivalent",
        "complex-key-existential-named-equivalent",
        "reference-diagnostics/complex-key-existential",
    ] {
        let source = std::fs::read_to_string(ofn_path(name)).unwrap();
        let ontology = sroiq_io::ofn::parse(&source).unwrap();
        let expected = CanonicalFacts::parse_file(&expected_path(name)).unwrap();
        // The original disagreement cases have a direct semantic contradiction;
        // pin that verdict independently of the external-observation files.
        if name.starts_with("reference-diagnostics/") {
            assert_eq!(
                AlchReasoner::new(ontology.clone())
                    .unwrap()
                    .check_consistency(),
                Consistency::Inconsistent,
                "semantic counterexample {name}"
            );
        }
        assert_eq!(
            canonical_facts_from_ontology(&ontology).unwrap(),
            expected,
            "{name}"
        );
        // Reordering logical axioms cannot change the answer or synthetic key identity semantics.
        let mut reverse = sroiq_syntax::Ontology::with_interner(ontology.interner().clone());
        reverse.extend_axioms(ontology.axioms_slice().iter().rev().cloned());
        assert_eq!(
            canonical_facts_from_ontology(&reverse).unwrap(),
            expected,
            "reversed {name}"
        );
    }
}

#[test]
fn built_in_data_iris_survive_ofn_and_owlxml_loading() {
    for source in [
        "Prefix(owl:=<http://www.w3.org/2002/07/owl#>) Ontology(DataPropertyAssertion(owl:bottomDataProperty <urn:a> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer>))",
        "Ontology(DataPropertyAssertion(<http://www.w3.org/2002/07/owl#bottomDataProperty> <urn:a> \"1\"^^<http://www.w3.org/2001/XMLSchema#integer>))",
    ] {
        let ontology = sroiq_io::ofn::parse(source).unwrap();
        assert_eq!(
            AlchReasoner::new(ontology).unwrap().check_consistency(),
            Consistency::Inconsistent
        );
    }
    let xml = r#"<Ontology xmlns="http://www.w3.org/2002/07/owl#"><DataPropertyAssertion><DataProperty IRI="http://www.w3.org/2002/07/owl#bottomDataProperty"/><NamedIndividual IRI="urn:a"/><Literal datatypeIRI="http://www.w3.org/2001/XMLSchema#integer">1</Literal></DataPropertyAssertion></Ontology>"#;
    let ontology = sroiq_io::xml::parse_owlxml(xml).unwrap();
    assert_eq!(
        AlchReasoner::new(ontology).unwrap().check_consistency(),
        Consistency::Inconsistent
    );
    let invalid = "Ontology(ClassAssertion(DataMaxCardinality(0 <http://www.w3.org/2002/07/owl#topDataProperty>) <urn:a>))";
    let ontology = sroiq_io::ofn::parse(invalid).unwrap();
    assert!(matches!(
        AlchReasoner::new(ontology),
        Err(ReasonerError::InvalidArgument(_))
    ));
}
