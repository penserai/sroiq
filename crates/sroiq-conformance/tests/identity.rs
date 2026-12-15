use sroiq_conformance::canonical::CanonicalFacts;
use sroiq_conformance::oracle::ReasonerVerdict;
use sroiq_conformance::{
    canonical_facts_from_ontology, canonical_facts_from_ontology_with_modes,
    canonical_facts_from_ontology_with_threads, expected_path, ofn_path,
};
use sroiq_tableau::{ClassifyAlgo, ForallMode, ReasonerSession};

#[test]
fn full_iris_equivalence_and_punning_survive_canonicalization() {
    let text = std::fs::read_to_string(ofn_path("identity-collisions")).unwrap();
    let ontology = sroiq_io::ofn::parse(&text).unwrap();
    let expected = CanonicalFacts::parse_file(&expected_path("identity-collisions")).unwrap();
    let facts = canonical_facts_from_ontology(&ontology).unwrap();
    assert_eq!(facts, expected);
    assert_eq!(
        canonical_facts_from_ontology_with_threads(&ontology, 2).unwrap(),
        facts
    );
    let left = "http://sroiq-corpus/identity/left#";
    let right = "http://sroiq-corpus/identity/right#";
    assert!(facts.unsatisfiable.contains(&format!("{left}Void")));
    assert!(!facts.unsatisfiable.contains(&format!("{right}Void")));
    assert!(
        facts
            .realization
            .contains(&(format!("{right}A"), format!("{left}A")))
    );
    let expected_taxonomy = ReasonerVerdict::from_canonical_facts("reference", &facts);
    for algo in [ClassifyAlgo::Matrix, ClassifyAlgo::EnhancedTraversal] {
        let by_mode =
            canonical_facts_from_ontology_with_modes(&ontology, algo, ForallMode::FullBfs).unwrap();
        assert_eq!(
            ReasonerVerdict::from_canonical_facts("subject", &by_mode).subsumptions,
            expected_taxonomy.subsumptions
        );
    }
    let hierarchy = ReasonerSession::from_ontology(ontology.clone())
        .unwrap()
        .classify()
        .unwrap();
    assert_eq!(
        ReasonerVerdict::from_class_hierarchy("subject", &hierarchy, &ontology).subsumptions,
        expected_taxonomy.subsumptions
    );
}

#[test]
fn an_undecided_canonical_result_is_an_error() {
    let text = r#"Prefix(:=<urn:identity:>) Ontology(
        ClassAssertion(DataSomeValuesFrom(:p <urn:unsupported-datatype>) :i)
    )"#;
    let ontology = sroiq_io::ofn::parse(text).unwrap();
    assert!(matches!(
        canonical_facts_from_ontology(&ontology),
        Err(sroiq_tableau::ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        canonical_facts_from_ontology_with_threads(&ontology, 2),
        Err(sroiq_tableau::ReasonerError::IncompleteReasoning)
    ));
}
