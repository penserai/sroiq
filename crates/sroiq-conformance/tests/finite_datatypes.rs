use sroiq_conformance::canonical::CanonicalFacts;
use sroiq_conformance::{canonical_facts_from_ontology, expected_path, ofn_path};

#[test]
fn finite_datatype_regressions_match_hermit_fixtures() {
    for name in [
        "finite-data-functional",
        "finite-data-alias-exhaustion",
        "finite-data-backtracking",
        "finite-data-pigeonhole",
        "finite-data-key",
    ] {
        let source = std::fs::read_to_string(ofn_path(name)).unwrap();
        let ontology = sroiq_io::ofn::parse(&source).unwrap();
        let expected = CanonicalFacts::parse_file(&expected_path(name)).unwrap();
        assert_eq!(
            canonical_facts_from_ontology(&ontology).unwrap(),
            expected,
            "{name}"
        );
    }
}
