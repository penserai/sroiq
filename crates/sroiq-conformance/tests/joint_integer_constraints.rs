use sroiq_conformance::canonical::CanonicalFacts;
use sroiq_conformance::{canonical_facts_from_ontology, expected_path, ofn_path};

#[test]
fn joint_integer_constraints_match_fresh_hermit_expectations() {
    for name in [
        "joint-integer-functional",
        "joint-integer-disjoint",
        "joint-integer-equality-chain",
        "joint-integer-max-one",
        "joint-integer-functional-disjoint",
        "joint-integer-negative",
        "integer-key-peer-class",
        "integer-key-mixed-unshared",
        "integer-key-mixed-shared",
        "integer-key-merged-data",
        "integer-witness-retry",
        "integer-witness-realization",
        "finite-key-named-rollback",
        "named-object-negative-merge",
        "named-data-negative-merge",
    ] {
        let ontology =
            sroiq_io::ofn::parse(&std::fs::read_to_string(ofn_path(name)).unwrap()).unwrap();
        let expected = CanonicalFacts::parse_file(&expected_path(name)).unwrap();
        assert_eq!(
            canonical_facts_from_ontology(&ontology).unwrap(),
            expected,
            "{name}"
        );
    }
}
