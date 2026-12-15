use sroiq_conformance::canonical::CanonicalFacts;
use sroiq_conformance::{canonical_facts_from_ontology, expected_path, ofn_path};

#[test]
fn symbolic_integer_regressions_match_hermit_fixtures() {
    for name in [
        "integer-large-alias",
        "integer-symbolic-backtracking",
        "integer-unbounded-hole",
        "integer-decimal-projection",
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

#[test]
fn adjudicated_reference_counterexamples_keep_correct_expectations() {
    // These fixtures have independent value-set proofs and an explicitly
    // recorded expectation source. They are not unanimous reference results.
    // See corpus/reference-diagnostics/README.md; CI regenerates each with
    // its documented generator and keeps strict disagreement reports failing.
    for name in [
        "integer-symbolic-cardinality",
        "integer-symbolic-cardinality-large",
        "integer-complement-exhaustion",
        "integer-singleton-exhaustion",
    ] {
        let name = format!("reference-diagnostics/{name}");
        let ontology =
            sroiq_io::ofn::parse(&std::fs::read_to_string(ofn_path(&name)).unwrap()).unwrap();
        let expected = CanonicalFacts::parse_file(&expected_path(&name)).unwrap();
        assert_eq!(
            expected.consistency,
            sroiq_conformance::canonical::Consistency::Inconsistent,
            "the documented proof requires inconsistency"
        );
        assert_eq!(
            canonical_facts_from_ontology(&ontology).unwrap(),
            expected,
            "{name}"
        );
    }
}
