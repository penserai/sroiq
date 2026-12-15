use sroiq_conformance::{
    canonical::CanonicalFacts, canonical_facts_from_ontology, expected_path, ofn_path,
};

#[test]
fn fixed_mixed_capacity_and_disjointness_match_reference_fixtures() {
    for name in [
        "fixed-mixed-capacity",
        "fixed-mixed-capacity-clash",
        "fixed-mixed-disjoint",
    ] {
        let source = std::fs::read_to_string(ofn_path(name)).unwrap();
        let parsed = sroiq_io::ofn::parse(&source).unwrap();
        assert_eq!(
            canonical_facts_from_ontology(&parsed).unwrap(),
            CanonicalFacts::parse_file(&expected_path(name)).unwrap(),
            "{name}"
        );
    }
}
