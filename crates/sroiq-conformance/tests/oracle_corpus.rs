//! Compare the subject with captured external reference taxonomies.
//! Fresh JVM comparisons run separately through `reasoner-agreement --check`.

use sroiq_conformance::canonical::CanonicalFacts;
use sroiq_conformance::oracle::{self, ReasonerVerdict};
use sroiq_conformance::{canonical_facts_from_ontology, expected_path, ofn_path};

const FIXTURES: [&str; 5] = [
    "alc-toy",
    "existentials-toy",
    "pizza-toy",
    "pizza",
    "identity-collisions",
];

#[test]
fn sroiq_and_hermit_agree_on_the_corpus_via_the_oracle() {
    for fixture in FIXTURES {
        let ofn = std::fs::read_to_string(ofn_path(fixture))
            .unwrap_or_else(|e| panic!("read {fixture} ofn: {e}"));
        let ontology =
            sroiq_io::ofn::parse(&ofn).unwrap_or_else(|errs| panic!("parse {fixture}: {errs:?}"));
        let sroiq_facts = canonical_facts_from_ontology(&ontology)
            .unwrap_or_else(|e| panic!("classify {fixture}: {e:?}"));
        let hermit_facts = CanonicalFacts::parse_file(&expected_path(fixture))
            .unwrap_or_else(|e| panic!("parse expected {fixture}: {e}"));

        let report = oracle::compare_with_references(
            &ReasonerVerdict::from_canonical_facts("sroiq", &sroiq_facts),
            &[ReasonerVerdict::from_canonical_facts(
                "hermit",
                &hermit_facts,
            )],
        )
        .unwrap();
        assert!(report.passes(), "{fixture}: {report:#?}");
    }
}
