use sroiq_conformance::{
    canonical::CanonicalFacts, canonical_facts_from_ontology, expected_path, ofn_path,
};
use sroiq_tableau::{Consistency, ReasonerSession};

#[test]
fn joint_integer_matching_reaches_the_reference_checked_tableau_result() {
    let name = "integer-matching-capacity";
    let ontology = sroiq_io::ofn::parse(&std::fs::read_to_string(ofn_path(name)).unwrap()).unwrap();
    let session = ReasonerSession::from_ontology(ontology.clone()).unwrap();
    assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    assert_eq!(
        canonical_facts_from_ontology(&ontology).unwrap(),
        CanonicalFacts::parse_file(&expected_path(name)).unwrap()
    );
}

#[test]
fn large_matching_workload_refutes_before_finite_enumeration() {
    let path = sroiq_conformance::corpus_path("benchmarks/workloads/integer-matching-capacity.ofn");
    let ontology = sroiq_io::ofn::parse(&std::fs::read_to_string(path).unwrap()).unwrap();
    let mut reasoner = sroiq_tableau::AlchReasoner::new(ontology).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Inconsistent);
    assert_eq!(reasoner.tableau.next_branch_id, 0);
    assert!(!reasoner.tableau.had_datatype_choice);
}
