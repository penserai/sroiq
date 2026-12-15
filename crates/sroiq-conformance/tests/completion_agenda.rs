//! Regressions for deterministic-first completion-graph scheduling.

use sroiq_conformance::corpus_path;
use sroiq_tableau::{AlchReasoner, CompiledOntology, Consistency, is_blocked};
use std::sync::Arc;

#[test]
fn official_cardinality_type_cycles_terminate_with_the_required_verdicts() {
    for (case, expected) in [
        ("601", Consistency::Inconsistent),
        ("606", Consistency::Consistent),
        ("608", Consistency::Inconsistent),
        ("628", Consistency::Consistent),
    ] {
        let bytes = std::fs::read(corpus_path(&format!(
            "owl2-tests/w3c-webont-description-logic-{case}/premise.rdf"
        )))
        .unwrap();
        let ontology = sroiq_io::rdf::parse_rdfxml(&bytes).unwrap();
        let mut reasoner = AlchReasoner::new(ontology).unwrap();

        assert_eq!(reasoner.check_consistency(), expected, "case {case}");
        assert!(
            reasoner.tableau.abox.raw_node_count() <= 32,
            "case {case} rebuilt an unbounded partial-type witness forest"
        );
    }
}

#[test]
fn satisfiable_cardinality_type_cycle_reaches_pairwise_blocking() {
    let bytes = std::fs::read(corpus_path(
        "owl2-tests/w3c-webont-description-logic-606/premise.rdf",
    ))
    .unwrap();
    let ontology = sroiq_io::rdf::parse_rdfxml(&bytes).unwrap();
    // Keep testing the blocking mechanism on its original cyclic compilation.
    // Exact definition elimination can remove the need for a witness cycle;
    // the verdict/node-bound test above covers that optimized execution too.
    let compiled = CompiledOntology::compile_with_definition_elimination(ontology, false).unwrap();
    let mut reasoner = AlchReasoner::for_compiled(Arc::new(compiled));

    assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    assert!(
        reasoner
            .tableau
            .abox
            .nodes()
            .any(|(node, _)| is_blocked(&reasoner.tableau, node)),
        "the cyclic finite model should close through pairwise blocking"
    );
}
