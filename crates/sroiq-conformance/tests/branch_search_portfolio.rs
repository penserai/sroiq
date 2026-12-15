use sroiq_conformance::ofn_path;
use sroiq_tableau::reasoner::{
    consistency_portfolio_fallbacks, reset_consistency_portfolio_fallbacks,
    reset_tableau_resource_halts, tableau_resource_halts,
};
use sroiq_tableau::{AlchReasoner, Consistency, ForallMode, ReasonerSession};

fn session(name: &str) -> ReasonerSession {
    let source = std::fs::read_to_string(ofn_path(name)).unwrap();
    let ontology = sroiq_io::ofn::parse(&source).unwrap();
    ReasonerSession::from_ontology(ontology).unwrap()
}

#[test]
fn branch_portfolio_handles_sparse_grid_and_dense_refutation() {
    reset_consistency_portfolio_fallbacks();
    reset_tableau_resource_halts();

    assert_eq!(
        session("ni-cardinality-grid").check_consistency(),
        Consistency::Consistent
    );
    assert_eq!(consistency_portfolio_fallbacks(), 0);

    assert_eq!(
        session("branch-portfolio-fallback").check_consistency(),
        Consistency::Inconsistent
    );
    // Correctly undoing derived role edges can refute this fixture in the
    // first attempt. A bounded fallback remains permitted, not mandatory.
    assert!(consistency_portfolio_fallbacks() <= 1);
    assert_eq!(tableau_resource_halts(), 0);
}

#[test]
fn finite_unary_refuter_handles_w3c_description_logic_504() {
    assert_eq!(
        session("unary-class-cnf-504").check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn nominal_sensitive_blocking_handles_w3c_description_logic_035() {
    assert_eq!(
        session("nominal-blocking-035").check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn complex_range_handles_w3c_transitive_property_002() {
    assert_eq!(
        session("complex-range-transitivity-002").check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn branch_reactivity_handles_w3c_consistent_but_all_unsat() {
    assert_eq!(
        session("branch-reactivity-all-unsat").check_consistency(),
        Consistency::Inconsistent
    );
}

#[test]
fn pruning_rechecks_witnesses_shared_with_surviving_nodes() {
    let input = std::fs::read_to_string(ofn_path("branch-reactivity-all-unsat")).unwrap();
    let assertion = "ClassAssertion(<http://example.com/2a> <__sroiq:individual:3>)";
    assert!(input.contains(assertion));
    for class in [
        None,
        Some("2a"),
        Some("a"),
        Some("b"),
        Some("c"),
        Some("bUNIONc"),
    ] {
        let assertion_replacement = class.map_or_else(String::new, |name| {
            format!("ClassAssertion(<http://example.com/{name}> <__sroiq:individual:3>)")
        });
        let source =
            sroiq_io::ofn::parse(&input.replace(assertion, &assertion_replacement)).unwrap();
        for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
            for enabled in [false, true] {
                let mut reasoner = AlchReasoner::new(source.clone())
                    .unwrap()
                    .with_forall_mode(mode)
                    .with_counting_search(enabled);
                // The base has an empty-class model. Every listed class is
                // nevertheless unsatisfiable by its finite bijections. Before
                // witness recompletion, asserting b left a live a node with
                // its a-to-b witness pruned and incorrectly returned SAT.
                assert_eq!(
                    reasoner.check_consistency(),
                    if class.is_some() {
                        Consistency::Inconsistent
                    } else {
                        Consistency::Consistent
                    },
                    "class={class:?} mode={mode:?} counting={enabled}"
                );
            }
        }
    }
}
