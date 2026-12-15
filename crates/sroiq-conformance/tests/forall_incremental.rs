//! Differential gate for incremental ∀-propagation: classifying under
//! [`ForallMode::Incremental`] must produce the BYTE-IDENTICAL class hierarchy
//! as the trusted [`ForallMode::FullBfs`] (the per-edge product-graph re-walk).
//!
//! This is the verdict-equivalence gate (the adversarial review's hard
//! requirement) — mirrors `et_matches_matrix.rs`. `classify_with_algo_and_forall`
//! forces the full SROIQ engine (bypassing EL/RL/QL) so the ∀-rule actually
//! runs under each mode. See
//! `docs/design/sroiq-reasoner/INCREMENTAL_FORALL_2026-05.md`.

use sroiq_conformance::ofn_path;
use sroiq_tableau::{ClassifyAlgo, ForallMode, classify_with_algo_and_forall};

const FIXTURES: [&str; 4] = ["alc-toy", "existentials-toy", "pizza-toy", "pizza"];

#[test]
fn incremental_forall_matches_full_bfs_on_corpus() {
    for fixture in FIXTURES {
        let src = std::fs::read_to_string(ofn_path(fixture))
            .unwrap_or_else(|e| panic!("read {fixture}: {e}"));
        let ont = sroiq_io::ofn::parse(&src).unwrap_or_else(|e| panic!("parse {fixture}: {e:?}"));

        let full = classify_with_algo_and_forall(&ont, ClassifyAlgo::Matrix, ForallMode::FullBfs)
            .unwrap_or_else(|e| panic!("full-bfs classify {fixture}: {e:?}"));
        let inc =
            classify_with_algo_and_forall(&ont, ClassifyAlgo::Matrix, ForallMode::Incremental)
                .unwrap_or_else(|e| panic!("incremental classify {fixture}: {e:?}"));

        assert_eq!(
            full.concepts, inc.concepts,
            "{fixture}: concept set diverged"
        );
        assert_eq!(
            full.unsatisfiable, inc.unsatisfiable,
            "{fixture}: unsatisfiable set diverged"
        );
        assert_eq!(
            full.direct_subsumptions,
            inc.direct_subsumptions,
            "{fixture}: direct-subsumption DAG diverged\n  full-bfs-only: {:?}\n  incremental-only: {:?}",
            full.direct_subsumptions
                .difference(&inc.direct_subsumptions)
                .collect::<Vec<_>>(),
            inc.direct_subsumptions
                .difference(&full.direct_subsumptions)
                .collect::<Vec<_>>(),
        );
        assert_eq!(
            full.equivalence_classes, inc.equivalence_classes,
            "{fixture}: equivalence classes diverged"
        );
    }
}
