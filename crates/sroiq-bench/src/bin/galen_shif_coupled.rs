//! `galen-shif-coupled` — sound tableau coupling for GALEN: `shif ∪ ET`.
//!
//! shif (forward consequence) and sroiq's Enhanced-Traversal tableau have
//! COMPLEMENTARY gaps on GALEN: shif derives the definitional-unfolding family
//! ET misses (e.g. CapsuleOfKnee ⊑ SynovialJointCapsule), and ET derives the
//! inverse-functional family shif misses (Tibia/Femur ⊑ …). Both are SOUND
//! (subsets of the true hierarchy), so their union (re-closed) is sound and
//! strictly more complete than either alone. `konclude-only` then collapses to
//! the edges BOTH miss — the genuine sroiq-vs-Konclude disputes.
//!
//! Coupling cannot be sub-second on GALEN (ET is the ~18s leg; GALEN's inverse+
//! functional saturation makes the residue taint ~32% of concepts, so there is
//! no cheap "route the residue" shortcut — the speed win belongs to the pure
//! consequence calculus). This bin quantifies the COMPLETENESS the coupling buys.
//!
//! Usage: `galen-shif-coupled [ontology.owl.xml]`

use std::process::ExitCode;
use std::time::Instant;

use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_conformance::oracle::{ReasonerVerdict, transitive_closure};
use sroiq_conformance::{canonical_facts_from_ontology_with_modes, corpus_path};
use sroiq_tableau::{ClassifyAlgo, ForallMode};

fn main() -> ExitCode {
    sroiq_bench::logging::init();
    match run() {
        Ok(code) => code,
        Err(e) => {
            tracing::error!(error = %e, "galen-shif-coupled failed");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<ExitCode, String> {
    let path = std::env::args()
        .nth(1)
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            corpus_path(
                ".konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
            )
        });
    let text =
        std::fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
    let ontology = sroiq_io::xml::parse_owlxml(&text).map_err(|e| format!("parse: {e:?}"))?;

    // shif — forward consequence (fast).
    let t0 = Instant::now();
    let shif_h = sroiq_tableau::shif::classify(&ontology).expect("valid Horn-SHIF input");
    let shif_secs = t0.elapsed().as_secs_f64();
    let shif_v = ReasonerVerdict::from_class_hierarchy("shif", &shif_h, &ontology);

    // ET — sound tableau (the coupling partner).
    let t1 = Instant::now();
    let et_facts = canonical_facts_from_ontology_with_modes(
        &ontology,
        ClassifyAlgo::EnhancedTraversal,
        ForallMode::Incremental,
    )
    .map_err(|e| format!("ET classify: {e:?}"))?;
    let et_secs = t1.elapsed().as_secs_f64();
    let et_v = ReasonerVerdict::from_canonical_facts("et", &et_facts);

    // Coupled = transitive closure of (shif ∪ ET). Sound (both sound).
    let mut union = shif_v.subsumptions.clone();
    union.extend(et_v.subsumptions.iter().cloned());
    let coupled = transitive_closure(&union);

    // Konclude — sound + complete oracle.
    let konclude = KoncludeInvocation::detect(&corpus_path("")).ok_or("Konclude not found")?;
    let konclude_facts = konclude
        .classify_facts(&path)
        .map_err(|e| format!("konclude classify: {e}"))?;
    let konclude_v = ReasonerVerdict::from_canonical_facts("konclude", &konclude_facts);

    let coupled_only: Vec<_> = coupled.difference(&konclude_v.subsumptions).collect();
    let konclude_only: Vec<_> = konclude_v.subsumptions.difference(&coupled).collect();
    let shif_only: Vec<_> = shif_v
        .subsumptions
        .difference(&konclude_v.subsumptions)
        .collect();
    let et_only: Vec<_> = et_v
        .subsumptions
        .difference(&konclude_v.subsumptions)
        .collect();
    let et_misses: Vec<_> = konclude_v
        .subsumptions
        .difference(&et_v.subsumptions)
        .collect();
    let shif_misses: Vec<_> = konclude_v
        .subsumptions
        .difference(&shif_v.subsumptions)
        .collect();

    tracing::info!(
        elapsed_s = shif_secs,
        closed = shif_v.subsumptions.len(),
        "shif classified (forward consequence)"
    );
    tracing::info!(
        elapsed_s = et_secs,
        closed = et_v.subsumptions.len(),
        "ET classified (sound tableau)"
    );
    tracing::info!(
        closed = coupled.len(),
        "coupled closed (shif ∪ ET, re-closed)"
    );
    tracing::info!(
        closed = konclude_v.subsumptions.len(),
        "konclude classified (sound + complete oracle)"
    );

    tracing::info!(
        incomplete = shif_misses.len(),
        unsound = shif_only.len(),
        "shif alone vs konclude"
    );
    tracing::info!(
        incomplete = et_misses.len(),
        unsound = et_only.len(),
        "ET alone vs konclude"
    );
    tracing::info!(
        incomplete = konclude_only.len(),
        unsound = coupled_only.len(),
        "coupled vs konclude"
    );

    // coupled-only — must be 0 for soundness. Emit one event per offending edge.
    for (a, b) in coupled_only.iter().take(40) {
        tracing::warn!(sub = %a, sup = %b, "coupled-only edge (konclude rejects)");
    }
    // konclude-only — edges BOTH shif and ET miss (genuine sroiq-vs-Konclude disputes).
    for (a, b) in konclude_only.iter().take(40) {
        tracing::info!(sub = %a, sup = %b, "konclude-only edge (both shif and ET miss)");
    }

    if coupled_only.is_empty() {
        tracing::info!(
            unsound = 0,
            "SOUND: coupled derives nothing Konclude rejects"
        );
        Ok(ExitCode::SUCCESS)
    } else {
        tracing::error!(
            unsound = coupled_only.len(),
            "UNSOUND: coupled has edges Konclude rejects"
        );
        Ok(ExitCode::FAILURE)
    }
}
