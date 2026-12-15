//! `galen-shif-konclude` — the CORRECT soundness/completeness gate for the
//! Horn-SHIF consequence classifier on GALEN.
//!
//! The in-tree `galen_shif_fragment` test compared `shif::classify` against
//! sroiq's own Enhanced-Traversal classifier — but ET has **68 core gaps vs
//! Konclude on GALEN** (see `galen-oracle`), so it is NOT a sound oracle: it
//! misses real definitional subsumptions (e.g. `CapsuleOfKnee ⊑
//! SynovialJointCapsule`) that both Konclude AND the EL-completion-based shif
//! correctly derive. This gate uses **Konclude** (sound + complete) as the
//! oracle instead.
//!
//! Both taxonomies are reduced to the canonical transitively-closed short-name
//! subsumption set (`ReasonerVerdict`), then diffed:
//!   - **shif-only** = shif ⊃ Konclude → genuine UNSOUNDNESS (must be 0)
//!   - **konclude-only** = Konclude ⊃ shif → shif INCOMPLETENESS (the `∃r⁻` +
//!     functional residue the saturation does not yet handle)
//!
//! Usage: `galen-shif-konclude [ontology.owl.xml]`

use std::process::ExitCode;
use std::time::Instant;

use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_conformance::corpus_path;
use sroiq_conformance::oracle::ReasonerVerdict;

fn main() -> ExitCode {
    sroiq_bench::logging::init();
    match run() {
        Ok(code) => code,
        Err(e) => {
            tracing::error!(error = %e, "galen-shif-konclude failed");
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

    // shif — the consequence classifier under test.
    let t0 = Instant::now();
    let shif_h = sroiq_tableau::shif::classify(&ontology).expect("valid Horn-SHIF input");
    let shif_secs = t0.elapsed().as_secs_f64();
    let shif_v = ReasonerVerdict::from_class_hierarchy("shif", &shif_h, &ontology);

    // Konclude — the sound + complete oracle.
    let konclude = KoncludeInvocation::detect(&corpus_path(""))
        .ok_or("Konclude not found (run corpus/scripts/download-konclude.sh)")?;
    let t1 = Instant::now();
    let konclude_facts = konclude
        .classify_facts(&path)
        .map_err(|e| format!("konclude classify: {e}"))?;
    let konclude_secs = t1.elapsed().as_secs_f64();
    let konclude_v = ReasonerVerdict::from_canonical_facts("konclude", &konclude_facts);

    let shif_only: Vec<_> = shif_v
        .subsumptions
        .difference(&konclude_v.subsumptions)
        .collect();
    let konclude_only: Vec<_> = konclude_v
        .subsumptions
        .difference(&shif_v.subsumptions)
        .collect();

    tracing::info!(
        ontology = %path.display(),
        shif_secs,
        shif_closed = shif_v.subsumptions.len(),
        konclude_secs,
        konclude_closed = konclude_v.subsumptions.len(),
        shif_only = shif_only.len(),
        konclude_only = konclude_only.len(),
        "GALEN shif (Horn-SHIF consequence) vs Konclude (sound+complete oracle)"
    );

    for (a, b) in shif_only.iter().take(60) {
        tracing::warn!(sub = %a, sup = %b, "shif-only edge (UNSOUND)");
    }
    for (a, b) in konclude_only.iter().take(80) {
        tracing::info!(sub = %a, sup = %b, "konclude-only edge (shif incomplete)");
    }

    if shif_only.is_empty() {
        tracing::info!(
            verdict = "sound",
            "shif derives no subsumption Konclude rejects"
        );
        Ok(ExitCode::SUCCESS)
    } else {
        tracing::error!(
            verdict = "unsound",
            shif_only = shif_only.len(),
            "shif derives subsumption(s) Konclude rejects"
        );
        Ok(ExitCode::FAILURE)
    }
}
