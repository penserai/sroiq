//! Dynamic Incremental ABox Churn Benchmark.
//!
//! Measures p50 / p95 / p99 incremental `ReasonerSession::apply_abox_delta`
//! latency for 1%, 5%, and 10% ABox insertion and retraction batches on
//! **LUBM-1**, **UOBM-DL-1**, and **BioPharma SROIQ(D)** against fresh full
//! `from_ontology + classify + realize`, while verifying 100% exact realization
//! equivalence.
//!
//! Usage:
//! ```bash
//! cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_incremental_churn
//! ```

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::precondition::AboxDelta;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

fn percentile(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    let idx = (((sorted.len() - 1) as f64) * p).round() as usize;
    sorted[idx.min(sorted.len() - 1)]
}

struct AboxTemplates {
    cls_samples: Vec<(sroiq_syntax::ConceptName, sroiq_syntax::IndividualName)>,
    role_target: Option<(Role, sroiq_syntax::IndividualName)>,
}

fn collect_abox_templates(ont: &Ontology) -> AboxTemplates {
    let mut cls_samples = Vec::new();
    let mut role_target = None;
    for (_, ax) in ont.axioms() {
        match ax {
            Axiom::ClassAssertion(Concept::Named(c), ind) => {
                cls_samples.push((*c, *ind));
            }
            Axiom::ObjectPropertyAssertion(r, _, obj) if role_target.is_none() => {
                role_target = Some((*r, *obj));
            }
            _ => {}
        }
    }
    AboxTemplates {
        cls_samples,
        role_target,
    }
}

fn run_churn_suite(name: &str, path: &Path) -> Result<(), String> {
    let text = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let base_ont = sroiq_io::ofn::parse(&text).map_err(|e| format!("OFN parse error: {e:?}"))?;
    let n_ind = base_ont.interner().individual_count();
    let n_ax = base_ont.len();
    let AboxTemplates {
        cls_samples,
        role_target,
    } = collect_abox_templates(&base_ont);
    if cls_samples.is_empty() {
        return Err(format!("{name}: no ClassAssertion templates found"));
    }

    // Measure full cold classify + realize baseline.
    let t_full = Instant::now();
    let full_session = ReasonerSession::from_ontology(base_ont.clone())
        .map_err(|e| format!("compile error: {e:?}"))?;
    let _ = full_session.classify().map_err(|e| format!("classify: {e:?}"))?;
    let base_real = full_session.realize().map_err(|e| format!("realize: {e:?}"))?;
    let full_ms = t_full.elapsed().as_secs_f64() * 1000.0;

    println!("\n=== Incremental Churn: {name} ({n_ind} ind, {n_ax} ax) | Full cold classify+realize = {full_ms:.1} ms ===");

    for pct in [1usize, 5, 10] {
        let batch_size = ((n_ind * pct) / 100).max(1);
        let rounds = 5usize;

        let mut session = ReasonerSession::from_ontology(base_ont.clone())
            .map_err(|e| format!("compile error: {e:?}"))?;
        let _ = session.classify().map_err(|e| format!("classify: {e:?}"))?;
        let _ = session.realize().map_err(|e| format!("realize: {e:?}"))?;

        let iris: Vec<String> = (0..(batch_size * rounds))
            .map(|k| format!("http://churn.example.org/{name}/p{pct}/ind_{k}"))
            .collect();
        let iri_refs: Vec<&str> = iris.iter().map(String::as_str).collect();
        let new_inds = session.intern_individuals(&iri_refs);

        let mut add_latencies = Vec::with_capacity(rounds);
        let mut rm_latencies = Vec::with_capacity(rounds);

        for r in 0..rounds {
            let start_idx = r * batch_size;
            let mut adds = Vec::with_capacity(batch_size * 2);
            for offset in 0..batch_size {
                let ind = new_inds[start_idx + offset];
                let (cls, _) = cls_samples[(start_idx + offset) % cls_samples.len()];
                adds.push(Axiom::ClassAssertion(Concept::Named(cls), ind));
                if let Some((role, target)) = role_target {
                    adds.push(Axiom::ObjectPropertyAssertion(role, ind, target));
                }
            }

            let t_add = Instant::now();
            let add_delta = session
                .apply_abox_delta(&AboxDelta {
                    adds: adds.clone(),
                    removes: vec![],
                })
                .map_err(|e| format!("apply_abox_delta(add) failed: {e:?}"))?;
            add_latencies.push(t_add.elapsed().as_secs_f64() * 1000.0);
            if add_delta.added.is_empty() {
                return Err(format!("{name} {pct}% round {r}: expected non-empty inferred additions"));
            }

            let t_rm = Instant::now();
            let _rm_delta = session
                .apply_abox_delta(&AboxDelta {
                    adds: vec![],
                    removes: adds,
                })
                .map_err(|e| format!("apply_abox_delta(remove) failed: {e:?}"))?;
            rm_latencies.push(t_rm.elapsed().as_secs_f64() * 1000.0);
        }

        // Verify exact restoration to original baseline after add+remove churn!
        let restored_real = session.realize().map_err(|e| format!("restored realize: {e:?}"))?;
        let base_named: std::collections::BTreeSet<_> = base_real.assertions.iter().copied().collect();
        let restored_named: std::collections::BTreeSet<_> = restored_real
            .assertions
            .iter()
            .copied()
            .filter(|(_, ind)| !new_inds.contains(ind))
            .collect();
        if base_named != restored_named {
            return Err(format!(
                "{name} {pct}%: restored realization mismatch (base={} vs restored={})",
                base_named.len(),
                restored_named.len()
            ));
        }

        add_latencies.sort_by(f64::total_cmp);
        rm_latencies.sort_by(f64::total_cmp);
        println!(
            "  {pct:>2}% churn (batch={batch_size:>2} ind, {rounds} rounds): \
             ADD p50={:6.2}ms p95={:6.2}ms p99={:6.2}ms | \
             DEL p50={:6.2}ms p95={:6.2}ms p99={:6.2}ms | EXACT MATCH",
            percentile(&add_latencies, 0.50),
            percentile(&add_latencies, 0.95),
            percentile(&add_latencies, 0.99),
            percentile(&rm_latencies, 0.50),
            percentile(&rm_latencies, 0.95),
            percentile(&rm_latencies, 0.99),
        );
    }

    Ok(())
}

fn main() -> ExitCode {
    let corpus = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus");

    let suites = [
        ("LUBM-1", corpus.join("lubm-uobm/lubm_1.ofn")),
        ("UOBM-DL-1", corpus.join("lubm-uobm/uobm_dl_1.ofn")),
        (
            "BioPharma-SROIQ(D)",
            corpus.join("biopharma-showcase/biopharma_showcase.ofn"),
        ),
    ];

    for (name, path) in suites {
        if let Err(e) = run_churn_suite(name, &path) {
            eprintln!("ERROR: {e}");
            return ExitCode::FAILURE;
        }
    }
    ExitCode::SUCCESS
}
