//! Micro-bench: how long does AlchReasoner::seeded take vs reset+probe?
//! Used to localise the bottleneck in classify pair-tests.

use std::sync::Arc;
use std::time::Instant;

use sroiq_io::ofn;
use sroiq_syntax::ConceptName;
use sroiq_tableau::ReasonerSession;
use sroiq_tableau::reasoner::{AlchReasoner, CompiledOntology};

fn main() {
    let path = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "/tmp/owl2bench/OWL2DL-1.ofn".to_string());
    let text = std::fs::read_to_string(&path).unwrap();
    let ont = ofn::parse(&text).unwrap();
    let compiled = Arc::new(CompiledOntology::compile(ont).unwrap());
    let n_concepts = compiled.clausifier_state.interner.concept_count();
    eprintln!("loaded {path} — {n_concepts} concepts");

    let t0 = Instant::now();
    let r0 = AlchReasoner::seeded(Arc::clone(&compiled));
    eprintln!("seed (cold):       {:>10.2?}", t0.elapsed());

    let t0 = Instant::now();
    let _ = AlchReasoner::seeded(Arc::clone(&compiled));
    eprintln!("seed (warm):       {:>10.2?}", t0.elapsed());

    let t0 = Instant::now();
    let _ = r0.clone();
    eprintln!("clone seeded:      {:>10.2?}", t0.elapsed());

    let mut reasoner = AlchReasoner::seeded(Arc::clone(&compiled));
    let n_concepts_u = n_concepts as u32;
    // Filter to "real" user-facing concepts the way SessionClassifier
    // does — skip the structural-transformer fresh names.
    let real: Vec<u32> = (0..n_concepts_u)
        .filter(|i| {
            compiled
                .clausifier_state
                .interner
                .is_public_concept(ConceptName::from_raw(*i))
        })
        .collect();
    eprintln!("real-concepts:  {}", real.len());

    let mut count = 0usize;
    let t0 = Instant::now();
    for &sub_i in &real {
        for &sup_i in &real {
            if sub_i == sup_i {
                continue;
            }
            reasoner.reset_to_seed_state();
            let _ = reasoner.probe_named_subsumed_by_reusable(
                ConceptName::from_raw(sub_i),
                ConceptName::from_raw(sup_i),
                None,
            );
            count += 1;
        }
    }
    let elapsed = t0.elapsed();
    eprintln!(
        "{count} reset+probe (real-named pairs, sequential): {:>10.2?} ({:.3?}/iter)",
        elapsed,
        elapsed / count as u32
    );

    // Now drive a cold-cache classify in a tight loop so a profiler can
    // sample the steady-state. Each iteration constructs a fresh
    // ReasonerSession (forcing the sub_cache / sat_cache to be empty).
    let n: usize = std::env::var("CLASSIFY_LOOP_N")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(30);
    let t0 = Instant::now();
    for _ in 0..n {
        let ontology = ofn::parse(&text).unwrap();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let _ = session.classify().unwrap();
    }
    let elapsed = t0.elapsed();
    eprintln!(
        "{n} cold classifies: {:>10.2?} ({:.2?}/classify)",
        elapsed,
        elapsed / n as u32
    );

    // Inspect the compiled state's growth axes — to see whether the
    // super-linear per-pair-test cost at scale is caused by ABox-side
    // growth (individual count, edges) rather than TBox-side
    // (concepts, clauses).
    eprintln!(
        "   compiled: concepts={} roles={} individuals={} clauses={}",
        compiled.clausifier_state.interner.concept_count(),
        compiled.clausifier_state.interner.role_count(),
        compiled.clausifier_state.interner.individual_count(),
        compiled.absorbed.len(),
    );
}
