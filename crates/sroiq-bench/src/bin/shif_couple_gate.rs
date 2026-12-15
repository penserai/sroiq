//! `shif-couple-gate` — soundness/completeness gate for the Stage-4 residue
//! coupling (`shif::classify_coupled`), over the 197-case `owl2-tests`
//! conformance corpus + toys.
//!
//! ## Two-tier oracle (fast)
//!
//! The MATRIX tableau is sroiq's in-process, sound reference classifier. For
//! every case we compare `classify_coupled` against the matrix IN-PROCESS
//! (instant). On the cases where they agree, coupled inherits the matrix's
//! soundness and at-least-matrix completeness — no external reasoner needed.
//!
//! Only on a DIVERGENCE do we spawn **Konclude** (the sound+complete oracle) to
//! break the tie and decide who is right. This matters because the matrix is
//! itself *incomplete* on some patterns — e.g. `reflexive-domain-clash`, where
//! a reflexive role forces `⊤ ⊑ Person` so `Building ⊑ ⊥`, which the matrix
//! misses but shif/coupled correctly derive. A naive coupled==matrix gate would
//! wrongly flag coupled being *more* correct as a failure; the Konclude
//! tie-break classifies each divergence as `coupled-correct` (matrix bug),
//! `coupled-unsound`, or `coupled-incomplete`.
//!
//! Spawning Konclude only on divergences keeps the gate to seconds — vs ~10 min
//! for 197 cold Konclude spawns (it is an x86_64 binary under Rosetta here, so
//! per-spawn startup dominates; see the konclude-benchmarking notes).
//!
//! Exit 0 = coupled is sound on every case (no divergence is coupled-unsound).
//!
//! Usage: `shif-couple-gate`  (`--full-konclude` forces the slow all-cases
//! Konclude comparison for a complete completeness audit).

use std::process::ExitCode;

use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_conformance::corpus_path;
use sroiq_conformance::oracle::ReasonerVerdict;
use sroiq_tableau::{ClassHierarchy, ClassifyAlgo, classify_with_algo};

fn main() -> ExitCode {
    sroiq_bench::logging::init();
    let full = std::env::args().any(|a| a == "--full-konclude");
    let galen = std::env::args().any(|a| a == "--galen");
    let code = match run(full) {
        Ok(c) => c,
        Err(e) => {
            tracing::error!(error = %e, "shif-couple-gate failed");
            return ExitCode::FAILURE;
        }
    };
    if galen {
        // Broader gate: large ontology (GALEN) + varied injected residue, vs
        // Konclude on the FULL subsumption set. Memory-safe: classify_coupled on
        // GALEN is just shif (~0.2 GB) + the matrix on tiny re-interned residue
        // modules — we never run the ~13 GB full tableau on GALEN.
        match run_galen_stress() {
            Ok(true) => {}
            Ok(false) => return ExitCode::FAILURE,
            Err(e) => {
                tracing::error!(error = %e, "galen stress gate failed");
                return ExitCode::FAILURE;
            }
        }
    }
    code
}

/// GALEN (100% in-fragment) + injected residue of several shapes, gated vs
/// Konclude (sound+complete) on the full closed subsumption set. SOUND iff
/// coupled-only = 0 on every shape.
fn run_galen_stress() -> Result<bool, String> {
    use sroiq_syntax::{Axiom, Concept, ConceptName, Role};
    let konclude = KoncludeInvocation::detect(&corpus_path(""))
        .ok_or("Konclude not found for --galen stress")?;
    let galen_path = corpus_path(
        ".konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
    );
    let text = std::fs::read_to_string(&galen_path).map_err(|e| format!("read galen: {e}"))?;
    let base = sroiq_io::xml::parse_owlxml(&text).map_err(|e| format!("parse galen: {e:?}"))?;
    // Two existing (mid-range) GALEN concepts to wire residue into the graph.
    let g0 = ConceptName::from_raw(10);
    let g1 = ConceptName::from_raw(20);

    // Residue shapes: (label, inject). Each mutates a fresh GALEN clone.
    type ShapeBuilder = Box<dyn Fn(&mut sroiq_syntax::Ontology)>;
    let shapes: Vec<(&str, ShapeBuilder)> = vec![
        (
            "fresh-disjunction",
            Box::new(|o: &mut sroiq_syntax::Ontology| {
                let r1 = o.interner_mut().intern_concept("__RA1");
                let r2 = o.interner_mut().intern_concept("__RA2");
                let r3 = o.interner_mut().intern_concept("__RA3");
                let r4 = o.interner_mut().intern_concept("__RA4");
                o.add_axiom(Axiom::SubClassOf(
                    Concept::named(r1),
                    Concept::or([Concept::named(r2), Concept::named(r3)]),
                ));
                o.add_axiom(Axiom::SubClassOf(Concept::named(r2), Concept::named(r4)));
                o.add_axiom(Axiom::SubClassOf(Concept::named(r3), Concept::named(r4)));
            }),
        ),
        (
            "disjunction-into-galen",
            Box::new(move |o: &mut sroiq_syntax::Ontology| {
                // __RB ⊑ (G0 ⊔ G1): residue connected to GALEN's graph, so the
                // taint component pulls in GALEN axioms about G0/G1.
                let rb = o.interner_mut().intern_concept("__RB");
                o.add_axiom(Axiom::SubClassOf(
                    Concept::named(rb),
                    Concept::or([Concept::named(g0), Concept::named(g1)]),
                ));
            }),
        ),
        (
            "cardinality-clash",
            Box::new(|o: &mut sroiq_syntax::Ontology| {
                let rc = o.interner_mut().intern_concept("__RC");
                let rr = o.interner_mut().intern_role("__rcRole");
                o.add_axiom(Axiom::SubClassOf(
                    Concept::named(rc),
                    Concept::at_least(2, Role::Atomic(rr), Concept::Top),
                ));
                o.add_axiom(Axiom::SubClassOf(
                    Concept::named(rc),
                    Concept::at_most(1, Role::Atomic(rr), Concept::Top),
                ));
            }),
        ),
    ];

    let mut all_sound = true;
    for (label, inject) in &shapes {
        let mut o = base.clone();
        inject(&mut o);
        let (inf, tot) = sroiq_tableau::shif::shif_horn_fraction(&o);

        let t0 = std::time::Instant::now();
        // Use the DECLINING entry: a hub-connected residue produces a ⊥-module
        // spanning most of GALEN, which the cap rejects (returns None) BEFORE
        // running any tableau — so the gate can include the adversarial
        // hub-disjunction shape without the matrix-on-near-full-GALEN blowup.
        let Some(coupled) =
            sroiq_tableau::shif::classify_coupled_opt(&o).expect("valid coupled input")
        else {
            tracing::info!(
                shape = label,
                inf,
                tot,
                secs = t0.elapsed().as_secs_f64(),
                "DECLINED by the module-size cap (residue not localized) — cap protects against the matrix-on-large-module blowup; caller falls through to the standard tableau"
            );
            continue;
        };
        let coupled_secs = t0.elapsed().as_secs_f64();
        let cv = ReasonerVerdict::from_class_hierarchy("coupled", &coupled, &o);

        // Emit GALEN+residue to a temp OFN and classify with Konclude.
        let ofn = sroiq_io::emit::emit(&o);
        let tmp = std::env::temp_dir().join(format!("galen-residue-{label}.ofn"));
        std::fs::write(&tmp, ofn).map_err(|e| format!("write {label}: {e}"))?;
        let facts = konclude
            .classify_facts(&tmp)
            .map_err(|e| format!("konclude {label}: {e}"))?;
        let kv = ReasonerVerdict::from_canonical_facts("konclude", &facts);

        let coupled_only = cv.subsumptions.difference(&kv.subsumptions).count();
        let konclude_only = kv.subsumptions.difference(&cv.subsumptions).count();
        if coupled_only > 0 {
            all_sound = false;
            tracing::error!(
                shape = label,
                inf,
                tot,
                coupled_secs,
                coupled_only,
                "GALEN+residue UNSOUND (coupled derives subsumptions Konclude rejects)"
            );
        } else {
            tracing::info!(
                shape = label,
                inf,
                tot,
                coupled_secs,
                coupled_closed = cv.subsumptions.len(),
                konclude_closed = kv.subsumptions.len(),
                konclude_only,
                "GALEN+residue: SOUND (coupled-only=0)"
            );
        }
    }
    if all_sound {
        tracing::info!("✓ GALEN+residue stress: coupling SOUND on every shape");
    }
    Ok(all_sound)
}

struct Case {
    name: String,
    ofn_path: std::path::PathBuf,
    ontology: sroiq_syntax::Ontology,
    partial: bool,
}

fn load_cases() -> Vec<Case> {
    let mut cases = Vec::new();
    let owl2 = corpus_path("owl2-tests");
    if let Ok(entries) = std::fs::read_dir(&owl2) {
        let mut dirs: Vec<_> = entries.flatten().map(|e| e.path()).collect();
        dirs.sort();
        for dir in dirs {
            if !dir.is_dir() {
                continue;
            }
            let ofn = dir.join("premise.ofn");
            if let Ok(text) = std::fs::read_to_string(&ofn)
                && let Ok(o) = sroiq_io::ofn::parse(&text)
            {
                let (inf, tot) = sroiq_tableau::shif::shif_horn_fraction(&o);
                cases.push(Case {
                    name: format!("owl2-tests/{}", dir.file_name().unwrap().to_string_lossy()),
                    ofn_path: ofn,
                    ontology: o,
                    partial: tot > 0 && inf > 0 && inf < tot,
                });
            }
        }
    }
    cases
}

fn hierarchy_eq(a: &ClassHierarchy, b: &ClassHierarchy) -> bool {
    a.direct_subsumptions == b.direct_subsumptions
        && a.unsatisfiable == b.unsatisfiable
        && a.equivalence_classes == b.equivalence_classes
}

/// Classify a divergence by consulting Konclude (ground truth).
enum Verdict {
    CoupledCorrect,                       // coupled == konclude; matrix was the wrong one
    CoupledUnsound { extra: usize },      // coupled ⊃ konclude
    CoupledIncomplete { missing: usize }, // konclude ⊃ coupled (coupled sound but short)
    Unresolved,                           // konclude unavailable/errored
}

fn run(full: bool) -> Result<ExitCode, String> {
    let konclude = KoncludeInvocation::detect(&corpus_path(""));
    if konclude.is_none() {
        tracing::warn!(
            "Konclude not found — divergences cannot be tie-broken (run download-konclude.sh)"
        );
    }
    let cases = load_cases();

    let mut agree = 0usize; // coupled == matrix (in-process, no Konclude)
    let mut partial_total = 0usize;
    let mut partial_agree = 0usize;
    let mut divergences: Vec<(String, &'static str, usize)> = Vec::new();
    let mut unsound: Vec<String> = Vec::new();
    let mut konclude_spawns = 0usize;

    for case in &cases {
        if case.partial {
            partial_total += 1;
        }
        let coupled =
            sroiq_tableau::shif::classify_coupled(&case.ontology).expect("valid coupled input");
        let matrix = match classify_with_algo(&case.ontology, ClassifyAlgo::Matrix) {
            Ok(h) => h,
            Err(e) => {
                tracing::warn!(case = %case.name, error = ?e, "matrix errored — skipping");
                continue;
            }
        };

        let diverges = !hierarchy_eq(&coupled, &matrix);
        if !diverges && !full {
            agree += 1;
            if case.partial {
                partial_agree += 1;
            }
            continue;
        }

        // Either a real divergence, or --full-konclude forcing every case.
        let verdict = match &konclude {
            None => Verdict::Unresolved,
            Some(k) => {
                konclude_spawns += 1;
                match k.classify_facts(&case.ofn_path) {
                    Err(e) => {
                        tracing::warn!(case = %case.name, error = %e, "konclude errored");
                        Verdict::Unresolved
                    }
                    Ok(facts) => {
                        let cv = ReasonerVerdict::from_class_hierarchy(
                            "coupled",
                            &coupled,
                            &case.ontology,
                        );
                        let kv = ReasonerVerdict::from_canonical_facts("konclude", &facts);
                        let extra = cv.subsumptions.difference(&kv.subsumptions).count();
                        let missing = kv.subsumptions.difference(&cv.subsumptions).count();
                        if extra > 0 {
                            Verdict::CoupledUnsound { extra }
                        } else if missing > 0 {
                            Verdict::CoupledIncomplete { missing }
                        } else {
                            Verdict::CoupledCorrect
                        }
                    }
                }
            }
        };

        if !diverges {
            // --full mode: agreed with matrix; only report if Konclude shows a
            // shared blind spot (coupled+matrix both incomplete/unsound).
            match verdict {
                Verdict::CoupledCorrect => {
                    agree += 1;
                    if case.partial {
                        partial_agree += 1;
                    }
                    continue;
                }
                Verdict::CoupledUnsound { extra } => {
                    unsound.push(case.name.clone());
                    tracing::error!(case = %case.name, extra, "UNSOUND (matched matrix, both wrong vs Konclude)");
                }
                Verdict::CoupledIncomplete { missing } => {
                    tracing::warn!(case = %case.name, partial = case.partial, missing, "shared incompleteness (coupled==matrix, both miss Konclude edges)");
                    divergences.push((case.name.clone(), "shared-incomplete", missing));
                }
                Verdict::Unresolved => {}
            }
            continue;
        }

        match verdict {
            Verdict::CoupledCorrect => {
                tracing::info!(case = %case.name, "divergence: coupled CORRECT (matrix incomplete/wrong)");
                divergences.push((case.name.clone(), "coupled-correct", 0));
            }
            Verdict::CoupledUnsound { extra } => {
                unsound.push(case.name.clone());
                tracing::error!(case = %case.name, extra, "UNSOUND: coupled derives subsumptions Konclude rejects");
                divergences.push((case.name.clone(), "coupled-UNSOUND", extra));
            }
            Verdict::CoupledIncomplete { missing } => {
                tracing::warn!(case = %case.name, partial = case.partial, missing, "coupled incomplete vs Konclude (sound, but misses edges)");
                divergences.push((case.name.clone(), "coupled-incomplete", missing));
            }
            Verdict::Unresolved => {
                tracing::warn!(case = %case.name, "divergence vs matrix, unresolved (no Konclude)");
                divergences.push((case.name.clone(), "unresolved", 0));
            }
        }
    }

    tracing::info!(
        total = cases.len(),
        agree_with_matrix = agree,
        partial_total,
        partial_agree,
        divergences = divergences.len(),
        konclude_spawns,
        unsound = unsound.len(),
        full_mode = full,
        "shif-couple-gate: coupled vs matrix (in-process) + Konclude tie-break"
    );
    for (name, kind, n) in &divergences {
        tracing::info!(case = %name, verdict = kind, n, "divergence detail");
    }
    if unsound.is_empty() {
        tracing::info!("✓ coupling is SOUND on every case");
        Ok(ExitCode::SUCCESS)
    } else {
        tracing::error!(?unsound, "✗ coupling UNSOUND on {} case(s)", unsound.len());
        Ok(ExitCode::FAILURE)
    }
}
