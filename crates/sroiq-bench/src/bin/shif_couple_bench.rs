//! `shif-couple-bench` — perf of the Stage-4 residue coupling on a large
//! PARTIAL-SHIF ontology: GALEN (100% in-fragment) + a small injected residue
//! cluster (a disjunction). The current dispatch would route this ENTIRELY to
//! the tableau (~18s); the coupling should serve GALEN's residue-free bulk via
//! shif (~1s) and hit the matrix only on the tiny residue module.
//!
//! Reports: shif-alone time (in-fragment projection), coupled time, and the
//! overhead (≈ per-concept ⊥-module extraction + matrix-on-module). If the
//! 28K-concept extraction dominates, that flags the taint-computation
//! optimization.
//!
//! Usage: `shif-couple-bench [galen.owl.xml]`

use std::process::ExitCode;
use std::time::Instant;

use sroiq_conformance::corpus_path;
use sroiq_syntax::{Axiom, Concept};

fn main() -> ExitCode {
    sroiq_bench::logging::init();
    match run() {
        Ok(c) => c,
        Err(e) => {
            tracing::error!(error = %e, "shif-couple-bench failed");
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
    let mut o = sroiq_io::xml::parse_owlxml(&text).map_err(|e| format!("parse: {e:?}"))?;

    let base_axioms = o.axioms().count();
    let base_concepts = o.interner().concept_count();

    // Baseline: pure shif on PRISTINE GALEN (100% in-fragment, no residue).
    // (Must measure here — `shif::classify` is only safe on in-fragment input;
    // feeding `el` residue constructs like `⊔`/`HasSelf` can diverge.)
    let t0 = Instant::now();
    let shif_h = sroiq_tableau::shif::classify(&o).expect("valid Horn-SHIF input");
    let shif_secs = t0.elapsed().as_secs_f64();

    // Inject a small, localized residue cluster (fresh concepts):
    //   Res1 ⊑ (Res2 ⊔ Res3); Res2 ⊑ Res4; Res3 ⊑ Res4   ⟹  Res1 ⊑ Res4
    // Genuinely needs the tableau's case split; its ⊥-module is just these 3
    // axioms, so only Res1..Res4 should be tainted.
    let r1 = o.interner_mut().intern_concept("__Res1");
    let r2 = o.interner_mut().intern_concept("__Res2");
    let r3 = o.interner_mut().intern_concept("__Res3");
    let r4 = o.interner_mut().intern_concept("__Res4");
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(r1),
        Concept::or([Concept::named(r2), Concept::named(r3)]),
    ));
    o.add_axiom(Axiom::SubClassOf(Concept::named(r2), Concept::named(r4)));
    o.add_axiom(Axiom::SubClassOf(Concept::named(r3), Concept::named(r4)));

    let (inf, tot) = sroiq_tableau::shif::shif_horn_fraction(&o);
    tracing::info!(
        ontology = %path.display(),
        base_axioms,
        base_concepts,
        in_frag = inf,
        total = tot,
        residue = tot - inf,
        "GALEN + injected disjunction residue (partial-SHIF)"
    );

    // The coupling on the now-partial ontology (projects to in-fragment
    // internally before saturating, so residue constructs never reach `el`).
    let t1 = Instant::now();
    let coupled_h = sroiq_tableau::shif::classify_coupled(&o).expect("valid coupled input");
    let coupled_secs = t1.elapsed().as_secs_f64();

    tracing::info!(
        shif_secs,
        shif_subsumptions = shif_h.direct_subsumptions.len(),
        coupled_secs,
        coupled_subsumptions = coupled_h.direct_subsumptions.len(),
        coupling_overhead_secs = coupled_secs - shif_secs,
        "timings: shif-alone vs coupled (overhead = taint scan + one matrix-on-module per residue cluster)"
    );

    // Sanity: the injected entailment Res1 ⊑ Res4 must show up in coupled
    // (it needs the tableau case split; shif alone cannot derive it).
    let res1_res4_coupled = closed_entails(&coupled_h, r1, r4);
    let res1_res4_shif = closed_entails(&shif_h, r1, r4);
    tracing::info!(
        coupled_derives_Res1_sub_Res4 = res1_res4_coupled,
        shif_alone_derives_Res1_sub_Res4 = res1_res4_shif,
        "injected disjunction entailment (coupled should = true, shif-alone = false)"
    );
    if !res1_res4_coupled {
        tracing::error!(
            "coupling FAILED to derive the injected disjunction entailment Res1 ⊑ Res4"
        );
        return Ok(ExitCode::FAILURE);
    }

    Ok(ExitCode::SUCCESS)
}

fn closed_entails(
    h: &sroiq_tableau::ClassHierarchy,
    sub: sroiq_syntax::ConceptName,
    sup: sroiq_syntax::ConceptName,
) -> bool {
    use std::collections::{BTreeMap, BTreeSet};
    let mut supers: BTreeMap<sroiq_syntax::ConceptName, Vec<sroiq_syntax::ConceptName>> =
        BTreeMap::new();
    for &(a, b) in &h.direct_subsumptions {
        supers.entry(a).or_default().push(b);
    }
    for class in &h.equivalence_classes {
        for &a in class {
            for &b in class {
                if a != b {
                    supers.entry(a).or_default().push(b);
                }
            }
        }
    }
    let mut seen: BTreeSet<sroiq_syntax::ConceptName> = BTreeSet::new();
    let mut stack = vec![sub];
    while let Some(n) = stack.pop() {
        if n == sup {
            return true;
        }
        if !seen.insert(n) {
            continue;
        }
        if let Some(ss) = supers.get(&n) {
            stack.extend(ss.iter().copied());
        }
    }
    false
}
