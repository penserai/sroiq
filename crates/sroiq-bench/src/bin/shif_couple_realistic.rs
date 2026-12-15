//! `shif-couple-realistic` — benchmark the residue coupling on GALEN + a
//! REALISTIC residue profile, as the closest feasible stand-in for a real
//! partial-SHIF ontology like FMA (which is neither fetchable nor oracle-able
//! on this machine — OBO's S3 download 403s and Konclude-under-Rosetta can't
//! oracle FMA-scale).
//!
//! Disjunctive definitions (`C ⊑ (F1 ⊔ F2)`, `F1 ⊑ S`, `F2 ⊑ S` ⟹ `C ⊑ S`,
//! genuinely needs the tableau's case split) are attached to GALEN concepts at
//! different graph positions, plus a disconnected fresh control:
//!   - `disconnected` — fresh concepts, no GALEN link (expected: localized).
//!   - `leaf`         — a minimum-degree GALEN concept.
//!   - `hub`          — the maximum-degree GALEN concept.
//!
//! For each, report (cheap, no reasoning) the residue taint structure
//! (`residue_taint_report`: per-cluster concept + ⊥-module axiom counts) and
//! whether the coupling COUPLES (small modules) or DECLINES (cap). For coupled
//! scenarios, time `classify_coupled` and validate vs Konclude on the full
//! subsumption set (coupled-only = unsound, konclude-only = incomplete), and
//! check the injected entailment `C ⊑ S` is derived.
//!
//! The central question this answers empirically: does the coupling's fast-path
//! apply to residue EMBEDDED in a dense real ontology, or only to peripheral /
//! disconnected residue?

use std::process::ExitCode;
use std::time::Instant;

use sroiq_bench::konclude::KoncludeInvocation;
use sroiq_conformance::corpus_path;
use sroiq_conformance::oracle::ReasonerVerdict;
use sroiq_syntax::{Axiom, Concept, ConceptName, FxMap, Ontology};
use sroiq_tableau::{Signature, extract_module};

fn main() -> ExitCode {
    sroiq_bench::logging::init();
    match run() {
        Ok(c) => c,
        Err(e) => {
            tracing::error!(error = %e, "shif-couple-realistic failed");
            ExitCode::FAILURE
        }
    }
}

/// Concept occurrence degree = number of axioms whose signature contains it.
fn concept_degrees(o: &Ontology) -> FxMap<ConceptName, usize> {
    let mut deg: FxMap<ConceptName, usize> = FxMap::default();
    for (_, ax) in o.axioms() {
        let mut sig = Signature::new();
        sig.extend_with_axiom(ax);
        for &c in &sig.concepts {
            *deg.entry(c).or_insert(0) += 1;
        }
    }
    deg
}

/// Attach a disjunctive definition `c ⊑ (F1 ⊔ F2)`, `F1 ⊑ S`, `F2 ⊑ S` (so
/// `c ⊑ S` is entailed, requiring the tableau's case split). Returns `S`.
fn inject_disjunction(o: &mut Ontology, c: ConceptName, tag: &str) -> ConceptName {
    let f1 = o.interner_mut().intern_concept(&format!("__rb_{tag}_F1"));
    let f2 = o.interner_mut().intern_concept(&format!("__rb_{tag}_F2"));
    let s = o.interner_mut().intern_concept(&format!("__rb_{tag}_S"));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(c),
        Concept::or([Concept::named(f1), Concept::named(f2)]),
    ));
    o.add_axiom(Axiom::SubClassOf(Concept::named(f1), Concept::named(s)));
    o.add_axiom(Axiom::SubClassOf(Concept::named(f2), Concept::named(s)));
    s
}

fn closed_entails(h: &sroiq_tableau::ClassHierarchy, sub: ConceptName, sup: ConceptName) -> bool {
    use std::collections::{BTreeMap, BTreeSet};
    let mut sup_map: BTreeMap<ConceptName, Vec<ConceptName>> = BTreeMap::new();
    for &(a, b) in &h.direct_subsumptions {
        sup_map.entry(a).or_default().push(b);
    }
    for class in &h.equivalence_classes {
        for &a in class {
            for &b in class {
                if a != b {
                    sup_map.entry(a).or_default().push(b);
                }
            }
        }
    }
    let mut seen: BTreeSet<ConceptName> = BTreeSet::new();
    let mut stack = vec![sub];
    while let Some(n) = stack.pop() {
        if n == sup {
            return true;
        }
        if !seen.insert(n) {
            continue;
        }
        if let Some(ss) = sup_map.get(&n) {
            stack.extend(ss.iter().copied());
        }
    }
    false
}

fn run() -> Result<ExitCode, String> {
    let galen_path = corpus_path(
        ".konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml",
    );
    let text = std::fs::read_to_string(&galen_path).map_err(|e| format!("read galen: {e}"))?;
    let base = sroiq_io::xml::parse_owlxml(&text).map_err(|e| format!("parse galen: {e:?}"))?;
    let base_axioms = base.axioms().count();
    let base_concepts = base.interner().concept_count();

    // Pick a minimum-degree (leaf) and maximum-degree (hub) GALEN concept.
    let deg = concept_degrees(&base);
    let mut by_deg: Vec<(ConceptName, usize)> = deg.iter().map(|(&c, &d)| (c, d)).collect();
    by_deg.sort_by_key(|&(c, d)| (d, c.as_u32()));
    let leaf = by_deg.first().map(|&(c, _)| c).ok_or("no concepts")?;
    let hub = by_deg.last().map(|&(c, _)| c).ok_or("no concepts")?;
    let leaf_deg = by_deg.first().map(|&(_, d)| d).unwrap_or(0);
    let hub_deg = by_deg.last().map(|&(_, d)| d).unwrap_or(0);
    tracing::info!(
        base_axioms, base_concepts,
        leaf = %base.interner().resolve_concept(leaf).unwrap_or("?"), leaf_deg,
        hub = %base.interner().resolve_concept(hub).unwrap_or("?"), hub_deg,
        "GALEN loaded; residue will attach to a leaf (min-degree) and the hub (max-degree)"
    );

    let konclude = KoncludeInvocation::detect(&corpus_path(""));

    // (label, builder returning (ontology, injected (sub, sup) entailments)).
    type ScenarioBuilder<'a> = Box<dyn Fn() -> (Ontology, Vec<(ConceptName, ConceptName)>) + 'a>;
    let scenarios: Vec<(&str, ScenarioBuilder<'_>)> = vec![
        (
            "disconnected",
            Box::new(|| {
                // Fresh cluster, NO GALEN link.
                let mut o = base.clone();
                let r1 = o.interner_mut().intern_concept("__rb_disc_C");
                let s = inject_disjunction(&mut o, r1, "disc");
                (o, vec![(r1, s)])
            }),
        ),
        (
            "leaf",
            Box::new(|| {
                let mut o = base.clone();
                let s = inject_disjunction(&mut o, leaf, "leaf");
                (o, vec![(leaf, s)])
            }),
        ),
        (
            "hub",
            Box::new(|| {
                let mut o = base.clone();
                let s = inject_disjunction(&mut o, hub, "hub");
                (o, vec![(hub, s)])
            }),
        ),
    ];

    let mut any_unsound = false;
    for (label, build) in &scenarios {
        let (o, entailments) = build();
        let (inf, tot) = sroiq_tableau::shif::shif_horn_fraction(&o);

        // Cheap structural diagnostic: residue taint clusters + module sizes.
        // Directed taint: per truly-tainted concept, its OWN ⊥-module size.
        let report = sroiq_tableau::shif::residue_taint_report(&o);
        let n_tainted = report.len();
        let max_module = report.iter().copied().max().unwrap_or(0);
        // Sanity: the injected concept's own ⊥-module size.
        let per_concept: Vec<usize> = entailments
            .iter()
            .map(|&(sub, _)| {
                extract_module(&o, Signature::new().with_concept(sub))
                    .axioms
                    .len()
            })
            .collect();
        tracing::info!(
            scenario = label, in_frag = inf, total = tot,
            truly_tainted_concepts = n_tainted,
            max_tainted_module_axioms = max_module,
            injected_concept_module_axioms = ?per_concept,
            "directed taint structure (per-concept ⊥-module ≤ cap ⇒ COUPLES; cap = max(256, total/4))"
        );

        // Does the coupling engage, or decline?
        let t0 = Instant::now();
        let coupled = sroiq_tableau::shif::classify_coupled_opt(&o).expect("valid coupled input");
        let coupled_secs = t0.elapsed().as_secs_f64();
        let Some(h) = coupled else {
            tracing::warn!(
                scenario = label,
                secs = coupled_secs,
                "coupling DECLINED (residue not localized — module exceeds cap) → would fall \
                 through to the tableau; no fast-path benefit here"
            );
            continue;
        };

        // Coupled: check the injected entailment + (if Konclude present) full soundness.
        let entail_ok = entailments
            .iter()
            .all(|&(sub, sup)| closed_entails(&h, sub, sup));
        let mut coupled_only = usize::MAX;
        let mut konclude_only = usize::MAX;
        if let Some(k) = &konclude {
            let ofn = sroiq_io::emit::emit(&o);
            let tmp = std::env::temp_dir().join(format!("galen-realistic-{label}.ofn"));
            std::fs::write(&tmp, ofn).map_err(|e| format!("write {label}: {e}"))?;
            match k.classify_facts(&tmp) {
                Ok(facts) => {
                    let cv = ReasonerVerdict::from_class_hierarchy("coupled", &h, &o);
                    let kv = ReasonerVerdict::from_canonical_facts("konclude", &facts);
                    coupled_only = cv.subsumptions.difference(&kv.subsumptions).count();
                    konclude_only = kv.subsumptions.difference(&cv.subsumptions).count();
                }
                Err(e) => tracing::warn!(scenario = label, error = %e, "konclude errored"),
            }
        }
        if coupled_only != usize::MAX && coupled_only > 0 {
            any_unsound = true;
        }
        tracing::info!(
            scenario = label,
            secs = coupled_secs,
            coupled_subsumptions = h.direct_subsumptions.len(),
            injected_entailment_derived = entail_ok,
            coupled_only_vs_konclude = coupled_only,
            konclude_only_vs_konclude = konclude_only,
            "COUPLED (localized residue) — coupled_only=0 ⇒ SOUND, konclude_only=0 ⇒ COMPLETE"
        );
    }

    if any_unsound {
        tracing::error!("✗ a coupled scenario was UNSOUND vs Konclude");
        Ok(ExitCode::FAILURE)
    } else {
        tracing::info!("✓ no coupled scenario was unsound vs Konclude");
        Ok(ExitCode::SUCCESS)
    }
}
