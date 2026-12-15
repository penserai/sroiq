# GALEN correctness — sroiq (ET + incremental ∀) vs Konclude

- ontology: `corpus/.konclude/Konclude-v0.7.0-1138-OSX-x64-Clang-Static-Qt5.12.10/Tests/galen.owl.xml`
- sroiq direct subsumptions: 3340
- konclude direct subsumptions: 3276
- closed disputed (oracle): 5

## Divergence attribution (per direct edge, FullBfs vs Incremental probe)

- **incremental-∀ bugs (FullBfs ≠ Incremental): 0**
- sroiq-core gaps (FullBfs == Incremental, both ≠ Konclude): 68
- unresolved (name/probe error): 0

✓ No incremental-∀ bug: every divergence is FullBfs==Incremental — the incremental change is verdict-equivalent on GALEN; the gaps are sroiq core.

## sroiq-only direct edges (66)

  - AscorbicAcid ⊑ NAMEDVitamin
  - Atrophyic_HyperplasticGastritisGastritisProcess ⊑ AtrophyProcess
  - Atrophyic_HyperplasticGastritisGastritisProcess ⊑ Gastritis
  - BonyHead ⊑ SolidBodyStructure
  - BrachiocephalVein ⊑ MirrorImagedBodyStructure
  - BrachiocephalVein ⊑ NAMEDVein
  - BundleBranch ⊑ PurkinjeFibres
  - BundleOfHis ⊑ PurkinjeFibres
  - CapsuleOfKnee ⊑ FibrousMembrane
  - CapsuleOfKnee ⊑ IntrinsicallyNormalBodyStructure
  - ClostridiumOedematiens ⊑ Clostridium
  - ClostridiumWelchii ⊑ Clostridium
  - Cobalamin ⊑ NAMEDVitamin
  - Coccyx ⊑ SolidBodyStructure
  - ConductionFibres ⊑ Myocardium
  - Corpus ⊑ SolidBodyStructure
  - Cortex ⊑ SolidBodyStructure
  - Extremity ⊑ SolidBodyStructure
  - ExtremityBodyPart ⊑ SolidBodyStructure
  - GastricMucosalAtrophy ⊑ AtrophyOfMucosa
  - GastricMucosalHypertrophy ⊑ HypertrophyOfMucosa
  - Gland ⊑ SolidBodyStructure
  - GreatSaphenousVein ⊑ NAMEDVein
  - GreaterSaphenousVein ⊑ NAMEDVein
  - Haem ⊑ ComplexChemicals
  - Haemoglobin ⊑ ComplexChemicals
  - Hemopericardium ⊑ PericardialSpace
  - HemorrhageFromStomach ⊑ HemorrhageProcess
  - Hilum ⊑ SolidBodyStructure
  - Horn ⊑ SolidBodyStructure
  - InterCondylarFemoralNotch ⊑ MirrorImagedBodyStructure
  - Kidney ⊑ SolidBodyStructure
  - LesserSaphenousVein ⊑ NAMEDVein
  - Ligament ⊑ SolidBodyStructure
  - Liver ⊑ SolidBodyStructure
  - Lobe ⊑ SolidBodyStructure
  - Lung ⊑ SolidBodyStructure
  - Lymphnode ⊑ SolidBodyStructure
  - MajorPelvis ⊑ SolidBodyStructure
  - Medulla ⊑ SolidBodyStructure
  - Meniscus ⊑ SolidBodyStructure
  - MinorPelvis ⊑ SolidBodyStructure
  - Muscle ⊑ SolidBodyStructure
  - Myocardium ⊑ Muscle
  - NAMEDNervousSystemPart ⊑ SolidBodyStructure
  - NAMEDSensoryPart ⊑ SolidBodyStructure
  - Nerve ⊑ SolidBodyStructure
  - Pancreas ⊑ SolidBodyStructure
  - Papilla ⊑ SolidBodyStructure
  - Patella ⊑ SolidBodyStructure
  - PatellarJointSurface ⊑ SolidBodyStructure
  - PericardialSpace ⊑ BodySpace
  - PurkinjeFibres ⊑ CardiacMuscle
  - PurkinjeFibres ⊑ Myocardium
  - Pyridoxine ⊑ NAMEDVitamin
  - Ridge ⊑ SolidBodyStructure
  - Rim ⊑ SolidBodyStructure
  - Sacrum ⊑ SolidBodyStructure
  - SmallSaphenousVein ⊑ NAMEDVein
  - SolidBodyStructure ⊑ BodyStructure

## konclude-only direct edges (2)

  - CapsuleOfKnee ⊑ SynovialJointCapsule
  - TricuspidValve ⊑ ForamenOvale

---

## How to read this

1. **Incremental ∀-propagation is correct on GALEN** — every divergence is
   `FullBfs == Incremental` (0 attributed to the ∀-mode change).
2. **Synonym-equivalence gap: FIXED** (2026-05-31). ET's bottom-search excluded
   the direct parents from its candidate set, so a concept equivalent to a
   direct parent (`A ≡ B`, every synonym pair) was never probed as a subsumee
   and the equivalence was dropped. Fix: also probe the subsumers for the
   reverse direction (services.rs `compute_subsumption_et`). Recovered 23 closed
   edges (disputed 40 → 17; +86 direct subsumptions). Regression:
   `sroiq-tableau/tests/equivalent_named_classes.rs` (the debug ET↔matrix
   cross-check catches it) + `sroiq-conformance/tests/galen_synonym.rs` (manual,
   `#[ignore]`).
3. **MirrorImaged / Conduction gap: cut by completion-reuse** (2026-05-31).
   Wiring ET top-search to reuse each concept's branch-free completion across
   its frontier probes (`SROIQ_ET_COMPLETION_REUSE`, default on) cut disputed
   **17 → 5** (sroiq-only 70 → 66, konclude-only 9 → 2). Building `c`'s full
   deterministic completion BEFORE the `¬sup` probe yields an order-independent
   fixpoint that catches the cardinality-defined `ExactlyPaired` / `MirrorImaged`
   subsumptions (CapsuleOfKnee, HilumOfKidney, KneeJointCavity, MeniscusOfKneeJoint,
   RenalPapilla ⊑ MirrorImagedBodyStructure) and the `DisorderedMyocardialConduction`
   ones (Left/RightBundleBranchBlock) that the interleaved from-seed expansion
   order missed. The change is **monotone** — at the closure level reuse adds 12
   subsumptions and removes 0 (verified `sroiq-conformance/tests/galen_reuse_differential.rs`,
   manual `#[ignore]`); the apparent "lost" direct edges (LateralMeniscus,
   MedialMeniscus ⊑ MirrorImagedBodyStructure, Left/RightBundleBranchBlock ⊑
   Conduction) still hold in closure, they just became transitive once the new
   edges inserted `ExactlyPaired`/`MirrorImaged` intermediates. It is also a
   ~3× step-2 speedup (GALEN 48s → 16s) — same work-reuse, measured by-the-edge
   identical to from-seed on the complete-fragment corpus
   (`sroiq-conformance/tests/et_matches_matrix.rs`).
4. **Remaining 5 disputed**: a residual Solid-vs-Tubular body-structure split
   and two `konclude-only` edges (`CapsuleOfKnee ⊑ SynovialJointCapsule`,
   `TricuspidValve ⊑ ForamenOvale`) — a separate SROIQ core-completeness
   investigation.

## Regenerate

```sh
sroiq/corpus/scripts/download-konclude.sh        # if not already present
# default (completion-reuse on):
cargo run --release -p sroiq-bench --bin galen-oracle -- --output corpus/benchmarks/galen-correctness.md
# A/B the from-seed baseline: prefix with SROIQ_ET_COMPLETION_REUSE=0
```
