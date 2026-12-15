# Pseudo-model merging — a sound subsumption fast-path

**Status:** design + first implementation (2026-05-31). Off by default
(`SROIQ_PSEUDO_MERGE=1` to enable). Goal: close the GALEN order-of-magnitude
gap vs Konclude (24 s / ~9–13 GB → target tens-of-MB / ~1 s) by making the
*majority* of subsumption probes O(1) instead of a full tableau saturation.

## The problem this solves

Classification asks `A ⊑ B?` for many `(A,B)` pairs. sroiq answers each by a
full tableau saturation of `A ⊓ ¬B` (≈263 K saturations on GALEN). Most pairs
are **non**-subsumptions, and most of those are "obvious" — `A` and `B` live in
unrelated parts of the hierarchy. Re-deriving a fresh tableau model for each is
the wrong work (Konclude caches a compact model per concept and does a cheap
compatibility check instead).

## The technique (Haarslev & Möller model merging)

For each named concept `C` we cache a **root pseudo-model** `pm(C)`, extracted
once (during step-1 satisfiability testing, which we already run):

```
pm(C) = (M⁺, M⁻, M∃, M∀)
  M⁺ = named concepts asserted +positively at the root of a model of C
  M⁻ = named concepts asserted −negatively at the root
  M∃ = roles with an outgoing successor edge at the root
  M∀ = roles with an active ∀-restriction at the root
```

To decide `A ⊑ B` (i.e. is `A ⊓ ¬B` unsatisfiable?) we **merge** `pm(A)` with
`pm(¬B)`. The merge test is a **sound sufficient condition for satisfiability**:

```
merge(pm(A), pm(¬B)) == MERGABLE   ⟹   A ⊓ ¬B is satisfiable   ⟹   A ⋢ B   (skip tableau)
merge(...) == INCONCLUSIVE         ⟹   fall back to the full tableau probe
```

The asymmetry is the whole safety story: **MERGABLE may only be returned when
satisfiability is *guaranteed*.** A false MERGABLE silently breaks the reasoner
(a missed subsumption); a false INCONCLUSIVE only costs a tableau probe we'd
have run anyway. **Bias is always fail-closed: when unsure, INCONCLUSIVE.**

### Why we need `pm(¬B)`, not just `pm(B)`

`A ⊑ B` can hold purely because `¬B` is *inconsistent* with `A` (e.g. `B = ¬C`
and `A ⊓ C` clashes) — which saturating `A` alone never reveals, so "B absent
from A's model" is **unsound**. Merging against a model of `¬B` accounts for the
`¬B` side. We extract `pm(¬C)` in step 1 alongside `pm(C)` (an extra N sat
tests; step 1 is ~0.2 s, so cheap).

## The sound merge test for ALEHIF+ (GALEN's fragment)

`merge(m1, m2)` returns **MERGABLE** iff ALL hold; otherwise **INCONCLUSIVE**:

1. **No atomic clash.** `M⁺(m1) ∩ M⁻(m2) = ∅` and `M⁻(m1) ∩ M⁺(m2) = ∅`.
   (Else the merged root would carry `C` and `¬C`.)
2. **No ∃/∀ role interaction** (closed under the role hierarchy `⊑*`). There is
   no role `R` with `R ∈ M∃(mᵢ)` and `S ∈ M∀(mⱼ)` where `R ⊑* S` (i≠j). (Else
   the ∀ forces a concept onto the successor the ∃ introduced — a non-local
   clash we can't rule out locally.)
3. **No locality-breaking feature** in either model: any **inverse** role
   (∀R⁻ at a successor back-constrains the root), **functional**/number role
   touched by `M∃` on both sides (two successors must merge), **nominal**,
   **self-restriction**, or **datatype** constraint ⟹ INCONCLUSIVE.

When 1–3 hold, the disjoint union of the two rooted structures (both label sets
on one root; the ∃-successor subtrees kept separate) is a model of `A ⊓ ¬B` —
**sound**. Conditions 2–3 are deliberately coarse; they can be tightened later
with measurement, never loosened without a soundness proof.

## Soundness gates (non-negotiable)

- **Debug cross-check:** every MERGABLE verdict is re-checked against a real
  tableau probe under `debug_assertions`; `debug_assert_eq!(merge_says_not_subsumed, tableau_verdict)`.
- **Matrix-equality differential:** with merging ON, the corpus classification
  must be byte-identical to the matrix (`et_matches_matrix`-style test).
- **galen-oracle parity:** GALEN closed-subsumption set unchanged vs merging OFF
  (and vs Konclude) before the flag is ever flipped to default.
- **Unit tests** of the merge test itself on hand-verified pseudo-models
  (atomic clash, ∃/∀ interaction, inverse/functional fallback).

## Explainability is preserved (design invariant)

The fast-path can **only ever conclude a non-subsumption** (`A ⋢ B`) — it is
mathematically incapable of concluding `A ⊑ B`. Therefore **every real
subsumption falls through to the full tableau and builds its proof DAG**, and
the `explain_*` APIs (which run their own on-demand probe) are untouched. The
only verdict merging skips a proof for is a non-entailment, which has no
positive justification anyway — and the merged pseudo-model is itself a
counterexample witness. A gate test asserts `explain_named_subsumption` still
yields a proof with merging on.

## Integration

- `PseudoModel` cache: `Arc<DashMap<ConceptName, PseudoModel>>` on
  `ReasonerSession`, plus the `¬C` models, populated in step 1.
- Fast-path: in `subsumed_with_cancel_opt`, after told/disjoint short-circuits,
  before the tableau probe: `if pseudo_merge && merge(pm[sub], pm[¬sup]) == MERGABLE { return NotSubsumed }`.
- Verdict is value-deterministic → safe to populate `sub_cache`.
- Flag: `SROIQ_PSEUDO_MERGE` (mirrors `SROIQ_ET_COMPLETION_REUSE`); off by
  default until the gates are green on GALEN.

## Rollout

1. ✅ `PseudoModel` + the sound merge test, unit-tested (9 tests).
2. ✅ Extraction (`AlchReasoner::probe_pseudo_model` / `extract_pseudo_model`) +
   lazy per-concept cache on `ReasonerSession` (`pm(C)` and `pm(¬C)`).
3. ✅ Gated fast-path in `subsumed_with_cancel_opt` (`try_pseudo_merge`) +
   per-hit debug cross-check + the `pseudo_merge_matches_matrix` corpus
   differential (merge-ON byte-identical to the matrix under both ∀ modes;
   242 hits, 0 unsound).
4. ✅ GALEN measured (below).
5. Flip default only when the time side is positive (see below) — stays OFF
   (`SROIQ_PSEUDO_MERGE`) for now.

## ⚠️ Soundness correction (2026-06-01) — the speedup was unsound

The "precise gates" that showed 22 s → 11.8 s were **unsound**. Relaxing the
functional fallback to gate 3 (refuse only when both `∃` edges share a
functional super-role) lets a false `Mergable` through on **cardinality-defined**
concepts: GALEN's `MirrorImagedBodyStructure` (an `ExactlyPaired` cardinality
class). Wiring merge into top-search exposed it — `InterCondylarFemoralNotch ⊑
MirrorImagedBodyStructure` was **dropped** (3294 → 3293). The 4-set pseudo-model
cannot represent number restrictions, so it can't see that clash; the
bottom-search probe set merely never hit the buggy pair (the byte-identical
result was luck, not soundness).

**Fix:** any functional / inverse-functional role used existentially marks the
model `unmergeable` (restored in `extract_pseudo_model`). With it, merge is
byte-identical merge-on vs merge-off everywhere, including top-search
(`galen_pseudo_merge_parity`). But because GALEN is functional-heavy, the sound
merge's hit rate collapses (99.7% → 22%) and it becomes a **net loss**:

| GALEN config | total | sound |
|---|---|---|
| merge OFF (completion-reuse only) | **17.85 s** | ✓ |
| sound merge ON (bottom-search) | 19.8 s | ✓ |
| "fast" relaxed gate | 6.7 s | ✗ drops a real subsumption |

**Conclusion:** the simple 4-set pseudo-model merge does **not** soundly speed up
GALEN — the win needs the Haarslev–Möller **SHN extension** (track `≤n`/`≥n`/
functional per role in the pseudo-model) so cardinality concepts can merge
soundly. Until then the feature stays OFF by default and is a net loss when on.
The real sound GALEN wins this session were compile (4.3→0.87 s) and finalise
(1.75 s→1.8 ms): **22 s → 17.85 s, byte-identical.**

## Measured (historical — the relaxed-gate numbers below are UNSOUND, see above)

GALEN, ET + Incremental ∀, merge the only variable. Two gate precisions:

| | merge OFF | conservative gate | **precise gate (shipped)** |
|---|---|---|---|
| classify | 22.0 s | 22.7 s | **11.8 s** |
| step-2 | 14.8 s | 16.2 s | **4.6 s** |
| peak RSS | 12.71 GB | 6.8 GB | 9.37 GB |
| direct / closed | 3294 / 28006 | 3294 / 28006 | **3294 / 28006** |
| hit fraction (fast-path-reached) | — | 30.9% | **99.7%** (62 526 / 172) |

All three rows are **byte-identical** (sound). The **precise gate** is the win:
**~1.9× total / ~3.2× step-2 faster**, 99.7% of fast-path probes merged.

### Why the precise gate, and why it's sound

The conservative first cut left the time win on the table: gate 2 treated *any*
∃/∀ across the two models as interaction (`|_,_| true`) and gate 0 marked any
inverse/functional role `unmergeable`. GALEN is inverse + functional + ∃/∀
heavy, so almost everything fell back → memory win only.

The shipped gate is precise and still sound:
- **Gate 2** uses the **real role-hierarchy closure** (`rbox.closure.is_super`):
  `∃R`/`∀S` only interact when `R ⊑* S`, so independent roles merge.
- **Gate 3** is a precise functional check: fall back only when both models
  have `∃` edges sharing a **functional super-role** (the successors would have
  to merge); other functional roles are fine.
- **Inverse roles are kept in the model**, not blanket-refused. This is sound
  because the pseudo-model is read **after full saturation**: any `∀R⁻`
  constraint a successor back-propagates onto the root is already in the root's
  label, and gate 2 handles the cross-model forward `∃R`/`∀R` case. The
  cross-session GALEN parity test (`galen_pseudo_merge_parity`, byte-identical
  on inverse-heavy GALEN) is the empirical proof.

Composes with proof-DAG reclamation (PR #84, 13.1→8.85 GB) for a combined
memory cut on top of the time win.
