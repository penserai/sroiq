# SHIF consequence-based classification — reproducing Konclude's GALEN speed

**Status:** design + scaffold (2026-06-01). The single highest-leverage reasoner
change: classify GALEN (and SHIF-shaped ontologies) by **forward consequence
saturation**, reading the hierarchy off the saturated structure, with the
tableau only for the nondeterministic residue — instead of ~263K backward
per-pair tableau probes.

## The evidence (why this is the win)

Konclude classifies GALEN in **106 ms** (`-v` log): preprocessing 21 ms,
**"precomputing" (saturation) 48 ms**, then *"Ontology has been sufficiently
SATURATED, extracting data for classification"* → **class classification 5 ms**.
It does **not** probe pairs; it saturates once and reads the hierarchy. Its
Readme names the mechanism: *"Representative completion graph caching."* This is
the published consequence-based / saturation-coupled-tableau architecture
(ELK for EL; Steigmiller/Liebig/Glimm for SHIF).

sroiq does the opposite: ~263K backward `A ⊓ ¬B` tableau saturations = **17.85 s
/ 6.8 GB**.

**Proof it reproduces in sroiq:** sroiq's *existing* EL completion
(`el.rs`, CR1–CR5), run on GALEN's EL subset (`CLASSIFY_RELAXED_EL`), classifies
GALEN in **357 ms / 204 MB**, recovering **3287 of 3294** subsumptions (99.8%).
The consequence engine is already here and already fast — it's just **gated off**
because GALEN is SHIF.

| GALEN | tableau (now) | EL consequence (relaxed) | Konclude |
|---|---|---|---|
| classify | 17.85 s | **0.357 s** | 0.106 s |
| peak RSS | 6.8 GB | **204 MB** | tens of MB |
| subsumptions | 3294 | 3287 (sound subset) | 3294 |

## Why GALEN is rejected from EL, and the exact gap

`profile::is_axiom_in_el` rejects GALEN on: `InverseObjectProperties`,
`FunctionalObjectProperty`, `InverseFunctionalObjectProperty` (and inverse roles
inside restrictions). EL already handles role **hierarchies, chains,
transitivity, domain/range**. So the gap to GALEN is precisely **inverse + functional**.

The 3287-vs-3294 gap (7 edges) is exactly the SHIF residue — the
`ExactlyPaired`/`MirrorImaged` cardinality + inverse/functional concepts. And
`branch_free_fraction = 0.985` confirms 98.5% of GALEN is deterministic
(consequence-derivable); only ~1.5% needs the tableau.

## Stage-1 result (2026-06-01): GALEN is 100% Horn-SHIF — NO residue

Measured (`galen_shif_fragment` test): **4735/4735 GALEN axioms (100%) are in
the Horn-SHIF consequence fragment, residue = 0.** GALEN has **no disjunction,
no general cardinality (`≤n`/`≥n`), no explicit `∀`** — the `MirrorImaged`/
`ExactlyPaired` concepts are **functional-role + ∃** definitions (in-fragment
via `F`), and the `∀`-like constraints are role **ranges** (in-fragment). So a
complete Horn-SHIF consequence saturation classifies **all** of GALEN with **no
tableau coupling at all** — pure saturation, fully sound, Konclude-class. The
residue/coupling machinery (below) is for *other* ontologies (genuine `⊔`/`≤n`),
not GALEN. This makes the build simpler: just EL completion + inverse +
functional rules; GALEN needs nothing else.

## Stage-2 result (2026-06-01): shif runs on GALEN — SOUND, 99.9% complete, 0.39s

`shif::classify` (the EL completion extended with the sound range/domain rules
+ the sound range-via-inverse rule, with `∃r⁻` existentials and functional
unification skipped soundly for now) now runs on GALEN. Gated against **Konclude**
(sound+complete oracle) by the `galen-shif-konclude` bin:

| GALEN | shif | Konclude |
|---|---|---|
| time | **0.389 s** | 0.53 s |
| closed subsumptions | 27 980 | 28 007 |
| **shif-only (unsound)** | **0** | — |
| konclude-only (shif incomplete) | 27 | — |

- **SOUND**: shif derives **zero** subsumptions Konclude rejects.
- **99.90% complete** (27 980 / 28 007); ~46× faster than the matrix's 17.85 s.
- The 27 missing are exactly the deferred residue: the `Intrinsically…` families,
  `Tibia`/`Femur`/`TricuspidValve` (`∃r⁻` inverse-in-existential), and
  `TibialTuberosity`/`MirrorImaged` (functional). These need the `∃r⁻` calculus
  (twin roles + sound backward existential propagation) and functional
  union-find — the genuinely hard Kazakov core, still to build.

**Oracle correction (important):** the first gate compared shif against sroiq's
own Enhanced-Traversal classifier and reported "2 unsound" edges. That was a
**flawed oracle**: `galen-oracle` shows sroiq-ET has **68 core gaps vs Konclude**
on GALEN — it MISSES real definitional subsumptions (e.g. `CapsuleOfKnee ⊑
SynovialJointCapsule`: all three conjuncts of `JointCapsule`'s definition hold,
so it is a valid EL entailment, which Konclude and shif both derive but ET does
not). So the "spurious" edges were shif being **more correct than ET**. The
authoritative gate is therefore Konclude (`galen-shif-konclude`), not ET. The
in-tree `galen_shif_vs_et_diagnostic` test is now informational only.

Surprising upshot: a 0.39 s EL-completion-based classifier is both ~46× faster
**and** strictly more complete than sroiq's production ET tableau on GALEN's
definitional subsumptions.

## Stage-3 result (2026-06-01): functional merge — konclude-only 27→10, still SOUND

The functional successor-label merge is implemented and gated against Konclude:

| GALEN | shif (before) | shif (functional merge) | Konclude |
|---|---|---|---|
| time | 0.39 s | **0.98 s** (was 3.9 s, optimised) | 0.37 s |
| closed subsumptions | 27 980 | **27 997** | 28 007 |
| shif-only (unsound) | 0 | **0** | — |
| konclude-only (incomplete) | 27 | **10** | — |

**Perf optimisation (2026-06-01):** the merge first regressed GALEN to 3.9 s
because the edge-add trigger re-scanned the full merged label on *every* `add_r`
(including no-op re-adds of an existing edge). Fixes: (a) only fire the trigger
when an edge was actually inserted (`any_inserted`); (b) gate the per-pop
S-growth trigger on a precomputed `cr4_funcrole[a]` bool (a concept can only fire
the merge if one of its CR4 axiom roles is beneath a functional super); (c) the
`|R(f,x)| ≥ 2` no-op guard; (d) drop the per-call `BTreeSet`/`clone`. Net **0.98 s**,
~18× faster than the matrix — back sub-second, soundness + the 10-edge residue
unchanged. (a) was the dominant win, profiled with macOS `sample`.

**Mechanism (the "Intrinsically X ⊑ X" family, 17 edges recovered).** `StatusAttribute`
is functional; `hasIntrinsicAbnormalityStatus`, `hasAbnormalityStatus` both
`⊑ StatusAttribute`; and GALEN has GCIs like `(BodyStructure ⊓
∃hasIntrinsicAbnormalityStatus.nonNormal) ⊑ ∃hasAbnormalityStatus.nonNormal`. The
two status successors are forced to be the SAME node (functional super-role), so
the intrinsic value (`abnormal`) transfers onto the general-status filler ⟹
`IntrinsicallyAbnormalBodyStructure ⊑ AbnormalBodyStructure`. Implemented as a
sound, terminating, fresh-node-free label merge (edge-add + S-growth triggers;
adds only to the subsumee's `S`). Inert when no functional roles → EL path
byte-identical (`et_matches_matrix` green).

**The remaining 10 — the genuinely hard inverse-functional + GCI fragment.**
`Tibia ⊑ {Plateau, TibialPlateau, NAMEDSolidBoneDivisions, …}`, `Femur ⊑
{BodySpace, Space}`, `TibialTuberosity ⊑ TibialInterCondylarEminence`,
`TricuspidValve ⊑ {ForamenOvale, NAMEDCVSBodyPart}`. These need the interaction of
GCIs with `∃isSpecificSolidDivisionOf.X` on the LHS, **functional**
`isSpecificSolidDivisionOf`, and its **inverse** `hasSpecificSolidDivision` — the
full Kazakov Horn-SHIQ inverse-functional calculus, not a simple `∃r⁻` rule. (A
hand model-theoretic derivation of `Tibia ⊑ TibialPlateau` does NOT close with the
role axioms alone, confirming the depth.)

**Caveat — not all 10 are confirmed entailed.** sroiq-ET (a sound tableau) derives
the Tibia/Femur edges (so those are genuinely entailed), but ET *also misses*
`TricuspidValve ⊑ ForamenOvale` (it is konclude-only for ET too). That edge is
disputed sroiq-ET-vs-Konclude; a third reasoner (HermiT, needs `openjdk@17`) is
required to confirm it is a real entailment and not a Konclude artifact before
chasing it (chasing a non-entailment would make shif UNSOUND).

**Two paths to close the residue:**
1. **Pure inverse-functional consequence calculus** (`∃r⁻` twin roles + functional
   inverse interplay) — research-grade, multi-session, keeps shif pure-saturation.
2. **Tableau coupling for the residue** (design stage 4) — route the handful of
   inverse-functional-dependent concepts to the proven tableau. Sound by
   construction (can only be incomplete if the taint under-approximates, never
   unsound); the architecture Konclude itself uses.

## Stage-4 finding (2026-06-01): coupling with ET is UNSOUND — shif is the soundest classifier

Attempted the tableau coupling `shif ∪ ET` (`galen-shif-coupled`). Measured vs Konclude:

| GALEN | incomplete (konclude-only) | unsound (vs Konclude) | time |
|---|---|---|---|
| shif alone | 10 | **0** | 3.9 s |
| ET alone | 3 | **2** | 18.6 s |
| coupled (shif ∪ ET) | 1 | **2** | 22.5 s |

**sroiq-ET is UNSOUND on GALEN** — it derives `InterCondylarFemoralNotch ⊑
ExactlyPairedBodyStructure` and `⊑ MirrorImagedBodyStructure`, which Konclude
REJECTS. shif derives neither (unsound = 0). So shif is the **soundest** of
sroiq's classifiers, and **coupling with ET is the wrong move**: the union
inherits ET's 2 false edges (sound-by-construction fails because the tableau
partner is itself unsound here).

Worse, `InterCondylarFemoralNotch ⊑ MirrorImagedBodyStructure` is the very edge
the prior pseudo-merge soundness fix (`ee4064e`) was written to *preserve* —
which means that "fix" likely entrenched a **sroiq-tableau unsoundness bug** on
the MirrorImaged/ExactlyPaired qualified-cardinality concepts (the 4-set pseudo
model can't represent cardinality; the tableau over-derives). This is a separate
bug to chase in the tableau path.

**The residue is a 3-way dispute, not a coupling target.** The remaining
disagreements — InterCondylar ×2 (shif+Konclude: no; sroiq-tableau: yes) and
`TricuspidValve ⊑ ForamenOvale` (only Konclude: yes) — need an independent third
reasoner (HermiT, `openjdk@17`) to settle ground truth. Until then: **shif
stands as the sound, 99.96%-complete (27 997/28 007), 0.98 s GALEN classifier** —
strictly sounder than sroiq's tableau and ~18× faster. Chasing the disputed
edges before confirming them would risk making shif unsound.

## Stage-5: HermiT adjudication (2026-06-01) — disputes resolved, shif confirmed sound

Ran HermiT (`openjdk@17` at `/opt/homebrew/opt/openjdk@17/bin`, `corpus/.hermit/`
`HermitDriver`) on GALEN as an independent third reasoner. HermiT agrees with
Konclude on **every** contested edge:

| edge | sroiq-ET | shif | Konclude | HermiT | ground truth |
|---|---|---|---|---|---|
| InterCondylarFemoralNotch ⊑ ExactlyPairedBodyStructure | yes | no | no | **no** | **FALSE** |
| InterCondylarFemoralNotch ⊑ MirrorImagedBodyStructure | yes | no | no | **no** | **FALSE** |
| TricuspidValve ⊑ ForamenOvale | no | no | yes | **yes** | **TRUE** |
| TricuspidValve ⊑ NAMEDCVSBodyPart | no | no | yes | **yes** | **TRUE** |
| (the other 8 residue edges: Tibia/Femur/TibialTuberosity) | yes | no | yes | **yes** | **TRUE** |

Conclusions, now backed by two independent sound+complete reasoners:
1. **shif is SOUND**; **sroiq-ET is UNSOUND** on the two `InterCondylar` edges
   (it derives subsumptions both Konclude and HermiT reject). The pseudo-merge
   fix `ee4064e` preserved `InterCondylar ⊑ MirrorImaged`, which is FALSE — that
   "fix" entrenched a tableau unsoundness bug (separate from shif, to chase in
   the SROIQ path).
2. **All 10 of shif's `konclude-only` residue edges are genuinely entailed**
   (Konclude + HermiT confirm). So `konclude-only = 0` is a fully sound target:
   building the `∃r⁻` inverse-functional calculus to close them cannot introduce
   unsoundness. The "don't chase blind" caveat is lifted.

Reproduce: `PATH=/opt/homebrew/opt/openjdk@17/bin:$PATH java -cp
"$(ls corpus/.hermit/*.jar|tr '\n' ':')corpus/.hermit" HermitDriver <galen.owl.xml>`.

## Stage-6: 100% Konclude parity (2026-06-01) — the ∃r⁻ calculus closes the residue

The inverse-functional back-edge merge (`fire_inverse_functional_edge`) closes the
last 10 edges. **shif now equals Konclude exactly on GALEN: 28 007 / 28 007 closed
subsumptions, shif-only = 0 (SOUND), konclude-only = 0 (COMPLETE), 0.98 s.**

**The mechanism** (e.g. `TricuspidValve ⊑ ForamenOvale`): `TricuspidValve ⊑
∃hasAlphaConnection.RightAtrium`; `hasAlphaConnection ≡ isAlphaConnectionOf⁻`, so
RightAtrium has an `isAlphaConnectionOf` back-edge to TricuspidValve;
`RightAtrium ⊑ ∃isAlphaConnectionOf.ForamenOvale` gives it a forward successor
ForamenOvale; `isAlphaConnectionOf` is **functional**, so the back-edge node
(TricuspidValve) and the forward successor (ForamenOvale) coincide ⟹ TricuspidValve
inherits ForamenOvale's label. The rule is DIRECTIONAL (only the back-edge node
inherits the forward successor's `S`, never the reverse — the
`inverse_functional_backedge_matches_matrix` fixture asserts `ForamenOvale ⋢ TV`).

**Why the matrix can't gate this:** sroiq's own tableau is INCOMPLETE on this
pattern (it does not derive `TricuspidValve ⊑ ForamenOvale`), so the rule is gated
against Konclude/HermiT (`galen-shif-konclude`), with the micro-fixture asserting
the HermiT-confirmed entailment directly rather than matrix-equality.

**Caveat (general completeness) — RESOLVED in Stage-7 below: no T3 needed.** The
rule fires on edge-add (T1/T2), copying the forward successor's `S` snapshot, and
does not re-fire on later S-growth of that successor. The original worry was that an
input where a functional successor's label grows *after* the back-edge is
established could be incomplete (a missing "T3" S-growth trigger). Stage-7 proves
that worry is unfounded: the snapshot also copies the successor itself
(`Z ∈ S(Z)`), recording `recipient ⊑ Z`, after which re-saturation replays all of
`Z`'s told axioms on the recipient and recovers every later growth. The snapshot
mechanism is already complete; no T3 trigger is required.

## Stage-7 result (2026-06-01): the snapshot+resaturation is COMPLETE — "T3" is unnecessary

The Stage-6 T3 caveat was over-conservative. The inverse-functional back-edge merge
needs **no** S-growth trigger; the edge-add snapshot is already general-SHIF complete.

**The completeness lemma.** `S(Z)` — the subsumer set of a named concept `Z` — is a
*position-independent* function of `Z`: it depends only on (a) `Z`'s told axioms
(CR1/CR2), and (b) the rules fired on `Z`'s **outgoing** edges. Every rule that writes
a label into a node keys on that node's *outgoing* edges plus global filler labels,
never on its incoming edges:
- CR1/CR2: the node's own told subsumers.
- CR4: the node owns the outgoing `role`-edge to the successor `Y`; `S(Y)` is global
  (successors are named concepts, so `S(Y)` is one shared set wherever `Y` is pointed at).
- functional-merge: lands on the **hub**, keyed on the hub's outgoing functional-role edges.
- inverse-functional T1/T2: the recipient owns the outgoing `inv_r` / `r` edge to the
  hub (`p ∈ r_inv[(inv_r,·)]` / `x ∈ r_inv[(r,·)]` both mean "owns an *outgoing* edge").
- range/domain: the predecessor's outgoing edge (plain range is rewritten to a told
  subsumption of the filler at normalization time).

No SHIF rule ever fabricates an R-edge (both merges call `add_s` only), so a node's
outgoing edge set is fixed by its told existentials closed under role-hierarchy /
chain / transitivity / reflexivity — all replayable.

**Why the snapshot is therefore complete.** When T1/T2 fire, they copy the *full*
`S(Z)` snapshot, which always includes `Z` itself, recording `recipient ⊑ Z` and
re-queuing `(recipient, Z)`. Re-saturation then replays `Z`'s told existentials via
CR3 onto the recipient, rebuilding the **identical** outgoing edges to the **same
global named successors**; every CR4 / functional-merge / inverse-functional rule
re-fires on the recipient exactly as on `Z`. By the lemma, the recipient derives all
of `S(Z)`-final, regardless of when (or whether) the snapshot was taken. The
predecessor-enumerating CR4 trigger (via `r_inv`) lands each label on the recipient
at the same logical moment it lands on `Z`. Snapshot timing is irrelevant.

**Evidence.** An 8-way adversarial fan-out (one agent per mechanism: CR4-growth,
nested inverse-functional, functional-merge growth, chain-derived recipient edge,
transitivity, super-role hierarchy, directionality, multi-hop cascade) failed to
construct a single counterexample. Seven mechanism-diverse "would-be gap" ontologies
are pinned as **green** regression tests (`replay_recovers_*` in `shif.rs`); each
asserts a genuinely-entailed subsumption that the no-T3 saturation derives. The
eighth attempt asserted `X ⊑ M` from a *forward-forward* functional merge
(`B ⊑ ∃s.X`, `B ⊑ ∃s.Z`, `s` functional) — which is **not** entailed (a co-successor
merge constrains `B`'s successor, not the named concepts `X`/`Z`); shif correctly
rejects it, and it is now a **soundness** guard
(`functional_merge_does_not_leak_to_co_forward_successor`). These tests guard the
property: any change that copies `S(Z) ∖ {Z}`, stops re-queuing the recipient, or
otherwise breaks the replay turns one of them red.

This is a pure-completeness result: zero reasoner code changed, so GALEN parity
(28 007 / 28 007, sound + complete, 0.98 s) is preserved by construction.

**Final GALEN scorecard (shif vs the alternatives):**

| | time | closed subs | unsound | incomplete |
|---|---|---|---|---|
| matrix (naive tableau) | ~17.85 s | — | — | — |
| sroiq-ET tableau | ~18 s | — | **2** (InterCondylar) | 3+ |
| **shif (consequence)** | **0.98 s** | **28 007** | **0** | **0** |
| Konclude | 0.4–1.2 s | 28 007 | 0 | 0 |

shif is ~18× faster than the matrix, **sound + complete (Konclude/HermiT parity)**,
and strictly sounder than sroiq's own tableau. Dispatched by default for
100%-in-fragment (GALEN-shaped) ontologies (`SROIQ_NO_SHIF` escape hatch). The
inverse-functional calculus is now proven complete for general Horn-SHIF inputs in
the fragment (Stage-7); broadening the *dispatch* to partially-in-fragment inputs
is the Stage-8 residue coupling below.

## Stage-8 result (2026-06-02): residue coupling — partial-SHIF at ~7× the tableau

The original design's stage 4 (taint + tableau coupling) is implemented as
`shif::classify_coupled`, for ontologies PARTIALLY in the fragment
(`0 < in_frag < total`) — which today fall ENTIRELY to the tableau.

**Mechanism (per-concept ⊥-module fast path).** Project the ontology onto its
in-fragment axioms and saturate with shif (sound everywhere; *complete* for any
concept whose ⊥-module is residue-free). For each concept, extract its
⊥-module: residue-free ⇒ shif's closed row is already complete (read directly);
otherwise the concept is **tainted** — recompute its complete subsumers with the
**matrix** tableau on that (small) module, memoised by the module's axiom set.
Overwrite only the tainted rows of shif's S-map; reduce once.

**Soundness + completeness (by construction).** The ⊥-module of `{c}` preserves
ALL of `c`'s subsumers and `c`'s (un)satisfiability (`Sig(c⊑D) ⊆ {c,D}`,
`Sig(c⊑⊥) = {c}` are covered by ⊥-locality), so matrix-on-module is
sound+complete for `c` — including residue-induced global inconsistency (which
forces the offending residue axioms into `c`'s module, hence taints `c`). Both
constituents are sound (shif by construction; matrix is the oracle), so the
union is sound.

**Latent bug found + fixed.** `el::classify` overflows the stack on residue
constructs it does not model (`ObjectHasSelf`, `⊔`) — never hit before because
residue ontologies route to the tableau, not shif. The coupling **must** feed
shif only its own fragment; the in-fragment projection both fixes this and is
the correct design.

**Gate (`shif-couple-gate`):** coupled vs the matrix IN-PROCESS for all 197
`owl2-tests` + toys (instant), spawning **Konclude** (sound+complete oracle)
ONLY on divergences to break ties — ~1 s vs ~10 min for 197 cold Konclude
spawns (x86_64 under Rosetta here). Result: **SOUND on all 189 loaded cases**
(coupled-only = 0), **EXACT on all 90 partial cases**. The lone divergence
(`reflexive-domain-clash`) is a *fully*-in-fragment case (= pure shif), a
pre-existing ABox-inconsistency gap where coupled still beats the matrix (matrix
finds 0 unsat; coupled derives `Building ⊑ ⊥`). Konclude is the right oracle,
**not** the matrix: the matrix is itself incomplete there (a reflexive role
forces `⊤ ⊑ Person`).

**Perf (`shif-couple-bench`, GALEN + an injected disjunction cluster):**

| | time | subsumptions |
|---|---|---|
| shif-alone (pristine GALEN, baseline) | 0.96 s | 3291 |
| **coupled** (GALEN + `⊔` residue) | **0.97 s** | 3294 (derives `Res1 ⊑ Res4`) |
| full tableau (today's partial-SHIF path) | ~18 s | — |

≈**18× faster** than falling to the tableau — i.e. shif-alone speed (the
coupling overhead is **8.9 ms**) — and it correctly derives the disjunction
entailment shif-alone cannot.

**Three optimizations took the overhead 1.63 s → 8.9 ms:**

1. *Taint scan (1.63 s → 0.6 ms).* The first cut spent 1.63 s in an O(N)
   per-concept `extract_module` loop just deciding which concepts need the
   tableau. Replaced with a **symbol co-occurrence union-find**: a concept is
   tainted iff it shares a connected component with a residue-axiom symbol.
   SOUND over-approximation (⊥-module extraction pulls only a *subset* of
   co-occurring axioms, so co-occurrence connectivity ⊇ ⊥-module membership;
   concepts in no residue component are provably untainted).
2. *Fewer matrix calls.* Profiling showed the real cost was the matrix runs: 4
   tiny per-concept modules took 3.27 s (~0.82 s each) and `par_iter` gave
   *zero* speedup. So group candidates by connected component and run **one
   union ⊥-module + one matrix per cluster** (a set-seeded ⊥-module preserves
   every member's subsumers — sound), parallelized across clusters.
3. *Module re-interning (~0.82 s → ~µs).* `classify_with_algo`'s per-call cost
   sizes to the ontology's **interner** (`concept_count`), not the module — so a
   3-axiom module carrying GALEN's 2748-concept interner still cost ~0.82 s.
   Re-intern each module into a FRESH minimal interner (only its own symbols;
   `Literal`/`DataRange`/datatype payloads are global/inline and cloned as-is),
   classify that, and map results back to original ids by IRI. The matrix cost
   is now **O(module), not O(total interner)** — which is what lets the coupling
   scale to large ontologies (otherwise every module classify is O(|interner|)).

## Stage-9 (2026-06-02): the module-size cap — and the flip to default

Broadening the gate to **GALEN + varied injected residue** (vs Konclude on the
full subsumption set) found a sharp failure mode, then fixed it.

**The blowup.** A disjunction wired to an *existing GALEN concept* (a densely
connected **hub**) produces a ⊥-module spanning ~most of GALEN. Running the
(nondeterministic) matrix tableau on that near-full-GALEN module — with the
disjunction's case split — consumed **83 GB** before being killed. The
coupling's whole premise is that residue ⊥-modules are *small*; a hub breaks
that. (Localized residue is fine: `classify_coupled` on GALEN there is just shif
+ a tiny re-interned module, ~0.2 GB.)

**The cap.** `classify_coupled_opt` now checks each residue cluster's ⊥-module
size — AFTER the cheap taint scan + extraction but BEFORE any shif/matrix work —
and **DECLINES** (returns `None`) if a module exceeds `max(256, total_axioms/4)`.
On decline the dispatch falls through to the standard classifier, so the
coupling is **never worse than today's "partial-SHIF → tableau"** path. The
`256` floor keeps the coupling unconditionally on for small ontologies (the
whole conformance corpus). Re-gated: the 83 GB hub shape now **declines in
1.4 ms** (no tableau, no OOM); the two localized shapes are **sound AND complete
vs Konclude on full GALEN** (28010/28010, 28008/28008) at shif speed (~0.97 s).

**Flip to default.** With the cap, partial-SHIF classification (`0 < in_frag <
total`) now routes to the coupling **by default** (both dispatch sites).
`SROIQ_NO_SHIF` (master) and `SROIQ_NO_SHIF_COUPLE` (coupling-only) opt out; the
`in_frag == total` GALEN path and the full-tableau path are untouched. No
regression: `sroiq-tableau` lib 492 passed, conformance green, owl2 gate sound
on all 189 (exact on all 90 partials). NB: like the EL/shif fast paths,
the coupling manages its own parallelism (rayon global pool), so
`classify_with_threads(n)` does not pin `n` for coupled ontologies.

**Honest scope.** The coupling is a big win for **localized** residue (most OBO
ontologies). For residue on a hub it declines to the tableau — which on a
genuinely hard input (GALEN + disjunction) can itself be very expensive; that is
a pre-existing tableau limitation (a reasoner-level resource cap is the separate
fix — Stage-10), not introduced by the coupling, and the cap ensures the
coupling never amplifies it.

## Stage-10 (2026-06-02): tableau memory guard — adversarially safe end-to-end

The coupling's module-size cap stops the coupling from *amplifying* a hard
input, but a genuinely adversarial ontology that reaches the tableau (e.g. via
`SROIQ_NO_SHIF`, or any non-fragment input) could still grow a single saturation
until it OOMs — the 83 GB hub blowup was one `run_to_saturation` building an
unbounded ABox. A **node-count guard** now bounds it: at the saturation loop's
periodic (1024-iteration) check, if the ABox's raw node count exceeds a limit
(`SROIQ_MAX_TABLEAU_NODES`, default 2,000,000) the sat check is **abandoned and
returns `Consistency::Unknown`**.

This is **sound**: `Unknown` concludes *no* subsumption (`Inconsistent` ⇒
`Subsumed`, everything else ⇒ not — `Unknown` never invents an edge; the ET
classify's `Unknown` arm continues the search without adding a subsumer), so a
resource-bounded probe degrades a classification to conservative/incomplete,
never wrong. It is **bounded** (peak memory per saturation ≤ limit × per-node
size; the matrix releases each probe's ABox, so peak ≈ concurrency × limit) and
**observable** (a `warn!` plus the `tableau_resource_halts()` counter — nonzero
⇒ some verdicts are conservative). With the default limit the guard is inert on
the whole test corpus (lib 493 / conformance green); a forced low limit trips it
and the verdict degrades to `Unknown` (`memory_guard_degrades_*` test). Net:
no input — adversarial or otherwise — can OOM the reasoner via tableau
saturation; hard ones bound out to `Unknown` instead.

## Stage-11 (2026-06-02): directed taint — couple EMBEDDED residue

Benchmarking the coupling on a real-world-shaped partial-SHIF ontology (GALEN +
disjunctive definitions attached at varied graph positions — the closest
feasible stand-in for FMA, which isn't fetchable/oracle-able here) exposed a
limitation in the Stage-9 implementation: the taint scan clustered candidates by
**co-occurrence component**, and a dense ontology is one component, so residue
attached to *any* concept lumped all 2748 GALEN concepts into one cluster → a
whole-GALEN union ⊥-module → the cap declined. Yet the **per-concept ⊥-modules
were tiny** (a degree-1 leaf: 3 axioms; the degree-140 hub: 11) — the coupling
*should* couple embedded residue. So as shipped it only accelerated
*disconnected* residue; residue embedded in the graph (the realistic case)
declined to the tableau.

**Fix — directed, per-concept taint.** The co-occurrence scan is kept only as a
cheap candidate over-approximation; a concept is *truly* tainted iff its OWN
⊥-module pulls a residue axiom (extracted per-candidate, in parallel). The
truly-tainted set is the residue's actual cone — small even in a dense ontology.
Their per-concept ⊥-modules are then UNIONED into ONE module (sound + complete:
the union ⊆ the ontology and ⊇ each `⊥-module({c})`, so the single matrix run is
sound and preserves every tainted concept's subsumers), re-interned, classified
once. The cap now applies to that union.

**Benchmark (GALEN + residue, vs Konclude):**

| residue placement | truly-tainted | union module | outcome |
|---|---|---|---|
| disconnected (fresh) | 1 | 3 | COUPLED — sound+complete, ~1.0s |
| **leaf** (degree 1) | 2 | 34 | **COUPLED** — sound+complete, ~1.2s *(was DECLINED)* |
| **hub** (degree 140) | 324 | > cap | **DECLINED in 0.13s** → tableau (residue cone too large) |

Embedded leaf residue now couples (the fix); the hub's residue affects 324
descendants (a large cone) so it declines fast to the tableau — correct and
cheap (the union cap catches "residue affects too much," with no per-concept
matrix blowup). owl2 gate unchanged: SOUND on all 189, exact on all 90 partials;
lib 493 / conformance green. So the coupling now accelerates residue that is
*locally modular* (small ⊥-cone), embedded or not — the realistic win — and
cleanly declines residue whose cone is large.

## Stage-12 (2026-06-02): matrix completeness fix + a ⊥-locality completeness guard

Two coupled findings, both rooted in `reflexive-domain-clash` (the gate's one
standing divergence).

**(1) Matrix tableau completeness fix.** The matrix missed reflexive→domain→
disjoint clashes: e.g. reflexive `knows` ⟹ every node has `knows(x,x)` ⟹ `⊤ ⊑
domain(knows) = Person`, so `Building` (disjoint from `Person`) is `⊑ ⊥`. The
*consistency* path got it (a declared individual is seeded by `seed_nominals`,
which injects reflexive self-loops), but the *classify* SAT-probe created its
fresh probe node WITHOUT the self-loop, so `domain⊑Person` never fired. Fix:
`create_probe_node` seeds reflexive self-loops on the probe root (the probe-side
analog of `seed_nominals`). Sound — reflexive `R` genuinely holds at every node,
so the added self-loop only surfaces *real* clashes (improves completeness,
never soundness). Now matrix AND ET derive `Building ⊑ ⊥`; the gate's divergence
on `reflexive-domain-clash` is resolved.

**(2) Coupling completeness guard.** Fixing the matrix UNMASKED a pre-existing
coupling hole (it had been hidden because the matrix was *equally* incomplete on
reflexive cases): the coupling is **incomplete on residue that escapes
⊥-locality** and so is never pulled into any ⊥-module —
  - `∀R.C` is **⊤-local** (`∀R.C` with `R` absent is vacuously ⊤), so a
    `C ⊑ ∀R.D` axiom is never pulled ⇒ a concept's ∀-derived subsumers (e.g.
    `Lover ⊑ Reflective` from `Lover ⊑ ∀loves.Reflective` + reflexive `loves`)
    are missed;
  - **role-only characteristic residue** (`Irreflexive`/`Asymmetric`/
    `DisjointObjectProperties`) anchors to no concept, so the per-concept scan
    taints nothing — yet it can cause GLOBAL inconsistency (reflexive +
    irreflexive on a role).
The fix is a **completeness guard**: the coupling's matrix sees only the union
module, so couple ONLY if every residue axiom is captured there (`residue ⊆
∪ tainted ⊥-modules`); otherwise DECLINE to the (now-complete) tableau. This
keeps the coupling SOUND + COMPLETE, just narrower — it accelerates residue
⊥-locality localises (disjunction, qualified cardinality) and defers ∀-/role-only
residue to the tableau. Gate after both fixes: **189/189 agree with the matrix,
90/90 partials exact, 0 divergences, 0 unsound**; lib 493 (+2 regression tests:
`matrix_derives_reflexive_domain_disjoint_unsat`,
`coupled_complete_on_forall_residue_via_decline`) / conformance green.

## The sound design

A new `shif` consequence classifier between EL and the SROIQ path:

1. **Extend EL completion** (the CR1–CR5 forward saturation over `S(A)` /
   `R(r,A)`) with:
   - **Inverse roles (I):** symmetric propagation — `Y ∈ R(r, X) ⟹ X ∈ R(r⁻, Y)`;
     treat `r⁻` as a first-class role in CR3/CR4 and the role-hierarchy closure.
   - **Functional roles (F):** when `r` is functional and `X` would gain two
     distinct `r`-successor *types*, unify them (union-find on successor types),
     re-running affected CR4 propagations.
2. **Gate** `shif::classify_supported`: accept EL + H + S + I + F **Horn**
   axioms; the **non-Horn residue** (`⊔` disjunction, `≤n`/`≥n` qualified
   cardinality, full negation) is what the saturation cannot settle
   deterministically.
3. **Couple the tableau for the residue only:** concepts whose subsumer set the
   saturation cannot prove complete (those *tainted* by a residue axiom — a
   sound over-approximation) are routed to the existing ET tableau, seeded with
   the saturation's subsumptions as told facts. Untainted concepts read their
   complete subsumer set straight from `S(·)` — **no probe**.

### Inverse roles: why naive fails, and the correct rule (stage 2)

The **naive** rule — `Y ∈ R(r,X) ⟹ X ∈ R(r⁻,Y)`, then CR4 fires `∃r⁻.A ⊑ B` — is
**UNSOUND**. In EL completion `R(r,X) ∋ Y` means "X's *canonical* model has an
r-successor of type Y"; it does **not** entail that every model of `Y` has an
r⁻-predecessor of type `X`. Propagating `B` onto `Y` from that back-edge invents
a constraint `Y` need not satisfy. Inverse roles break EL's tree-model property
— the reason ELK is EL-only.

The **sound** mechanism (Kazakov, *Consequence-Driven Reasoning for Horn-SHIQ*,
IJCAI-2009): inverse interaction propagates **universal (range-like) constraints
backward**, not existential successors. Concretely, the sound inverse rule fires
only when there is a `∀r⁻.B`-style constraint reachable: if `X` must have every
r-predecessor in `B` (e.g. from a range axiom `range(r⁻) ⊑ B`, i.e.
`⊤ ⊑ ∀r⁻.B` after internalisation) and `Y ∈ R(r,X)`, then `B ∈ S(Y)`. The
calculus tracks these `∀`-style constraints per concept and propagates them
along the *existing* edges — it never fabricates a back-edge as a fresh
successor. GALEN's inverse usage is exactly this range/∀-via-inverse shape, which
is why a correct Kazakov-style rule classifies it; the build is: add per-concept
`∀r.B` constraint sets, propagate them across `R(r,X)` edges (forward and along
inverses), and fire them into `S`.

This is the hard core. It is implemented incrementally, each sub-rule gated
byte-identical to the matrix on inverse micro-fixtures → corpus → GALEN; a naive
version that passes small fixtures but diverges on GALEN is the failure mode to
avoid (cf. the pseudo-merge episode).

### Soundness (non-negotiable — gated like everything else)

- Forward consequence rules are sound by construction (each derives a real
  entailment); the danger is **incompleteness** (a missed subsumption), which a
  classifier must not have. Therefore: **every step gated byte-identical to the
  matrix** (`shif_matches_matrix`, mirroring `et_matches_matrix`) on the corpus
  **and** GALEN (`galen` parity), and **OFF by default** until green.
- Taint over-approximation must never *under*-mark (that would drop a
  subsumption); when unsure, taint → tableau (slower, sound). The matrix gate
  catches any under-marking.
- Determinism: union-find with deterministic representative selection; `FxMap`/
  `BTreeSet` only.

## Projected payoff

GALEN ~**0.4 s / ~0.2 GB, sound** — Konclude-class, ~45× faster than today. Makes
the proof-reclaim / pseudo-merge / finalise micro-optimisations moot for this
fragment (the tableau barely runs).

## Staged build (each stage gated byte-identical to the matrix)

1. `shif.rs` scaffold + `classify_supported` gate + dispatch slot (EL → **SHIF**
   → SROIQ) + `shif_matches_matrix` test harness. ← this commit
2. Inverse-role consequence rules; gate green on inverse-only fixtures + corpus.
3. Functional-role unification; gate green on functional fixtures.
4. Residue taint analysis + tableau coupling; gate green on a mixed fixture.
5. GALEN: byte-identical to matrix/ET, measure time + memory + residue size.
6. Flip the dispatch to route SHIF ontologies here once GALEN parity holds.
