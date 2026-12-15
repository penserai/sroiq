# Enhanced Traversal classification — first results

Enhanced Traversal (ET; Baader/Hollunder/Nebel, *Empirical Analysis of
Optimization Techniques for Terminological Representation Systems*, 1994) is
the classic replacement for the O(N²) pairwise-subsumption matrix: insert each
concept into a growing taxonomy via **top-search / bottom-search**, probing only
the current frontier instead of every ordered `(sub, sup)` pair.

This is the milestone the mega-review (`docs/design/sroiq-reasoner/REVIEW_AND_EXPANSION_2026-05.md`)
flagged as the #1 scaling fix. It is wired as an **opt-in** algorithm; the
all-pairs matrix remains the shipping default until ET has earned trust across
the full corpus (see *Correctness* and *Why not default yet*).

## How it's wired

- `ClassifyAlgo { Matrix, EnhancedTraversal }` selects the step-2 algorithm.
- `classify_with_algo(&ontology, algo)` forces the full SROIQ engine (bypasses
  the EL/RL/QL fast paths) under a chosen algorithm — the differential-test and
  benchmark entry point.
- `SROIQ_CLASSIFY_ALGO=et` flips the normal `classify` path (for non-fast-path
  ontologies) without an API change.
- **Debug cross-check:** in debug builds, the ET path also runs the matrix and
  `debug_assert_eq!`s the two closed subsumption sets on *every* classification.
  This differential is the primary correctness mechanism gating ET's promotion.

## Correctness — ET produces the IDENTICAL hierarchy as the matrix

The contract is set-equality of the closed subsumption relation (and hence a
byte-identical `ClassHierarchy`). Verified on:

| Workload | Mechanism | Result |
|---|---|---|
| `alc-toy`, `existentials-toy`, `pizza-toy`, `pizza` (full SROIQ) | `tests/et_matches_matrix.rs` differential | identical ✓ |
| synthetic SNOMED-shape, 400 concepts, forced SROIQ | in-method `debug_assert_eq!(et, matrix)` | identical ✓ |
| synthetic SNOMED-shape, 2000 concepts, forced SROIQ | release run, edge-count + direct-subsumption equality | 10 182 / 1 999, identical ✓ |
| full `sroiq-tableau` + `sroiq-conformance` suites under `SROIQ_CLASSIFY_ALGO=et` | debug cross-check active on every SROIQ classify | green ✓ |

The corrected design (after an adversarial review found a naive per-search
accumulator unsound) takes the **final-skeleton closure through union-find
equivalence classes** as the sole source of truth — never per-search edge sets,
which drop edges when a sub is interned before a non-told super. Pruning is
3-valued-safe: descend on `Unknown`, prune only on a definitive `NotSubsumed`.

## Speed — the win, on the regime the matrix is worst at

Synthetic SNOMED-shape, **2000 concepts, forced through the full SROIQ engine**
(`SROIQ_FORCE_SROIQ=1`), release build, this dev box (10-core, macOS arm64):

| | Matrix (parallel, 10 workers) | Enhanced Traversal (sequential) |
|---|---|---|
| step-2 oracle probes | 3 998 000 | **40 725 (98× fewer)** |
| step-2 wall time | 246.6 s | **6.6 s (37× faster)** |
| total classify | 247.1 s | **7.0 s** |
| closed edges / direct subsumptions | 10 182 / 1 999 | 10 182 / 1 999 (identical) |

ET inserts in told-subsumption **topological order** (most-general first), which
keeps each concept's real parents already present at insertion so the
bottom-search candidate set stays tiny — the difference between ET being
sub-quadratic and degenerating to the all-reps O(N²) trap.

### Parallel frontier probes

The oracle probes *within* one concept's insertion are mutually independent and
read-only, so they're parallelized over the policy pool (insertions themselves
stay sequential — concept c+1 reads the skeleton c placed):

- **Bottom-search** is a flat scan of a frozen candidate set → a verbatim clone
  of the matrix's deterministic `par_iter().collect()` pattern (sub = m, sup = c).
- **Top-search** is a level-synchronized BFS wavefront: probe the whole frontier
  in parallel, then sequentially descend into children of Subsumed/Unknown and
  prune NotSubsumed subtrees. `visited` is marked on the main thread *before*
  dispatch, so workers never touch it and the DFS→BFS transform is
  result-equivalent.
- All skeleton mutation (union-find / parents / children / roots / splice /
  merge) stays sequential on the main thread, between the two parallel phases.

The design was produced by a judge-panel of independent designs and then
**adversarially verified across four lenses** (set-equality soundness,
determinism, concurrency safety, cancellation+perf) — all returned *sound*. Two
tests lock the contract: the corpus differential plus
`enhanced_traversal_is_deterministic_across_thread_counts`, which asserts the
hierarchy is **byte-identical for thread counts {1, 2, 4, 8, global}** and
set-equal to the matrix on a 160-concept multi-inheritance DAG.

Measured win (synthetic SNOMED-shape 2000, forced SROIQ, 10-core), identical
10 182 closed edges throughout:

| | matrix | ET sequential | ET parallel-frontier |
|---|---|---|---|
| step-2 wall | 246.6 s | 6.6 s | **3.2 s** |
| vs matrix | 1× | 37× | **77×** |

The frontier parallelism buys ~2× here, not 10×, and the doc is honest about
why: top-search wavefronts are usually narrow (most levels take the sequential
fast path), and cheap (told-resolved, ~160 µs) probes make rayon's per-batch
dispatch overhead visible. The large parallel lever is **wide bottom-search on
expensive-probe concepts** — exactly the GALEN root-concept shape.

## The honest GALEN finding — ET is NOT a silver bullet on hard DL

Real GALEN (2748 concepts, OWL/XML, inverses + functional + GCIs) is the
**opposite regime**, and it corrects a mega-review assumption:

- **Per-concept satisfiability (step 1), not the N² matrix, is GALEN's first
  wall.** Each named-concept SAT check costs ~0.3–1 s (no model caching /
  incomplete GCI absorption). Step 1 alone: **162 s on 10 parallel workers**
  (≈27 min sequential). 0 unsatisfiable.
- **Even with parallel frontier probes, ET does not rescue GALEN.** ET's
  bottom-search for a *general* concept probes `m ⊑ c` over a large candidate
  set, and for a general `c` most of those are false → a full non-told tableau
  test (~0.6 s each). Parallelizing the frontier cuts that by ~10×, but the
  absolute count × 0.6 s still dominates: ET step 2 did not reach its first
  256-concept checkpoint within ~66 s. So GALEN is per-probe-SAT-bound in BOTH
  step 1 and step 2 — an engine cost, not an algorithm-of-classification cost.
- Konclude classifies the same GALEN in ~1.06 s because of pseudo-model /
  completion-graph caching that makes each (un)satisfiability test near-free —
  the deep engine work sroiq still lacks (mega-review Phase 18+). That caching,
  NOT a better classification skeleton, is the GALEN prerequisite.

## Companion win — parallel step 1 (algorithm-independent)

Independently of ET, step 1 (the N per-concept SAT checks) is now fan-out
parallel over the policy pool, mirroring the matrix's rayon dispatch. It's
embarrassingly parallel, deterministic (output is a `BTreeSet`, byte-identical
across thread counts), and helps the **default** matrix path too. On GALEN it
turns a ~27 min sequential pass into 162 s (10 cores). The full 459-test
`sroiq-tableau` suite + conformance differential stay green under it.

## Why not default yet

1. On expensive-probe ontologies (GALEN/NCI) the parallel matrix still wins:
   ET's frontier parallelism (now implemented) gives a constant-factor speedup,
   but ET issues fewer *total* probes only by serializing the insertion order,
   so the matrix's full-N² fan-out keeps more cores busy when each probe is
   costly. The remaining lever is **auto-selecting by estimated per-probe cost**
   (cheap → ET; expensive → matrix), layered on the model-caching engine work.
2. The matrix is the differential ground truth; the debug cross-check must stay
   green across a wider corpus before flipping.
3. The synthetic SNOMED win is on an EL-shaped TBox *forced* through SROIQ. The
   organic EL path already routes such ontologies to the polynomial EL
   classifier; ET's real production target is genuine SROIQ ontologies whose
   step 2 is N²-bound with cheap probes — still to be sourced as a real corpus.

## Reproduce

```sh
cd sroiq
cargo build --release -p sroiq-bench --bin time-classify
cargo run --release -p sroiq-bench --bin gen-snomed-ofn -- --size 2000 --output /tmp/snomed-2k.ofn

# ET vs matrix, forced through the full SROIQ engine (cheap-probe regime):
RUST_LOG=sroiq::classify=debug SROIQ_FORCE_SROIQ=1 SROIQ_CLASSIFY_ALGO=et     ./target/release/time-classify /tmp/snomed-2k.ofn
RUST_LOG=sroiq::classify=debug SROIQ_FORCE_SROIQ=1 SROIQ_CLASSIFY_ALGO=matrix ./target/release/time-classify /tmp/snomed-2k.ofn

# GALEN (expensive-probe regime — per-concept SAT dominates; step-1 timing):
RUST_LOG=sroiq::classify=debug SROIQ_CLASSIFY_ALGO=et ./target/release/time-classify \
  corpus/.konclude/*/Tests/galen.owl.xml

# Correctness differential + cross-thread-count determinism (ET == matrix,
# byte-identical for threads {1,2,4,8,global}):
cargo test -p sroiq-conformance --test et_matches_matrix
```
