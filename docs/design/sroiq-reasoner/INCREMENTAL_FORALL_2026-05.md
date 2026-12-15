# Incremental ∀-propagation (persistent automaton tokens)

Status: **implemented + differential-green** (2026-05-31). Branch
`claude/incremental-forall`. Default OFF (`ForallMode::FullBfs`); opt-in via
`SROIQ_FORALL_MODE=incremental` / `with_forall_mode`. Flip pending the merge
micro-fixtures + sub-GALEN/oracle gate below.

## Results (measured)

Verdict-equivalent: `tests/forall_incremental.rs` asserts byte-identical
`ClassHierarchy` under `FullBfs` vs `Incremental` on alc-toy / existentials-toy
/ pizza-toy / **pizza** (full SROIQ), and the entire 459-test `sroiq-tableau`
suite + conformance pass under `SROIQ_FORALL_MODE=incremental`. The first
differential run caught the propagate-after-assert bug (the contrapositive
∀-recognition `Margherita ⊑ VegetarianPizza` clash was missed because the
token-asserted ∀-target atoms weren't routed through the matcher/rules) —
exactly the gate's purpose.

**GALEN (2748 concepts, OWL/XML), 10-core, release:**

| phase | `FullBfs` | `Incremental` |
|---|---|---|
| step 1 (per-concept SAT) | 162 s | **0.22 s (~700×)** |
| step 2 (subsumption) | — | 51 s (ET, 236 K probes vs 7.5 M matrix) |
| total classify | **DNF (>180 s)** | **58 s** (3251 direct / 27 971 closed edges) |

The ∀ re-walk *was* the step-1 wall; Incremental crushed it ~700×, so GALEN
**classifies for the first time** (was never-finishing). The residual 51 s is
ET step 2's 236 K sequential-ish probes — the next lever (further ET-frontier
parallelism / pseudo-model caching), not this one. Konclude does GALEN in
~1.06 s, so this is a milestone, not yet parity. GALEN-specific correctness
must still be confirmed via the HermiT/Konclude oracle (full-BFS can't
cross-check it — it doesn't finish).

## Problem

On hard-DL GALEN each `is_named_satisfiable` / `is_named_subsumed_by` probe
costs ~0.3–1 s. The dominant driver is the ∀-rule re-walk:

- `fire_universal` (rules.rs:1170) does a **complete BFS over the DFA-state ×
  ABox-node product graph** from a start node, with a **per-call** `visited`
  set, accumulating CDBJ deps along each path and asserting the ∀-target on
  every accepting state.
- `refire_universals_after_edge` (reasoner.rs:4619) is called on **every** edge
  addition (chokepoints reasoner.rs:3595 and :4516), **discards the new-edge
  endpoint** (`let _ = from;`), and re-runs `fire_universal` from **every** node
  carrying a relevant ∀-concept. ⇒ `O(edges × ∀-nodes × product-size)` per probe.

## Design — fully-trailed per-node automaton tokens

Replace the per-edge full re-walk with a single least-fixpoint over the product
graph. Each `(source_proof, dfa_id, state, node)` pair is touched once (plus
once per dependency-set growth).

**Token store** (Tableau-owned, parallel to `data_forall_history`; NOT in
`ProofGraph`, NOT in `GroundIndex`):

```
forall_tokens: FxMap<NodeId, IndexMap<TokenKey, DependencySet>>   // outer key = CANONICAL NodeId
forall_target: FxMap<ProofNodeId, Concept>                        // ∀-source proof → its target concept
TokenKey = (source_proof: ProofNodeId, dfa_id: Role /*eq.representative*/, state: StateId)
```

`source_proof` is the load-bearing discriminator: `∀R.A` and `∀R.B` on one node
share ONE Role-keyed DFA, so without it they alias. It also recovers the
source's init deps (`proof.deps_of`) and is what `Justification::AutomatonStep`
already threads.

**Seed step** — replaces `fire_universal` at the single-source firing sites
(try_fire_rule `Definition::Forall` @reasoner.rs:4239; unit-clause ∀ @1831/1849):
`seed_forall_token(on, role, target, src)` canonicalises `on`, guards on
`for_role`/`initial` (same as fire_universal:1179-1184), records
`forall_target[src]=target`, and `insert_or_grow_token(on, (src,dfa_id,initial),
deps_of(src))`. Seed sits at INITIAL and does not assert; `insert_or_grow_token`
then walks the node's current outgoing edges (the initial-BFS equivalent).

**Edge step** — replaces `refire_universals_after_edge` (now USING the endpoint):
`step_tokens_on_edge(R, u, v)`: for each token `((src,dfa_id,state), deps)` at
canonical `u`, `next = dfa.step(state, eq.rep(R))?`; assert into `v` via
`insert_or_grow_token(v, (src,dfa_id,next), deps ∪ edge_deps, edge_proof)`.

**`insert_or_grow_token(node, key, new_deps, producing_edge)`**:
- ABSENT → push `TokenAdded`, insert, `maybe_assert_accept`, then
  `step_token_frontier(node, key)` over the node's CURRENT outgoing edges.
- PRESENT → `merged = old ∪ new_deps`; if `merged == old`, **still call
  `maybe_assert_accept`** (no-op if the atom is live; re-asserts if a prior
  backjump removed it) then stop (fixpoint guard); else push `TokenDepsUpdated`,
  set merged, `maybe_assert_accept(merged)`, re-walk frontier.
- `maybe_assert_accept`: assert/clash iff accepting AND `state != initial`,
  reusing fire_universal:1203-1232 verbatim (Bottom → `record_clash`; else
  `assert_ground(target@node, deps, AutomatonStep{forall:src, edge})`).

`step_token_frontier` is **mandatory and unconditional** on every insert and
every deps-grow (verdict blocker: retro-propagation / token-absent-at-edge-time).

## Soundness / verdict-equivalence

- Union-over-paths deps are a **sound over-approximation** of full-BFS's
  union-of-firings deps. `assert_ground` is first-derivation-wins
  (engine.rs:183), so for ASSERTED atoms both schemes freeze the first
  derivation's deps identically; looser token deps only gate `record_clash`
  (explicit Bottom target, rules.rs:1204) and the implicit polarity clash inside
  `assert_ground` (engine.rs:254-265) — in both, a superset no-good ⇒ CDBJ
  retries branches it could have skipped (more work, never an unsound skip).
- `ClassHierarchy` output is a pure function of the consistency verdict set (no
  dep/proof provenance) ⇒ byte-identical hierarchy holds under sound-over-approx
  deps. **Precondition to confirm in code.**
- Termination: deps ⊆ {0..branch_count}, union monotone+idempotent ⇒ fixpoint in
  ≤ |branches| growth steps per token. Debug ceiling = product_size × branch_count.

## Backjump / trail / merge

- Two new `TrailEntry` variants modeled on `DataForallHistoryAdded`:
  `TokenAdded{node,key}` (undo via **`shift_remove`** — NOT `swap_remove`; the
  store is iterated, so order must be path-independent) and
  `TokenDepsUpdated{node,key,prev}` (undo restores `prev`). Fully trailed ⇒
  `backjump_to` and `reset_to_seed_state` restore them automatically.
- Token undo does NOT set `had_atom_removal` (tokens aren't premises).
- A node's `TokenAdded` is pushed strictly BEFORE the `AtomAdded` its acceptance
  produces (so reverse-order unwind removes the token before the slot is
  reclaimed). Assert this invariant.
- **Merge migration (must ship in increment 1, not deferred):** in
  `Tableau::merge` (engine.rs:619-784), `migrate_tokens(absorbed, surviving)` —
  translate ALL of absorbed's tokens (every DFA state, not just initial) onto
  surviving, dedup by `(source,dfa,state)`, **union** deps on collision, **rekey
  `source_proof`** off absorbed, and **trail each migration** (forwarding is
  restored on backjump, so migration can't be merely derived from it). Run
  before the survivor-edge re-walk that `propagate_atoms_added_since` triggers.

## Determinism

`forall_tokens` is `IndexMap` (insertion-ordered) + `shift_remove` undo ⇒
backjump+re-derive yields a byte-identical store to a fresh forward build. Never
iterate a `std::HashMap`. Output stays byte-identical across thread counts/reruns.

## Flag + cross-check (gate)

`ForallMode { FullBfs, Incremental, CrossCheck }` threaded as a **parameter**
through `SessionClassifier`/`ReasonerSession` (like `ClassifyAlgo` via
`with_algo`), env `SROIQ_FORALL_MODE` only as the `from_env` default — NOT a
`LazyLock` (verdict blocker: the differential must run both modes in ONE process).

- **CrossCheck**: after each saturation fixpoint, recompute the full-BFS
  asserted-target set + the **union over all full-BFS firings** of each
  accepting pair's path-deps, and `debug_assert` the incremental scheme produced
  the SAME pair set + clash kinds with `incremental_deps ⊇ that union` (strict
  bring-up mode first). Mirrors the `et_matches_matrix` self-cross-check.
- **Edge-coverage guard**: assert the SET of distinct `(canonical_role, from,
  to)` tuples seen by `step_tokens_on_edge` equals the set of `GroundAtom::Role`
  tuples inserted into `GroundIndex` since the last fixpoint — fails loudly if a
  future edge site bypasses both chokepoints.

## Gate before flipping default → Incremental (all green)

1. **Differential vs full-BFS** (et_matches_matrix mold): byte-identical
   `ClassHierarchy` under `ForallMode::FullBfs` vs `Incremental` on the
   conformance corpus **plus dedicated micro-fixtures per edge-injection path**
   (role-chain `R∘S⊑T` + `∀T.C`, inverse, reflexive self-loop, `ObjectHasSelf`,
   nominal-merge `SameIndividual`, universal-role `Role::Top`, deep ∀-fan) **plus
   a sub-GALEN fragment** small enough that full-BFS CrossCheck finishes. Full
   GALEN verdict-equivalence is gated on the HermiT/Konclude oracle + timing
   (full-BFS won't finish to cross-check directly).
2. **Determinism**: `classify_with_algo_and_threads` over {1,2,4,8} + axiom
   shuffle ⇒ byte-identical hierarchy.
3. **GALEN timing**: `time-classify --iters 5` on galen.owl.xml, FullBfs vs
   Incremental, reporting step-1 (per-concept SAT) and step-2 separately — the
   per-probe ∀ re-walk should drop materially.

## Phased rollout

1. `ForallMode` threading + token store + trail variants + algorithm + dispatch
   at the two chokepoints + seed sites, **default FullBfs** (dead path).
2. CrossCheck mode + saturation differential + edge-coverage guard; green on the
   merge-free corpus.
3. `migrate_tokens` + its differential; green on merge-triggering fixtures.
4. Micro-fixture corpus + sub-GALEN; wire into the CI matrix dimension; flip
   default to Incremental once the gate is byte-identical-green AND GALEN timing
   confirms the win.
