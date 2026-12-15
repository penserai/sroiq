# High-Scale Materialization & Incremental Reasoning Roadmap

This document defines the four-phase engineering, formal-verification, and benchmarking roadmap for scaling `sroiq` from a complete, machine-verified OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) reasoner into a unified high-throughput engine that combines **100% OWL 2 DL completeness** with **dense-graph incremental maintenance, compact columnar in-memory storage (≤ 100 B/triple), and stratified Datalog / SHACL / SPARQL 1.1**.

---

## 1. Architectural Motivation

Knowledge-graph reasoning engines historically split into two incompatible categories:

1. **In-memory rule-materialization engines**: achieve high throughput, compact RAM density (~100 B/triple), and sub-millisecond incremental updates via Forward-Backward-Forward (FBF) / Delete-and-Rederive (DRed), but are restricted to OWL 2 RL, RDFS, or Datalog. They cannot reason completely over full OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) constructs such as existential restrictions on the right-hand side (`A ⊑ ∃R.B`), disjunction (`A ⊑ B ⊔ C`), qualified cardinality restrictions (`≥n R.C`, `≤n R.C`), or general TBox satisfiability.
2. **Complete DL tableau reasoners**: decide full OWL 2 DL, but typically lack true $O(|\Delta|)$ incremental retraction on dense hub-connected ABoxes, are memory-bound at tens of millions of triples, and lack machine-checked soundness proofs or byte-deterministic execution.

### Current Strengths vs. Target Gaps

| Dimension | `sroiq` Baseline | Target Architecture |
| :--- | :--- | :--- |
| **Full OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$)** | **100% complete** (hybrid Horn-$\mathcal{SHIF}$ + hypertableau + finite-model refutation) | Preserved with seamless escalation from RL/Datalog |
| **Machine-Verified Proofs** | **Lean 4 `v4.36.0`** (44 theorems, 0 `sorry`, 0 custom axioms — incl. `FbfSoundness.lean`) | Extended with columnar/stratified-Datalog proofs (Phase 4) |
| **Byte-Deterministic Execution** | **100× verified** (seedless `FxMap`/`BTreeSet`) | Preserved across parallel FBF shards & columnar indexes |
| **Sparse / Modular DL Incremental ABox** | **Sub-ms** Three-Tier Incremental ABox (Tier 0 FBF + Tiers 1–2 Isolation) | Preserved for non-RL $\mathcal{SROIQ}(\mathcal{D})$ ontologies |
| **Dense / Hub Graph Incremental ABox (DRed/FBF)** | **Phase 1 Completed**: True semi-naive + backward-pruned FBF in `O(|Δ_affected|)` | **Phase 2**: Deterministic parallel Rayon FBF shards |
| **10M–100M+ Triple RAM Density** | ~1–2 KiB/triple AST + `IndexMap` | **Phase 2**: Packed `u32` columnar / CSR store (**≤ 96 B/triple**) |
| **Unified Datalog + SHACL + Parallel SPARQL 1.1** | Core SPARQL-OWL + WCOJ `RoleQueryIndex` | **Phase 3**: Stratified Datalog/SWRL (NAF, aggregates, built-ins) + incremental SHACL + parallel WCOJ |

---

## 2. Baseline Bottlenecks Audited in `sroiq`

Direct inspection of `crates/sroiq-tableau/src/rl.rs` and `crates/sroiq-tableau/src/services.rs` identified four bottlenecks limiting large-scale RL throughput and incremental density:

1. **Full-table fixpoint rescans in `rl.rs`**: `SaturationState` lacked delta queues (`pending_class`, `pending_role`); each fixpoint round re-scanned `class_stable` and `role_stable` and duplicated `class_by_class` alongside `class_stable`.
2. **No incremental maintenance on `RlProgram`**: Every `ReasonerSession::apply_abox_delta` discarded `self.rl_program = Arc::new(OnceLock::new())`. Whenever an edit touched a central hub or a connected component covering ≥50% of the ABox (or an ontology containing `ObjectHasValue` nominals or a clash), localized component isolation fell back to `realize_via_overlay` ($O(N + |\text{overlay}|)$ full ontology rebuild + cold saturation).
3. **Incomplete W3C OWL 2 RL rule coverage**: `rl.rs` omitted high-frequency enterprise and benchmark rules — notably **`prp-spo2`** (property chains $R_1 \circ \dots \circ R_k \sqsubseteq S$), **`cls-avf`** ($C \sqsubseteq \forall R.D$), **`cls-svf1/2`** ($\exists R.D \sqsubseteq E$, $\exists R.\top \sqsubseteq E$, and conjunctive LHS $D_1 \sqcap \dots \sqcap \exists R.C \sqsubseteq E$), **`cls-uni`** ($A \sqcup B \sqsubseteq C$), and RHS complements.
4. **AST-heavy heap representation for large ABoxes**: Retaining millions of ground assertions as `Vec<Axiom>` plus pointer-chasing `IndexMap<IndividualName, IndexSet<...>>` costs ~1–2 KiB per triple versus ≤100 bytes in a packed `u32` columnar/CSR store.

---

## 3. Four-Phase Engineering Roadmap

### Phase 1 — True Semi-Naive + Incremental DRed/FBF OWL 2 RL Engine *(Completed)*

**Goal**: Eliminate cold re-materialization on dense and hub-centric OWL 2 RL graphs, achieving sub-millisecond $O(|\Delta_{\text{affected}}|)$ additions, deletions, and clash recovery inside `ReasonerSession::apply_abox_delta`.

**Deliverables**:
1. **True Semi-Naive Delta Saturation (`rl.rs`)**:
   - Remove the redundant `class_by_class` mirror.
   - Maintain exact explicit assertion multiplicities (`explicit_class`, `explicit_role`) so repeated assertions and partial retractions obey exact multiset semantics.
   - Replace full-table rule scans with FIFO delta queues (`pending_class`, `pending_role`) driven by compiled forward/reverse trigger indexes (`subclass_supers`, `subprop_supers`, `inverse_partners`, `chains_by_left`/`right`/`head`, `forall_by_class`/`role`/`target`, `exists_by_role`/`filler`/`head`, `intersections_by_conjunct`/`head`).
   - Close Stage 1 TBox `subclass_supers` under `intersection_def` and `one_way_intersections` so named-class subsumptions induced by conjunctions are complete even outside the EL fast path.
2. **Expanded W3C OWL 2 RL Rule Coverage (`rl.rs`, `profile.rs`)**:
   - **`prp-spo2`**: Arbitrary-length atomic property chains $R_1 \circ \dots \circ R_k \sqsubseteq S$ binarized internally without leaking synthetic role IDs.
   - **`cls-avf`**: Universal restrictions on RHS ($C \sqsubseteq \forall R.D$, nested `And`/`Forall`, and $\forall R.\bot$ clashes).
   - **`cls-svf1` / `cls-svf2` & conjunctive existential LHS**: $\exists R.D \sqsubseteq E$, $\exists R.\top \sqsubseteq E$, and $D_1 \sqcap \dots \sqcap \exists R.C \sqsubseteq E$.
   - **`cls-uni` & complements**: $A \sqcup B \sqsubseteq C$ and $A \sqsubseteq \neg B$.
   - **Exact `ObjectHasValue` semantics**: Separate `cls-hv1` (`C ⊑ ∃R.{a}`) and `cls-hv2` (`∃R.{a} ⊑ C`) rules with Stage 3 fresh-witness TBox probing (`probe_has_value_tbox_closure`) so classification and realization stay 100% sound and complete relative to full $\mathcal{SROIQ}(\mathcal{D})$.
3. **Exact DRed / Forward-Backward-Forward (FBF) Incremental Engine (`RlProgram::apply_delta_with_cancel`)**:
   - **Pure additions**: Increment explicit counts, enqueue novel ground facts, run semi-naive `saturate_queues`, and check clashes in $O(|\text{net\_added}|)$.
   - **Deletions & mixed batches (DRed / FBF)**:
     - **D-step (Over-deletion)**: Forward-propagate deletions against the unmodified pre-delta store $M$ before stripping $D$, guaranteeing multi-premise deletions and mutually supporting cycles (`prp-symp`, `prp-inv`, `prp-trp`) are completely cleared before re-derivation.
     - **B-step (One-step Backward Re-derivation)**: Test every over-deleted fact against surviving explicit counts and 1-step derivations over $M \setminus D$ via reverse rule indexes.
     - **F-step (Forward Re-saturation)**: Seed restored B-step facts and batch additions into the semi-naive delta queues to fixpoint.
     - **Exact Clash Recovery**: Re-evaluate clash detectors when recovering from an inconsistent state (`inconsistent: true → false`).
     - **$O(|\text{touched}|)$ Atomic Cancellation Rollback**: Journal live-store changes so mid-update `CancellationToken` aborts roll back atomically without cloning the materialized graph.
4. **Zero-Clone COW Session Integration (`services.rs`)**:
   - Wire `try_apply_rl_fbf_abox_delta` into `ReasonerSession::apply_abox_delta_inner` right after `try_apply_taxonomy_abox_adds`.
   - Mutate `self.rl_program` in place via `Arc::make_mut` ($O(1)$ unique mutable borrow; copy-on-write snapshot isolation for cloned sessions).
   - Patch `self.incremental_realization` in $O(|\text{affected\_individuals}| \cdot (k^2 + \log N))$ from exact per-individual net type diffs (zero $O(N)$ baseline scan).
   - Keep `self.rl_program` live across consecutive deltas so subsequent `classify()` / `realize()` calls pay zero re-saturation cost.
5. **Differential Verification & Benchmark (`tests/rl_fbf_incremental.rs`, `bench_rl_fbf`)**:
   - Oracle comparison against full SROIQ tableau, adversarial cycle/diamond/hub/multiplicity/clash/COW/cancellation tests, and a 100-step randomized stateful differential test.
   - Release benchmark `crates/sroiq-bench/src/bin/bench_rl_fbf.rs` measuring cold saturation vs. FBF incremental ADD/DEL/MIXED/hub-cut latency on 100%-connected hub graphs at 1k, 10k, and 100k individuals.

**Phase 1 Acceptance Gate *(Verified)***:
- 100% workspace tests, conformance tests, and strict `clippy -D warnings` green.
- Verified release results from `cargo run --release -p sroiq-bench --bin bench_rl_fbf` on 100%-connected hub-centric OWL 2 RL graphs (`prp-spo2`, `cls-avf`, `cls-svf1`, `Transitive`, `Inverse`, `Domain`, `Range`, `DisjointClasses`):
  - **100,000 individuals (200,012 axioms)**: Cold `RlProgram` `119.0 ms` / Cold `ReasonerSession` `177.0 ms` vs. FBF **ADD `3.9 µs` p50** (45,192× faster), FBF **DEL `3.3 µs` p50** (53,642× faster; 27,644× faster than unpruned naive DRed), FBF **MIXED `5.6 µs` p50**, and **498-individual Hub Cut `1.02 ms` DEL / `0.40 ms` ADD** (all flat $O(|\Delta_{\text{affected}}|)$ with 100% parity verified at 1k & 10k and across randomized differential tests).

---

### Phase 2 — Compact Columnar `u32` ABox Store, Zero-AST Ingestion & Parallel FBF

**Goal**: Achieve ≤100 bytes/triple in-memory footprint and multi-core materialization at **10M–100M+ triples** (`LUBM-100` → `LUBM-1000`).

**Planned Architecture**:
1. **Packed `u32` Columnar / CSR Triple Store**:
   - Replace per-individual `FxMap<IndividualName, FxSet<...>>` hash tables with flat sorted/bucketed `u32` CSR arrays (`PSO` / `POS`) + dense bitsets for class memberships (`concept_id × ind_id`).
   - Target footprint: **≤ 96 bytes/triple** across all required indexes and explicit-multiplicity side tables, reducing RSS by 10–15× versus pointer-based `IndexMap` storage.
2. **Zero-AST Streaming RL Loader**:
   - Stream Turtle / N-Triples / N-Quads directly from `oxttl` into interned `u32` IDs and the columnar store without materializing `Vec<Axiom>` AST nodes for ABox triples.
   - Maintain a compact TBox/RBox AST sidecar so full-DL escalation and profile validation remain 100% exact.
3. **Deterministic Parallel Partitioned Semi-Naive & FBF (Rayon)**:
   - Partition delta queues by deterministic hash shards (`subject_id % P` for forward joins, `object_id % P` for inverse joins).
   - Workers compute candidate derivations lock-free per shard, then merge in deterministic shard order to preserve `sroiq`'s strict 100× byte-determinism guarantee.
4. **Equality & Key Rules (`owl:sameAs` Union-Find)**:
   - Maintain incremental `owl:sameAs` equivalence classes (`eq-ref`, `eq-sym`, `eq-trans`, `eq-rep-s/p/o`, `eq-diff1`), unlocking **`prp-fp`** (functional properties), **`prp-ifp`** (inverse functional properties), **`cls-maxc1`** / **`cls-maxqc1`**, and **`owl:hasKey`** (`cls-key`) inside the RL+FBF engine.

**Phase 2 Acceptance Gate**:
- `LUBM-100` (~13.8M triples): cold load + materialize in **< 10 s** and **< 1.8 GiB RSS**; incremental FBF edit in **< 2 ms**.
- `LUBM-1000` (~138M triples): cold load + materialize in **< 120 s** and **< 16 GiB RSS**.
- 100× byte-identical output across `threads ∈ {1, 2, 4, 8}`.

---

### Phase 3 — Unified Stratified Datalog, Incremental SHACL, Parallel SPARQL 1.1 & Automatic DL Escalation

**Goal**: Provide a complete declarative rule, validation, and analytical query engine unified with automatic escalation to full $\mathcal{SROIQ}(\mathcal{D})$.

**Planned Architecture**:
1. **Stratified Datalog + SWRL Engine**:
   - Compile declarative Datalog rules and OWL 2 SWRL (`Axiom::DlSafeRule`) with Tarjan-SCC stratification analysis.
   - Support stratified negation-as-failure (`NOT`), grouped aggregates (`COUNT`, `SUM`, `MIN`, `MAX`, `AVG`), and built-in evaluators (arithmetic, XSD temporal/string/regex), all incrementally maintained stratum-by-stratum via FBF.
2. **Incremental SHACL Validation**:
   - Compile SHACL Core shapes (`sh:minCount`, `sh:maxCount`, `sh:class`, `sh:datatype`, `sh:pattern`, `sh:closed`, property paths) into stratified Datalog violation predicates over the live FBF store so every ABox mutation emits an incremental validation diff in sub-millisecond time.
3. **Parallel Worst-Case Optimal Join (WCOJ) SPARQL 1.1**:
   - Connect `sroiq`'s Leapfrog Triejoin (`RoleQueryIndex`) directly to the Phase 2 `u32` CSR indexes for zero-copy cyclic BGP evaluation (`OPTIONAL`, `UNION`, `MINUS`, property paths, `GROUP BY`), deterministically parallelized over top-level bindings.
4. **Automatic Hybrid Escalation (`RL/Datalog ↔ Full SROIQ(D)`)**:
   - When an ontology mixes massive ABox graphs with non-RL DL axioms (existential-on-RHS, disjunctions, qualified cardinality $\ge 2$), materialize the RL/Horn consequences in the columnar FBF store and automatically delegate only the localized non-RL residue module to `sroiq`'s hypertableau + finite-model refuter.

**Phase 3 Acceptance Gate**:
- Pass W3C SPARQL 1.1 query evaluation subset + W3C SHACL Core test suite + stratified Datalog/SWRL differential suite.
- Demonstrate end-to-end hybrid reasoning on `UOBM-DL` and industrial OBDA workloads requiring full OWL 2 DL completeness.

---

### Phase 4 — Lean 4 Formal Verification of FBF & Reproducible Standard-Corpus Publication

**Goal**: Machine-verify the incremental FBF/DRed engine and publish fully reproducible empirical results on standard open benchmarks.

**Deliverables**:
1. **Machine-Checked Lean 4 Proof (`paper/lean/SroiqProofs/FbfSoundness.lean`) *(Completed)***:
   - Formalized the immediate consequence operator $T_P$, inductive least fixpoint `Lfp`, backward explicit-proof pruning `E' ∪ T_P(E')`, backward-pruned over-deletion closure `ValidOverdeletion`, one-step re-derivation `BStep`, and forward saturation `FbfResult` in zero-Mathlib Lean 4 `v4.36.0` (0 `sorry`, 0 custom axioms).
   - Proved **Exactness (`fbf_exact`)**, **Cancellation Rollback Atomicity (`fbf_rollback_exact`, `rollbackCounts_exact`)**, and **`O(|net_added|)` Incremental Clash Soundness (`fbf_clash_delta_exact`)** (8 theorems added; 44 total verified in `paper/lean/verify.sh`).
2. **Reproducible Standard-Corpus Benchmark Suite**:
   - Publish automated, Dockerized reproduction scripts, SHA-256 manifests, and compressed JSONL evidence on canonical open corpora:
     - **LUBM-100 & LUBM-1000** (materialization throughput, peak RSS, p50/p99 FBF add/delete latency),
     - **UOBM-DL** (full $\mathcal{SROIQ}(\mathcal{D})$ completeness + realization),
     - **Claros** (dense inverse/symmetric/domain/range/chain rules),
     - **Reactome** (biomedical pathway graphs with high-degree hub updates).

---

## 4. Milestone Tracker

| Phase | Scope | Key Target | Status |
| :--- | :--- | :--- | :--- |
| **Phase 1** | True semi-naive RL, `prp-spo2` / `cls-avf` / `cls-svf1/2` / `cls-uni`, exact DRed/FBF incremental engine, zero-clone COW `ReasonerSession` integration, `bench_rl_fbf` | Sub-ms hub ADD/DEL on 100k-ind RL graphs (`3.9 µs` ADD, `3.3 µs` DEL, `1.02 ms` 498-ind hub cut); 100% parity | **Completed** |
| **Phase 2** | Packed `u32` CSR ABox store, zero-AST loader, deterministic parallel Rayon FBF, `sameAs` union-find (`prp-fp`/`ifp`/`hasKey`) | ≤ 96 B/triple; `LUBM-100` < 10 s / < 1.8 GiB; `LUBM-1000` < 120 s | Planned |
| **Phase 3** | Stratified Datalog + SWRL (NAF, aggregates, built-ins), incremental SHACL, parallel WCOJ SPARQL 1.1, automatic RL ↔ Full $\mathcal{SROIQ}(\mathcal{D})$ escalation | Complete declarative KG stack + full OWL 2 DL completeness | Planned |
| **Phase 4** | Lean 4 `v4.36.0` `FbfSoundness.lean` proof (0 `sorry`) *(Completed)* + reproducible LUBM/UOBM-DL/Claros/Reactome suite *(Planned)* | Machine-verified FBF exactness *(Done)* + reproducible public corpus suite | In Progress |
