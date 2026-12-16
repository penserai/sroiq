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
| **Dense / Hub Graph Incremental ABox (DRed/FBF)** | **Phase 1 & 2 Completed**: Deterministic parallel BSP Rayon FBF + `owl:sameAs` union-find (`3.1 µs` p50) | Preserved & extended to stratified Datalog/SHACL (Phase 3) |
| **10M–100M+ Triple RAM Density** | **Phase 2 Completed**: Packed `u32` columnar / CSR store + contiguous UTF-8 IRI arena (**`8.2 B/fact`**, **`26.3 B/in`** incl. IRI arena) | Preserved across WCOJ SPARQL 1.1 & Datalog (Phase 3) |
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

### Phase 2 — Compact Columnar `u32` ABox Store, Zero-AST Ingestion, Parallel FBF & `owl:sameAs` Union-Find *(Completed)*

**Goal**: Achieve ≤100 bytes/triple in-memory footprint, multi-core materialization at **10M–100M+ triples** (`LUBM-100` → `LUBM-1000`), and full W3C OWL 2 RL equality & key reasoning inside Tier 0 RL+FBF.

**Deliverables**:
1. **Packed `u32` Columnar & Adaptive CSR Triple Store (`crates/sroiq-tableau/src/rl_store.rs`)**:
   - Replaced pointer-heavy `FxMap<IndividualName, FxSet<...>>` adjacency tables with `CompactClassStore` (4,096-bit sparse `PagedBitset` + adaptive flat `u64` reverse bit-matrix up to 512 concepts / sparse `SmallVec<[u32; 4]>` beyond + 1-bit `explicit_bits` with rare overflow side table) and `CompactRoleStore` (adaptive dense/sparse `u32` `PSO`/`POS` CSR + zero-copy pre-compacted explicit promotion + sorted `SmallVec` dynamic FBF overlay + parallel `par_sort_unstable` bulk merge).
   - Measured store density: **`8.2 B/materialized fact`** (**`26.3–28.6 B/input triple`** including the entire IRI interner arena) — more than **3× below** the ≤ 96 B/triple target.
2. **Compact UTF-8 Individual Arena & Zero-AST Streaming RL Loader (`crates/sroiq-syntax/src/intern.rs`, `crates/sroiq-io/src/stream_rl.rs`)**:
   - Replaced per-individual `Vec<Arc<str>>` + hash map in `Interner` with a contiguous `IndividualArena` (`Vec<u8>` UTF-8 buffer + `Vec<u64>` offsets + deterministic open-addressing `Vec<u32>` table), keeping named and anonymous individual spaces strictly disjoint.
   - Streamed N-Triples, Turtle, and N-Quads directly from `oxttl` over `BufRead` into interned `u32` IDs and flat `RlProgram` staging buffers with zero `Vec<Axiom>` / `Vec<Triple>` allocation.
3. **Deterministic Parallel BSP Semi-Naive & FBF (Rayon, `crates/sroiq-tableau/src/rl.rs`)**:
   - Evaluated large delta waves (`≥ 4,096` facts) via lock-free read-only Bulk-Synchronous Parallel (BSP) Rayon chunks merged in strict chunk order (with bulk flat-CSR merge during cold saturation), while small waves stay on the zero-overhead single-threaded FIFO fast path (`3.1 µs` FBF).
   - Parallelized large-batch FBF B-steps (`≥ 4,096` over-deleted facts) while preserving strict byte-determinism across `threads ∈ {1, 2, 4, 8}`.
4. **Equality & Key Rules (`owl:sameAs` Canonical-Representative Union-Find, `rl.rs`, `profile.rs`, `services.rs`)**:
   - Added sparse deterministic union-by-size canonical-representative `EquivTable` (`O(1)` lock-free `find`, `O(N log N)` amortized merges, 0 B when unused) supporting **`SameIndividual`** (`eq-ref`/`eq-sym`/`eq-trans`/`eq-rep-s/p/o`), **`DifferentIndividuals`** (`eq-diff1/2/3`), **`FunctionalObjectProperty`** (`prp-fp`), **`InverseFunctionalObjectProperty`** (`prp-ifp`), **`≤1 R.⊤` / `≤1 R.C`** (`cls-maxc1`/`cls-maxqc1`), and object-property **`HasKey`** (`cls-key`, enforcing W3C named-individual / named-witness semantics) inside Tier 0 RL + incremental FBF + Stage 3 `ObjectHasValue` TBox witness closure.
   - Verified 100% parity against full $\mathcal{SROIQ}(\mathcal{D})$ tableau across adversarial edge cases, anonymous-to-named witness merges, 100-step randomized stateful FBF differential tests, mid-delta atomic cancellation rollbacks, and parallel BSP `threads ∈ {1, 2, 4, 8}` determinism tests.

**Phase 2 Acceptance Gate *(Verified)***:
- Verified release results from `cargo run --release -p sroiq-bench --bin bench_phase2_scale` (Apple Silicon, 10 threads):
  - **`LUBM-10`** (1.40M input → 2.73M mat. facts): **`0.98 s`** total (`78.1 ms` parallel saturate = **2.44×** vs. 1T), **`8.3 B/fact`** (`26.1 B/in`), **`124.6 MiB` RSS**, cascading FBF **`0.8 µs` ADD / `1.4 µs` DEL**.
  - **`LUBM-100`** (13.99M input → 27.31M mat. facts): **`9.88–10.25 s`** total (`0.89 s` parallel saturate), **`8.2 B/fact`** (`26.3 B/in` incl. IRI arena), **`1.14 GiB` Peak RSS** *(target < 1.8 GiB)*, cascading FBF **`0.8 µs` ADD / `1.6 µs` DEL** *(target < 2 ms)*.
  - **`LUBM-1000`** (139.86M input → 273.08M mat. facts): **`108.07 s`** total (`11.19 s` parallel saturate, *(target < 120 s)*), **`8.2 B/fact`** (`28.6 B/in` incl. IRI arena), **`4.14 GiB` Peak RSS** *(target < 16 GiB)*, cascading FBF **`0.2 µs` ADD / `0.3 µs` DEL**.
- 100k-individual hub FBF (`bench_rl_fbf`): improved to **`3.2 µs` ADD / `3.1 µs` DEL / `3.6 µs` MIXED** (58k–73k× faster than cold) and **`0.61 ms` DEL / `0.32 ms` ADD** on 498-individual hub cut.
- Byte-identical across `threads ∈ {1, 2, 4, 8}` verified on both standard RL and equality/HasKey BSP suites.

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
| **Phase 2** | Packed `u32` CSR ABox store, zero-AST loader, deterministic parallel Rayon FBF, `sameAs` union-find (`prp-fp`/`ifp`/`≤1`/`hasKey`) | **`8.2 B/fact`** (`28.6 B/in` incl. arena); `LUBM-100` `9.9 s` / `1.14 GiB`; `LUBM-1000` `108 s` / `4.14 GiB`; 100% equality parity | **Completed** |
| **Phase 3** | Stratified Datalog + SWRL (NAF, aggregates, built-ins), incremental SHACL, parallel WCOJ SPARQL 1.1, automatic RL ↔ Full $\mathcal{SROIQ}(\mathcal{D})$ escalation | Complete declarative KG stack + full OWL 2 DL completeness | Planned |
| **Phase 4** | Lean 4 `v4.36.0` `FbfSoundness.lean` proof (0 `sorry`) *(Completed)* + reproducible LUBM/UOBM-DL/Claros/Reactome suite *(Planned)* | Machine-verified FBF exactness *(Done)* + reproducible public corpus suite | In Progress |
