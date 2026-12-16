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
| **Machine-Verified Proofs** | **Phase 4 Completed**: **Lean 4 `v4.36.0`** (**53 theorems**, 0 `sorry`, 0 custom axioms — incl. `FbfSoundness.lean` & `StratifiedDatalog.lean`) | Achieved |
| **Byte-Deterministic Execution** | **100× verified** (seedless `FxMap`/`BTreeSet`) | Achieved across parallel BSP FBF, CSR WCOJ (`1/2/4/8T`), & stratified Datalog |
| **Sparse / Modular DL Incremental ABox** | **Sub-ms** Three-Tier Incremental ABox (Tier 0 FBF + Tiers 1–2 Isolation) | Achieved for full $\mathcal{SROIQ}(\mathcal{D})$ ontologies |
| **Dense / Hub Graph Incremental ABox (DRed/FBF)** | **Phase 1–4 Completed**: Deterministic parallel BSP Rayon FBF + `owl:sameAs` union-find (`1.8–3.8 µs` p50 up to 250M+ facts) + stratified Datalog/SHACL FBF | Achieved & Lean 4 machine-verified (`FbfSoundness.lean`, `StratifiedDatalog.lean`) |
| **10M–100M+ Triple RAM Density** | **Phase 2–4 Completed**: Packed `u32` columnar / CSR store + contiguous UTF-8 IRI arena (**`8.36 B/fact`**, **`29.4–32.2 B/in`** incl. IRI arena; `3.69 GiB` RSS at `LUBM-1000`) + zero-copy CSR WCOJ | Achieved & published in `benchmarks/reproducible/` |
| **Unified Datalog + SHACL + Parallel SPARQL 1.1** | **Phase 3–4 Completed**: Stratified Datalog/SWRL (Tarjan SCC, NAF, aggregates, built-ins) + incremental SHACL Core (`11.25 µs` p50 on 2k nodes) + parallel zero-copy CSR WCOJ SPARQL 1.1 + automatic RL ↔ Full $\mathcal{SROIQ}(\mathcal{D})$ escalation | Achieved & published with reproducible standard-corpus evidence |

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

### Phase 3 — Unified Stratified Datalog, Incremental SHACL, Parallel SPARQL 1.1 & Automatic DL Escalation *(Completed)*

**Goal**: Provide a complete declarative rule, validation, and analytical query engine unified with automatic escalation to full $\mathcal{SROIQ}(\mathcal{D})$.

**Deliverables**:
1. **Stratified Datalog + SWRL Engine (`crates/sroiq-tableau/src/datalog.rs`)**:
   - Compiled declarative Datalog rules and OWL 2 SWRL (`Axiom::DlSafeRule`) with deterministic Tarjan-SCC stratification analysis (`StratifiedProgram::compile`) rejecting unstratifiable negative/aggregate cycles and unsafe non-range-restricted rules.
   - Supported stratified negation-as-failure (`NOT`), grouped aggregates (`COUNT`, `COUNT DISTINCT`, `SUM`, `MIN`, `MAX`, `AVG`), and built-in evaluators (arithmetic, semantic comparisons, XSD strings, linear-time Thompson NFA regex with flags, XSD temporal `DateBefore`/`DateAfter`/`DateDiffDays`, and RDF/datatype guards), layered directly over Phase 2's `RlProgram` (`CompactClassStore`, `CompactRoleStore`, `EquivTable`) and indexed `DataPropertyStore`.
   - Implemented stratum-by-stratum incremental FBF (`StratifiedProgram::apply_delta`): $O(1)$ skip for unaffected strata, semi-naive & DRed/FBF for positive recursive strata, and exact $O(|\Delta_{\text{affected}}|)$ key-local re-evaluation for NAF/aggregate strata (verified across 50-step randomized stateful differential tests).
2. **Incremental SHACL Core Validation (`crates/sroiq-tableau/src/shacl.rs`)**:
   - Implemented full W3C SHACL Core validation (`sh:minCount`, `sh:maxCount`, `sh:class` honoring OWL 2 RL inferred types, `sh:datatype`, `sh:nodeKind`, `sh:minLength`/`maxLength`, `sh:pattern`/`flags`, `sh:languageIn`, `sh:uniqueLang`, `sh:minInclusive`/`maxInclusive`/`minExclusive`/`maxExclusive`, `sh:hasValue`, `sh:in`, `sh:equals`/`disjoint`/`lessThan`/`lessThanOrEquals`, `sh:closed`/`ignoredProperties`, `sh:node`, `sh:not`, `sh:and`, `sh:or`, `sh:xone`, and all SHACL property paths `Predicate`/`Inverse`/`Sequence`/`Alternative`/`ZeroOrMore`/`OneOrMore`/`ZeroOrOne`) with both a typed Rust builder API and a native W3C Turtle shapes parser (`parse_shacl_turtle` via `oxttl`).
   - Compiled shapes directly into stratified Datalog violation predicates over the live Phase 2 FBF store so `IncrementalShaclValidator::apply_delta` emits exact `ValidationDelta` diffs in $O(|\Delta_{\text{affected}}|)$ time (verified across 30-step randomized stateful parity tests and 2,000-node localized key checks).
3. **Parallel Zero-Copy CSR WCOJ & SPARQL 1.1 (`services/wcoj.rs`, `services/role_queries.rs`, `services/sparql.rs`, `services/cq.rs`)**:
   - Connected Leapfrog Triejoin (`evaluate_wcoj_csr`), `RoleQueryIndex`, and `instances_of` directly to Phase 2's packed `u32` CSR slices (`PerRoleStore::targets_cow`/`sources_cow` returning `Cow::Borrowed(&[u32])` with zero heap allocations) and `PagedBitset`.
   - Completed SPARQL 1.1 algebra lowering & execution: `MINUS` (W3C §8.2), full property paths (`^`, `/`, `|`, `*`, `+`, `?`, `!`), nested `SELECT` subqueries, blank-node pattern variables, `REGEX`, `STRENDS`, `IN`/`NOT IN`, expression operands in `FILTER`, `ABS`/`ROUND`/`CEIL`/`FLOOR`/`SUBSTR`/`STRBEFORE`/`STRAFTER`/`DATATYPE`, `GROUP_CONCAT`, and `SAMPLE`.
   - Deterministically parallelized WCOJ root candidates, `UNION` branches, and large `Join`/`LeftJoin` expansions via Rayon (verified byte-identical across `threads ∈ {1, 2, 4, 8}`).
4. **Automatic Hybrid Escalation (`crates/sroiq-tableau/src/hybrid.rs`)**:
   - Partitioned mixed ontologies into `O_rl ⊎ O_dl`, materialized `O_rl` in the Phase 2 columnar FBF `RlProgram`, and used cached per-component syntactic $\bot$-locality module extraction (`extract_module`) to keep provably RL-pure ABox components on the microsecond Tier 0 FBF fast path while escalating only $\bot$-locality coupled components to `sroiq`'s full $\mathcal{SROIQ}(\mathcal{D})$ hypertableau + finite-model refuter.
   - Verified 100% exact `classify()` & `realize()` parity against monolithic full $\mathcal{SROIQ}(\mathcal{D})$ on `UOBM-DL`, adversarial conjunctive-LHS DL residues, and 1,000-asset industrial OBDA workloads (where 1,000 RL-pure assets stay on `pure_rl_fast_path` while only 3 DL-coupled individuals escalate).

**Phase 3 Acceptance Gate *(Verified)***:
- `crates/sroiq-conformance/tests/phase3_acceptance.rs` passes 100% across W3C SPARQL 1.1 + parallel CSR WCOJ (`threads ∈ {1, 2, 4, 8}` on `LUBM`), W3C SHACL Core + 30-step randomized incremental parity, stratified Datalog/SWRL + `owl:sameAs` + 50-step randomized FBF parity, and end-to-end hybrid escalation on `UOBM-DL` + 1,000-asset OBDA.

---

### Phase 4 — Extended Lean 4 Formal Verification & Reproducible Standard-Corpus Publication *(Completed)*

**Goal**: Machine-verify the incremental FBF/DRed, stratified Datalog, key-local SHACL, `owl:sameAs` quotient, and hybrid escalation engines, and publish fully reproducible empirical results on standard open benchmarks.

**Deliverables**:
1. **Machine-Checked Lean 4 Proofs (`paper/lean/SroiqProofs/FbfSoundness.lean` & `StratifiedDatalog.lean`) *(Completed)***:
   - **`FbfSoundness.lean`**: Formalized $T_P$, inductive least fixpoint `Lfp`, backward explicit-proof pruning `E' ∪ T_P(E')`, backward-pruned over-deletion closure `ValidOverdeletion`, one-step re-derivation `BStep`, and `FbfResult` in pure core `Init` Lean 4 `v4.36.0` (0 `sorry`, 0 custom axioms), proving **Exactness (`fbf_exact`)**, **Cancellation Rollback Atomicity (`fbf_rollback_exact`, `rollbackCounts_exact`)**, and **`O(|net_added|)` Incremental Clash Soundness (`fbf_clash_delta_exact`)**.
   - **`StratifiedDatalog.lean`**: Extended the pure core `Init` Lean 4 `v4.36.0` suite with **9 additional theorems** (**53 total kernel-verified theorems & exported certificates** in `paper/lean/verify.sh` and `paper/data/lean4-axiom-audit.txt`): **Stratified Model Uniqueness (`stratified_model_unique`)**, **`O(1)` Unchanged-Stratum Skip Soundness (`stratified_skip_invariant`)**, **Stratum-by-Stratum Incremental FBF Exactness (`stratified_fbf_exact`)**, **Key-Local Incremental SHACL / NAF Exactness (`key_local_stratum_exact`)**, **Canonical-Representative `owl:sameAs` Quotient Soundness, Completeness & Equivalence (`canonFact_idempotent`, `equiv_quotient_sound`, `equiv_quotient_complete`, `equiv_quotient_iff`)**, and **Hybrid $\bot$-Locality RL-Pure Non-Interference (`hybrid_rl_pure_sound`)**.
2. **Reproducible Standard-Corpus Benchmark Suite (`benchmarks/reproducible/`, `bench_reproducible_corpus`) *(Completed)***:
   - Published automated native & Dockerized reproduction scripts (`benchmarks/reproducible/run_suite.sh`, `Dockerfile`, `README.md`), SHA-256 manifest (`evidence/SHA256SUMS.txt`), compact compressed JSONL evidence (`evidence/results.jsonl.gz`, 826 B), and verified release summary (`evidence/SUMMARY.md`, Apple Silicon, 10 threads):
     - **`LUBM-10`** (1.20M → 2.50M mat): **`0.816 s`** (`0.070 s` sat = 35.6M facts/s), **`8.48 B/fact`**, **`110.5 MiB` RSS**, FBF ADD **`0.83 µs` p50 / `3.67 µs` p99**, DEL **`1.46 µs` p50 / `2.46 µs` p99**.
     - **`LUBM-100`** (12.04M → 25.04M mat): **`8.535 s`** (`0.708 s` sat = 35.3M facts/s), **`8.36 B/fact`** (`29.42 B/in` incl. arena), **`1.04 GiB` RSS**, FBF ADD **`2.04 µs` p50 / `15.71 µs` p99**, DEL **`3.75 µs` p50 / `21.13 µs` p99**.
     - **`LUBM-1000`** (120.36M → **250.40M** mat): **`94.628 s`** (`10.791 s` sat = 23.2M facts/s), **`8.36 B/fact`** (`32.17 B/in` incl. arena), **`3.69 GiB` RSS**, FBF ADD **`1.79 µs` p50 / `55.71 µs` p99**, DEL **`2.33 µs` p50 / `73.50 µs` p99**.
     - **`LUBM-Q9` Parallel CSR WCOJ**: **`2.54×` parallel speedup** (`1T=987.5 µs → 8T=388.8 µs`), **100% byte-identical** across `threads ∈ {1, 2, 4, 8}`.
     - **`UOBM-DL` + 10k-Asset Hybrid OBDA**: `UOBM-DL` **`826.3 ms`** hybrid vs. `1,016.4 ms` monolithic (**100% exact parity** on all 648 assertions); 10k OBDA escalates only **3 of 10,003** individuals with **`0.83 µs` p50 / `12.54 µs` p99** pure-RL deltas.
     - **`Claros`** (dense inverse/symmetric/3-hop `prp-spo2`/`owl:sameAs`, 293.5k mat): **`11.51 ms`**, **`11.75 B/fact`**, dense-cycle FBF ADD **`0.33 µs` p50 / `0.67 µs` p99**, DEL **`0.46 µs` p50 / `1.00 µs` p99**.
     - **`Reactome`** (10k reactions on 5 ultra-high-degree hubs, 126.6k mat + 2k-node SHACL Core): **`7.99 ms`**, **`10.38 B/fact`**, Hub FBF ADD **`0.38 µs` p50 / `1.83 µs` p99**, DEL **`0.58 µs` p50 / `1.13 µs` p99**, **Incremental SHACL Core 2k-node diff: `11.25 µs` p50 / `152.88 µs` p99**.

---

## 4. Milestone Tracker

| Phase | Scope | Key Target | Status |
| :--- | :--- | :--- | :--- |
| **Phase 1** | True semi-naive RL, `prp-spo2` / `cls-avf` / `cls-svf1/2` / `cls-uni`, exact DRed/FBF incremental engine, zero-clone COW `ReasonerSession` integration, `bench_rl_fbf` | Sub-ms hub ADD/DEL on 100k-ind RL graphs (`3.9 µs` ADD, `3.3 µs` DEL, `1.02 ms` 498-ind hub cut); 100% parity | **Completed** |
| **Phase 2** | Packed `u32` CSR ABox store, zero-AST loader, deterministic parallel Rayon FBF, `sameAs` union-find (`prp-fp`/`ifp`/`≤1`/`hasKey`) | **`8.2–8.4 B/fact`** (`28.6–32.2 B/in` incl. arena); `LUBM-100` `8.5 s` / `1.04 GiB`; `LUBM-1000` `94.6 s` / `3.69 GiB`; 100% equality parity | **Completed** |
| **Phase 3** | Stratified Datalog + SWRL (NAF, aggregates, built-ins), incremental SHACL Core, parallel zero-copy CSR WCOJ SPARQL 1.1, automatic RL ↔ Full $\mathcal{SROIQ}(\mathcal{D})$ escalation | Complete declarative KG stack + 100% OWL 2 DL `UOBM-DL`/OBDA parity + `11.25 µs` key-local SHACL/FBF diffs | **Completed** |
| **Phase 4** | Lean 4 `v4.36.0` `FbfSoundness.lean` + `StratifiedDatalog.lean` (**53 theorems**, 0 `sorry`) + Dockerized reproducible `LUBM`/`UOBM-DL`/`Claros`/`Reactome` suite | Machine-verified FBF/stratified/quotient/hybrid proofs + SHA-256 verified public corpus suite (`benchmarks/reproducible/`) | **Completed** |
