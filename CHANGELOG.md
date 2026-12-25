# Changelog

All notable changes to **SROIQ** are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added
- **In-Process JVM JNI Adapter (`crates/sroiq-jni` + `java/`)**:
  - Pure Apache-2.0, zero-subprocess Rust `cdylib` (`libsroiq_jni.{so,dylib,dll}`) and Java 11+ library (`org.penserai.sroiq:sroiq-jni`, `SroiqReasoner implements AutoCloseable`) supporting streaming file/string load, consistency, classification, realization, SPARQL 1.1 SELECT/ASK, minimal justifications, and zero-`sorry` Lean 4 proof export.
  - Wired live JNI JUnit 5 + example execution into CI and 5-target native library + JAR packaging into `.github/workflows/release.yml`.
- **Multi-Language Examples (`examples/`)**:
  - Added side-by-side runnable examples in `examples/rust/` (public `crates.io`), `examples/python/` (public `PyPI`), and `examples/jvm/` (in-process JNI) over a shared OWL 2 DL ontology (`examples/ontologies/family.ofn`).

## [0.1.1] - 2026-12-24

Distribution and ecosystem release adding standalone cross-platform CLI binaries, Python ABI3 wheels, and a Protégé 5.6+ OSGi reasoner plugin (all pure Apache-2.0, zero LGPL dependencies).

### Added
- **Standalone Native CLI (`sroiq-cli` / `sroiq`)**:
  - Cross-platform release binaries (`linux-x86_64`, `linux-aarch64`, `macos-aarch64`, `macos-x86_64`, `windows-x86_64`) and `cargo install sroiq-cli`.
  - Subcommands: `classify`, `consistent`, `realize`, `subclass`, `instances`, `query` (SPARQL 1.1), `justify` (minimal justifications), `prove` (zero-`sorry` Lean 4 proof export for inconsistency, subsumption, realization, finite-population cancellation, and functional fibre divisibility), and `protege-snapshot` (structured JSON snapshot for Protégé).
- **Standalone Python Bindings (`python/`, `pip install sroiq`)**:
  - Pure Apache-2.0 PyO3 ABI3 package (`cp39-abi3`, Python 3.9–3.13+, `py.typed` + `.pyi` stubs) with GIL released (`py.detach`) during all reasoning, querying, and Lean 4 proof export calls.
  - Exposes `Reasoner`, `ClassificationResult`, `RealizationResult`, and one-shot `classify`, `is_consistent`, `realize`, `query`, and Lean 4 proof exporters.
- **Protégé 5.6+ Desktop Reasoner Plugin (`protege/`, `sroiq-protege-0.1.1.jar`)**:
  - Apache-2.0 OSGi bundle implementing `ProtegeOWLReasonerInfo`, `OWLReasonerFactory`, and `OWLReasoner` (OWL API 4.5 / Protégé 5.6+), delegating full $\mathcal{SROIQ}(\mathcal{D})$ reasoning to the native `sroiq` CLI binary.
- **Automated Cross-Platform Release Pipeline (`.github/workflows/release.yml`)**:
  - Builds and attaches 5-target `sroiq` CLI archives, 5-target `sroiq` Python ABI3 wheels + sdist, `sroiq-protege-0.1.1.jar`, `sroiq-paper.pdf`, and `RELEASE_SHA256SUMS.txt` on every `v*` tag, with automated PyPI publishing.

## [0.1.0] - 2026-12-23

First official tagged release of **SROIQ**, a byte-deterministic, source-certified hybrid OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) reasoner written in pure Rust (`edition = "2024"`, MSRV `1.88`).

### Core Reasoning Engine
- **Complete OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) Hypertableau & Consequence-Based Hybrid Kernel**:
  - Dual-indexed, inert-filtered Horn-$\mathcal{SHIF}$ consequence saturation with CR2-closed local seeding, inert-CR3 role elimination, `owl:Thing` LHS GCI/equivalence Horn admission, redundant local filler skipping, linear-bitset Hasse transitive reduction, and conflict-free equality-free `FunctionalDataProperty` certification.
  - Five fail-closed non-Horn residue projections (union, positive nominal, cardinality multiplicity, concrete-domain data, universal witness) with indexed universal-case refinement over shared `SaturatedProjection` state, Horn-strengthening sandwich completeness, and demand-driven lock-free `OnceLock` per-role Brzozowski RBox DFAs.
  - Complete hypertableau expansion with zero-allocation nominal-sensitive anywhere blocking, compact `DifferentIndividuals` clique groups, NI-rule, $O(1)$ `NonemptyFastIndex` filtering, session-shared full-ABox saturation reuse, branch-free pre-disjunction seed prefix reuse, monotonic `node_epoch` joint-datatype dirty-check caching, and recursive multi-level parallel non-deterministic branch search (`with_parallel_branch_depth` / `with_parallel_tableau`).
  - Source-certified finite-model witnessing (with direct multi-cell fixed-prefix CNF grounding, retained assumption-only PicoSAT, and bounded parallel prefix harvesting) and algebraic finite-population cancellation & functional fibre divisibility refuters verified strictly against the unnormalized OWL 2 DL AST.
  - Byte-deterministic execution across thread counts (`std::collections::HashMap` denied via Clippy; insertion-ordered `FxMap`/`BTreeSet` throughout).

### High-Scale Storage, Incremental Reasoning & Querying
- **Packed `u32` Columnar CSR Engine & Parallel Ingestion**:
  - `8.36 B/fact` columnar/CSR storage with contiguous UTF-8 IRI arena, zero-allocation parallel chunked N-Triples/N-Quads ingestion, deterministic parallel BSP saturation (`LUBM-1000`: 250.4M facts in `28.13 s` / `3.74 GiB` Peak RSS), and streaming FNV-1a checksummed zero-`unsafe` binary snapshots (`SROIQRL1` / `SROIQDL1` / `SROIQHB1`).
  - Bounded-memory `BufRead` streaming ingestion across OWL/XML, wave-parallel & serial OFN, RDF/XML, and Turtle (`sroiq_io::load_path_streaming`), compatible with `oxrdf/rdf-12`.
- **Three-Tier Incremental ABox & TBox/RBox Maintenance**:
  - **Tier 0**: Backward-pruned FBF/DRed for dense hub-centric OWL 2 RL (`1.04–3.9 µs` ADD / `1.96–3.3 µs` DEL), Rule-DRed incremental TBox/RBox/rule deltas (`28.8×–105.6×` faster than cold at 100k individuals), equality-rule-aware component-local `owl:sameAs` splits (`2.5 µs` at 100k individuals under active `Functional`/`HasKey` rules), and strict $O(1)$ `DifferentIndividuals` clash tracking.
  - **Tier 1 & Tier 2**: Disjoint-union connected-component isolation (`0.36 ms` ADD / `0.35 ms` DEL at 100k full-DL individuals) and intra-component directed influence-cone isolation (`1.31 ms` ADD / `0.64 ms` DEL on single-hub `LUBM-1`), plus component-local syntactic $\bot$-locality `HybridReasoner` escalation.
- **Full SPARQL 1.1, Stratified Datalog/SWRL & Incremental SHACL Core**:
  - Unified acyclic + cyclic zero-copy parallel CSR Leapfrog Triejoin WCOJ (`LUBM-Q9` in `129.6–166.8 µs`, byte-identical across threads), bidirectional CSR property paths, $O(|L|+|R|)$ hash inner/`OPTIONAL`/W3C §8.2 `MINUS` joins, semi-join domain pushdown for full-DL `OPTIONAL`/`Join` and cross-subject batch negative data-property refutations (**`3,281×` speedup** on `biopharma_large_abox.ofn` `q3`: `226,378 ms → 69 ms`), `CONSTRUCT`, `DESCRIBE`, multi-graph `GRAPH`, and live incremental SPARQL 1.1 Updates (`57.9–92.0 µs`).
  - Tarjan-SCC stratified Datalog/SWRL (`NOT`, grouped aggregates, built-ins) and key-local incremental W3C SHACL Core validation (`23.8 µs` p50 over 2,000 nodes).

### Formal Verification & Proof Export
- **151 Machine-Checked Lean 4 (`v4.36.0`) Proofs** (`paper/lean/`, core `Init`-only, zero Mathlib, `0 sorry`, `0 custom axioms`), covering all propositions, Theorems 1–15, and 28 verbatim exported certificates.
- **Kernel-Replayed Lean 4 & Typed LFSC Proof Export**: Zero-`sorry` Lean 4 proof export for finite countermodels, constructive subsumptions, finite-population cancellation & functional fibre divisibility, disjunctive/modal/RBox/`AtMost(k)` ($k \le 6$ pigeonhole + arbitrary $k > 6$ `List.Nodup`) hypertableau refutations, and concrete `xsd:integer`, dense `Rat` `xsd:decimal`, `xsd:boolean`, zoned & unzoned/mixed ($\pm 14\text{h}$) `xsd:dateTime`/`xsd:dateTimeStamp`, IEEE 754 `xsd:float`/`xsd:double`, canonical `xsd:hexBinary`/`xsd:base64Binary`, and inline-DFA cyclic multi-pattern + bounded-length `xsd:string` regex clashes.

### Verified ORE 2015 300-Ontology Benchmark Summary
- **Panel A (90 / 20 MiB)**: `73/73` SROIQ completions, `0` timeouts, `0` mismatches, **`72–0` (100.0%, 6/6 tracks swept)** vs. Konclude (`3.79×` aggregate / `8.24×` geomean / `7.97×` median).
- **Panel B (180 / 600 MiB)**: `180/180` non-skipped, `0/180` SROIQ timeouts, `0` true mismatches, **`176–1` (99.4%, 5/6 tracks swept)** (`5.35×` aggregate / `7.54×` geomean / `7.25×` median).
- **Panel C (300 / 600 MiB)**: `300/300` non-skipped (up to `563.5 MiB` / `3.18M` axioms), **`0/300` SROIQ timeouts**, **`0` true SROIQ mismatches**, **`290–4` (98.6%)** including **4/6 tracks swept 100%** (`dl_classification` `50–0`, `el_classification` `50–0`, `el_consistency` `50–0`, `el_instantiation` `47–0`) at **`4.82×` aggregate / `7.28×` geomean / `7.11×` median** speedup.
