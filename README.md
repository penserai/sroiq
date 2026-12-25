# SROIQ

[![crates.io](https://img.shields.io/crates/v/sroiq-tableau.svg)](https://crates.io/crates/sroiq-tableau)
[![docs.rs](https://docs.rs/sroiq-tableau/badge.svg)](https://docs.rs/sroiq-tableau)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![Rust 1.88+](https://img.shields.io/badge/Rust-1.88%2B-orange.svg)](https://www.rust-lang.org)
[![Protégé 5.6+](https://img.shields.io/badge/Prot%C3%A9g%C3%A9-5.6%2B%20plugin-purple.svg)](./protege/README.md)

**SROIQ**[^1] is a byte-deterministic, source-certified hybrid OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) reasoner written in pure Rust.

**[Try the Live Browser Playground](https://tesserai.io/playground)** · **[Read the Research Paper (PDF)](./paper/sroiq-paper.pdf)** · **[Verify 151 Lean 4 Proofs](./paper/README.md)** · **[Reproducible Corpus Suite](./benchmarks/reproducible/README.md)** · **[Changelog](./CHANGELOG.md)**

## Highlights

- **Full OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$), Lazy RBox DFAs, Horn-Strengthening Sandwich, Multi-Threaded Tableau Search & Hybrid Escalation**: Hybrid architecture combining dual-indexed inert-filtered Horn-$\mathcal{SHIF}$ consequence saturation with CR2-closed local seeding, `owl:Thing` LHS GCI/equivalence Horn admission, inert-CR3 role elimination, redundant filler skipping, linear-bitset Hasse reduction, equality-free conflict-free `FunctionalDataProperty` certification, indexed universal-case refinement over shared `SaturatedProjection` state, canonical-model & datatype-choice clash-free model harvesting, $O(|O|)$ sound-projection certificate dispatch (including finite `DataOneOf` intersections and capacity-inert `ObjectHasValue` upper-cardinality roles), compact `DifferentIndividuals` clique groups, session-shared full-ABox saturation reuse, monotonic `node_epoch` joint-datatype dirty-check caching, direct multi-cell fixed-prefix SAT grounding with retained assumption-only PicoSAT and bounded 1-per-class parallel prefix harvesting, lock-free pre-tableau fast paths, uneliminated small-ABox realization views, bounded-memory `BufRead` streaming ingestion across OWL/XML, wave-parallel OFN, RDF/XML, and Turtle, zero-allocation nominal-sensitive blocking, Horn-strengthening sandwich completeness for positive disjunctions, demand-driven lock-free `OnceLock` per-role Brzozowski DFAs, parallel bottom-locality modules, deduplicated SHIF coupling, 3-tier inline `SubsumerSet`, component-local orbit automorphisms, co-occurring Pass-2 individual-model realization pruning, and coalesced witness-local SHIF replay (**Panel A (90)**: **73/73** completions, **0 mismatches**, **0 SROIQ timeouts**, **72–0 / 100.0% clean sweep across all 6/6 tracks** vs. Konclude, **3.79× aggregate / 8.24× geomean / 7.97× median**; **Panel B (180 / 600 MiB)**: **180/180 non-skipped, 0 skipped**, **176–1 / 99.4%** across 6 tracks [5/6 tracks swept 100%, sole 10 ms margin on `ore_ont_10702`], **0/180 SROIQ timeouts**, **5.35× aggregate / 7.54× geomean / 7.25× median**, **0 true SROIQ mismatches**; **Panel C (300 / 600 MiB)**: **300/300 non-skipped, 0 skipped** up to **563.5 MiB / 3.18M axioms**, **0/300 SROIQ timeouts** [eliminating the former `ore_ont_1833` timeout down to `2.98 s`], **290–4 / 98.6%** jointly timed wins including **4/6 tracks swept 100%**—**147–0 (100%) across all 3 EL tracks** plus **50–0 (100%) on `dl_classification`** and **143–4 (97.3%) across full DL**—**4.82× aggregate / 7.28× geomean / 7.11× median**, **0 true SROIQ mismatches**, solving 550.0 MiB `ore_ont_15059` in `4.67 s` vs. Konclude's `29.30 s` [6.3× faster], 563.5 MiB `ore_ont_12898` in `8.24 s` vs. `29.18 s` [3.5× faster], 109.7 MiB `ore_ont_2574` in `26.92 s` while Konclude times out `>30 s`, 291.3 MiB `ore_ont_3524` in `2.28 s` vs. `15.67 s` [6.9× faster, `922.3 MiB` RSS], 53.2 MiB `ore_ont_4572` in `0.61 s` vs. `2.69 s` [4.4× faster], and real `GALEN` compile+classify in **`72.22 ms`**—**2.19× faster than Konclude**), $\mathcal{EL}$/RL/QL/Horn-realization fast paths (`LUBM-1` realize in `9.1 ms`), full hypertableau expansion with stack-allocated anywhere blocking, NI-rule, $O(1)$ `NonemptyFastIndex` filtering, and branch-free pre-disjunction seed prefix reuse (`UOBM-DL-1` cold classify in **`78.3–82.4 ms`**—beating Konclude's `81.8 ms`—and `3.19 ms` warm), recursive multi-level parallel non-deterministic branch search (`with_parallel_branch_depth` / `with_parallel_tableau`, backed by $O(1)$ CoW `Arc` `Interner` cloning, shared atomic iteration budgets, and linked child cancellation), source-certified finite-model & population-cancellation refutation, and component-local incremental $\bot$-locality RL ↔ Full $\mathcal{SROIQ}(\mathcal{D})$ escalation (`HybridReasoner`, zero full session rebuilds on ABox/TBox deltas).
- **Compact Columnar Storage, Parallel Zero-Alloc RDF Ingestion, Rule-DRed TBox Deltas & Binary Snapshots**: Packed `u32` columnar/CSR storage (`8.36 B/fact`, `32.2 B/in` incl. contiguous UTF-8 IRI arena), zero-allocation parallel chunked N-Triples/N-Quads ingestion (`stream_ntriples_abox_parallel` / `stream_nquads_abox_parallel`), deterministic parallel BSP Rayon saturation (`LUBM-1000`: 250M+ facts in `28.1 s` total / `3.74 GiB` RSS), incremental TBox/RBox rule additions ($\Delta R^+$) and Rule-DRed retractions ($\Delta R^-$, `28.8×–105.6×` faster than cold on 100k-individual graphs) with structural hash-consing, canonical-representative `owl:sameAs` union-find with equality-rule-aware component-local splits (`2.5 µs` vs. `5.53 ms` cold at 100k individuals under active `Functional` + `HasKey` rules—**2,212× speedup**) and strict $O(1)$ `DifferentIndividuals` clash tracking, and streaming FNV-1a checksummed zero-`unsafe` binary snapshots (`SROIQRL1` / `SROIQDL1` / `SROIQHB1`).
- **Unified Stratified Datalog, SWRL, Incremental SHACL Core & Full Zero-Copy CSR SPARQL 1.1**: Tarjan-SCC stratified Datalog/SWRL (`NOT`, grouped `COUNT`/`SUM`/`MIN`/`MAX`/`AVG`, arithmetic/string/NFA-regex/temporal built-ins, live incremental rule/TBox deltas), W3C SHACL Core incremental validation (`23.8 µs` p50 diffs on 2,000 nodes), and unified acyclic + cyclic zero-copy parallel CSR Leapfrog Triejoin SPARQL 1.1 (`owl:sameAs` canonical lookup + expansion, bidirectional CSR BFS property paths, $O(|L|+|R|)$ hash inner/`OPTIONAL`/always-exact W3C §8.2 `MINUS` joins, full-DL semi-join `OPTIONAL`/`Join` domain pushdown + cross-subject batch negative data-property refutations accelerating full-DL `OPTIONAL` + `LANGMATCHES` on `biopharma_large_abox.ofn` **3,281×** from `226.4 s → 69 ms`, correlated `BIND` inside `OPTIONAL` and `FILTER (NOT) EXISTS`, `CONSTRUCT`, `DESCRIBE` in `28.3 µs`, multi-graph `NamedGraphDataset` `GRAPH` joins, live incremental SPARQL 1.1 Updates `INSERT/DELETE DATA` / `DELETE/INSERT WHERE` / `CLEAR` in `57.9–92.0 µs`, subqueries, `GROUP BY`; `LUBM-Q9` in `129.6–166.8 µs`, byte-identical across `threads ∈ {1, 2, 4, 8}`).
- **Byte-deterministic**: Insertion-ordered `FxMap` / `BTreeSet` containers throughout (`std::collections::HashMap` denied via Clippy), verified by a 100× byte-identical determinism harness.
- **Three-tier incremental ABox & TBox reasoning**: Backward-pruned FBF/DRed for microsecond ABox updates (`0.38–3.9 µs` p50), `2.5 µs` equality-rule-aware local `owl:sameAs` splits, and sub-millisecond Rule-DRed TBox/RBox updates (`0.16–0.58 ms`) on dense and hub-centric OWL 2 RL graphs, paired with sub-0.4 ms disjoint-union connected-component isolation (`0.36 ms ADD / 0.35 ms DEL` at 100k individuals) and intra-component directed influence-cone isolation for full OWL 2 DL.
- **Kernel-replayed proof export & concurrency**: Zero-`sorry`, zero-custom-`axiom` Lean 4 proof export for finite countermodels, constructive subsumptions, standalone finite-population cancellation & functional fibre divisibility, disjunctive/modal/RBox/`AtMost(k)` ($k \le 6$ pigeonhole + arbitrary $k > 6$ `List.Nodup` witness lists & explicit distinct cliques) hypertableau refutations, and concrete `xsd:integer` (`omega`), native dense `Rat` `xsd:decimal`, `xsd:boolean`, zoned & mixed/unzoned ($\pm 14\text{h}$ XSD 1.1 §3.3.7.4) `xsd:dateTime`/`xsd:dateTimeStamp`, IEEE 754 `xsd:float`/`xsd:double` (monotone discrete order rank), canonical `xsd:hexBinary`/`xsd:base64Binary`, and `xsd:string` length/`OneOf`/inline-DFA ($\le 48$/128 states) cyclic multi-pattern + bounded-length DP `Facet::Pattern` clashes (`export_verified_*_lean4`), typed LFSC (`sroiq_mp1`/`sroiq_mp2`), proof DAG, minimal-justification extraction, locality-based $\bot$-modules, rayon-parallel classify/realize/tableau search, cooperative cancellation, and `ReasonerSession` over `Arc<CompiledOntology>`.
- **Machine-verified proofs**: Companion research paper and zero-`sorry`, zero-Mathlib **Lean 4 (`v4.36.0`)** formalization of all **151** propositions, theorems, and verbatim exported certificates in [`paper/`](./paper/README.md).

## Quick Start

### Rust (`crates.io`)

```toml
[dependencies]
sroiq-io      = "0.1"
sroiq-tableau = "0.1"
sroiq-syntax  = "0.1"
```

```rust
use sroiq_io::load_path_streaming;
use sroiq_tableau::ReasonerSession;

let ontology = load_path_streaming(std::path::Path::new("ontology.ofn"))?;
let session = ReasonerSession::from_ontology(ontology)?;
let hierarchy = session.classify()?;

for (sub, sup) in &hierarchy.direct_subsumptions {
    println!("{sub:?} ⊑ {sup:?}");
}
```

### Python (`pip install sroiq`)

Prebuilt ABI3 wheels (Python 3.9–3.13+, GIL released during reasoning, zero JVM, pure Apache-2.0 — see [`python/README.md`](./python/README.md)):

```python
import sroiq

reasoner = sroiq.Reasoner.from_file("ontology.ofn")
assert reasoner.is_consistent()
hierarchy = reasoner.classify()
print(hierarchy.is_subclass("http://ex/Dog", "http://ex/Animal"))
lean_proof = reasoner.export_lean4_subsumption("http://ex/Dog", "http://ex/Animal")
```

### CLI (Prebuilt Binaries & `cargo install sroiq-cli`)

Download prebuilt binaries for Linux, macOS, and Windows from [GitHub Releases](https://github.com/penserai/sroiq/releases/latest), or install via `cargo install sroiq-cli`:

```bash
sroiq classify ontology.ofn --json
sroiq consistent ontology.ofn
sroiq realize ontology.ofn --json
sroiq query ontology.ofn "PREFIX : <http://ex/> SELECT ?x WHERE { ?x a :Animal }"
sroiq justify ontology.ofn --sub http://ex/Dog --sup http://ex/Animal
sroiq prove ontology.ofn --sub http://ex/Dog --sup http://ex/Animal --theorem dog_animal
```

### Java / JVM (In-Process JNI)

Pure Apache-2.0, zero-subprocess JNI adapter for Java 11+, Kotlin, and Scala (see [`java/README.md`](./java/README.md) and [`examples/jvm/`](./examples/jvm/README.md)):

```java
try (SroiqReasoner reasoner = SroiqReasoner.fromFile(Path.of("examples/ontologies/family.ofn"))) {
    ClassificationResult hierarchy = reasoner.classify();
    System.out.println(hierarchy.isSubclass("http://example.org/family#Dog", "http://example.org/family#Animal"));
    String proof = reasoner.exportLean4Subsumption(
        "http://example.org/family#Dog", "http://example.org/family#Animal", "dog_is_animal"
    ).orElseThrow();
}
```

### Protégé 5.6+ Desktop Plugin

Drop `sroiq-protege-<version>.jar` from [GitHub Releases](https://github.com/penserai/sroiq/releases/latest) into your Protégé `plugins/` directory, ensure the `sroiq` CLI binary is on your `PATH`, and select **Reasoner → SROIQ**. Full setup & build instructions live in [`protege/README.md`](./protege/README.md).

### Runnable Examples

See [`examples/`](./examples/README.md) for side-by-side end-to-end projects in **Rust** (`examples/rust/`), **Python** (`examples/python/`), and **Java / JVM JNI** (`examples/jvm/`).

## Workspace Layout

| Crate / Package     | Role |
|---------------------|------|
| `sroiq-syntax`      | AST: classes, properties, individuals, axioms, datatypes, IRI interner. |
| `sroiq-normalize`   | NNF, structural transformation, clausifier (DL-clauses), absorption recogniser. |
| `sroiq-rbox`        | Role hierarchy, simple-role analysis, role NFAs (Brzozowski-determinised). |
| `sroiq-tableau`     | Hypertableau core, EL/RL/QL/Horn-SHIF fast paths, localized incremental ABox, RoleQueryIndex & WCOJ, proof certificates, services API. |
| `sroiq-io`          | Bounded-memory `BufRead` streaming OWL/XML, wave-parallel & serial OWL 2 Functional Syntax (OFN), RDF/XML, and Turtle parsers and emitters. |
| `sroiq-cli`         | Native `sroiq` CLI binary (`classify`, `consistent`, `realize`, `query`, `justify`, `prove`, and `protege-snapshot`). |
| `sroiq-jni`         | Native Rust JNI shared library (`libsroiq_jni.{so,dylib,dll}`) for in-process JVM reasoning. |
| `sroiq-conformance` | Differential conformance harness (HermiT & Openllet oracles), OWL 2 corpus runner, canonical-fact diff. |
| `sroiq-bench`       | Criterion microbenchmarks, scale stress tests, incremental churn benches, and head-to-head runners vs. Konclude, HermiT, and ELK. |
| `sroiq-planning`    | PDDL ↔ SROIQ atom mapping and `OracleSession` for inferred-fact preconditions. |
| `python/`           | Standalone PyO3 ABI3 Python package (`pip install sroiq`) with type stubs and GIL-free execution. |
| `java/`             | Standalone JVM JNI Java library (`org.penserai.sroiq:sroiq-jni`, JDK 11+, Apache-2.0). |
| `protege/`          | Protégé 5.6+ OSGi reasoner plugin (`sroiq-protege-*.jar`, Apache-2.0). |
| `examples/`         | Side-by-side runnable examples in pure Rust (`examples/rust/`), Python (`examples/python/`), and JVM JNI (`examples/jvm/`). |

The `sroiq-fuzz` crate lives outside the workspace in [`fuzz/`](./fuzz) for nightly `cargo-fuzz` targets.

## Research Paper & Lean 4 Verification

The preprint manuscript, compiled PDF, raw empirical benchmark datasets, SHA-256 manifest, and Lean 4 formalization live in [`paper/`](./paper/README.md):

```bash
# Machine-verify all 151 theorems & exported certificates in Lean 4 v4.36.0 (< 5s, zero Mathlib)
cd paper/lean && ./verify.sh

# Or inside the pinned Docker container
cd paper/lean && ./verify.sh --docker

# Verify cryptographic checksums
cd paper && shasum -a 256 -c SHA256SUMS.txt
```

## Building & Testing

Requires Rust `1.88` or newer (`edition = "2024"`):

```bash
# Build all crates
cargo build --locked --workspace

# Run full workspace test suite (unit, conformance, proptest, determinism)
cargo test --locked --workspace --tests

# Lint (enforces disallowed_types = "deny")
cargo clippy --locked --workspace --all-targets -- -D warnings
```

## Documentation

- [`docs/USING.md`](./docs/USING.md) — library API, format support, CLI binaries, and worked examples.
- [`docs/DEVELOPING.md`](./docs/DEVELOPING.md) — architecture, determinism conventions, tracing, and troubleshooting.
- [`docs/TESTING.md`](./docs/TESTING.md) — test pyramid, conformance corpus, differential testing, and benchmarks.
- [`docs/SCALE_AND_INCREMENTAL_ROADMAP.md`](./docs/SCALE_AND_INCREMENTAL_ROADMAP.md) — 4-phase engineering and formal-verification roadmap for high-scale materialization (FBF incremental RL, columnar CSR storage, stratified Datalog/SHACL/SPARQL 1.1, and Lean 4 proofs).
- [`paper/README.md`](./paper/README.md) — research paper (PDF), Lean 4 proof verification, and empirical reproduction commands.

## License

Copyright (c) 2026 Renzo Sanchez-Silva. All rights reserved.

Licensed under the Apache License, Version 2.0 (Apache-2.0) - see [LICENSE](LICENSE) for details.

[^1]: **SROIQ** *(pronounced "shroyk")* is named after $\mathcal{SROIQ}(\mathcal{D})$, the decidable Description Logic underpinning W3C OWL 2 DL: **$\mathcal{S}$** ($\mathcal{ALC}$ with transitive roles), **$\mathcal{R}$** (complex role inclusions / property chains, reflexivity, asymmetry, disjoint roles, and the universal role), **$\mathcal{O}$** (nominals / enumerated classes), **$\mathcal{I}$** (inverse roles), **$\mathcal{Q}$** (qualified cardinality restrictions), and **$(\mathcal{D})$** (concrete datatypes).
