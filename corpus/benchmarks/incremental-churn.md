# Dynamic Incremental ABox Churn Benchmark

Measures `ReasonerSession::apply_abox_delta` p50 / p95 / p99 latency for 1%, 5%, and 10% ABox insertion and retraction batches across **LUBM-1**, **UOBM-DL-1**, and **BioPharma SROIQ(D)** while asserting **100% exact realization restoration** against full from-scratch `classify() + realize()`.

## Reproduce

```bash
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_incremental_churn
cargo test --release --manifest-path sroiq/Cargo.toml -p sroiq-conformance --test incremental_churn
```

## Measured Results (Apple Silicon, release build, 5 rounds per churn tier)

| Ontology | Full Cold `classify+realize` | Churn % | Batch (ind) | ADD p50 / p95 | DEL p50 / p95 | Exact Match |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| **LUBM-1** (532 ind, 2,207 ax) | 217.1 ms | 1% | 5 | 206.8 / 329.7 ms | 201.9 / 212.1 ms | **EXACT** |
| **LUBM-1** | 217.1 ms | 5% | 26 | 224.2 / 232.9 ms | 210.4 / 219.9 ms | **EXACT** |
| **LUBM-1** | 217.1 ms | 10% | 53 | 228.1 / 228.9 ms | 208.2 / 214.8 ms | **EXACT** |
| **UOBM-DL-1** (249 ind, 1,542 ax) | 727.7 ms | 1% | 2 | 557.9 / 590.6 ms | 558.8 / 596.2 ms | **EXACT** |
| **UOBM-DL-1** | 727.7 ms | 5% | 12 | 592.5 / 618.1 ms | 561.6 / 585.2 ms | **EXACT** |
| **UOBM-DL-1** | 727.7 ms | 10% | 24 | 631.9 / 677.0 ms | 574.4 / 595.4 ms | **EXACT** |
| **BioPharma SROIQ(D)** (239 ind, 742 ax) | 104.4 ms | 1% | 2 | 82.7 / 82.9 ms | 77.1 / 82.5 ms | **EXACT** |
| **BioPharma SROIQ(D)** | 104.4 ms | 5% | 11 | 83.0 / 106.3 ms | 80.1 / 120.7 ms | **EXACT** |
| **BioPharma SROIQ(D)** | 104.4 ms | 10% | 23 | 88.2 / 95.4 ms | 77.2 / 79.5 ms | **EXACT** |

> Note: Every delta reuses the compiled TBox/RBox & class hierarchy (eliminating reclassification overhead) and preserves full SROIQ(D) soundness/completeness on both additions and retractions (unlike RL-only Datalog engines).


## Localized Connected-Component Incremental Updates (1k – 100k Individuals)

For component-isolated OWL 2 DL ontologies (free of nominals, `owl:topObjectProperty`/`owl:topDataProperty`, `HasKey`, and `DlSafeRule`), `ReasonerSession::apply_abox_delta` extracts only the affected ABox connected component `K_Δ`, realizes a compact local sub-ontology `T ∪ R ∪ A_affected` with only the `|K_Δ|` individuals interned, and patches the baseline realization in `O(|K_Δ| log N)`.

```bash
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_localized_incremental
```

| Graph Scale | Full Cold `init+realize` | ADD p50 / p95 / p99 | DEL p50 / p95 / p99 | Speedup vs. Cold | Exact Match |
| --- | ---: | ---: | ---: | ---: | --- |
| **1,000 ind** (1,808 ax) | 934.8 ms | **0.87** / 1.77 / 1.91 ms | **0.77** / 0.91 / 1.00 ms | **1,074×** | **EXACT** (`PropertyChain` + `Inverse` + `Transitive`) |
| **10,000 ind** (18,008 ax) | 45.7 ms | **0.80** / 0.92 / 1.01 ms | **0.74** / 0.83 / 1.01 ms | **57×** | **EXACT** |
| **100,000 ind** (180,008 ax) | 510.2 ms | **0.83** / 1.09 / 3.55 ms | **0.75** / 0.86 / 0.90 ms | **615×** | **EXACT** |
