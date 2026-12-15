# LUBM & UOBM-DL Benchmark Corpus

Native OWL 2 Functional Syntax (`.ofn`) ontologies and benchmark runners for:
- **LUBM** (`lubm_1.ofn`: 35 classes, 532 individuals, 2,207 axioms, 10 departments) — Lehigh University Benchmark (`EquivalentClasses` intersections, `TransitiveObjectProperty`, `InverseObjectProperties`, subproperties, 14 SPARQL-OWL queries).
- **UOBM-DL** (`uobm_dl_1.ofn`: 34 classes, 249 individuals, 1,542 axioms, 10 departments) — University Ontology Benchmark full OWL 2 DL (`ObjectUnionOf`, `ObjectOneOf` nominals, `ObjectHasValue`, `ObjectAllValuesFrom`, `ObjectMinCardinality(>=3)` + `DifferentIndividuals`, `FunctionalObjectProperty` alias merges, `SymmetricObjectProperty`, `ObjectComplementOf` + `DisjointClasses`, 10 SPARQL-OWL queries).

## Regenerate at Arbitrary Scale

```bash
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin gen_lubm_uobm -- \
  --out-dir sroiq/corpus/lubm-uobm --departments 10
```

## Run Head-to-Head vs. Konclude

```bash
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_lubm_uobm
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin realize_agreement -- sroiq/corpus/lubm-uobm/lubm_1.ofn --check-instances
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin realize_agreement -- sroiq/corpus/lubm-uobm/uobm_dl_1.ofn --check-instances
```

## Baseline Results (Apple Silicon, release build)

| Ontology | Classes | Individuals | Axioms | SROIQ Classify+Realize | Konclude Realize | Exact Parity |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `lubm_1.ofn` | 35 | 532 | 2,207 | **229 ms** | 160–1,170 ms | **1,714/1,714 EXACT PASS** |
| `uobm_dl_1.ofn` | 34 | 249 | 1,542 | **750 ms** | 170–187 ms | **1,189/1,189** (matches single-threaded Konclude; multi-threaded Konclude v0.7.0 non-deterministically drops 14 `BusyStudent` assertions) |

### SPARQL-OWL Highlights (post-PR #335 `RoleQueryIndex`)
- **LUBM-1 (all 14 queries)**: **52.83 ms total** (`LUBM-Q2`: `0.33 ms`, `LUBM-Q8`: `0.26 ms`, `LUBM-Q9`: `0.51 ms`, `LUBM-Q12`: `0.04 ms`).
- **UOBM-DL-1 (all 10 queries)**: **1,256.31 ms total** (`UOBM-Q1/Q2/Q3/Q5/Q6/Q7`: `0.01–0.06 ms`, `UOBM-Q9` `GROUP BY` + `AVG`: `1,036 ms`).
