# NPD (Norwegian Petroleum Directorate) Industrial Analytical SPARQL-OWL Benchmark

Native OWL 2 Functional Syntax (`.ofn`) ontology (`npd_industrial.ofn`), parameterized scale generator (`gen_npd_benchmark`), 12-query analytical SPARQL-OWL benchmark runner (`bench_npd_analytical`), and CI conformance test (`sroiq-conformance/tests/npd_analytical.rs`).

Modeled on the **NPD FactPages OBDA / DL benchmark**, exercising:
- Multi-level industrial class hierarchies (`Platform ⊑ FixedFacility ⊑ Facility`, `ExplorationWellbore ⊑ Wellbore`, `OilDiscovery ⊑ Discovery`) + `DisjointClasses`
- `EquivalentClasses` existential definitions (`ActiveField`, `Operator`, `Licensee`)
- `FunctionalObjectProperty(hasOperator)` alias merges + `InverseObjectProperties`
- Combined **SROIQ property chains + transitivity** (`fieldHasWellbore ∘ penetratesUnit ⊑ fieldPenetratesUnit`, `fieldPenetratesUnit ∘ partOfUnit ⊑ fieldPenetratesUnit`, `TransitiveObjectProperty(partOfUnit)`)
- All 12 analytical SPARQL-OWL 2 DL queries (`FILTER`, `OPTIONAL`, `UNION`, `VALUES`, `BIND`, nested `IF`, `GROUP BY`, `HAVING`, `COUNT`/`SUM`/`AVG`/`MIN`/`MAX`, `ORDER BY`, `DISTINCT`, `LIMIT`/`OFFSET`, `ASK`).

## Reproduce

```bash
# Regenerate at arbitrary scale (default: 12 fields)
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin gen_npd_benchmark -- \
  --out-dir sroiq/corpus/npd-benchmark --fields 12

# Verify 100% exact realization parity vs. Konclude
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin realize_agreement -- \
  sroiq/corpus/npd-benchmark/npd_industrial.ofn --check-instances

# Run all 12 industrial analytical SPARQL-OWL queries + Konclude timing
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_npd_analytical
```

## Baseline Results (Apple Silicon, release build)

- **`realize_agreement`**: **`PASS pairs=352 sroiq=0.15s konclude=1.18s`** (**7.87× faster than Konclude v0.7.0**, 100% exact bit-for-bit parity).
- **`bench_npd_analytical` (all 12 analytical SPARQL-OWL queries, post-PR #335)**: **484.88 ms total** (`NPD-Q5`: `0.03 ms`, `NPD-Q8`: `0.02 ms`, `NPD-Q12`: `0.01 ms`, `NPD-Q4` `GROUP BY`+`SUM`+`AVG`+`HAVING`: `70.68 ms`).
- **`sroiq-conformance --test npd_analytical`**: **PASS in 0.27s**.
