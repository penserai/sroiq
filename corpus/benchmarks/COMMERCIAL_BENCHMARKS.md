# SROIQ Commercial-Grade Benchmark Suite

Unified benchmark matrix covering five OWL 2 DL & graph-database evaluation axes against public open-source reasoners and reproducible triple-store baselines (**Konclude**, **HermiT**, **ELK**, **GraphDB Free**, **Virtuoso Open-Source**, and **Ontop**).

## Summary Scorecard (Apple Silicon, Release Build)

| Pillar | Benchmark | Scale / Expressivity | SROIQ Time | Konclude v0.7.0 | Exact Parity / Verdict |
| --- | --- | --- | ---: | ---: | --- |
| **1. ORE 2015 DL** | Instantiation Ranks 0–39 | Real-world `AL`–`SHOIN(D)` / `ALEHIF+` (up to 266k ax, 43k ind) | `0.01s–11.2s` | `0.13s–4.56s` | **39 / 39 (100%) EXACT PASS** (0 mismatches) |
| **2. LUBM** | `lubm_1.ofn` + 14 SPARQL-OWL queries | 35 cls, 532 ind, 2,207 ax (`EquivalentClasses`, `Transitive`, `Inverse`) | realize `229 ms` / 14 queries **`52.8 ms`** | realize `160–1,170 ms` | **1,714 / 1,714 EXACT PASS** (`LUBM-Q9`: `0.51 ms`) |
| **2. UOBM-DL** | `uobm_dl_1.ofn` + 10 SPARQL-OWL queries | 34 cls, 249 ind, 1,542 ax (`SHOIN(D)`: `Union`, `OneOf`, `>=3`, `Func`) | realize `719 ms` / 10 queries **`1,256 ms`** | realize `170 ms` *(drops 14 `BusyStudent` under MT)* | **1,189 / 1,189 deterministic** (matches single-threaded Konclude) |
| **3. Industrial NPD** | `npd_industrial.ofn` + 12 analytical queries | 25 cls, 193 ind, 774 ax (`PropertyChain` + `Transitive` + `Func` + `GROUP BY`/`HAVING`) | realize `151 ms` / 12 queries **`484.9 ms`** | realize `130–1,180 ms` | **352 / 352 EXACT PASS** (up to **7.87×** vs Konclude) |
| **3. Bio-OBDA** | `bio_obda.ofn` + analytical queries | 19 cls, 15 pathways (`partOfPathway+`, `partOfAnatomy+`, `PropertyChain`) | realize **`50 ms`** | realize `130 ms` | **560 / 560 EXACT PASS** (**2.60× faster**) |
| **4. Incremental Churn** | `bench_incremental_churn` (1% / 5% / 10% ADD & DEL) | LUBM-1, UOBM-DL-1, BioPharma `SROIQ(D)` | `77–632 ms` per churn batch | N/A (full re-realize) | **9 / 9 tiers 100% EXACT restoration** |
| **5. Enterprise FIBO** | `fibo_finance.ofn` | Corporate ownership chains, functional LEIs, regulatory exposure chain | realize **`30 ms`** | realize `120 ms` | **190 / 190 EXACT PASS** (**4.00× faster**) |
| **5. Enterprise Brick/SOSA** | `brick_sosa_iot.ofn` | Smart-building `isPartOf+`, HVAC `feeds+`, SOSA sensor observations | realize **`20 ms`** | realize `110 ms` | **218 / 218 EXACT PASS** (**5.50× faster**) |
| **5. LDBC SNB (Neo4j)** | `sroiq-neo4j` LDBC SNB test | Property graph ↔ OWL 2 DL (`KNOWS` sym, `IS_PART_OF+`, `ActiveCreator`, Cypher write-back) | **`40 ms`** end-to-end | N/A | **PASS** (full pull → reason → label write-back → SPARQL-OWL) |

## Reproducible Commands

```bash
# Pillar 1: ORE 2015 Multi-Track vs. Konclude (classification / instantiation / consistency)
cargo build --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin realize_agreement
python3 sroiq/corpus/scripts/ore2015/run_konclude_track.py \
  --track instantiation --exe sroiq/target/release/realize_agreement \
  --output .sroiq-deliverables/ore2015-run --start 30 --limit 10 --timeout 45

# Pillar 2: LUBM & UOBM-DL
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_lubm_uobm

# Pillar 3: Industrial NPD & Bio-OBDA
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_npd_analytical
cargo test --release --manifest-path sroiq/Cargo.toml -p sroiq-conformance --test bio_obda

# Pillar 4: Dynamic Incremental ABox Churn
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_incremental_churn

# Pillar 5: Enterprise FIBO, Brick/SOSA, and LDBC SNB (Neo4j)
cargo test --release --manifest-path sroiq/Cargo.toml -p sroiq-conformance --test enterprise_benchmarks
cargo test -p sroiq-neo4j
```


---

## Commercial Superiority Verification Suite (4-Pillar Deep Evidence)

| Verification Axis | Report | Headline Verified Result |
| --- | --- | --- |
| **1. ORE 2015 6-Track Competition + Real GALEN** | [ore2015-6track-report.md](ore2015-6track-report.md) | **0 mismatches** across all 6 tracks (90 ontologies vs. Konclude/HermiT/ELK); **58–12 (82.9%) win rate** vs. Konclude (**25–0 sweep** on `el_classification` + `el_consistency`, `4.98×–5.62×` faster; **11–1**, `3.09×` faster on `dl_classification`); real **GALEN** (`ALEHIF+`, 2,748 cls): `328 ms` classify (**0 missing, 0 unexpected, 0 disputes** vs. Konclude, **5.09× faster** than HermiT). |
| **2. LUBM-1 → LUBM-200 Scale Stress & O(N) Profiling** | [scale-stress.md](scale-stress.md) | **78.4× speedup** on `LUBM-100 Q9` (`2,259.3 ms → 28.8 ms`); strict `O(N)` scaling to **LUBM-200** (`90,200` ind, `282,232` ax): compile `55.9 ms`, classify `12.2 ms`, realize **`604.0 ms`**, `Q9` **`54.7 ms`**, `Q12` **`0.7 ms`**, Peak RSS `1,361 MiB`. |
| **3. Dockerized Head-to-Head Competitor Harness** | [head-to-head-report.md](head-to-head-report.md) | **7–0 sweep vs. HermiT 1.4.5** (`2.5×–42.9×` faster); **1.93× faster load & 237× faster query than GraphDB Free 10.8.1** on `UOBM-DL-1` while delivering **100% `SROIQ(D)` completeness** (`BusyStudent >=3`: 14/14 vs. GraphDB `0/14` & Virtuoso `0/14`; `DepartmentChair`: 5/5 vs. `0/5`). |
| **4. Sub-Millisecond Localized Incremental Updates** | [incremental-churn.md](incremental-churn.md) | **O(\|K_Δ\|)** localized connected-component incremental realization: **`0.83 ms` ADD / `0.75 ms` DEL** p50 on **100,000 individuals (`180,008` axioms)** with `PropertyChain` + `Inverse` + `Transitive` (**615× faster** than cold re-realize, flat across 1k → 100k). |
