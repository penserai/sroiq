# Head-to-Head Competitor Benchmark Report (Identical Hardware)

## Part 1: OWL 2 DL Reasoners (SROIQ vs. Konclude v0.7.0 vs. HermiT 1.4.5)

End-to-end wall-clock classification (3-run median, release build, identical Apple Silicon host):

| Workload | SROIQ (Rust) | Konclude v0.7.0 | HermiT 1.4.5 (JVM) | SROIQ vs. Konclude | SROIQ vs. HermiT |
| --- | ---: | ---: | ---: | ---: | ---: |
| **LUBM-1** | **9.9 ms** | 70.9 ms | 424.4 ms | **7.16×** | **42.87×** |
| **UOBM-DL-1** | **274.8 ms** | 81.8 ms | 683.3 ms | **0.30×** | **2.49×** |
| **NPD-Industrial** | **71.4 ms** | 67.1 ms | 355.8 ms | **0.94×** | **4.98×** |
| **Bio-OBDA** | **16.2 ms** | 60.6 ms | 350.0 ms | **3.74×** | **21.60×** |
| **FIBO-Finance** | **11.8 ms** | 60.0 ms | 331.1 ms | **5.08×** | **28.06×** |
| **Brick/SOSA-IoT** | **8.9 ms** | 57.2 ms | 335.8 ms | **6.43×** | **37.73×** |
| **GALEN (real)** | **675.1 ms** | 158.2 ms | 3433.5 ms | **0.23×** | **5.09×** |

## Part 2: Dockerized Triple-Store SPARQL-OWL Completeness & Speed (UOBM-DL-1)

Same `uobm_dl_1.ofn` ontology (`SHOIN(D)`: `Union`, `OneOf`, `>=3`, `Functional`, `EquivalentClasses`) loaded into live Docker containers vs. SROIQ:

| Engine | Load + Materialize | `Q1` (`Student`, exact=160) | `Q2` (`BusyStudent >=3`, exact=14) | `Q3` (`DepartmentChair`, exact=5) | DL Completeness |
| --- | ---: | ---: | ---: | ---: | --- |
| **SROIQ (Rust, full SROIQ(D) tableau)** | 719.0 ms | 160 rows (0.4 ms) | 14 rows (0.2 ms) | 5 rows (0.2 ms) | **100% Complete (`SROIQ(D)`)** |
| **GraphDB Free 10.8.1 (owl2-rl-optimized)** | 1385.1 ms | 160 rows (94.8 ms) | 0 rows (10.0 ms) | 0 rows (5.8 ms) | Incomplete (misses DL `>=3` / `EquivalentClasses`) |
| **Virtuoso Open-Source 7 (`rdfs_rule_set`, 2,011 triples)** | 117.6 ms | 160 rows (4.0 ms) | 0 rows (2.1 ms) | 0 rows (1.7 ms) | Incomplete (misses DL `>=3` / `EquivalentClasses`) |
