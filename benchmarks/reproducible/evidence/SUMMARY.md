# Reproducible Standard-Corpus Benchmark Summary

- **Threads**: 10
- **Architecture**: `macos` / `aarch64`

| Corpus | Category | Materialized / Scope | Cold Time | Density / Parity | Incremental p50 / p99 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **LUBM-10** | `owl2_rl_scale` | 1203610 in → 2504020 mat | 0.226 s (0.083 s sat) | 8.48 B/fact (29.19 B/in, 182.3 MiB RSS) | ADD 0.88 / 4.67 µs; DEL 1.42 / 3.96 µs |
| **LUBM-100** | `owl2_rl_scale` | 12036100 in → 25040200 mat | 2.217 s (0.719 s sat) | 8.36 B/fact (29.42 B/in, 1077.7 MiB RSS) | ADD 0.83 / 1.75 µs; DEL 1.63 / 2.54 µs |
| **LUBM-1000** | `owl2_rl_scale` | 120361000 in → 250402000 mat | 28.132 s (11.241 s sat) | 8.36 B/fact (32.17 B/in, 3832.2 MiB RSS) | ADD 1.04 / 28.58 µs; DEL 1.96 / 37.38 µs |
| **LUBM-Q9-CSR-WCOJ** | `parallel_wcoj_sparql11` | 50 cyclic triangle rows | 1T=163.83 µs, 4T=202.08 µs, 8T=166.79 µs | byte-identical 1/2/4/8T: `true` | zero-copy CSR Leapfrog |
| **UOBM-DL** | `full_sroiq_dl_and_hybrid` | 648 assertions + 10k OBDA (10000 RL-pure / 3 DL-esc) | UOBM 954.62 ms; 10k OBDA 73.81 ms | 100% full-DL parity: `true` | OBDA pure-RL delta 2.88 / 34.08 µs |
| **Claros** | `dense_inverse_chain_equality` | 60652 axioms → 293511 mat | 22.66 ms | 11.75 B/fact | ADD 0.83 / 1.67 µs; DEL 1.17 / 1.92 µs |
| **Reactome** | `biomedical_hub_and_shacl` | 10000 rxns → 126615 mat | 14.13 ms | 10.38 B/fact | Hub FBF ADD 0.38 / 6.0 µs; DEL 0.54 / 4.08 µs; SHACL 2k 23.79 / 145.0 µs |
