# Reproducible Standard-Corpus Benchmark Summary

- **Threads**: 10
- **Architecture**: `macos` / `aarch64`

| Corpus | Category | Materialized / Scope | Cold Time | Density / Parity | Incremental p50 / p99 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **LUBM-10** | `owl2_rl_scale` | 1203610 in → 2504020 mat | 0.816 s (0.07 s sat) | 8.48 B/fact (29.19 B/in, 110.5 MiB RSS) | ADD 0.83 / 3.67 µs; DEL 1.46 / 2.46 µs |
| **LUBM-100** | `owl2_rl_scale` | 12036100 in → 25040200 mat | 8.535 s (0.708 s sat) | 8.36 B/fact (29.42 B/in, 1066.6 MiB RSS) | ADD 2.04 / 15.71 µs; DEL 3.75 / 21.13 µs |
| **LUBM-1000** | `owl2_rl_scale` | 120361000 in → 250402000 mat | 94.628 s (10.791 s sat) | 8.36 B/fact (32.17 B/in, 3775.7 MiB RSS) | ADD 1.79 / 55.71 µs; DEL 2.33 / 73.5 µs |
| **LUBM-Q9-CSR-WCOJ** | `parallel_wcoj_sparql11` | 50 cyclic triangle rows | 1T=987.5 µs, 4T=424.79 µs, 8T=388.79 µs | byte-identical 1/2/4/8T: `true` | zero-copy CSR Leapfrog |
| **UOBM-DL** | `full_sroiq_dl_and_hybrid` | 648 assertions + 10k OBDA (10000 RL-pure / 3 DL-esc) | UOBM 826.31 ms; 10k OBDA 36.57 ms | 100% full-DL parity: `true` | OBDA pure-RL delta 0.83 / 12.54 µs |
| **Claros** | `dense_inverse_chain_equality` | 60652 axioms → 293511 mat | 11.51 ms | 11.75 B/fact | ADD 0.33 / 0.67 µs; DEL 0.46 / 1.0 µs |
| **Reactome** | `biomedical_hub_and_shacl` | 10000 rxns → 126615 mat | 7.99 ms | 10.38 B/fact | Hub FBF ADD 0.38 / 1.83 µs; DEL 0.58 / 1.13 µs; SHACL 2k 11.25 / 152.88 µs |
