# SROIQ classify thread-sweep

Repeats: 3 (median); sizes: [100, 500, 2000]; threads: [1, 2, 4, 8]

| Concepts | Threads | Median (ms) | Speedup vs T=1 |
|----------|---------|-------------|----------------|
|      100 |       1 |        0.25 |           1.00x |
|      100 |       2 |        0.23 |           1.09x |
|      100 |       4 |        0.22 |           1.11x |
|      100 |       8 |        0.22 |           1.10x |
|      500 |       1 |        1.32 |           1.00x |
|      500 |       2 |        1.12 |           1.18x |
|      500 |       4 |        1.05 |           1.25x |
|      500 |       8 |        0.54 |           2.47x |
|     2000 |       1 |        2.47 |           1.00x |
|     2000 |       2 |        2.37 |           1.04x |
|     2000 |       4 |        2.37 |           1.04x |
|     2000 |       8 |        2.43 |           1.02x |

*The synthetic SNOMED-shaped fixture is EL-profile, so itroutes through the EL fast path. Threading payoff is limitedhere; full per-pair parallelism shows on SROIQ catch-allworkloads (∀, ⊔, nominals).*
