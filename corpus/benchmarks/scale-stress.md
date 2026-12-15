# Large-Scale LUBM Stress-Test & O(N) Profiling (LUBM-1 → LUBM-200)

Benchmarks `sroiq` end-to-end across **LUBM-1**, **LUBM-10**, **LUBM-50**, **LUBM-100**, and **LUBM-200** (up to **90,200 individuals / 282,232 axioms / 96,200 realized assertions**), profiling `compile`, `classify`, `realize`, SPARQL-OWL queries (`Q1`, `Q6`, `Q9` 3-way cyclic join, `Q12`), and peak RSS memory.

## Quadratic Bottlenecks Eliminated

1. **`CqExecutor::pick_next_var` (`sroiq-tableau/src/services/cq.rs`)**:
   - Previously materialized every remaining unbound variable's full unary domain into a `Vec<QueryValue>` *before* checking if `dom.len() < best.cands.len()`. On cyclic joins (`LUBM-Q9`), this copied `O(N)` domains on every backtracking step (`O(N²)`).
   - Fixed to compare `dom.len()` before allocating `Vec<QueryValue>`.
2. **`RoleQueryIndex` (`sroiq-tableau/src/services/role_queries.rs`)**:
   - Previously called `self.public_named_individuals()` (allocating a fresh `N`-element `Vec`) on every single `fast_is_related` / `fast_object_property_values` lookup (`O(N²)` across join probes).
   - Fixed to cache `public_inds` once inside `RoleQueryIndex`.
- **Combined impact on `LUBM-100 Q9`**: **`2,259.3 ms → 28.8 ms` (78.4× speedup)**, restoring strict **`O(N)`** scaling!

## Reproduce

```bash
cargo run --release --manifest-path sroiq/Cargo.toml -p sroiq-bench --bin bench_scale_stress -- --tiers 1,10,50,100,200
```

## Measured Results (Apple Silicon, Release Build)

| Scale | Individuals | Axioms | Realized | Compile | Classify | Realize | Q1 | Q6 | Q9 (3-way join) | Q12 | Peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **LUBM-1** | 451 | 1,443 | 481 | 3.3 ms | 0.4 ms | 98.5 ms | 2.0 ms | 0.1 ms | **0.3 ms** | 0.1 ms | 68.7 MiB |
| **LUBM-10** | 4,510 | 14,142 | 4,810 | 2.1 ms | 0.3 ms | 28.0 ms | 18.1 ms | 0.6 ms | **2.5 ms** | 0.1 ms | 100.5 MiB |
| **LUBM-50** | 22,550 | 70,582 | 24,050 | 9.7 ms | 1.6 ms | 135.6 ms | 96.3 ms | 3.2 ms | **13.6 ms** | 0.3 ms | 250.5 MiB |
| **LUBM-100** | 45,100 | 141,132 | 48,100 | 25.0 ms | 4.1 ms | 290.0 ms | 203.5 ms | 7.3 ms | **28.8 ms** | 0.4 ms | 681.0 MiB |
| **LUBM-200** | 90,200 | 282,232 | 96,200 | 55.9 ms | 12.2 ms | **604.0 ms** | 417.1 ms | 13.8 ms | **54.7 ms** | 0.7 ms | 1,361.0 MiB |

> Note: `Q1` is the first role query in each tier and includes the one-time lazy `RoleQueryIndex` build (`~200 ms` at LUBM-100, `~410 ms` at LUBM-200); all subsequent role queries (`Q9`, `Q12`, etc.) reuse the cached index.
