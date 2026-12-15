# Reasoner comparison — sroiq vs Konclude / HermiT / ELK

Consolidated **correctness + time + peak-memory** matrix from the `benchmark`
and `reasoner-agreement` bins (P0+P1 of the "is sroiq the best?" scope).
Everything here is **local, on Apple-silicon macOS** — see the caveats; the
speed numbers against Konclude are **not** a verdict (Rosetta), the memory
numbers are.

## How this was measured

- Every reasoner runs as a **subprocess**, captured uniformly via `wait4`
  (`sroiq_bench::measure`): end-to-end wall (parse + classify) + peak RSS
  (`ru_maxrss`). This removes the in-process-sroiq vs subprocess-others
  asymmetry of the older `bench-vs-*` bins.
- `benchmark --repeats N`: median + p25–p75 over N runs after one discarded
  warmup; per-cell SIGKILL timeout.
- `reasoner-agreement`: majority-vote oracle (sroiq + HermiT + ELK + Konclude),
  per-reasoner recall (incompleteness) / precision (unsoundness).

### Caveats (load-bearing)

- ⚠️ **Konclude wall is Rosetta-emulated** (x86_64 binary on arm64) → inflated
  and **not credible** for a speed verdict. Native x86_64 (CI) is the only
  honest speed bar. Memory (RSS) is far less emulation-sensitive.
- **HermiT/ELK wall includes ~250 ms JVM startup**; on tiny fixtures that
  dominates, so their toy "time" is not a reasoning measurement. Their toy RSS
  (~95–115 MB) is mostly the **JVM heap floor**, not the ontology.
- At the time of this run, sroiq's shipping default was **Matrix + FullBfs ∀**,
  which does **not finish GALEN** (shown as `timeout`); the GALEN row used the
  then-opt-in **ET + incremental ∀ + completion-reuse** config.
  **Since the 2026-06 evaluation follow-ups, ET + incremental ∀ ARE the
  shipping defaults** (escape hatches: `SROIQ_CLASSIFY_ALGO=matrix`,
  `SROIQ_FORALL_MODE=fullbfs`), and told facts are additionally seeded from
  the Horn-fragment saturation (`SROIQ_NO_TOLD_SATURATION=1` reverts).

## 2026-06-11 regeneration (Linux x64, 4 cores, 15 GB — native Konclude)

Post-#105–#109 + the rbox DFA fixes, on the SHIPPING defaults (no env
vars), `galen.owl.xml` from the Konclude release, native Linux binaries
both sides:

| Measure | sroiq | Konclude |
|---|---|---|
| classify (closed subsumptions) | **28007** | **28007** |
| divergence (either direction) | **0** | **0** |
| classify wall | 2.0–2.8 s | 0.5–4.1 s (cold/warm) |
| END-TO-END wall (parse+compile+classify) | **4.4 s** | ~4.1 s |
| direct subsumptions | 3291 (was 3340 pre-soundness-fixes) | — |

- **Exact taxonomy parity with Konclude on GALEN via the shipping
  path** (`galen_shif_konclude`: shif_only=0, konclude_only=0, verdict
  sound) — the 5-disputed-edge residue from the May run is GONE
  (the chain-RIA/automata soundness fixes removed the spurious edges;
  the gate fixes recovered the missing ones).
- End-to-end parity came from two rbox fixes found DURING this run:
  per-role Brzozowski now determinises the extracted reachable region
  (not the whole pool), and non-chain-affected roles are flattened to
  singleton-closure transitions instead of multiplicatively copied
  (GALEN `dfas` phase 21 s → 0.68 s; total wall 42.9 s → 4.4 s).
- The SROIQ-engine escape hatch (`SROIQ_NO_SHIF=1`) still hits the
  per-probe memory wall on GALEN (OOM-killed at 15.2 GB on this box)
  — per-probe pseudo-model caching remains the open item there.
- ELK is **EL-only** → sound but incomplete on non-EL ontologies (pizza, GALEN).

## Correctness — majority-vote oracle (recall / precision)

| Fixture | sroiq | HermiT | Konclude | ELK |
|---------|-------|--------|----------|-----|
| alc-toy | 1.000 / 1.000 | 1.000 / 1.000 | 1.000 / 1.000 | 1.000 / 1.000 |
| existentials-toy | 1.000 / 1.000 | 1.000 / 1.000 | 1.000 / 1.000 | 1.000 / 1.000 |
| pizza-toy | 1.000 / 1.000 | 1.000 / 1.000 | 1.000 / 1.000 | 1.000 / 1.000 |
| pizza | **1.000 / 1.000** | 1.000 / 1.000 | 1.000 / 1.000 | 0.761 / 1.000 (EL-only) |
| GALEN (vs Konclude) | 5 closed-disputed of ~3340 (≈99.85%) | — | oracle | — |

sroiq is **sound and complete** (1.000/1.000) against HermiT+Konclude on the
conformance corpus; on GALEN it is at near-parity with Konclude (5 residual
disputed edges — see `galen-correctness.md`).

## Time + peak RSS

| Ontology | Reasoner | classify wall (median) | peak RSS |
|----------|----------|------------------------|----------|
| alc-toy | sroiq (default) | 6.1 ms | **2 MB** |
|  | konclude | 50.6 ms | 26 MB |
|  | hermit | 208 ms | 95 MB |
|  | elk | 228 ms | 109 MB |
| pizza | sroiq (default) | 6.2 ms | **8 MB** |
|  | konclude | 53.3 ms | 29 MB |
|  | hermit | 231 ms | 101 MB |
|  | elk | 250 ms | 108 MB |
| **GALEN** | sroiq (default) | **timeout** (Matrix DNFs) | — |
|  | **sroiq (et+inc)** | **24.1 s** | **13,138 MB** |
|  | konclude | 0.157 s (Rosetta) | **94 MB** |
|  | hermit | not run (impractical locally — JVM memory) | — |
|  | elk | not run (EL-only; GALEN is non-EL) | — |

(toy fixtures elided to the two extremes; full matrix from
`benchmark --repeats N`.)

## The verdict — is sroiq "the best"?

**No, not overall — but it is uniquely good on a specific axis.**

- **Small / EL-profile ontologies** — sroiq is the **fastest and by far the
  smallest** (2–8 MB vs Konclude's ~27 MB vs the JVM's ~100 MB floor), and
  correctness-perfect. For an **embedded** reasoner this is the win that
  matters.
- **Hard DL (GALEN)** — sroiq is **~150× slower** (24 s vs 0.16 s) and **~140×
  more memory-hungry** (**13 GB vs 94 MB**) than Konclude. Correctness is at
  near-parity. **Konclude is decisively better here.**
- **Determinism + explainability** — byte-identical output across thread counts
  + proof graphs. Konclude/HermiT/ELK do not advertise this. **Uniquely sroiq.**

> Honest one-liner: *sroiq is a deterministic, explainable, embeddable SROIQ
> reasoner with verified correctness parity — best-in-class for footprint on
> small/EL ontologies, but an order(s)-of-magnitude behind Konclude on hard-DL
> speed AND memory.*

## #1 finding: the GALEN memory wall (~10–13 GB)

The wall-clock hid it; measuring RSS surfaced it. sroiq's GALEN classify
allocates **~13 GB** — vs Konclude's 94 MB. This is the real production
scalability wall (it is what made a full local matrix thrash the machine).

It is **inherent to the ET + incremental-∀ engine, not a completion-reuse
regression**: reuse-OFF GALEN is **54.2 s / 10.6 GB**; reuse-ON is **24.1 s /
13.1 GB**. So completion-reuse buys **2.3× speed for +24% memory** — a sound
trade — but the ~10 GB floor predates it. Closing this gap (Konclude's
pseudo-model caching keeps per-concept SAT near-free in tens of MB) is the
highest-leverage next investigation for making sroiq competitive at scale.

## Reproduce

```sh
export JAVA_HOME=/opt/homebrew/opt/openjdk@17   # HermiT/ELK
cargo build --release -p sroiq-bench
# correctness:
./target/release/reasoner-agreement --output corpus/benchmarks/agreement.md
# time + memory (toys; GALEN heavy reasoners excluded to avoid local thrash):
./target/release/benchmark --output corpus/benchmarks/matrix.md
./target/release/benchmark --ontologies galen --reasoners et+inc,konclude --repeats 2
```
