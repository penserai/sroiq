# Head-to-head benchmarks

Phase 15 chunk 3 — wall-clock comparison against HermiT and ELK on
the workspace's classification fixtures.

## Files

- `hermit-comparison.md` — output of `cargo run --release --bin
  bench-vs-hermit -- --repeats 5 --warmup`. Wall-clock head-to-head
  against HermiT.
- `elk-comparison.md` — output of `cargo run --release --bin
  bench-vs-elk -- --repeats 5 --warmup`. Wall-clock head-to-head
  against ELK.
- `thread-sweep.md` — output of `cargo run --release --bin
  bench-threads`. Sweeps `classify_with_threads(1..=8)` over a
  synthetic SNOMED-shaped fixture at three scales (100, 500, 2000
  concepts) and reports speedup-vs-T=1. Determinism check baked in
  (asserts byte-identical class-hierarchy across all thread counts).

## Re-running

Both binaries are skip-friendly: if `corpus/.hermit/` is empty
(reasoner jars not downloaded) they print a short message and exit
0. To populate the jar pool:

```sh
sroiq/corpus/scripts/download-hermit.sh
```

Then, with Java on PATH:

```sh
cargo build --release --bin bench-vs-hermit --bin bench-vs-elk

./target/release/bench-vs-hermit \
  --repeats 5 --warmup \
  --output sroiq/corpus/benchmarks/hermit-comparison.md

./target/release/bench-vs-elk \
  --repeats 5 --warmup \
  --output sroiq/corpus/benchmarks/elk-comparison.md
```

## What the numbers mean

- **Our reasoner**: classify-only wall clock, median of `--repeats`
  iterations. Excludes parse/compile (their counterpart pays for
  parse via OWLAPI but we don't bake that in for our side).
- **HermiT / ELK**: full subprocess wall clock — JVM startup +
  OWLAPI parse + classify. With `--warmup`, the first iteration is
  discarded so OS file cache, class loading, and JIT are warm by
  run 2; the steady-state JVM startup baseline (~120 ms on this
  host) is still there but the iteration-to-iteration variance
  drops by ~3x.
- **Speedup**: `their_median / our_median`, rendered as `Nx`. On
  small fixtures (`alc-toy`, `existentials-toy`, `pizza-toy`) the
  ratio is dominated by JVM startup overhead and is not
  representative of the *reasoning* speedup. The `pizza` row is
  the fairest of the four — both sides spend most of the time
  actually classifying.

## v2 acceptance

PLAN §9 acceptance criterion 7 (head-to-head benchmarks):

> **Benchmarks**: `cargo bench` produces a head-to-head report
> against HermiT and ELK on the standard corpus, regenerated in CI.

PLAN §9 acceptance criterion 6 (concurrency):

> **Concurrency**: per-concept sat queries inside `classify` run on
> N threads with linear speed-up to N=8 and determinism preserved.

These three markdown files are the report; the binaries that produce
them live under `crates/sroiq-bench/src/bin/`. Wiring the report
into CI as a non-blocking artefact is a separate infrastructure
task.

### Notes on the thread-sweep numbers

The synthetic SNOMED-shaped fixture is EL-profile, so it routes
through the EL fast-path classifier. EL completion is itself a
saturation pass; per-pair sat parallelism doesn't apply. Threading
gains there are limited and inconsistent (the 500-concept row
shows ~2.5× at N=8; the 2000-concept row plateaus). The full
per-pair parallelism shows on SROIQ catch-all workloads (∀, ⊔,
nominals); pizza-class fixtures are too small for thread overhead
to amortise, so this artifact is the infrastructure (binary +
report format) and the qualitative shape — not a tight scaling
proof. Run on SNOMED-CT itself (downloaded separately under
licensing) for the headline number.
