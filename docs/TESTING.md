# Testing the SROIQ reasoner

The test gauntlet, top-to-bottom: what each layer covers, how to run
it, and how to add to it. Pair with [USING.md](./USING.md) (API
surface) and [DEVELOPING.md](./DEVELOPING.md) (architecture).

## Contents

- [The pyramid](#the-pyramid)
- [Quick reference](#quick-reference)
- [Unit tests](#unit-tests)
- [OWL 2 conformance corpus](#owl-2-conformance-corpus)
- [Property tests (proptest)](#property-tests-proptest)
- [Fuzz (cargo-fuzz)](#fuzz)
- [HermiT differential](#hermit-differential)
- [Determinism harness](#determinism-harness)
- [Benchmarks](#benchmarks)
- [Regression gate](#regression-gate)
- [CI walkthrough](#ci-walkthrough)
- [Reproducing failures locally](#reproducing-failures-locally)

---

## The pyramid

```
                 ┌────────────────────────────┐
                 │  Bench-vs-{HermiT,ELK}      │  end-to-end, JVM in
                 │  (head-to-head wall-clock)  │  the loop. Manual.
                 ├────────────────────────────┤
                 │  Conformance corpus (130+)  │  POSITIVE / NEGATIVE
                 │  HermiT differential (toys) │  entailment, consistency.
                 ├────────────────────────────┤
                 │   Determinism harness 100×  │  byte-identical output
                 │   threaded determinism      │  across runs + threads.
                 ├────────────────────────────┤
                 │   Property tests (proptest) │  semantic shapes:
                 │   normalize/rbox/io/locality│  parsers panic-free,
                 │                             │  automata accept right.
                 ├────────────────────────────┤
                 │  Fuzz (cargo-fuzz)          │  arbitrary bytes panic-free
                 │  ofn_parser, random_axiom   │  on parser + reasoner.
                 ├────────────────────────────┤
                 │   Unit tests (per crate)    │  ~1000 tests across
                 │                             │  22 binaries.
                 └────────────────────────────┘
```

The contract: **conformance corpus is the source of truth** for
verdict semantics, **HermiT is the oracle** for differential
ground-truth where the corpus needs an answer regenerated, and
**determinism is enforced by the harness, not by hope**.

## Quick reference

```bash
# Unit + integration tests across all 8 crates (~1003 tests, 22 binaries)
cargo test --manifest-path sroiq/Cargo.toml --workspace --tests

# Lint
cargo clippy --manifest-path sroiq/Cargo.toml --workspace --all-targets -- -D warnings

# Conformance corpus only (130+ OWL 2 fixtures, parallel via rayon)
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-conformance --tests

# One conformance fixture
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-conformance \
    --test conformance -- <fixture-name>

# Determinism harness (100× byte-identical)
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-conformance \
    --test conformance -- determinism

# Fuzz (nightly)
cd sroiq/fuzz
cargo +nightly fuzz run ofn_parser            -- -max_total_time=60
cargo +nightly fuzz run random_axiom_reasoner -- -max_total_time=60

# Benchmarks
cargo bench --manifest-path sroiq/Cargo.toml

# HermiT/ELK head-to-head
bash sroiq/corpus/scripts/download-hermit.sh
cargo run --release --manifest-path sroiq/Cargo.toml --bin bench-vs-hermit -- --fixtures pizza
cargo run --release --manifest-path sroiq/Cargo.toml --bin bench-vs-elk    -- pizza
```

---

## Unit tests

Each crate has its own `#[test]` modules colocated with the code
under test. Public-API integration tests live in
`crates/<crate>/tests/`. The harness is plain `cargo test`.

Counts (May 2026): 1003 passing, 0 failing, 34 ignored across 22
binaries — mostly tableau and conformance.

To run one crate:
```bash
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-tableau
```

Filter by name:
```bash
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-tableau \
    has_key_inferred_class
```

Run with output (helpful when developing):
```bash
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-tableau \
    -- --nocapture
```

The 34 `#[ignore]`'d tests are external-tooling-dependent (HermiT /
ELK / Java) or exercise the SNOMED-shape scaling probe (capped via
`SNOMED_PROBE_MAX`). To run them, set the env knob and pass
`--ignored`:
```bash
SNOMED_PROBE_MAX=10000 \
    cargo test --manifest-path sroiq/Cargo.toml \
    -p sroiq-conformance -- --ignored snomed
```

---

## OWL 2 conformance corpus

The corpus lives at `sroiq/corpus/owl2-tests/`. Each test is a
directory:

```
sroiq/corpus/owl2-tests/<test-name>/
├── premise.ofn        # input ontology in OFN
├── type.txt           # one of:
│                      #   CONSISTENCY
│                      #   INCONSISTENCY
│                      #   POSITIVE_ENTAILMENT
│                      #   NEGATIVE_ENTAILMENT
└── conclusion.ofn     # required for *_ENTAILMENT
```

Verdict semantics match the W3C OWL 2 conformance spec:

| Type                 | Passes iff                                                 |
|----------------------|------------------------------------------------------------|
| `CONSISTENCY`        | reasoner reports `premise` consistent.                     |
| `INCONSISTENCY`      | reasoner reports `premise` inconsistent.                   |
| `POSITIVE_ENTAILMENT`| `premise ∪ {¬conclusion}` is inconsistent.                 |
| `NEGATIVE_ENTAILMENT`| `premise ∪ {¬conclusion}` is consistent.                   |

For ABox-shape conclusions the runner generates the negation
automatically. For TBox conclusions (e.g. `SubClassOf(C, D)`) the
runner introduces a probe individual.

The harness `sroiq_conformance::owl2` walks the directory in
parallel (rayon) and accepts `.owx`, `.rdf`, and `.ttl` premise
files in addition to `.ofn` (the I/O dispatch is content-addressed
on extension).

### Running the corpus

```bash
# All fixtures
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-conformance --tests

# A specific fixture
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-conformance \
    --test conformance -- functional_property_merge_clash
```

### Adding a fixture

1. Create the directory and `premise.ofn`.
2. Set the verdict in `type.txt`.
3. For entailment tests, write the conclusion in `conclusion.ofn`.
4. Run the conformance suite — the new fixture is picked up
   automatically.

Conventions:
- Names are kebab-case directory names.
- `premise.ofn` should declare its prefixes; the corpus convention
  is `:` for the empty default prefix.
- Keep fixtures minimal: one or two axioms beyond what's needed to
  exercise the case lets a regression bisect cleanly.
- For pure clash tests (`INCONSISTENCY`), often two axioms are
  enough — e.g. `ClassAssertion(:A :a)` + `ClassAssertion(ObjectComplementOf(:A) :a)`.

When the right verdict isn't obvious, consult HermiT (see
[HermiT differential](#hermit-differential)).

---

## Property tests (proptest)

Four proptest harnesses, all under `crates/<crate>/tests/proptest_*.rs`:

| File                                  | Property                                                    |
|---------------------------------------|-------------------------------------------------------------|
| `proptest_normalize.rs`               | NNF + structural transform preserve satisfiability.         |
| `proptest_automata.rs`                | Role NFAs accept the right regular language for SROIQ chains. |
| `proptest_parser.rs`                  | OWL/XML emit ↔ parse + RDF/XML and Turtle parsers panic-free. |
| `proptest_locality.rs`                | Locality ⊥-modules contain every axiom whose signature touches the seed concept. |

Run all four:
```bash
cargo test --manifest-path sroiq/Cargo.toml --workspace --test 'proptest_*'
```

When a proptest finds a regression, proptest writes a regression
file (e.g. `proptest_normalize.proptest-regressions`) committed to
git. The next run re-checks it before the random search; never
delete a regression file without understanding the bug it captures.

---

## Fuzz

Two cargo-fuzz targets in `sroiq/fuzz/fuzz_targets/`:

| Target                  | Property                                              |
|-------------------------|-------------------------------------------------------|
| `ofn_parser`            | `sroiq_io::ofn::parse` accepts arbitrary bytes without panic / OOM / SIGSEGV. |
| `random_axiom_reasoner` | `AlchReasoner::new(o).check_consistency()` never panics on any well-formed `Axiom` sequence. Verdict can be Consistent / Inconsistent / Unknown — only a panic counts as a hit. |

Setup (one-time):
```bash
cargo install cargo-fuzz
```

Run:
```bash
cd sroiq/fuzz
cargo +nightly fuzz run ofn_parser            -- -max_total_time=60
cargo +nightly fuzz run random_axiom_reasoner -- -max_total_time=60
```

The fuzz crate uses `panic = abort`, which is why it sits **outside**
the main workspace (under `sroiq/fuzz/`). Don't try to merge it back
in.

CI runs both targets for 60s on every push to main. If a fuzz run
finds a panic, the corpus seed is committed under
`sroiq/fuzz/corpus/<target>/` and a unit test is added to the
relevant crate to prevent regression.

---

## HermiT differential

HermiT is the project's OWL 2 reasoning oracle. The toy fixtures in
`corpus/{alc,existentials,pizza}-toy/` and the real Pizza fixture
in `corpus/pizza/` carry an `expected.txt` produced by HermiT, and
the reasoner's output must match byte-for-byte.

Setup (one-time):
```bash
bash sroiq/corpus/scripts/download-hermit.sh
```

This Gradle-resolves HermiT + ELK + OWLAPI's transitive dep tree
into `sroiq/corpus/.hermit/` (gitignored). Single fetch covers both
reasoners.

Regenerate the expected output for one fixture:
```bash
bash sroiq/corpus/scripts/regen-expected.sh alc-toy
```

Or for the whole corpus:
```bash
bash sroiq/corpus/scripts/regen-expected.sh
```

After regeneration, **review the diff**. Any change to
`expected.txt` must be tied to either an intentional ontology edit
or a documented HermiT version bump — never a silent drift.

The differential test runner is at
`crates/sroiq-conformance/tests/conformance.rs`:

```bash
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-conformance \
    --test conformance
```

---

## Determinism harness

Two layers, both in `sroiq-conformance`:

1. **Single-threaded 100× harness** —
   `canonical_facts_from_ontology` is run 100 times against the
   same ontology, asserting byte-identical output every time.
2. **Threaded harness** —
   `canonical_facts_from_ontology_with_threads(n)` is run for
   `n ∈ {1, 2, 4, 8}`, asserting byte-identical output across all
   thread counts.

Together they enforce the determinism contract documented in
[DEVELOPING.md](./DEVELOPING.md#determinism-contract).

Run:
```bash
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-conformance \
    --test conformance -- determinism
```

A failing run in the threaded harness usually means a `FxMap` was
populated from a parallel iterator without `IndexedParallelIterator`
ordering, or a sat-cache hit fired before its `Pending` cell was
resolved (thundering-herd guard regression).

---

## Benchmarks

### Criterion microbenches

Five benches under `crates/sroiq-bench/benches/`:

| Bench           | Measures                                              |
|-----------------|-------------------------------------------------------|
| `compile.rs`    | `CompiledOntology::compile` per-fixture wall.         |
| `classify.rs`   | `ReasonerSession::classify` (cold + warm).            |
| `realize.rs`    | `ReasonerSession::realize`.                           |
| `sat.rs`        | Single-shot `is_satisfiable`.                         |
| `precondition.rs` | `OracleSession::evaluate` across delta sizes 0/1/4/16. |

Run:
```bash
cargo bench --manifest-path sroiq/Cargo.toml
```

Or one bench:
```bash
cargo bench --manifest-path sroiq/Cargo.toml --bench classify
```

Filter by ID:
```bash
cargo bench --manifest-path sroiq/Cargo.toml --bench classify -- pizza
```

PR-level smoke test (fast, criterion `--quick` mode):
```bash
cargo bench --manifest-path sroiq/Cargo.toml -- --quick
```

### Head-to-head binaries

`bench-vs-hermit` and `bench-vs-elk` are deliberately **not**
criterion benches — each external invocation pays full JVM startup,
and criterion's warm-process model would amortise it away. Each
binary times the end-to-end "external user of HermiT/ELK" path
(JVM startup included) so the comparison reflects what users see.

```bash
cargo run --release --manifest-path sroiq/Cargo.toml \
    --bin bench-vs-hermit -- --fixtures pizza
cargo run --release --manifest-path sroiq/Cargo.toml \
    --bin bench-vs-elk    -- pizza
```

For ad-hoc ontologies:
```bash
cargo run --release --manifest-path sroiq/Cargo.toml \
    --bin bench-vs-elk -- --label DOID --ontology /path/to/doid.ofn

# Relaxed-EL apples-to-apples for ontologies with non-EL stragglers
cargo run --release --manifest-path sroiq/Cargo.toml \
    --bin bench-vs-elk -- --relaxed-el --label DOID --ontology /path/to/doid.ofn
```

The `bench-threads` binary sweeps `classify_with_threads(n)` for
`n ∈ {1, 2, 4, 8}` to validate the v2 acceptance criterion for
concurrency:

```bash
cargo run --release --manifest-path sroiq/Cargo.toml \
    --bin bench-threads -- pizza
```

### Generating SNOMED-shape fixtures

```bash
cargo run --release --manifest-path sroiq/Cargo.toml \
    --bin gen-snomed-ofn -- 100000 > /tmp/snomed-100k.ofn
cargo run --release --manifest-path sroiq/Cargo.toml \
    --bin bench-vs-elk -- --relaxed-el \
        --label "SNOMED-100K" --ontology /tmp/snomed-100k.ofn
```

Local numbers: 10K 20ms vs ELK 790ms (39×); 100K 297ms vs ELK
2.29s (7.7×); 250K 1.25s vs 5.26s (4.2×). Caveat: synthetic shape,
not real SNOMED CT.

---

## Regression gate

The Phase 15 chunk 4 regression gate compares each criterion bench's
`new/estimates.json` against `previous/estimates.json` and fails if
any test regressed by more than the threshold (default 10%):

```bash
bash sroiq/corpus/scripts/check-bench-regression.sh \
    sroiq/target/criterion 10
```

In CI, the nightly job persists `target/criterion` via
`actions/cache` between runs so the comparison is meaningful.
Bumps are not enforced — only regressions trigger the gate.

To establish a new baseline (e.g. after a perf improvement),
update the numbers in
[`docs/design/sroiq-reasoner/BENCHMARKS.md`](../../docs/design/sroiq-reasoner/BENCHMARKS.md)
and let the next nightly write the new criterion JSON.

---

## CI walkthrough

The GitHub Actions workflow at `.github/workflows/ci.yml` runs:

| Job               | Triggers        | What it runs |
|-------------------|-----------------|--------------|
| `rust-workspace`  | every push / PR | `cargo build --locked --workspace`, debug + release test suites, 100× determinism harness, and `cargo clippy --workspace --all-targets -- -D warnings`. |
| `lean-proofs`     | every push / PR | Lean 4 `v4.36.0` kernel verification (`cd paper/lean && ./verify.sh`) and `sha256sum -c paper/SHA256SUMS.txt`. |

Manual x86_64 head-to-head runs against Konclude live in
`.github/workflows/konclude-benchmark.yml` (`workflow_dispatch`).

---

## Reproducing failures locally

### "Conformance test X failed in CI"

```bash
git fetch && git checkout <commit>
bash corpus/scripts/download-hermit.sh
cargo test -p sroiq-conformance --test conformance -- <test-name>
```

If still failing, see
[DEVELOPING.md → Soundness divergence vs HermiT](./DEVELOPING.md#soundness-divergence-vs-hermit).

### "Clippy fails on PR"

```bash
cargo clippy --manifest-path sroiq/Cargo.toml --workspace \
    --all-targets -- -D warnings
```

The threshold knobs in `sroiq/clippy.toml` are documented; bumping
them is acceptable for new intentional violations but should land in
the same PR with the rationale in the clippy.toml comment.

### "Determinism harness flapped"

Most likely a parallel-collect that lost ordering or a sat-cache
race. Force single-threaded to confirm:

```bash
RAYON_NUM_THREADS=1 cargo test --manifest-path sroiq/Cargo.toml \
    -p sroiq-conformance --test conformance -- determinism
```

If it passes single-threaded but flaps multi-threaded, look at any
`par_iter().collect::<FxMap<_,_>>()` — the FxMap sees insertion in
arbitrary order. Use `par_iter().collect::<Vec<_>>()` then sort, or
`IndexedParallelIterator::collect_into_vec`.

### "Fuzz target found a panic"

```bash
cd sroiq/fuzz
cargo +nightly fuzz run <target> corpus/<target>/<artifact>
```

Then minimise:
```bash
cargo +nightly fuzz tmin <target> corpus/<target>/<artifact>
```

Add the minimised case as a unit test in the offending crate, fix
the bug, and commit both the artifact (as a corpus seed) and the
test.

### "Bench regressed >10% on the gate"

```bash
cargo bench --manifest-path sroiq/Cargo.toml
bash sroiq/corpus/scripts/check-bench-regression.sh \
    sroiq/target/criterion 10
```

The gate output points to the offending bench. Re-run with
`time-classify --iters 5` and a profiler (see
[DEVELOPING.md → Performance regressions](./DEVELOPING.md#performance-regressions))
to localise.
