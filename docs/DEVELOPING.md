# Developing the SROIQ reasoner

Architecture, conventions, and the things you need to know to make
sound changes. Pair with [USING.md](./USING.md) (API surface) and
[TESTING.md](./TESTING.md) (test gauntlet).

## Contents

- [Architecture](#architecture)
- [Phase plan](#phase-plan)
- [Code conventions](#code-conventions)
  - [Determinism contract](#determinism-contract)
  - [Collections](#collections)
  - [Logging via tracing](#logging-via-tracing)
  - [Errors](#errors)
  - [Lints](#lints)
- [Debug env vars](#debug-env-vars)
- [Tracing setup](#tracing-setup)
- [Adding to the reasoner](#adding-to-the-reasoner)
  - [A new axiom shape](#a-new-axiom-shape)
  - [A new datatype](#a-new-datatype)
  - [A new OWL profile rule](#a-new-owl-profile-rule)
  - [A conformance fixture](#a-conformance-fixture)
  - [A benchmark](#a-benchmark)
- [Debugging recipes](#debugging-recipes)
  - [Soundness divergence vs HermiT](#soundness-divergence-vs-hermit)
  - [Non-determinism](#debugging-non-determinism)
  - [Performance regressions](#performance-regressions)
- [Workspace gotchas](#workspace-gotchas)

---

## Architecture

Eight crates plus a fuzz crate. Dependency DAG (sub → super):

```
sroiq-syntax  (no internal deps)
   ↑
   ├── sroiq-rbox
   │      ↑
   ├── sroiq-normalize ─────────────┐
   │      ↑                          │
   │      └── sroiq-tableau ←────────┘
   │              ↑
   ├── sroiq-io   │
   │      ↑       │
   ├── sroiq-conformance
   │      ↑
   ├── sroiq-bench
   └── sroiq-planning
```

Roles in one line each:

| Crate              | Role                                                                       |
|--------------------|----------------------------------------------------------------------------|
| `sroiq-syntax`     | AST + interner + `FxMap`/`FxSet`/`Polarity`/`DependencySet`. No reasoning. |
| `sroiq-normalize`  | NNF → structural xform → DL-clauses. Plus the absorption recogniser.       |
| `sroiq-rbox`       | Role hierarchy → equivalence quotient → simple-role analysis → role NFAs → super-role closure → Brzozowski DFAs. |
| `sroiq-tableau`    | Hypertableau: ABox / ground index / DL-clause matcher / expansion rules / trail+backjump / blocking / NI-rule / nominal-merge / EL-RL-QL fast paths / services API / explanations / cancellation / parallel classify+realize. |
| `sroiq-io`         | OFN, OWL/XML, RDF/XML, Turtle parsers + emitters. Imports resolution. Parallel parse via rayon. |
| `sroiq-conformance`| Differential test harness, OWL 2 corpus runner, canonical-fact diff, determinism harness. Toy + real ontologies. |
| `sroiq-bench`      | criterion benches + `bench-vs-{elk,hermit}` + `time-classify` + thread sweep. |
| `sroiq-planning`   | PDDL ↔ SROIQ mapping, `OracleSession`, `:init` splicer.                    |

The `sroiq-fuzz` cargo-fuzz package sits outside the workspace under
`sroiq/fuzz/` so its `panic = abort` profile doesn't leak into the
main build.

The reasoner is **synchronous** at the public API. Internal
parallelism is allowed (rayon for classification + realize + parse +
compile) but never exposed as `async`. PLAN §1.

## Phase plan

The implementation followed a staged plan
([PLAN.md](../../docs/design/sroiq-reasoner/PLAN.md)):

| Phase | Scope                                                                          |
|------:|--------------------------------------------------------------------------------|
| 1     | Workspace bootstrap, `sroiq-syntax`, `sroiq-normalize` foundations.            |
| 2     | RBox: hierarchy, automata, super-role closure.                                 |
| 3     | Tableau core: clauses, ground index, ALCH driver.                              |
| 4     | SROIQ branching, blocking, NI-rule, nominal-merge.                             |
| 5–6   | Reasoning services + EL fast path + explanation + locality-based ⊥-modules.   |
| 8     | Test harness + determinism + proptest + cargo-fuzz + Pizza differential + CI. |
| 9     | I/O: OFN, OWL/XML, RDF/XML, Turtle, parallel parse.                            |
| 10    | Datatypes + facets + DataAtMost cardinality.                                   |
| 11    | OWL 2 EL / RL / QL fast paths.                                                 |
| 12    | `ReasonerSession` + `CompiledOntology` + incremental clausify.                 |
| 13    | Absorption + edge materialisation (TBox + RBox).                               |
| 14    | Concurrent classify + realize + cooperative cancellation.                      |
| 15    | Benchmarks: criterion, `bench-vs-{elk,hermit}`, regression gate, relaxed-EL.   |
| 16    | PDDL planner integration (16a materialise; 16b oracle session).                |

The README at
[`docs/design/sroiq-reasoner/README.md`](../../docs/design/sroiq-reasoner/README.md)
keeps a dated changelog; PLAN.md is the master synthesis. ADRs in
`docs/design/sroiq-reasoner/decisions/` lock in design choices that
were debated during a phase.

---

## Code conventions

### Determinism contract

PLAN §1.3. The reasoner is deterministic by construction. Two runs
over the same ontology produce byte-identical output, including:

- `ClassHierarchy::direct_subsumptions` (BTreeSet) and
  `equivalence_classes` (lexicographically sorted within an
  equivalence class).
- `Realization::assertions` (BTreeSet).
- `Proof::render_text()`.
- Canonical-fact output for the conformance harness.

Mechanically:
- Iteration order is **insertion order** (`FxMap`, `IndexSet`) or
  **sorted** (`BTreeMap`, `BTreeSet`). Never `std::HashMap` /
  `std::HashSet` (the workspace's `clippy.toml` bans them).
- Slotmap keys are allocated sequentially from 0; iteration order
  matches insertion order.
- Concurrent classify uses `IndexedParallelIterator::collect` so
  result ordering is independent of thread schedule.
- Random axiom synthesis (e.g. structural fresh names) is
  content-addressed: the same DL-clause body produces the same
  fresh name across sessions.

### Collections

Use `sroiq_syntax::FxMap<K, V>` and `FxSet<T>`. They alias:

```rust
pub type FxMap<K, V> = indexmap::IndexMap<K, V, fxhash::FxBuildHasher>;
pub type FxSet<T>    = indexmap::IndexSet<T, fxhash::FxBuildHasher>;
```

— deterministic iteration via `IndexMap` insertion order, `FxHasher`
for speed (no DoS-resistance needed; we control inputs).

For shared concurrent state use `dashmap::DashMap<_, _, FxBuildHasher>`
(see the sat-verdict cache in `services.rs`).

### Logging via tracing

The `tracing` crate is the single sink. **Never use** `println!` /
`eprintln!` in library or test code; the workspace was scrubbed in
commit `d957192` and will fail review on regressions.

```rust
use tracing::{trace, debug, info, warn, error};

debug!(
    target: "sroiq_tableau::engine",
    n = ?node_id, c = ?concept,
    "asserting ground concept"
);
```

Conventions:
- `trace`: per-rule firings, per-edge propagation.
- `debug`: per-step decisions ("clash on…", "blocked by…").
- `info`: phase boundaries (compile start/end).
- `warn`: sound-but-incomplete fallbacks (`classify_relaxed_el`
  dropping a non-EL axiom; `Consistency::Unknown` on checker
  errors).
- `error`: programming bugs that abort the run.

Targets are crate paths; `target: "sroiq_tableau::engine"` filters
finer than crate-level.

### Errors

- Public `Result<_, ReasonerError>` for the reasoner API.
- I/O errors are crate-local (`OfnParseError`, `XmlParseError`,
  `RdfLoadError`).
- Variant-large enums use `large-error-threshold = 256` in
  `clippy.toml`; revisit if a variant grows past that.
- Soundness fallbacks return `*Result::Unknown` rather than `Err`
  (see `SatisfiabilityResult`, `SubsumptionResult`, `Consistency`).
  An `Err` should be reserved for genuine failures (ABox inconsistent
  for the wrong reason, parser error, etc.).
- Consistency fallbacks must also populate `ConsistencyReport` with at least
  one `IncompletenessReason`; never add a new `Unknown` exit that leaves
  operators with an opaque verdict. Resource exits distinguish the saturation
  iteration ceiling from the tableau node ceiling and retain the exact-run
  `SearchProfile`.
- Public satisfiability, subsumption, and instance-entailment workflows that
  expose `Unknown` or `IncompleteReasoning` should also offer a `QueryReport`
  path. Preserve optimized definitive shortcuts; rerun only an incomplete
  answer through a fresh diagnostic tableau so cached `Unknown` values never
  become the sole copy of their cause.
- Reusable worker-local reasoners that retain a saturated seed or completion
  must key that state by the compiled snapshot, `ForallMode`, and population
  policy, plus `ReasoningLimits`. Unsaturated templates may instead restamp
  all three settings before every probe. Policy builders must detach
  verdict/model/pseudo-model and checked-consequence caches because `Unknown`
  is performance-path dependent and `CrossCheck` must execute its own path.
- Tableau-node, proof-DAG-node, open-branch, retained-firing, incremental
  universal-token, and iteration ceilings belong in session/reasoner-owned
  `ReasoningLimits`.
  `SROIQ_MAX_TABLEAU_NODES`, `SROIQ_MAX_PROOF_NODES`,
  `SROIQ_MAX_OPEN_BRANCHES`, `SROIQ_MAX_RETAINED_FIRINGS`,
  `SROIQ_MAX_FORALL_TOKENS`, and `SROIQ_MAX_TABLEAU_ITERATIONS` are cached
  process defaults only. Preserve
  explicit zero builder values as deliberate diagnostic halts, and keep every
  resource exit mapped to a precise `IncompletenessReason::ResourceLimit`.
  Check branch snapshot limits before cloning the live agenda; cadence-only
  checks cannot prevent a single oversized allocation. Universal tokens need
  the same pre-insertion discipline because one propagation call can traverse
  a large DFA-state × ABox-node product before the next loop poll. Bulk
  cardinality rules must project their entire witness batch before reserving a
  `Vec` or creating the first node. NI name pools are sequential ranges rather
  than per-name vectors; they are bounded before minting, survive ordinary
  branch backjumps, and roll back only at explicit reusable-probe checkpoints.
  Synthetic probe roots must use the trail-aware tableau allocator. Reserve
  IDs with checked arithmetic relative to the compiled individual frontier;
  never cast an interner count or add a probe counter with `as u32`/unchecked
  `+`.
- New public failures must map to a stable `ReasonerErrorCode`, provide an
  operator-readable `Display` message, and preserve an underlying error via
  `std::error::Error::source` when one exists. Do not make API consumers parse
  debug output to distinguish invalid input, incompleteness, and capacity.
- Cancellation checkpoints must call `CancellationToken::is_cancelled`, not
  read internal state, so absolute deadlines and explicit cancellation have
  identical coverage. Public service methods continue to return
  `ReasonerError::Cancelled`; callers distinguish the winning cause through
  the token's stable `CancellationReason`. Every terminal tableau verdict and
  exact pre-tableau shortcut must pass the shared terminal guard so neither
  cancellation nor state-size limits can be bypassed by a short path.

### Lints

`cargo clippy --workspace --all-targets -- -D warnings` is the gate.
The `sroiq/clippy.toml` config relaxes two thresholds with comments
explaining why:

- `too-many-arguments-threshold = 8` — the `fire_data_*` rule firers
  take 8 args by design.
- `large-error-threshold = 256` — `ElError::AxiomOutsideEl` carries
  a diagnostic `Axiom` (~160 bytes); boxing every error path is not
  worth a stylistic lint.

`disallowed-types` bans `std::collections::HashMap` / `HashSet`
(use `FxMap` / `FxSet`).

---

## Debug env vars

| Variable                         | Effect                                                                |
|----------------------------------|-----------------------------------------------------------------------|
| `SROIQ_BINARY_ABSORPTION=0`      | Disable Phase 13 int.3 binary-absorption hook (default ON).           |
| `SROIQ_COMPILE_PHASES=1`         | Print per-phase compile timing (rbox / clausify / absorption).        |
| `SROIQ_PARALLEL_PARSE=1`         | Use the chunked rayon OFN parser in `time-classify`.                  |
| `SROIQ_PARALLEL_PARSE_PHASES=1`  | Per-phase logging in the parallel parser.                             |
| `SROIQ_MAX_TABLEAU_NODES=N`      | Positive default node ceiling for new reasoners (default 2,000,000).  |
| `SROIQ_MAX_TABLEAU_ITERATIONS=N` | Positive default iteration ceiling for new reasoners (default 1,010,000). |
| `SROIQ_MAX_PROOF_NODES=N`        | Positive default live proof-node ceiling (default 4,000,000).         |
| `SROIQ_MAX_OPEN_BRANCHES=N`      | Positive default open disjunctive-branch ceiling (default 65,536).   |
| `SROIQ_MAX_RETAINED_FIRINGS=N`   | Positive live + snapshotted firing ceiling (default 2,000,000).      |
| `SROIQ_MAX_FORALL_TOKENS=N`      | Positive incremental universal-token ceiling (default 2,000,000).   |
| `CLASSIFY_THREADS=N`             | `time-classify` thread count (default: serial classify).              |
| `CLASSIFY_RELAXED_EL=1`          | Route `time-classify` through `classify_relaxed_el`.                  |
| `CLASSIFY_LOOP_N=N`              | `seed-bench` loop iterations.                                         |
| `SNOMED_PROBE_MAX=N`             | `snomed_shaped_classify_scaling_probe` cap (default 2000 in CI).      |
| `RUST_LOG=sroiq_tableau=debug`   | Standard `tracing-subscriber` filter (see [Tracing setup](#tracing-setup)). |
| `RUST_BACKTRACE=1`               | Standard Rust backtrace on panic.                                     |

Audit counters (read via `tracing::debug` or test asserts):

| Counter                        | What it measures                                            |
|--------------------------------|-------------------------------------------------------------|
| `compile_count`                | Compiles since session creation.                            |
| `el_classify_count`            | EL fast-path classify invocations.                          |
| `el_realize_count`             | EL fast-path realize invocations.                           |
| `el_incremental_update_count`  | Delta-driven EL re-saturations.                             |
| `rl_classify_count`            | RL fast-path classify invocations.                          |
| `ql_classify_count`            | QL fast-path classify invocations.                          |
| `parallel_sat_queries_fired`   | Sat queries served by the rayon classify pool.              |
| `parallel_realize_queries_fired` | Realize queries served in parallel.                       |
| `realize_call_counts`          | Per-individual realize calls (saturated_named_labels view). |
| `ReasonerSession::satisfiability_cache_stats` | Per-session ready/coalesced hits, misses, admission skips, entries, and bytes. |
| `ReasonerSession::subsumption_cache_stats` | Per-session named-pair cache telemetry with the same dimensions. |

Process counters have `reset_*` test companions. Cache snapshots are monotonic
for a session and its clones; a policy change that detaches caches starts fresh
telemetry. See `crates/sroiq-tableau/src/services.rs` and the `el.rs` / `rl.rs`
/ `ql.rs` files.

---

## Tracing setup

For binaries, install `tracing-subscriber` once at startup:

```rust
fn main() {
    tracing_subscriber::fmt()
        .with_env_filter(tracing_subscriber::EnvFilter::from_default_env())
        .init();

    // ... your program
}
```

```bash
RUST_LOG=sroiq_tableau::engine=trace,sroiq_normalize=debug \
    cargo run --release --bin time-classify -- ontology.ofn
```

Useful filters:
- `RUST_LOG=sroiq_tableau=debug` — every assert + clash + blocking
  decision.
- `RUST_LOG=sroiq_tableau::el=trace` — every EL completion-rule
  firing.
- `RUST_LOG=sroiq_normalize::absorption=debug` — see which axioms
  the absorption pre-pass classifies as binary / domain / range /
  nominal / role.
- `RUST_LOG=sroiq_io::ofn=debug` — parser progress on large files.

For tests, use `tracing-test`:

```rust
#[traced_test]
#[test]
fn my_test() {
    // tracing output captured by the test harness, printed only on
    // failure.
}
```

---

## Adding to the reasoner

### A new axiom shape

If the new axiom type is a SROIQ-expressible rewrite of existing
shapes (e.g. `EquivalentClasses(C, D)` ⇒ `SubClassOf(C, D)` +
`SubClassOf(D, C)`), do the rewrite in the structural transformer
(`crates/sroiq-normalize/src/structural.rs`) and you're done.

For genuinely new axiom kinds:

1. **AST** — add a variant to `Axiom` in
   `crates/sroiq-syntax/src/axiom.rs`. Update the 250+ exhaustive
   matches across the workspace; clippy and rustc will list them.
2. **Polarity** — extend `polarity::flip_axiom` if the new shape can
   appear in negated form (e.g. via `ObjectComplementOf`).
3. **NNF** — extend `nnf::push_axiom` if the shape needs negation
   pushed to literals.
4. **Structural transform** — extend
   `structural::transform_axiom` if the axiom needs flattening into
   simpler shapes (factor out fresh names for nested subexpressions).
5. **Clausifier** — extend
   `clausify::Clausifier::clausify_axiom` to emit DL-clauses
   (`body → head`). Prefer Horn (single-head) form when sound.
6. **Absorption** — extend
   `crates/sroiq-normalize/src/absorption.rs` if the shape can be
   absorbed (consumed at compile / init time, no runtime clauses).
   The pass already handles binary, domain, range, nominal, role,
   role-pair-disjoint, role-characteristic, and inverse forms.
7. **Tableau** — if the absorbed form needs a reactive hook, add it
   in `crates/sroiq-tableau/src/reasoner.rs::AlchReasoner::inject_*`.
   Trail every state change via `TrailEntry::*` so backjumps undo
   it; consult `crates/sroiq-tableau/src/trail.rs`.
8. **EL/RL/QL** — extend the corresponding `el.rs` / `rl.rs` /
   `ql.rs` if the shape is expressible in that profile. Update
   `is_in_el` / `is_in_rl` / `is_in_ql` profile predicates.
9. **OFN parser** — extend `crates/sroiq-io/src/ofn.rs` to recognise
   the new keyword.
10. **OWL/XML + RDF** — extend `xml.rs` and `rdf.rs` similarly.
11. **OFN emitter** — extend `crates/sroiq-io/src/emit.rs`.
12. **Tests** — add a fixture under `corpus/owl2-tests/<name>/` and
    a unit test in the relevant crate. See
    [TESTING.md](./TESTING.md#owl-2-conformance-corpus).

### A new datatype

`crates/sroiq-syntax/src/datatype/`:

1. Add a `Datatype::*` variant if it's a built-in (`xsd:foo`).
2. Implement `DatatypeChecker` in
   `crates/sroiq-syntax/src/datatype/checker.rs`:
   ```rust
   pub trait DatatypeChecker: Send + Sync {
       fn accepts_lexical(&self, lex: &str) -> bool;
       fn lexical_equality(&self, a: &str, b: &str) -> Option<bool>;
       fn satisfies_facet(&self, lex: &str, f: &Facet) -> Result<bool, FacetError>;
       fn canonical_lexical(&self, lex: &str) -> Option<String> { None }
   }
   ```
   `Send + Sync` is required (Phase 14 parallel classify). Implement
   `canonical_lexical` if your datatype has multiple lexical forms
   for the same value (e.g. `"+18"` vs `"18"`); the registry calls
   it on insert so functional-property clashes don't fire on
   value-equal-but-lexically-distinct inputs.
3. Register in `CheckerRegistry::default_for_workspace()`.
4. Add facet semantics (`min/maxInclusive`, `min/maxExclusive`,
   `length`, `minLength`, `maxLength`, `pattern`, `totalDigits`,
   `fractionDigits`).
5. Tests: 4–8 sentinel tests covering accept / reject / facet /
   canonical-lex / cross-checker mismatch.

### A new OWL profile rule

The fast paths are in `el.rs`, `rl.rs`, `ql.rs`. To add an EL
completion rule (CR1–CR6 are present; new rules go in the same
shape):

1. Find the rule in the W3C OWL 2 EL spec.
2. Add a `fire_<rule>` method on `ElSaturation`.
3. Wire its triggers into `saturate`'s main loop.
4. Add an array-backed index if the rule has a fast lookup key
   (mirror `cr1_by_lhs`, `cr2_by_first`, etc.).
5. Update `is_in_el` if the rule introduces new accepted axiom
   shapes.

For RL/QL: the W3C-defined rule sets are in
[OWL 2 Profiles §4.3 (RL)](https://www.w3.org/TR/owl2-profiles/#OWL_2_RL)
and [§4.4 (QL)](https://www.w3.org/TR/owl2-profiles/#OWL_2_QL). The
RL fast path implements 13/80 W3C RL rules; the QL fast path implements
11. Track coverage in PLAN.md / README.md when extending.

### A conformance fixture

```
sroiq/corpus/owl2-tests/<your-test-name>/
├── premise.ofn        # required — the input ontology in OFN
├── type.txt           # required — one of:
│                      #   CONSISTENCY
│                      #   INCONSISTENCY
│                      #   POSITIVE_ENTAILMENT
│                      #   NEGATIVE_ENTAILMENT
└── conclusion.ofn     # required for *_ENTAILMENT only
```

Verdict semantics match the W3C OWL 2 conformance spec:

- `POSITIVE_ENTAILMENT` — passes iff `premise ∪ {¬conclusion}` is
  inconsistent. The runner generates the negation automatically for
  ABox-shape conclusions.
- `NEGATIVE_ENTAILMENT` — passes iff `premise ∪ {¬conclusion}` is
  consistent.

Pick names that read well as test IDs (kebab-case): e.g.
`functional-property-merge-clash`, `data-property-domain-via-equiv`.

The harness picks them up automatically. See
[TESTING.md](./TESTING.md#owl-2-conformance-corpus).

### A benchmark

For criterion (microbench, in-process):

1. Add a file under `crates/sroiq-bench/benches/<name>.rs`.
2. Reference it from `crates/sroiq-bench/Cargo.toml`:
   ```toml
   [[bench]]
   name    = "yourbench"
   harness = false
   ```
3. Run via `cargo bench --manifest-path sroiq/Cargo.toml`.

For end-to-end head-to-head with an external reasoner:

1. Add a binary under `crates/sroiq-bench/src/bin/<name>.rs` and a
   `[[bin]]` entry in the manifest.
2. Mirror `bench-vs-elk` / `bench-vs-hermit` for canonical-fact diff +
   wall-clock timing.
3. Wire into the nightly job in `.github/workflows/rust.yml`.
4. Update `corpus/scripts/check-bench-regression.sh` with a
   threshold if the bench is on the regression gate.

---

## Debugging recipes

### Soundness divergence vs HermiT

A conformance test fails because our verdict differs from
HermiT's. Workflow:

1. Reproduce the minimal fixture: copy the failing ontology to a
   scratch directory, drop axioms one at a time, re-run until the
   smallest case still diverges.
2. Find which side is right:
   ```bash
   bash corpus/scripts/regen-expected.sh corpus/owl2-tests/<name>
   ```
   regenerates the expected verdict via HermiT. If our verdict
   matches HermiT's regenerated one, the divergence is in our
   `expected.txt` (not the reasoner). Otherwise:
3. Trace the offending derivation:
   ```bash
   RUST_LOG=sroiq_tableau=trace cargo test \
       --manifest-path sroiq/Cargo.toml \
       -p sroiq-conformance \
       <your-fixture-name>
   ```
4. The CDBJ accumulator (`reasoner.rs`) is the most common cause of
   over-derivation. Look for `Justification::*` whose `parent_proof`
   was unwound by an earlier backjump but still appears in the final
   ABox. The Phase 13 int.3 stale-firing guard catches the common
   case; if you see a new shape, file a Task.
5. Common soundness traps:
   - `∀R.⊥` not recording a clash on the actual edge proof.
   - `≤k R.⊤` over-counting value-equal-but-lexically-distinct data
     literals (chunk 7B caveat).
   - Self-loops + cardinality (chunk 13/16 fixtures).

### Debugging non-determinism

Two runs over the same ontology produce different output. Possible
causes:

1. `std::collections::HashMap` slipped in. `cargo clippy` should
   catch it (`disallowed-types`).
2. Iterating a `FxMap` whose insertion order depends on a thread
   schedule. Audit your code path — does it merge a parallel result
   without sorting?
3. Slotmap key reuse (we never `remove`, only mark dead).

Tools:
- The 100× determinism harness in
  `crates/sroiq-conformance/src/lib.rs` runs N classifies and
  asserts byte-identical output.
- The threaded determinism harness does the same with
  `classify_with_threads(n)` for `n ∈ {1,2,4,8}`.
- `cargo test -p sroiq-conformance --test conformance` is the
  ground-truth.

### Performance regressions

`time-classify --iters 5` is the steady-state probe (see
[USING.md](./USING.md#time-classify)).

For per-phase breakdown:
```bash
SROIQ_COMPILE_PHASES=1 cargo run --release \
    --bin time-classify -- ontology.ofn
```

For per-rule profiling on macOS arm64, use **`sample(1)`**, not
`samply` — see the project's per-user memory note
`profiling_macos_arm64.md`. The high-level recipe:

```bash
cargo build --release --bin time-classify
./target/release/time-classify ontology.ofn --iters 5 &
PID=$!
sleep 0.5
sample $PID 5 -file profile.txt
wait $PID
```

The bench regression gate (Phase 15 chunk 4) lives at
`corpus/scripts/check-bench-regression.sh`. It compares against a
baseline cached by `actions/cache` in the nightly job; >10% slowdown
fails CI. To establish a new baseline, run the criterion benches
locally and commit the new numbers to
`docs/design/sroiq-reasoner/BENCHMARKS.md`.

---

## Workspace gotchas

- **Standalone workspace**: `sroiq` has no private repository dependencies;
  `sroiq-io` depends on crates.io `oxrdf`, `oxrdfxml`, and `oxttl`. Standard
  `cargo test --workspace` and `cargo clippy --workspace --all-targets` work
  directly from the repository root.
- **`sroiq-fuzz` is outside the workspace** — its `panic = abort`
  profile would conflict with the workspace's settings.
  Build with `cargo +nightly fuzz run` (see
  [TESTING.md](./TESTING.md#fuzz)).
- **OWL 2 conformance harness uses OFN, not RDF/XML**. The W3C suite
  is published in RDF/XML; we OFN-translate cases by hand or via
  `OwlToOfn.java`. Verdict semantics match the spec, so future
  RDF/XML translation drops in unchanged.
- **HermiT and ELK jars** live under `corpus/.hermit/` (gitignored).
  `bash corpus/scripts/download-hermit.sh` resolves both via Gradle
  in a single fetch.
- **Determinism is a contract, not best-effort**. If you find
  yourself reaching for a sort to "make output stable", check
  whether you should be using `FxMap`'s insertion order or
  `BTreeSet` instead. A sort-on-output is a compatibility wart; a
  proper container choice is a design decision.
