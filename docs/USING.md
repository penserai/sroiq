# Using the SROIQ reasoner

Library API and command-line tools, with worked examples. For
architecture and contributor workflow see [DEVELOPING.md](./DEVELOPING.md);
for the test suite see [TESTING.md](./TESTING.md).

## Contents

- [Library API](#library-api)
  - [Loading ontologies](#loading-ontologies)
  - [Compiling and sessions](#compiling-and-sessions)
  - [Request-scoped reasoning limits](#request-scoped-reasoning-limits)
  - [Definition preparation and symbol identity](#definition-preparation-and-symbol-identity)
  - [Checked countermodel reuse](#checked-countermodel-reuse)
  - [Classification](#classification)
  - [Realization](#realization)
  - [Single-shot queries](#single-shot-queries)
  - [Explanations](#explanations)
  - [Profile detection](#profile-detection)
  - [Cancellation](#cancellation)
  - [Concurrency](#concurrency)
  - [Determinism](#determinism)
- [Format support](#format-support)
- [Command-line tools](#command-line-tools)
- [Worked examples](#worked-examples)
  - [Pizza ontology](#pizza-ontology)
  - [Real OBO ontology with relaxed-EL](#real-obo-ontology-with-relaxed-el)
  - [PDDL planning with inferred preconditions](#pddl-planning-with-inferred-preconditions)

---

## Library API

Consistency, satisfiability, and subsumption results can be `Unknown` when
the reasoner reaches a resource limit or cannot complete datatype reasoning.
Boolean entailment APIs, precondition evaluation, justification evaluation,
and complete classification/realization return
`ReasonerError::IncompleteReasoning` when a required probe is inconclusive.
Treat this as an incomplete computation, not a negative entailment result.
The `try_is_inconsistent`, `try_is_satisfiable`, and `try_holds` conversions
preserve that distinction. Compilation reports illegal non-simple role use
as `ReasonerError::NonSimpleRoles`.

For an operable consistency boundary, call
`ReasonerSession::check_consistency_report()`. Its `ConsistencyReport` carries
the verdict, exact-run `SearchProfile`, and deterministic structured causes
such as `NormalizationLimit`, `DatatypeChecker`, `RoleProvenance`,
`DatatypeWitnessExhaustion`, or a specific iteration, tableau-node, proof-node,
open-branch, retained-firing, universal-token, NI-nominal, or synthetic-
individual resource limit.
Complete verdicts always have an empty cause list. The
`check_consistency_report_with_cancel` sibling preserves the same diagnostics
while honoring cooperative cancellation.

`ReasonerSession::is_satisfiable_report()` and
`ReasonerSession::is_subsumed_by_report()` provide the same boundary for
concept queries. `ReasonerSession::is_instance_of_report()` adds a
three-valued `EntailmentResult` for instance checks that would otherwise return
`ReasonerError::IncompleteReasoning`; its cancellation-aware sibling preserves
the same causes. These methods preserve the normal cache, validated-model, and
proof shortcuts. If those paths are incomplete, the report performs one fresh
diagnostic tableau run and returns its structured causes and `SearchProfile`.
Definitive first-pass answers carry an empty profile and cause list.

Changing `ForallMode`, the population-reasoning policy, or `ReasoningLimits`
detaches verdict and model caches from session clones. Reusable subsumption
and realization templates are keyed by the compiled snapshot, both policies,
and the limits, preventing a worker thread from resuming a completion
saturated under different settings.

All `ReasonerError` values implement `std::error::Error` and `Display`.
`ReasonerError::code()` returns a stable `ReasonerErrorCode`; use
`code().as_str()` for API status mapping and the formatted error for operator
logs. Normalization limits and incomplete answers remain distinct from invalid
input and resource exhaustion.

After a successful `ReasonerSession::apply_abox_delta`, direct queries and
realization see the same updated ontology. Session clones retain their prior
snapshot. A failed delta leaves the published session unchanged. See the
[September implementation status](../../docs/design/sroiq-reasoner/IMPLEMENTATION_STATUS_2026-09.md)
for current datatype limitations and remaining production milestones.

### Loading ontologies

The reasoner consumes a [`sroiq_syntax::Ontology`]. Pick the parser
that matches your input format:

```rust
use sroiq_io::{ofn, xml, rdf, parallel};
use sroiq_syntax::Ontology;

// OFN — OWL 2 Functional Syntax (the project's native format)
let ontology: Ontology = ofn::parse(&text).map_err(|errs| errs[0].clone())?;

// OFN — same parser, chunked rayon body for ontologies > ~1MB
let ontology: Ontology = parallel::parse(&text).map_err(|errs| errs[0].clone())?;

// OWL/XML  (.owx)
let ontology: Ontology = xml::parse_owlxml(&text)?;

// RDF/XML  (.rdf)
let ontology: Ontology = rdf::parse_rdfxml(bytes)?;

// Turtle   (.ttl)
let ontology: Ontology = rdf::parse_turtle(bytes)?;
```

OFN parser features:
- zero-copy where possible, depth limit, prefix shadowing, name cache
- error recovery: returns `Vec<ParseError>` so a single typo doesn't
  hide the rest of the file
- tolerates `Annotation(...)` axioms and RDF lang-tagged string
  literals (`"foo"@en`) at the OFN level, so OBO ontologies converted
  via `OwlToOfn.java` round-trip without preprocessing

The RDF/XML and Turtle loaders go through [`oxigraph`] and reify the
W3C OWL 2 Mapping to RDF Graphs. They support `propertyChainAxiom`,
`hasSelf`, `AllDisjointClasses`, blank-node restriction walking, and
reified `NegativePropertyAssertion`.

### Compiling and sessions

A [`ReasonerSession`] wraps a compiled snapshot
([`Arc<CompiledOntology>`]). One compile is amortised across many
queries; mutations go through `extend_with_augmentation` /
`extend_with_batch_augmentation`, which incrementally re-clausify and
re-extend indices instead of recompiling.

```rust
use sroiq_tableau::{ReasonerSession, CompiledOntology};
use std::sync::Arc;

// Easy path — compile + session in one go
let session = ReasonerSession::from_ontology(ontology)?;

// Manual path — share the compiled snapshot across threads / queries
let compiled: Arc<CompiledOntology> = Arc::new(CompiledOntology::compile(ontology)?);
let session = ReasonerSession::from_compiled(compiled.clone());
```

`CompiledOntology::compile` runs three independent passes in parallel:
RBox compile, clausify, absorption. Phase timings are gated behind
`SROIQ_COMPILE_PHASES=1` (see [DEVELOPING.md](./DEVELOPING.md#debug-env-vars)).

### Request-scoped reasoning limits

Use [`ReasoningLimits`] to give each reasoner or session its own tableau-node,
proof-DAG-node, open-branch, retained-firing, and saturation-iteration
ceilings, plus a pre-allocation ceiling for incremental universal-propagation
tokens. This is the preferred service boundary for tenant- or
request-specific work budgets because it does not mutate process environment
or leak policy between concurrent sessions.

```rust
use sroiq_tableau::{ReasonerSession, ReasoningLimits};

let limits = ReasoningLimits::new(
    250_000, // maximum observed tableau nodes per attempt
    200_000, // total saturation-iteration budget per query portfolio
    500_000, // maximum live proof-DAG nodes per attempt
    4_096,   // maximum simultaneously open disjunctive branches
    250_000, // live agenda plus all retained branch snapshots
    500_000, // live incremental universal-product tokens
);
let session = ReasonerSession::from_ontology(ontology)?
    .with_reasoning_limits(limits);

let report = session.check_consistency_report();
if !report.is_complete() {
    // ResourceLimit(TableauNodes), ResourceLimit(ProofNodes),
    // ResourceLimit(OpenBranches), ResourceLimit(RetainedFirings), or
    // ResourceLimit(ForallTokens), ResourceLimit(NiNominals),
    // ResourceLimit(SyntheticIndividuals), or ResourceLimit(SaturationIterations)
    // identifies the stopped resource.
}
```

`AlchReasoner::with_reasoning_limits` and `set_reasoning_limits` expose the
same control for direct reasoner users; both reasoners and sessions expose
`reasoning_limits()` for operational introspection. `ReasoningLimits::default()`
reads the cached process defaults:
`SROIQ_MAX_TABLEAU_NODES` (2,000,000),
`SROIQ_MAX_TABLEAU_ITERATIONS` (1,010,000), and
`SROIQ_MAX_PROOF_NODES` (4,000,000), `SROIQ_MAX_OPEN_BRANCHES` (65,536), and
`SROIQ_MAX_RETAINED_FIRINGS` (2,000,000), and `SROIQ_MAX_FORALL_TOKENS`
(2,000,000). Environment values must be positive;
zero or invalid environment values select the built-in default. Explicit
builder values may be zero: a zero iteration budget forces an immediate
structured `Unknown`; zero tableau/proof/firing limits stop a run once
corresponding live state is observed; zero open branches rejects the first
nondeterministic choice; and zero incremental universal tokens rejects the
first token before allocation. Branch and token limits are checked before the
potentially oversized allocation. Minimum-cardinality witness batches are
likewise projected against the tableau-node ceiling before reserving their
storage. Persistent nominal-introduction pools share that ceiling, use compact
checked name ranges instead of cardinality-sized vectors, and return
`ResourceLimit(NiNominals)` before mutation. NI pools survive branch retries as
required by the calculus but are restored to a checkpoint between independent
reusable probes. The same ceiling also derives the bounded edge budget used
for explicit universal-object-property closure.

Reusable classification probes reserve two checked IDs immediately after the
source individual frontier: one for one-shot probes and one for the trailed
reusable root; NI ranges begin after both. Reset removes the reusable root and
its lookup before reusing that slot. Exhaustion, wraparound, or a second probe
without the required reset returns `ResourceLimit(SyntheticIndividuals)`
instead of panicking or aliasing an existing individual.

Changing a session's limits detaches verdict, model, pseudo-model and checked
consequence caches. Worker-local templates are either restamped with the new
limits before use or rebuilt when they retain saturated state, so concurrent
sessions cannot inherit an answer computed under another budget. Validated
proof/model and profile-engine shortcuts may still answer without starting a
tableau. These ceilings are deterministic work/memory guards, not wall-clock
deadlines; combine them with [`CancellationToken`] for request cancellation.

### Definition preparation and symbol identity

Compilation normally uses a bounded shared graph for supported object-only
acyclic named definitions. It preserves the original immutable source, equation
IDs and public vocabulary, and emits both defining directions for private
wrappers. Unsupported data syntax uses bounded expansion; an admission miss
falls back to original compilation. Existing HasKey and nominal/counting guards
also retain original compilation. These fallbacks do not discard axioms.

For an explicit per-compile control without changing process environment, use
`CompiledOntology::compile_with_definition_preparation(ontology, policy)` with
`DefinitionPreparation::{Adaptive, Original, BoundedExpansion, Shared}` from
`sroiq_tableau`. Adaptive is the default: small expansions have a 65,536-unit,
depth-64 probe; larger admitted object definitions keep the shared graph.
Forced Shared is a differential control and may add substantial search work.
For ordinary compilation, `SROIQ_SHARED_DEFINITIONS=0` selects
bounded expansion and `SROIQ_DEFINITION_ELIMINATION=0` selects original
compilation. Changing preparation does not relax source role-legality checks or
the `Unknown` boundary.

Public IRIs and private concept/role labels have distinct identities in
`Interner`. `get_concept` and `get_role` look up public IRIs; a private diagnostic
label is not a public lookup key. Retain the ID returned by a private allocator
and use `resolve_concept`/`resolve_role` for its display label. Interning a public
IRI with the same text creates a separate public ID, including after an interner
clone. Structural and role-chain reuse require complete key equality; digest
labels alone never establish identity. Use `is_public_concept`, `is_public_role`,
and `is_named_individual` when projecting public results. Source IRIs beginning
with `__sroiq:` remain valid public names; anonymous identity does not depend on
an individual's display spelling.

### Checked countermodel reuse

Sessions retain fully source-validated finite interpretations to answer later
satisfiability and non-entailment queries without another SAT search. Retained
models belong to the exact original source snapshot; edits detach this state.
A model does not establish a positive entailment. Unsupported expressions,
finite UNSAT, cancellation and exhausted budgets remain misses for this path.

The default uses exact compact storage and a FIFO count cap of 128, subject to
the separate 16 MiB retained-model byte estimate. The count cap is clamped to
128; zero prevents model admission. The byte estimate includes the stored model
buffers, but excludes shared source storage, allocator bookkeeping and process
RSS. The immutable-program and concurrent-solver budgets remain separate.

Use consuming session builders to choose an explicit control:

```rust
// The previous storage/count policy, useful for matched measurements.
let legacy = session.clone()
    .with_compact_countermodels(false)
    .with_countermodel_capacity(8);

// A smaller compact portfolio under the same byte limit.
let compact = session.clone()
    .with_compact_countermodels(true)
    .with_countermodel_capacity(32);

// Disable retained-model shortcuts and admission together.
let without_model_reuse = session.with_countermodel_reuse(false);
```

Changing storage or count policy detaches query caches, models, programs and
worker pools from sibling session snapshots. New sessions read
`SROIQ_COMPACT_COUNTERMODELS` (`0` or `false` disables packing) and
`SROIQ_COUNTERMODEL_CAPACITY` (default 128). Builder values override those
settings. `countermodel_stats()` reports packing attempts/misses/time, compact
model count, configured capacity, retained bytes and solver work.

Every native finite-model solve also reserves process-wide admission before it
enters PicoSAT. The default process envelope is eight simultaneous owners and
2 GiB of reserved native allocator capacity, in addition to the existing
two-owner/512 MiB limit for one session lineage. Set
`SROIQ_NATIVE_PROCESS_OWNERS` and `SROIQ_NATIVE_PROCESS_BYTES` before the first
reasoner use to lower or raise the process envelope; values are capped at 64
owners and 16 GiB, and zero disables native admission without disabling the
complete tableau fallback. Under live contention, requests enter a bounded
process FIFO for up to 10 ms before taking the ordinary inconclusive fallback.
Set `SROIQ_NATIVE_PROCESS_WAIT_MS` before first use to change that bound; zero
disables waiting and values above 1,000 ms are capped. The FIFO admits at most
256 waiters, polls cancellation and the caller's existing deadline every
millisecond, and never waits for a full per-session lineage. The configuration
is frozen on first use.
`countermodel_stats().retained_sat` exposes current and peak process owners and
bytes, configured limits, aggregate process admission misses, current/lifetime
queue counts, the effective frozen wait/queue limits, admitted waits, timeouts,
cancellations, budget exits, lineage exits, queue-cap rejects and total wait
nanoseconds. These are conservative reservations rather than process RSS
measurements.

For an `OwnedValidatedModel`, `interpretation()` returns
`Cow<'_, Interpretation>`: expanded storage borrows, while compact storage
creates a caller-owned diagnostic expansion. Use `.as_ref()` for a borrow,
`.into_owned()` when a mutable copy is needed, and `object_count()` to avoid
expansion when only the carrier size is needed. There is no decoded cache.
Manually retained expanded models keep their existing Arc identity.

See the [representation and acceptance contract](../../docs/design/sroiq-reasoner/COMPACT_COUNTERMODELS_2026-10.md)
for packing limits, independent model checks and complete-task measurements.

### Classification

[`ReasonerSession::classify`] returns a [`ClassHierarchy`]:

```rust
let hierarchy = session.classify()?;

for (sub, sup) in &hierarchy.direct_subsumptions {
    println!("{sub:?} ⊑ {sup:?}");
}
for class in &hierarchy.unsatisfiable {
    println!("{class:?} is unsatisfiable");
}
for equiv_set in &hierarchy.equivalence_classes {
    println!("equivalent: {equiv_set:?}");
}
```

[`ClassHierarchy`] is `BTreeSet`-backed for deterministic iteration —
two runs over the same ontology produce byte-identical output. This
is the contract the conformance corpus enforces (100× determinism
harness).

Variants:
- `classify_relaxed_el()` — partition the ontology, route the EL
  subset through the fast path, drop non-EL residue with a
  `tracing::warn`. Sound but possibly incomplete; matches ELK's
  documented relaxed mode. Use for real OBO ontologies that contain
  a few non-EL axioms (DOID, GO).
- `classify_with_threads(n)` — rayon-parallel pair-tests across `n`
  worker threads. Determinism preserved via
  `IndexedParallelIterator::collect`.
- `classify_with_threads_and_cancel(n, &CancellationToken)` — same,
  cooperatively cancellable.

The reasoner picks the fastest sound path automatically:
**EL → RL → QL → SROIQ**. Profile detection lives in
[`sroiq_tableau::profile`].

### Realization

[`ReasonerSession::realize`] returns the most-specific named types
for every individual:

```rust
let realization = session.realize()?;
for (class, individual) in &realization.assertions {
    println!("{class:?}({individual:?})");
}
```

Threaded variants: `realize_with_threads(n)` and
`realize_with_threads_and_cancel(n, &token)`.

### Single-shot queries

```rust
use sroiq_tableau::{SatisfiabilityResult, SubsumptionResult};

// "Is concept C satisfiable in this ontology?"
match session.is_satisfiable(&concept_c)? {
    SatisfiabilityResult::Satisfiable   => { /* model exists */ }
    SatisfiabilityResult::Unsatisfiable => { /* C ⊑ ⊥ */ }
    SatisfiabilityResult::Unknown       => { /* checker error,
                                                 sound-but-incomplete */ }
}

// "Does C ⊑ D hold?" — anonymous concepts allowed (useful for
// CQs reformulated as subsumption tests).
match session.is_subsumed_by(&c, &d)? {
    SubsumptionResult::Subsumed    => {}
    SubsumptionResult::NotSubsumed => {}
    SubsumptionResult::Unknown     => {}
}

// Faster path when both sides are named
session.is_named_subsumed_by(c_name, d_name)?;

// "Is `a` an instance of `C`?"
session.is_instance_of(individual_a, &concept_c)?;
```

### Explanations

The proof DAG is built by construction (PLAN §5). Functions in
[`sroiq_tableau::services`] convert it to a [`Proof`] tree suitable
for rendering:

```rust
use sroiq_tableau::services::{
    explain_subsumption, explain_unsatisfiability,
    explain_inconsistency, explain_instance,
};

if let Some(proof) = explain_subsumption(&ontology, &c, &d)? {
    println!("{}", proof.render_text());
}
```

For minimal justifications (the smallest axiom set entailing a
conclusion):

```rust
use sroiq_tableau::{
    EntailmentQuery,
    find_one_minimal_justification,
    find_all_minimal_justifications,
    render_justification,
};

let query = EntailmentQuery::Subsumption { sub: c, sup: d };
if let Some(j) = find_one_minimal_justification(&ontology, &query)? {
    println!("{}", render_justification(&j, &ontology));
}
```

Locality-based ⊥-modules ([`sroiq_tableau::locality`]) prune the
ontology to the axioms relevant to a signature before justification
search; this is what keeps explanation tractable on large TBoxes.

### Profile detection

```rust
use sroiq_tableau::profile::{Profiles, detect_profiles, is_in_el};

let profiles: Profiles = detect_profiles(&ontology);
if profiles.el { /* EL fast path engaged automatically */ }
if profiles.rl { /* RL forward-chaining (13/80 rules) */ }
if profiles.ql { /* QL polynomial closure (11 rules) */ }

// Or check just one
let in_el = is_in_el(&ontology);
```

Routing inside `classify` is automatic; `detect_profiles` is for
diagnostic output (e.g. `time-classify` reports the first 5 non-EL
axioms when the EL path doesn't engage).

### Cancellation

```rust
use sroiq_tableau::{CancellationReason, CancellationToken, ReasonerError};
use std::time::{Duration, Instant};

let deadline = Instant::now()
    .checked_add(Duration::from_secs(30))
    .expect("30-second deadline is representable");
let token = CancellationToken::with_deadline(deadline);

match session.classify_with_threads_and_cancel(8, &token) {
    Ok(hierarchy) => { /* finished */ }
    Err(ReasonerError::Cancelled) => match token.cancellation_reason() {
        Some(CancellationReason::DeadlineExceeded) => { /* timed out */ }
        Some(CancellationReason::Explicit) => { /* caller cancelled */ }
        None => unreachable!("a cancelled call has a terminal token"),
    },
    Err(e) => return Err(e.into()),
}
```

`CancellationToken::new()` remains the manual-cancellation form; call
`cancel()` from any clone. Deadline tokens require no timer thread. The first
explicit cancel or elapsed-deadline observation wins atomically and is exposed
through `CancellationReason::as_str()` as `cancelled` or `deadline_exceeded`
for metrics/status mapping.

The token is polled inside the SROIQ tableau drain (every ~1024 iterations),
EL/RL/QL/SHIF fixpoints, finite-model workflows, and incremental publication
boundaries. The tableau rechecks at every terminal verdict boundary, including
exact finite-constraint shortcuts, so a short run cannot bypass a deadline
between its last amortised poll and result publication. Cancellation is
cooperative rather than hard preemption: an atomic rule body or native solve
already in flight finishes before the next checkpoint.

### Concurrency

[`ReasonerSession`] is `Send + Sync`. Verified by compile-time
witnesses in [`sroiq_tableau::concurrency_audit`].

Threaded operations:

| Method                          | Default                                             |
|---------------------------------|-----------------------------------------------------|
| `classify`                      | single-threaded (matches `classify_with_threads(1)`) |
| `classify_with_threads(n)`      | rayon ThreadPool cached on the session              |
| `realize`                       | single-threaded                                     |
| `realize_with_threads(n)`       | rayon, threaded determinism harness in tests        |

The shared sat-verdict cache uses
`dashmap::DashMap<_, _, FxBuildHasher>` with thundering-herd
protection (`CacheEntry::Pending(OnceCell)` / `Ready(V)`), so two
threads running the same satisfiability query never both saturate.

### Determinism

The contract: same input ontology + same query → byte-identical
output. Enforced by:

- `FxMap` / `IndexSet` everywhere (deterministic iteration order)
- `BTreeSet` for the public hierarchy types
- Slotmap keys allocated from 0 in insertion order
- `clippy.toml` bans `std::collections::HashMap` / `HashSet`
- 100× determinism harness in `sroiq-conformance`
- Threaded determinism harness for `classify_with_threads`

If you see non-determinism, it's a bug — file it. See
[DEVELOPING.md](./DEVELOPING.md#debugging-non-determinism) for
debugging tips.

---

## Format support

| Format        | Parse | Emit | Notes                                      |
|---------------|:-----:|:----:|--------------------------------------------|
| OFN (`.ofn`)  | ✅    | ✅   | Native; full coverage. Fuzz-tested.        |
| OWL/XML (`.owx`) | ✅ | ✅   | Annotation tolerance; full class expr.     |
| RDF/XML (`.rdf`) | ✅ | ❌   | Via oxigraph. Round-trip = parse + OFN emit. |
| Turtle (`.ttl`)  | ✅ | ❌   | Via oxigraph.                              |

Cross-format determinism is exercised by
`tests/proptest_parser.rs` (panic-free fuzz) and the `sroiq-conformance`
cross-format round-trip tests.

For real OWL/XML ontologies that need OFN form, run
`corpus/scripts/OwlToOfn.java` (OWLAPI-driven).

---

## Command-line tools

All under `cargo run --release --manifest-path sroiq/Cargo.toml --bin <name>`.

### `time-classify`

Profiles parse / compile / classify on one OFN file. Reports phase
timing and diagnostics for the SROIQ-vs-EL routing decision.

```bash
cargo run --release --bin time-classify -- ontology.ofn
cargo run --release --bin time-classify -- ontology.ofn --iters 5
```

`--iters N` re-runs `classify()` against the same compiled session N
times — useful for sampling-profiler steady-state windows. When the
EL fast path doesn't engage, the binary prints the first 5 non-EL
axioms so you can decide whether to add them or use
`classify_relaxed_el`.

Env knobs:
- `SROIQ_COMPILE_PHASES=1` — break compile down by phase (rbox /
  clausify / absorption).
- `SROIQ_PARALLEL_PARSE=1` — use the chunked rayon parser.
- `CLASSIFY_THREADS=N` — pass to `classify_with_threads`.
- `CLASSIFY_RELAXED_EL=1` — route through `classify_relaxed_el`.

### `bench-vs-hermit` / `bench-vs-elk`

Wall-clock head-to-head comparisons against external reasoners.
Both call out to the JVM via `corpus/scripts/HermitDriver.java` or
`corpus/scripts/ElkDriver.java` and time the end-to-end "external user
of HermiT/ELK" path (including JVM startup).

```bash
# One-shot: download HermiT + OWLAPI + ELK jars (writes to corpus/.hermit/)
bash corpus/scripts/download-hermit.sh

# Compare on a built-in fixture (alc-toy, existentials-toy, pizza-toy, pizza)
cargo run --release --bin bench-vs-hermit -- --fixtures pizza
cargo run --release --bin bench-vs-elk    -- pizza

# Compare on an arbitrary OFN ontology
cargo run --release --bin bench-vs-elk -- --label DOID --ontology /path/to/doid.ofn

# ELK relaxed-EL mode for ontologies with a few non-EL axioms
cargo run --release --bin bench-vs-elk -- --relaxed-el --label DOID --ontology /path/to/doid.ofn
```

Output is canonical-fact diff; mismatches print the first divergence.

### `bench-threads`

Sweeps `classify_with_threads(n)` for `n ∈ {1, 2, 4, 8}` to validate
the v2 acceptance criterion for concurrency (per-concept sat queries
inside a TBox-only seed).

```bash
cargo run --release --bin bench-threads -- pizza
```

### `gen-snomed-ofn`

Writes a synthetic SNOMED-shaped fixture as OFN. Used by
`bench-vs-elk` / `bench-vs-hermit` for scaling comparisons up to
500K concepts.

```bash
cargo run --release --bin gen-snomed-ofn -- 100000 > snomed-100k.ofn
```

### `parse-only`

Tight loop, OFN parse only. Suitable for `sample(1)` profiling
windows — runs N parses against the same source so a 5-second
sample lands inside the parser hot path.

```bash
cargo run --release --bin parse-only -- ontology.ofn 100
```

### Conformance corpus

Run the full OWL 2 conformance harness (130+ fixtures, parallel
runner via rayon):

```bash
cargo test --manifest-path sroiq/Cargo.toml -p sroiq-conformance --tests
```

Adding fixtures and the harness layout is documented in
[TESTING.md](./TESTING.md#owl-2-conformance-corpus).

---

## Worked examples

### Pizza ontology

The classic test case. Build the toy fixture in-process or load the
real OFN file from `corpus/pizza/ontology.ofn`.

```rust
use sroiq_io::ofn;
use sroiq_tableau::ReasonerSession;

let text = std::fs::read_to_string("sroiq/corpus/pizza/ontology.ofn")?;
let ontology = ofn::parse(&text).map_err(|errs| errs[0].clone())?;

let session = ReasonerSession::from_ontology(ontology)?;
let hierarchy = session.classify()?;

println!("Pizza hierarchy: {} concepts, {} direct edges, {} unsatisfiable",
    hierarchy.concepts.len(),
    hierarchy.direct_subsumptions.len(),
    hierarchy.unsatisfiable.len());
```

Differential against HermiT:
```bash
cargo run --release --bin bench-vs-hermit -- --fixtures pizza
```
Local numbers (M-series Mac): 5.92ms vs HermiT 237ms (~37×).

### Real OBO ontology with relaxed-EL

Real-world OBO ontologies (DOID, GO, ChEBI) carry a few non-EL
axioms (e.g. `∃R.(A ⊔ B)`, `InverseObjectProperties`). The strict
EL detector routes the entire ontology to the SROIQ tableau, which
is overkill. `classify_relaxed_el` partitions the ontology, routes
the EL subset through the fast path, and drops the residue.

```rust
let session = ReasonerSession::from_ontology(doid_ontology)?;
let hierarchy = session.classify_relaxed_el()?;
```

Local numbers: DOID (16K classes) 79ms vs ELK 5.25s (66×); GO (52K
classes) 504ms vs ELK 2.79s (5.5×). See
[`docs/design/sroiq-reasoner/BENCHMARKS.md`](../../docs/design/sroiq-reasoner/BENCHMARKS.md)
for the full table.

To convert OWL/XML OBO ontologies to OFN:
```bash
javac corpus/scripts/OwlToOfn.java -cp corpus/.hermit/*
java  -cp 'corpus/scripts:corpus/.hermit/*' OwlToOfn doid.owx doid.ofn
```

### PDDL planning with inferred preconditions

`sroiq-planning` provides a PDDL-shape oracle on top of the
reasoner. Preconditions can reference inferred facts (e.g. an action
applies to anything that is an instance of `Vegetarian`, not just
explicitly typed individuals).

```rust
use sroiq_planning::{
    OracleSession, PddlSroiqMapping, PlannerLiteral, PlannerDelta,
    NegationMode,
};

let session = ReasonerSession::from_ontology(ontology)?;
let mapping = PddlSroiqMapping::from_ontology(session.compiled())?;

let oracle = OracleSession::new(session, mapping)?
    .with_negation_mode(NegationMode::OpenWorld);

// Evaluate a precondition against an ABox delta produced by the planner
let lit = PlannerLiteral::ClassMember { class: "Vegetarian", individual: "p1" };
let delta = PlannerDelta::default();
let holds: bool = oracle.evaluate(&lit, &delta)?;
```

Batch evaluation amortises the delta translation:

```rust
let lits = [lit_a, lit_b, lit_c];
let results = oracle.evaluate_many(&lits, &delta)?;
```

Splice inferred facts into a PDDL `:init` block:

```rust
use sroiq_planning::{materialise_planning_facts, splice_init_facts};

let facts = materialise_planning_facts(session.compiled(), &mapping)?;
let updated_problem = splice_init_facts(&problem_pddl, &facts)?;
```

End-to-end example: `crates/sroiq-planning/tests/end_to_end.rs`
(CheesyPizza fixture; tiny BFS planner exercises the inferred-fact
oracle).

---

[`sroiq_syntax::Ontology`]: ../crates/sroiq-syntax/src/ontology.rs
[`oxigraph`]: https://github.com/oxigraph/oxigraph
[`ReasonerSession`]: ../crates/sroiq-tableau/src/services.rs
[`Arc<CompiledOntology>`]: ../crates/sroiq-tableau/src/reasoner.rs
[`ReasoningLimits`]: ../crates/sroiq-tableau/src/reasoner.rs
[`CancellationToken`]: ../crates/sroiq-tableau/src/cancel.rs
[`ClassHierarchy`]: ../crates/sroiq-tableau/src/services.rs
[`Proof`]: ../crates/sroiq-tableau/src/explanation.rs
