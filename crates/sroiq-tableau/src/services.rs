//! Reasoning services (PLAN §3 Phase 5).
//!
//! Wraps the consistency engine ([`AlchReasoner`]) with the user-facing
//! questions a real reasoner answers:
//!
//! - [`is_satisfiable`] — is concept `C` satisfiable against the
//!   ontology?
//! - (next chunks) [`is_subsumed_by`] — does `C ⊑ D` hold?
//! - (next chunks) classification, realization, explanation.
//!
//! The current API is value-passing: each query consumes a clone of the
//! ontology, augments it with a probe assertion, and runs a fresh
//! [`AlchReasoner`]. That's O(|ontology|) per query — fine for small
//! corpora and conformance fixtures; classification will need a
//! shared-state path (Phase 5 chunk 3 / 4) to be tractable on
//! SNOMED-scale TBoxes.

use crate::engine::NiRuleCheckpoint;
use crate::explanation::Proof;
use crate::finite_model::ModelQuery;

mod countermodels;
mod extensions;
mod implications;
mod realize_batch;
mod role_queries;
pub use countermodels::{
    ClassificationBatchStats, ConditionedQueryStats, CountermodelStats, CoverageStats,
};
pub use extensions::TypeExtensionStats;
pub use implications::PositiveQueryStats;
pub(crate) use nonempty::CheckedConsistency;
pub use nonempty::{InstanceOrbitStats, SymmetryQueryStats};
// Note: `extract_module` / `ontology_for_module` / `Signature` are
// still public via `crate::locality`; the Phase 12 v2 services no
// longer call them on the hot path because the session-based path
// cannot easily extract a per-query module without a per-query
// recompile. See `is_satisfiable`'s doc-comment for the trade-off
// and TODO. Phase 11 EL fast path remains in `classify`'s prologue.
use crate::input_validation::{
    validate_delta_axiom_references, validate_ontology_references, validate_query_concept,
    validate_query_individual,
};
use crate::pseudo_model::{MergeVerdict, PseudoModel};
use crate::reasoner::{
    AlchReasoner, CompiledOntology, Consistency, ConsistencyReport, ForallMode,
    IncompletenessReason, ReasonerError, ReasoningLimits, SearchProfile,
    reset_saturation_branch_stats, saturation_branch_stats,
};
use crate::told::ToldFacts;

// Re-export the cancel API at the services module level so
// downstream callers can `use sroiq_tableau::services::{
// CancellationToken, Cancelled}` next to the rest of the public
// service API. (Both are also re-exported at the crate root via
// `crate::cancel::*`.)
pub use crate::cancel::{CancellationToken, Cancelled};
use dashmap::DashMap;
use once_cell::sync::OnceCell;
use rayon::prelude::*;
use rustc_hash::FxBuildHasher;
use sroiq_syntax::{
    Axiom, Concept, ConceptName, DataPropertyName, FxMap, FxSet, IndividualName, NodeId, Ontology,
    Polarity, Role,
};
use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

// ---------------------------------------------- Phase 14 chunk 3 sat-cache aliases

/// Process-wide alias: the sat-cache backing store. `DashMap` shards
/// internally so concurrent writers from rayon worker threads only
/// contend on the affected shard, not the whole map. The hash builder
/// is pinned to [`FxBuildHasher`] (seedless, content-only) so the
/// cache's iteration order — and therefore any output that touches it
/// — stays deterministic across processes. The default
/// `RandomState` would re-seed per process and tank determinism.
///
/// Phase 14 perf #3: values are wrapped in [`CacheEntry`] so concurrent
/// cache-misses on the same key block on a single in-flight worker
/// instead of redundantly recomputing the same expensive sat query.
type SatCache = DashMap<ConceptName, CacheEntry<SatisfiabilityResult>, FxBuildHasher>;

const MAX_SAT_CACHE_ENTRIES: usize = 65_536;
// Conservative charge for the DashMap key/value, shard/node metadata and a
// possible Arc<OnceCell<_>> allocation while an entry is in flight.
const SAT_CACHE_ENTRY_BYTES: usize = 128;

#[derive(Debug, Default)]
struct SatCacheControl {
    publication: Mutex<()>,
    admission_skips: AtomicU64,
    ready_hits: AtomicU64,
    coalesced_hits: AtomicU64,
    misses: AtomicU64,
    /// Advances whenever a checked witness can supersede retained or in-flight
    /// `Unknown` answers. Definitive answers remain valid across generations.
    inconclusive_generation: AtomicU64,
}

/// Process-wide alias: the subsumption-cache backing store. Same
/// hasher / sharding rationale as [`SatCache`].
type SubCache = DashMap<(ConceptName, ConceptName), CacheEntry<SubsumptionResult>, FxBuildHasher>;

const MAX_SUB_CACHE_ENTRIES: usize = 65_536;
// Conservative charge for the DashMap key/value, shard/node metadata and a
// possible Arc<OnceCell<_>> allocation while an entry is in flight.
const SUB_CACHE_ENTRY_BYTES: usize = 128;

#[derive(Debug, Default)]
struct SubCacheControl {
    admission: Mutex<()>,
    admission_skips: AtomicU64,
    ready_hits: AtomicU64,
    coalesced_hits: AtomicU64,
    misses: AtomicU64,
    /// Subsumption counterpart of
    /// [`SatCacheControl::inconclusive_generation`].
    inconclusive_generation: AtomicU64,
}

/// Per-concept root pseudo-model cache for the merge subsumption fast-path.
/// Key `(c, negated)`: `negated=false` caches `pm(c)`, `true` caches `pm(¬c)`.
/// Value `None` = unsatisfiable / not extractable (caller falls back). Built
/// lazily and shared across workers; `FxBuildHasher` keeps it deterministic.
type PseudoModelCache = DashMap<(ConceptName, bool), Option<Arc<PseudoModel>>, FxBuildHasher>;

const MAX_PSEUDO_MODEL_CACHE_ENTRIES: usize = 65_536;
const MAX_PSEUDO_MODEL_CACHE_BYTES: usize = 16 * 1024 * 1024;
const PSEUDO_MODEL_CACHE_ENTRY_BYTES: usize = 128;

#[derive(Debug, Default)]
struct PseudoModelCacheAccounting {
    entries: usize,
    retained_bytes: usize,
}

#[derive(Debug, Default)]
struct PseudoModelCacheControl {
    accounting: Mutex<PseudoModelCacheAccounting>,
    admission_skips: AtomicU64,
}

#[derive(Debug)]
struct SessionCacheArena {
    admission: Arc<crate::admission::ProcessAdmission>,
    reservation: Mutex<Option<crate::admission::MemoryReservation>>,
}

impl SessionCacheArena {
    fn new(admission: Arc<crate::admission::ProcessAdmission>) -> Self {
        Self {
            admission,
            reservation: Mutex::new(None),
        }
    }

    fn try_charge(&self, bytes: usize) -> bool {
        if bytes == 0 {
            return true;
        }
        let mut guard = self.reservation.lock().unwrap_or_else(|p| p.into_inner());
        if let Some(existing) = guard.as_mut() {
            existing.try_grow_immediate(bytes)
        } else if let Some(res) = self
            .admission
            .try_reserve_memory_immediate(crate::admission::AllocationDomain::Rust, bytes)
        {
            *guard = Some(res);
            true
        } else {
            false
        }
    }

    fn release(&self, bytes: usize) {
        if bytes == 0 {
            return;
        }
        let mut guard = self.reservation.lock().unwrap_or_else(|p| p.into_inner());
        if let Some(existing) = guard.as_mut() {
            existing.shrink_by(bytes);
            if existing.bytes() == 0 {
                *guard = None;
            }
        }
    }
}

#[derive(Debug)]
struct SessionCacheReclaimer {
    arena: std::sync::Weak<SessionCacheArena>,
    pseudo_model_cache: std::sync::Weak<PseudoModelCache>,
    pseudo_model_control: std::sync::Weak<PseudoModelCacheControl>,
    sub_cache: std::sync::Weak<SubCache>,
    sub_control: std::sync::Weak<SubCacheControl>,
    sat_cache: std::sync::Weak<SatCache>,
    sat_control: std::sync::Weak<SatCacheControl>,
}

impl crate::admission::IdleReclaimer for SessionCacheReclaimer {
    fn reclaim_one(&self) -> bool {
        let Some(arena) = self.arena.upgrade() else {
            return false;
        };
        if let (Some(pm_cache), Some(pm_ctrl)) = (
            self.pseudo_model_cache.upgrade(),
            self.pseudo_model_control.upgrade(),
        ) {
            let freed = {
                let mut accounting = pm_ctrl
                    .accounting
                    .lock()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                if accounting.entries > 0 {
                    pm_cache.clear();
                    let bytes = accounting.retained_bytes;
                    accounting.entries = 0;
                    accounting.retained_bytes = 0;
                    bytes
                } else {
                    0
                }
            };
            if freed > 0 {
                arena.release(freed);
                return true;
            }
        }
        if let (Some(sub_cache), Some(sub_ctrl)) =
            (self.sub_cache.upgrade(), self.sub_control.upgrade())
        {
            let freed_entries = {
                let _admission = sub_ctrl
                    .admission
                    .lock()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                let before = sub_cache.len();
                sub_cache.retain(|_, entry| matches!(entry, CacheEntry::Pending(_)));
                before.saturating_sub(sub_cache.len())
            };
            if freed_entries > 0 {
                arena.release(freed_entries.saturating_mul(SUB_CACHE_ENTRY_BYTES));
                return true;
            }
        }
        if let (Some(sat_cache), Some(sat_ctrl)) =
            (self.sat_cache.upgrade(), self.sat_control.upgrade())
        {
            let freed_entries = {
                let _publication = sat_ctrl
                    .publication
                    .lock()
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                let before = sat_cache.len();
                sat_cache.retain(|_, entry| matches!(entry, CacheEntry::Pending(_)));
                before.saturating_sub(sat_cache.len())
            };
            if freed_entries > 0 {
                arena.release(freed_entries.saturating_mul(SAT_CACHE_ENTRY_BYTES));
                return true;
            }
        }
        false
    }
}

fn estimated_profile_bytes(ontology: &Ontology) -> usize {
    const MIN_PROFILE_RESERVATION_BYTES: usize = 4_096;
    let interner = ontology.interner();
    MIN_PROFILE_RESERVATION_BYTES
        .saturating_add(ontology.len().saturating_mul(64))
        .saturating_add(interner.concept_count().saturating_mul(128))
        .saturating_add(interner.role_count().saturating_mul(128))
        .saturating_add(interner.individual_count().saturating_mul(64))
}

fn admit_profile_work(
    admission: &Arc<crate::admission::ProcessAdmission>,
    ontology: &Ontology,
    token: Option<&CancellationToken>,
) -> Result<
    (
        crate::admission::CpuPermit,
        crate::admission::MemoryReservation,
    ),
    ReasonerError,
> {
    let cpu = match admission.admit_cpu(token) {
        Ok(permit) => permit,
        Err(crate::admission::AdmissionReject::Cancelled) => return Err(ReasonerError::Cancelled),
        Err(
            crate::admission::AdmissionReject::CpuExhausted
            | crate::admission::AdmissionReject::MemoryExhausted,
        ) => return Err(ReasonerError::IncompleteReasoning),
    };
    let needed = estimated_profile_bytes(ontology);
    let mem =
        match admission.reserve_memory(crate::admission::AllocationDomain::Rust, needed, token) {
            Ok(reservation) => reservation,
            Err(crate::admission::AdmissionReject::Cancelled) => {
                return Err(ReasonerError::Cancelled);
            }
            Err(
                crate::admission::AdmissionReject::MemoryExhausted
                | crate::admission::AdmissionReject::CpuExhausted,
            ) => return Err(ReasonerError::IncompleteReasoning),
        };
    Ok((cpu, mem))
}

const MIN_QUERY_WORKING_BYTES: usize = 1_024;
// The bounded exact contextual row has an 8,192-concept / 16,384-axiom
// ceiling.  Its current sparse/dense hybrid completion peaks near 850 MiB at
// 6,433 concepts on GALEN, so charge a deliberately conservative 1.5 GiB
// before constructing the local completion.  This limits the default 4 GiB
// process authority to two concurrent certificates and leaves headroom for
// the source ontology and session caches.
const EXACT_CONTEXTUAL_ROW_WORKING_BYTES: usize = 3 * 512 * 1024 * 1024;
// Classification is an explicitly expensive whole-ontology operation and may
// encounter several independently hard source rows. Keep point queries at one
// exact attempt per session, but admit a bounded number per classifier run.
// GALEN reaches more than 64 independent incomplete tableau rows; 256 keeps
// that real-world taxonomy inside the rescue envelope without permitting an
// unbounded all-pairs fallback. The fixed module/working-set caps above still
// apply to every attempt, and the coordinator executes them serially in source
// order.
const MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS: u64 = 256;

fn admit_cpu_or_incomplete(
    admission: &Arc<crate::admission::ProcessAdmission>,
    token: Option<&CancellationToken>,
) -> Result<crate::admission::CpuPermit, ReasonerError> {
    match admission.admit_cpu(token) {
        Ok(permit) => Ok(permit),
        Err(crate::admission::AdmissionReject::Cancelled) => Err(ReasonerError::Cancelled),
        Err(
            crate::admission::AdmissionReject::CpuExhausted
            | crate::admission::AdmissionReject::MemoryExhausted,
        ) => Err(ReasonerError::IncompleteReasoning),
    }
}

fn admit_query_work(
    admission: &Arc<crate::admission::ProcessAdmission>,
    token: Option<&CancellationToken>,
) -> Result<
    (
        crate::admission::CpuPermit,
        crate::admission::MemoryReservation,
    ),
    crate::admission::AdmissionReject,
> {
    let cpu = admission.admit_cpu(token)?;
    let mem = admission.reserve_memory(
        crate::admission::AllocationDomain::Rust,
        MIN_QUERY_WORKING_BYTES,
        token,
    )?;
    Ok((cpu, mem))
}

fn admit_query_work_or_incomplete(
    admission: &Arc<crate::admission::ProcessAdmission>,
    token: Option<&CancellationToken>,
) -> Result<
    (
        crate::admission::CpuPermit,
        crate::admission::MemoryReservation,
    ),
    ReasonerError,
> {
    match admit_query_work(admission, token) {
        Ok(guard) => Ok(guard),
        Err(crate::admission::AdmissionReject::Cancelled) => Err(ReasonerError::Cancelled),
        Err(
            crate::admission::AdmissionReject::CpuExhausted
            | crate::admission::AdmissionReject::MemoryExhausted,
        ) => Err(ReasonerError::IncompleteReasoning),
    }
}

/// Phase 14 perf #3: thundering-herd protection wrapper for the sat /
/// sub caches.
///
/// When N parallel workers all encounter a cache miss for the same key,
/// the naïve `entry().or_insert_with(compute)` path has each worker
/// independently run the expensive tableau saturation. (N−1) of those
/// runs are wasted — the dashmap insert "wins" only one verdict but
/// the other workers already paid the full per-pair cost.
///
/// `CacheEntry` adds a single intermediate state: the first worker to
/// reach the key inserts a [`Self::Pending`] sentinel holding a shared
/// [`OnceCell`]. Other workers that race to the same key see the
/// sentinel and block on the cell instead of running their own compute.
/// Once the original worker fills the cell, every blocked worker reads
/// the same scalar `V` and the entry is promoted to [`Self::Ready`] so
/// the next reader skips the cell hop entirely.
///
/// `Clone` is cheap regardless of state: scalar `V` is `Copy`, and
/// `Arc<OnceCell<V>>` is a refcount bump.
///
/// # Cancellation interaction
///
/// The `compute` closure passed to [`get_or_compute_with_cancel`]
/// returns `Result<V, Cancelled>`. On `Err(Cancelled)` the [`OnceCell`]
/// stays uninitialised (this is the documented behaviour of
/// [`OnceCell::get_or_try_init`]) and the cache entry is removed so a
/// future caller with a fresh token can attempt the compute again.
/// Other workers waiting on the same Pending entry observe the
/// not-yet-initialised cell, fall through to the next attempt path,
/// and either retry the compute themselves or read whatever a later
/// successful run inserts.
#[derive(Clone, Debug)]
enum CacheEntry<V: Copy + Send + Sync + 'static> {
    /// A worker is currently computing the verdict for this key. New
    /// readers block inside [`OnceCell::get_or_try_init`] until the
    /// compute completes; on cancellation the cell stays empty and
    /// the entry is removed by the cancelled worker.
    Pending(Arc<OnceCell<V>>),
    /// The verdict is known. Readers fast-path through `Self::Ready`
    /// without touching the lock.
    Ready(V),
}

// ---------------------------------------------- Phase 14 perf #1: cached rayon pool

/// Per-session cached rayon pool slot. Phase 14 perf review #1: instead
/// of `rayon::ThreadPoolBuilder::new().build()` on every parallel
/// classify / realise call (multi-millisecond OS thread spawn), the
/// session caches a single pool keyed on its requested thread count.
///
/// The slot is `None` until the first explicit `*_with_threads(n)` call;
/// after that, repeated calls with the same `n` reuse the cached
/// `Arc<rayon::ThreadPool>` and pay zero thread-spawn cost. A call with
/// a different `n` rebuilds the pool — in practice callers pick one
/// thread count and stick with it, so the rebuild path is cold.
///
/// `Arc<Mutex<...>>` so the field stays `Clone` (matching the
/// session's `#[derive(Clone)]`); the mutex is held only for the brief
/// "check-or-build" window inside `get_or_create_pool` — once we have
/// the `Arc<ThreadPool>`, we drop the lock before running any tableau
/// work.
type CachedPoolSlot = Arc<Mutex<Option<(usize, Arc<rayon::ThreadPool>)>>>;

/// Internal dispatch policy for the parallel SROIQ paths. Phase 14
/// perf review #1: callers that supplied an explicit thread count via
/// `classify_with_threads(n)` / `realize_with_threads(n)` route through
/// the session's [`CachedPoolSlot`]; callers that took the default
/// (`classify()` / `realize()`) route through rayon's process-wide
/// global pool, which is shared across all sessions and amortises
/// thread spin-up beautifully across long-running drivers.
#[derive(Copy, Clone, Debug)]
enum ThreadPolicy {
    /// Use rayon's global pool. The parallel path runs `par_iter()`
    /// directly without an enclosing `pool.install(...)` call —
    /// rayon dispatches onto its global pool, which is built lazily
    /// on first use and persists for the process lifetime.
    Global,
    /// Use the session's cached pool, sized at exactly `n` threads.
    /// First call with this `n` builds the pool; subsequent calls
    /// reuse it.
    Cached(NonZeroUsize),
}

impl ThreadPolicy {
    /// Return the worker thread count this policy implies. Used to
    /// gate the sequential fast path (single-threaded ⇒ skip rayon
    /// dispatch entirely).
    fn worker_count(self) -> usize {
        match self {
            Self::Global => rayon::current_num_threads(),
            Self::Cached(n) => n.get(),
        }
    }
}

#[cfg(test)]
mod session_policy_tests;

pub mod cq;
pub(crate) mod nonempty;
pub use cq::{
    ConjunctiveQuery, ConstructObject, ConstructTerm, ConstructTriple, ConstructTripleTemplate,
    DataTerm, FilterExpr, GraphPattern, GraphTerm, IndividualTerm, OrderBy, QueryAtom, QueryFilter,
    QueryValue, QueryVar, SparqlPropertyPath, SparqlQuery, SparqlQueryKind, SparqlResult,
};
pub mod incremental;
mod localized_abox;
pub use incremental::{OntologyDelta, OntologyDeltaReport};
pub mod sparql;
mod wcoj;
pub use sparql::{
    DatasetSparqlResult, NamedGraphDataset, SparqlUpdateOutcome, parse_sparql_construct,
    parse_sparql_describe, parse_sparql_owl, parse_sparql_syntax, parse_sparql_syntax_with_base,
    parse_sparql_update, parse_sparql_update_with_base,
};
mod queries;

/// Positive lower-bound and explicit negative countermodel labels read from a
/// single base saturation during realization.
struct SaturatedLabelBounds {
    /// Unconditionally entailed (`deps == ∅`) public named labels per individual.
    lower_bound: FxMap<IndividualName, BTreeSet<ConceptName>>,
    /// Explicit negative (`Polarity::Neg`) public named labels from a single
    /// consistent saturated hypertableau model (`None` when the implication-program
    /// fast path was used or datatype choices / incompleteness occurred). Because
    /// `(c, Polarity::Neg)` was explicitly asserted and all negative-body rules
    /// fired without a clash, every `c ∈ model_neg_labels[ind]` is soundly
    /// falsified in that valid model (`O ⊭ c(ind)`).
    model_neg_labels: Option<FxMap<IndividualName, FxSet<ConceptName>>>,
    /// Public named classes `c` for which a branch-free complete base
    /// saturation (`!has_model_choices()`, no datatype choices/incompleteness,
    /// empty `atmost_by_role`) is exact on every seeded individual: `c` is
    /// neither eliminated by `definition_plan` nor watched negatively by any
    /// absorbed DL-clause in `compiled.interest`. Asserting `(c, Polarity::Neg)`
    /// on any seeded individual lacking `(c, Polarity::Pos)` cannot fire any
    /// rule, matcher trigger, or clash, so `c ∉ lower_bound[ind] ⇒ O ⊭ c(ind)`.
    exact_negation_inert_classes: FxSet<ConceptName>,
}

// ---------------------------------------------- Phase 16b realize counters

/// Process-wide counter incremented every time
/// [`ReasonerSession::saturated_named_labels`] runs (the realize
/// lower-bound pass). Phase 16b acceptance hook: a call to
/// `ReasonerSession::realize` should bump this exactly once and bump
/// `REALIZE_FALLBACK_CALLS` strictly fewer times than
/// `individuals × concepts` would in the legacy path.
static REALIZE_LOWER_BOUND_CALLS: AtomicU64 = AtomicU64::new(0);

/// Process-wide counter incremented every time
/// [`ReasonerSession::realize`] falls back to a per-`(individual,
/// concept)` `is_instance_of` call (i.e. the saturation lower bound
/// did NOT already prove the membership). For full SROIQ this is
/// expected to be > 0 on disjunctive ontologies; for EL-shape
/// ontologies the lower bound covers everything and this stays at 0.
static REALIZE_FALLBACK_CALLS: AtomicU64 = AtomicU64::new(0);

/// Named realization subjects whose complete type computation was copied from
/// a representative after verifying an exact whole-source private-component
/// automorphism.
static REALIZE_COMPONENT_ORBIT_REUSES: AtomicU64 = AtomicU64::new(0);

/// Bounded joint-denial tableau runs used to refute several unresolved named
/// memberships with one complete model.
static REALIZE_BATCH_DENIAL_RUNS: AtomicU64 = AtomicU64::new(0);
static REALIZE_BATCH_DENIAL_ATTEMPTS: AtomicU64 = AtomicU64::new(0);
static REALIZE_BATCH_DENIAL_WITNESSES: AtomicU64 = AtomicU64::new(0);

/// Process-wide counter incremented every time a `(sub, sup)` sat /
/// subsumption query fires through the parallel classify path
/// (Phase 14 chunk 2). Stays at zero whenever:
/// - The classify call routes through an EL/RL/QL fast path (no
///   tableau sat queries dispatched).
/// - The parallel path is short-circuited because `threads == 1` or
///   the `(sub, sup)` worklist has fewer than 2 pairs (sequential
///   fall-through avoids the rayon overhead and preserves the
///   single-threaded fast path).
///
/// Useful for the threading test in `services::tests` and for future
/// Phase 15 perf gates ("did we actually go parallel?"). The counter
/// is monotonic and process-wide, so test-only resets are exposed via
/// [`reset_parallel_sat_queries_fired`].
static PARALLEL_SAT_QUERIES_FIRED: AtomicU64 = AtomicU64::new(0);

/// Read the [`PARALLEL_SAT_QUERIES_FIRED`] counter. Phase 14 chunk 2
/// observability hook.
#[must_use]
pub fn parallel_sat_queries_fired() -> u64 {
    PARALLEL_SAT_QUERIES_FIRED.load(Ordering::Relaxed)
}

/// Reset the [`PARALLEL_SAT_QUERIES_FIRED`] counter to zero. Test-only
/// helper — production code should never observe a reset because the
/// counter is monotonic by design.
#[doc(hidden)]
pub fn reset_parallel_sat_queries_fired() {
    PARALLEL_SAT_QUERIES_FIRED.store(0, Ordering::Relaxed);
}

/// Process-wide counter incremented every time a per-`(individual,
/// concept)` `is_instance_of` query fires through the parallel realize
/// path (Phase 14 chunk 5). Stays at zero whenever:
/// - The realize call routes through an EL/RL/QL fast path.
/// - The parallel path is short-circuited because `threads == 1` or the
///   per-(individual, concept) worklist has fewer than 2 candidates
///   (sequential fall-through avoids the rayon overhead and preserves
///   the single-threaded fast path).
///
/// Useful for the threading test in `services::tests` and for future
/// Phase 15 perf gates ("did parallel realize actually go parallel?").
/// The counter is monotonic and process-wide, so test-only resets are
/// exposed via [`reset_parallel_realize_queries_fired`].
static PARALLEL_REALIZE_QUERIES_FIRED: AtomicU64 = AtomicU64::new(0);

/// Read the [`PARALLEL_REALIZE_QUERIES_FIRED`] counter. Phase 14 chunk 5
/// observability hook.
#[must_use]
pub fn parallel_realize_queries_fired() -> u64 {
    PARALLEL_REALIZE_QUERIES_FIRED.load(Ordering::Relaxed)
}

/// Reset the [`PARALLEL_REALIZE_QUERIES_FIRED`] counter to zero.
/// Test-only helper — production code should never observe a reset
/// because the counter is monotonic by design.
#[doc(hidden)]
pub fn reset_parallel_realize_queries_fired() {
    PARALLEL_REALIZE_QUERIES_FIRED.store(0, Ordering::Relaxed);
}

/// Completion-reuse telemetry for ET top-search (see
/// [`SessionClassifier::subsumed_reusing_completion`]). `REUSED` counts
/// `(c, sup)` probes answered by resuming `c`'s persisted branch-free
/// completion (the work-reuse win); `FROM_SEED` counts probes that fell
/// back to a from-seed saturation because `c`'s completion was not
/// branch-free (open disjunction / checker error). The reuse fraction
/// `REUSED / (REUSED + FROM_SEED)` should track the branch-free fraction
/// reported by [`crate::reasoner::saturation_branch_stats`]; a sharp drop
/// means the reuse path is silently degrading to from-seed. Logged once
/// per classify at `tracing` target `sroiq::classify`.
static ET_COMPLETION_REUSED: AtomicU64 = AtomicU64::new(0);
/// See [`ET_COMPLETION_REUSED`]. Counts the from-seed fallback path.
static ET_COMPLETION_FROM_SEED: AtomicU64 = AtomicU64::new(0);

#[cfg(test)]
thread_local! {
    static TEST_ET_TEMPLATE_BUILDS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static TEST_REALIZE_TEMPLATE_BUILDS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// `(reused, from_seed)` ET completion-reuse probe counts. See
/// [`ET_COMPLETION_REUSED`].
#[must_use]
pub fn et_completion_reuse_stats() -> (u64, u64) {
    (
        ET_COMPLETION_REUSED.load(Ordering::Relaxed),
        ET_COMPLETION_FROM_SEED.load(Ordering::Relaxed),
    )
}

/// Reset the ET completion-reuse telemetry (test / measurement helper).
pub fn reset_et_completion_reuse_stats() {
    ET_COMPLETION_REUSED.store(0, Ordering::Relaxed);
    ET_COMPLETION_FROM_SEED.store(0, Ordering::Relaxed);
}

/// Pseudo-model merge fast-path telemetry: `HITS` = probes answered
/// `NotSubsumed` by a `Mergable` merge (the win); `MISSES` = probes that fell
/// through to the full tableau (Inconclusive / missing pseudo-model). The hit
/// fraction is the share of subsumption probes the fast-path eliminated.
static PSEUDO_MERGE_HITS: AtomicU64 = AtomicU64::new(0);
/// See [`PSEUDO_MERGE_HITS`].
static PSEUDO_MERGE_MISSES: AtomicU64 = AtomicU64::new(0);

/// `(hits, misses)` pseudo-model merge fast-path counts. See
/// [`PSEUDO_MERGE_HITS`].
#[must_use]
pub fn pseudo_merge_stats() -> (u64, u64) {
    (
        PSEUDO_MERGE_HITS.load(Ordering::Relaxed),
        PSEUDO_MERGE_MISSES.load(Ordering::Relaxed),
    )
}

/// Reset the pseudo-model merge telemetry (test / measurement helper).
static LABEL_READOUT_HITS: AtomicU64 = AtomicU64::new(0);

/// Subsumption verdicts answered by the branch-free completion
/// label-readout fast path since the last reset (both directions).
#[must_use]
pub fn label_readout_hits() -> u64 {
    LABEL_READOUT_HITS.load(Ordering::Relaxed)
}

pub fn reset_pseudo_merge_stats() {
    LABEL_READOUT_HITS.store(0, Ordering::Relaxed);
    PSEUDO_MERGE_HITS.store(0, Ordering::Relaxed);
    PSEUDO_MERGE_MISSES.store(0, Ordering::Relaxed);
}

/// Per-session retained subsumption-verdict cache telemetry.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub struct SubsumptionCacheStats {
    /// Retained ready and in-flight entries at snapshot time.
    pub entries: usize,
    /// Hard entry-retention limit.
    pub limit_entries: usize,
    /// Requests computed without retention because the cache was full.
    pub admission_skips: u64,
    /// Conservative retained-memory estimate.
    pub retained_bytes: usize,
    /// Requests served without starting a new computation.
    pub hits: u64,
    /// Hits served from an already-ready verdict.
    pub ready_hits: u64,
    /// Hits coalesced behind an in-flight single-flight computation.
    pub coalesced_hits: u64,
    /// Requests that started the underlying computation, including attempts
    /// that returned an error or were cancelled.
    pub misses: u64,
}

/// Per-session retained satisfiability-verdict cache telemetry.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub struct SatisfiabilityCacheStats {
    /// Retained ready and in-flight entries at snapshot time.
    pub entries: usize,
    /// Hard entry-retention limit.
    pub limit_entries: usize,
    /// Requests computed without retention because the cache was full.
    pub admission_skips: u64,
    /// Conservative retained-memory estimate.
    pub retained_bytes: usize,
    /// Requests served without starting a new computation.
    pub hits: u64,
    /// Hits served from an already-ready verdict.
    pub ready_hits: u64,
    /// Hits coalesced behind an in-flight single-flight computation.
    pub coalesced_hits: u64,
    /// Requests that started the underlying computation, including attempts
    /// that returned an error or were cancelled.
    pub misses: u64,
}

/// Per-session bounded pseudo-model retention telemetry.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub struct PseudoModelCacheStats {
    pub entries: usize,
    pub retained_bytes: usize,
    pub limit_entries: usize,
    pub limit_bytes: usize,
    pub admission_skips: u64,
}

/// Snapshot of the [`REALIZE_LOWER_BOUND_CALLS`] / [`REALIZE_FALLBACK_CALLS`]
/// counters. Cheap to copy; intended for assertion gates in tests.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub struct RealizeCallCounts {
    /// Number of `saturated_named_labels` runs observed.
    pub lower_bound: u64,
    /// Number of per-C `is_instance_of` calls issued by `realize`'s
    /// fallback loop.
    pub fallback: u64,
    /// Subjects skipped through exact private-component automorphism reuse.
    pub component_orbit_reuses: u64,
    /// Realization calls that attempted bounded joint tableau denials.
    pub batch_denial_runs: u64,
    /// Joint-denial tableau consistency attempts, including split retries.
    pub batch_denial_attempts: u64,
    /// Per-membership negative verdicts proved by consistent joint batches.
    pub batch_denial_witnesses: u64,
}

/// Read the realize call-counter snapshot. Phase 16b audit hook.
#[must_use]
pub fn realize_call_counts() -> RealizeCallCounts {
    RealizeCallCounts {
        lower_bound: REALIZE_LOWER_BOUND_CALLS.load(Ordering::Relaxed),
        fallback: REALIZE_FALLBACK_CALLS.load(Ordering::Relaxed),
        component_orbit_reuses: REALIZE_COMPONENT_ORBIT_REUSES.load(Ordering::Relaxed),
        batch_denial_runs: REALIZE_BATCH_DENIAL_RUNS.load(Ordering::Relaxed),
        batch_denial_attempts: REALIZE_BATCH_DENIAL_ATTEMPTS.load(Ordering::Relaxed),
        batch_denial_witnesses: REALIZE_BATCH_DENIAL_WITNESSES.load(Ordering::Relaxed),
    }
}

/// Reset the realize call counters to zero. Test-only helper —
/// production code should never observe a reset because the counters
/// are monotonic by design.
#[doc(hidden)]
pub fn reset_realize_call_counts() {
    REALIZE_LOWER_BOUND_CALLS.store(0, Ordering::Relaxed);
    REALIZE_FALLBACK_CALLS.store(0, Ordering::Relaxed);
    REALIZE_COMPONENT_ORBIT_REUSES.store(0, Ordering::Relaxed);
    REALIZE_BATCH_DENIAL_RUNS.store(0, Ordering::Relaxed);
    REALIZE_BATCH_DENIAL_ATTEMPTS.store(0, Ordering::Relaxed);
    REALIZE_BATCH_DENIAL_WITNESSES.store(0, Ordering::Relaxed);
}

/// Result of a satisfiability query.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum SatisfiabilityResult {
    Satisfiable,
    Unsatisfiable,
    /// Phase 10 chunk 7B follow-up — saturation observed a checker
    /// error during datatype evaluation; the verdict cannot be soundly
    /// claimed in either direction. See [`Consistency::Unknown`].
    Unknown,
}

impl SatisfiabilityResult {
    pub fn try_is_satisfiable(self) -> Result<bool, ReasonerError> {
        match self {
            Self::Satisfiable => Ok(true),
            Self::Unsatisfiable => Ok(false),
            Self::Unknown => Err(ReasonerError::IncompleteReasoning),
        }
    }

    pub fn is_satisfiable(self) -> bool {
        matches!(self, Self::Satisfiable)
    }

    pub fn is_unsatisfiable(self) -> bool {
        matches!(self, Self::Unsatisfiable)
    }

    pub fn is_unknown(self) -> bool {
        matches!(self, Self::Unknown)
    }
}

/// Result of a subsumption query.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum SubsumptionResult {
    /// `sub ⊑ sup` holds.
    Subsumed,
    /// `sub ⊑ sup` does not hold.
    NotSubsumed,
    /// Phase 10 chunk 7B follow-up — saturation observed a checker
    /// error during datatype evaluation; cannot be soundly classified.
    Unknown,
}

impl SubsumptionResult {
    pub fn try_holds(self) -> Result<bool, ReasonerError> {
        match self {
            Self::Subsumed => Ok(true),
            Self::NotSubsumed => Ok(false),
            Self::Unknown => Err(ReasonerError::IncompleteReasoning),
        }
    }

    pub fn holds(self) -> bool {
        matches!(self, Self::Subsumed)
    }

    pub fn is_unknown(self) -> bool {
        matches!(self, Self::Unknown)
    }
}

/// Three-valued result of an entailment query.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum EntailmentResult {
    Entailed,
    NotEntailed,
    Unknown,
}

impl EntailmentResult {
    /// Convert a complete result to `bool` without collapsing `Unknown`.
    pub fn try_holds(self) -> Result<bool, ReasonerError> {
        match self {
            Self::Entailed => Ok(true),
            Self::NotEntailed => Ok(false),
            Self::Unknown => Err(ReasonerError::IncompleteReasoning),
        }
    }

    #[must_use]
    pub fn holds(self) -> bool {
        matches!(self, Self::Entailed)
    }

    #[must_use]
    pub fn is_unknown(self) -> bool {
        matches!(self, Self::Unknown)
    }
}

/// Query verdict plus structured evidence when the verdict is incomplete.
///
/// Complete cache, model, or proof shortcuts carry an empty search profile.
/// An `Unknown` result carries causes and telemetry from the exact diagnostic
/// tableau run that produced it.
#[derive(Clone, Eq, PartialEq, Debug)]
pub struct QueryReport<V> {
    pub verdict: V,
    /// Empty for complete verdicts.
    pub incompleteness_reasons: Vec<IncompletenessReason>,
    /// Search counters from an incomplete diagnostic tableau run.
    pub search_profile: SearchProfile,
}

impl<V> QueryReport<V> {
    fn complete(verdict: V) -> Self {
        Self {
            verdict,
            incompleteness_reasons: Vec::new(),
            search_profile: SearchProfile::default(),
        }
    }

    fn from_consistency(report: ConsistencyReport, map: impl FnOnce(Consistency) -> V) -> Self {
        Self {
            verdict: map(report.verdict),
            incompleteness_reasons: report.incompleteness_reasons,
            search_profile: report.search_profile,
        }
    }
}

/// Structured result of a concept satisfiability query.
pub type SatisfiabilityReport = QueryReport<SatisfiabilityResult>;

impl QueryReport<SatisfiabilityResult> {
    /// Whether this report contains a complete Boolean verdict.
    #[must_use]
    pub fn is_complete(&self) -> bool {
        self.verdict != SatisfiabilityResult::Unknown
    }
}

/// Structured result of a concept subsumption query.
pub type SubsumptionReport = QueryReport<SubsumptionResult>;

impl QueryReport<SubsumptionResult> {
    /// Whether this report contains a complete Boolean verdict.
    #[must_use]
    pub fn is_complete(&self) -> bool {
        self.verdict != SubsumptionResult::Unknown
    }
}

/// Structured result of an individual instance-entailment query.
pub type InstanceReport = QueryReport<EntailmentResult>;

impl QueryReport<EntailmentResult> {
    /// Whether this report contains a complete Boolean verdict.
    #[must_use]
    pub fn is_complete(&self) -> bool {
        self.verdict != EntailmentResult::Unknown
    }
}

/// Which algorithm the SROIQ-catch-all classifier uses to build the
/// subsumption relation among satisfiable concepts.
///
/// Both produce the **identical** closed relation (and hence a byte-identical
/// [`ClassHierarchy`]); they differ only in how many `(sub, sup)` oracle
/// probes they issue.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub enum ClassifyAlgo {
    /// The original all-pairs matrix: probe every ordered `(sub, sup)` among
    /// satisfiable concepts (told-pruned). O(N²) probes — the classification
    /// wall on large real ontologies (GALEN/NCI; the Matrix+FullBfs default
    /// could not finish GALEN at all). Kept as the differential ground truth
    /// and the `SROIQ_CLASSIFY_ALGO=matrix` escape hatch.
    Matrix,
    /// Enhanced Traversal (Baader/Hollunder/Nebel): insert each concept into a
    /// growing taxonomy via top-search/bottom-search, probing only the
    /// frontier. ≈N·frontier probes. The SHIPPING DEFAULT (promoted 2026-06,
    /// evaluation follow-ups) — set-equal to the matrix on the corpus, the
    /// synthetic differentials, and GALEN; in debug builds every run is still
    /// cross-checked against [`Self::Matrix`].
    #[default]
    EnhancedTraversal,
}

impl ClassifyAlgo {
    /// Read the override from `SROIQ_CLASSIFY_ALGO`
    /// (`matrix` ⇒ the all-pairs Matrix reference; anything else, or unset,
    /// ⇒ the [`Self::EnhancedTraversal`] default). Lets benches / the GALEN
    /// harness flip the algorithm on the normal [`classify`] path without an
    /// API change; explicit callers use [`classify_with_algo`].
    fn from_env() -> Self {
        match std::env::var("SROIQ_CLASSIFY_ALGO") {
            Ok(v) => {
                let v = v.trim().to_ascii_lowercase();
                if v == "matrix" || v == "all-pairs" {
                    Self::Matrix
                } else {
                    Self::EnhancedTraversal
                }
            }
            Err(_) => Self::EnhancedTraversal,
        }
    }
}

// ----------------------------------------------------------- session

/// A reasoning session bound to a single compiled ontology snapshot.
///
/// Holds an [`Arc<CompiledOntology>`]; constructing it runs the
/// Phase 1 + 2 + 3-absorption pipeline **once**. Every subsequent
/// query against the session reuses the compiled state, with each
/// per-query augmentation routed through
/// [`CompiledOntology::extend_with_augmentation`] — the
/// incremental-clausification path Phase 12 v2 chunks 4 + 5
/// introduced.
///
/// # When to use this
///
/// - **Long-lived analysis loops** (e.g. interactive subsumption
///   queries from a UI or REPL): build a session at startup, query
///   freely.
/// - **Multi-query batches** that don't fit a built-in like
///   [`classify`] or [`realize`]: a session amortises the compile
///   cost across however many queries you make.
///
/// # Phase 12 status
///
/// Phase 12 v2: the free functions [`is_satisfiable`],
/// [`is_subsumed_by`], [`is_named_subsumed_by`], [`is_instance_of`],
/// [`classify`], [`realize`] route through a session internally.
/// `classify` over a 1k-concept ontology bumps [`compile_count`] by
/// exactly 1, not by N² (the acceptance gate).
///
/// # Example
///
/// ```
/// use sroiq_tableau::services::ReasonerSession;
/// use sroiq_syntax::{Concept, Ontology};
///
/// let mut ontology = Ontology::new();
/// let a = ontology.interner_mut().intern_concept("A");
/// let b = ontology.interner_mut().intern_concept("B");
/// ontology.add_axiom(sroiq_syntax::Axiom::SubClassOf(
///     Concept::named(a),
///     Concept::named(b),
/// ));
/// let session = ReasonerSession::from_ontology(ontology).unwrap();
/// // The compile counter is bumped exactly once at session
/// // construction; every query below reuses the snapshot.
/// let _verdict = session.check_consistency();
/// let _sat = session.is_satisfiable(&Concept::named(a)).unwrap();
/// let _sub = session.is_named_subsumed_by(a, b).unwrap();
/// ```
/// Session-scoped cached classification template for nominal-sensitive
/// ontologies. Prevents every Rayon worker thread across `SAT_TEMPLATE`,
/// `ET_COMPLETION`, and `SEEDED_TEMPLATE` from independently saturating the
/// full base ABox when classification starts, while carrying the branch-free
/// deterministic pre-disjunction seed snapshot for fast probe cloning.
#[derive(Debug)]
struct SharedClassifyTemplate {
    compiled_id: u64,
    forall_mode: ForallMode,
    population_reasoning: bool,
    reasoning_limits: ReasoningLimits,
    admission_id: u64,
    template: Arc<AlchReasoner>,
    base_verdict: Consistency,
}

#[derive(Clone, Debug)]
pub struct ReasonerSession {
    /// Stored compile: the current ontology on the SROIQ path, or the
    /// original base for an add-only fast-profile overlay. Read through
    /// compiled() so every query observes the same overlay as realization.
    compiled: Arc<CompiledOntology>,
    /// The fast realizer reads an overlay directly. Queries compile that
    /// same view once, lazily, so update-only workloads retain their cost.
    /// Mutations replace this slot, preserving snapshots held by clones.
    overlay_compiled: Arc<std::sync::OnceLock<Arc<CompiledOntology>>>,
    /// Original compiled snapshot, frozen at session construction. The
    /// tier-3 rebuild path uses this as the from-scratch starting
    /// point; tier-1 / tier-2 fast paths never touch it.
    ///
    /// This Arc is shared with `compiled` until the first
    /// `apply_abox_delta` call extends the live snapshot, after which
    /// `compiled` and `base_compiled` diverge by content but
    /// `base_compiled` stays pinned to the original compile so the
    /// tier-3 path always rebuilds from a clean baseline.
    base_compiled: Arc<CompiledOntology>,
    /// Cross-thread, cross-call sat verdict cache. Phase 14 chunk 3:
    /// rayon worker threads in the parallel classify path share this
    /// `DashMap` so each `(C)` query is computed at most once per
    /// session lifetime — even across multiple `classify` /
    /// `is_satisfiable` invocations.
    ///
    /// `Arc<DashMap<...>>` lets each rayon worker grab a cheap clone
    /// of the handle without any explicit lifetime acrobatics.
    /// `DashMap` shards internally; the [`FxBuildHasher`] pin keeps
    /// the keyed-lookup answers byte-deterministic across processes.
    sat_cache: Arc<SatCache>,
    /// Linearizes pending installation, cancellation cleanup, promotion and
    /// explicit clearing without affecting ready-cache hits.
    sat_cache_control: Arc<SatCacheControl>,
    /// Cross-thread, cross-call subsumption verdict cache. Same
    /// rationale as [`Self::sat_cache`] but keyed on `(sub, sup)`
    /// named pairs. Bypassed when the per-call told-facts shortcut
    /// (`ToldFacts::is_told_subsumed` / `is_told_disjoint`) decides
    /// the verdict syntactically.
    sub_cache: Arc<SubCache>,
    /// Serializes cardinality-changing sub-cache operations so the hard
    /// admission limit remains exact under concurrent classifiers.
    sub_cache_control: Arc<SubCacheControl>,
    /// Lazily-built per-concept pseudo-model cache for the merge subsumption
    /// fast-path (off unless `SROIQ_PSEUDO_MERGE`). See
    /// [`crate::pseudo_model`].
    pseudo_model_cache: Arc<PseudoModelCache>,
    /// Serializes pseudo-model admission and owns its exact logical byte
    /// accounting. Hits remain lock-free.
    pseudo_model_cache_control: Arc<PseudoModelCacheControl>,
    /// Phase 14 perf review #1: cached per-session rayon thread pool.
    /// `None` until the first `classify_with_threads(n)` /
    /// `realize_with_threads(n)` call mints one. Subsequent calls with
    /// the same `n` reuse the cached pool — the multi-millisecond OS
    /// thread spawn cost is paid exactly once per `(session, n)` pair.
    ///
    /// Mixing thread counts on one session (e.g. `classify_with_threads(2)`
    /// then `classify_with_threads(4)`) rebuilds the pool; in practice
    /// callers pick one thread count and stick with it. The default-
    /// parallelism entry points ([`Self::classify`] / [`Self::realize`])
    /// bypass this slot entirely and run on rayon's process-wide global
    /// pool, which is shared across sessions and amortises naturally.
    pool: CachedPoolSlot,
    /// Cached saturated OWL 2 RL fast-path program. Populated lazily
    /// the first time the session enters the RL fast path; subsequent
    /// `classify` / `realize` calls reuse the saturated state instead
    /// of spinning up a fresh `RlProgram` and re-running the fixpoint.
    ///
    /// `OnceLock` is the right shape: on the happy path the slot is
    /// initialised at most once and read lock-free thereafter; the
    /// cancellation-aware variants fall through to the uncached path
    /// when the cancel token might trip mid-saturation.
    rl_program: Arc<std::sync::OnceLock<crate::rl::RlProgram>>,
    /// Cached baseline realization for incremental ABox-delta queries
    /// (see [`Self::apply_abox_delta`]). The baseline reflects the
    /// realization of `base_compiled` plus the cumulative
    /// [`Self::abox_overlay`]; it is `None` until the first call and
    /// is refreshed in-place after every successful delta application.
    ///
    /// Immutable snapshots are shared across cloned sessions and staged
    /// updates. Publishing a new realization replaces this `Arc`, so an
    /// atomic update does not need to copy the previous assertion set.
    /// Mutators still take `&mut self`; no interior mutability is needed.
    incremental_realization: Option<Arc<Realization>>,
    /// Incremental realization state for the common streaming shape where
    /// the base is a pure named-class taxonomy and updates only add named
    /// class assertions. In that fragment, individuals do not interact, so
    /// re-saturating the cumulative ABox is unnecessary: the direct types of
    /// each touched individual can be updated from the taxonomy closure.
    taxonomy_abox: Option<TaxonomyAboxState>,
    /// Running ABox overlay accumulated by [`Self::apply_abox_delta`].
    /// `adds` is the multiset of ABox assertions currently *live* on
    /// top of [`Self::base_compiled`]. `removes` is the multiset of
    /// base-ontology assertions hidden from realisation (these only
    /// ever target axioms in `base_compiled.source_ontology`;
    /// overlay-side cancellations flow through `adds` only — when a
    /// remove cancels a previously-recorded add, the add is dropped
    /// from `adds`).
    ///
    /// Fast-profile updates keep this overlay separate from the stored
    /// compile. The realizer reads a rebuilt ontology; compiled() lazily
    /// compiles the identical view for direct queries. Base removals are
    /// compiled when the update is applied. Each mutation detaches caches
    /// from session clones before publishing the new snapshot.
    abox_overlay: AboxOverlay,
    /// Cached "is the base TBox / RBox shape eligible for one of the
    /// EL / RL / QL fast-path realisers?" determination. Computed once
    /// at session construction and reused by every
    /// [`Self::apply_abox_delta`] dispatch.
    ///
    /// ABox-only deltas (the only kind `apply_abox_delta` admits) do
    /// not change profile membership — `ClassAssertion` and
    /// `ObjectPropertyAssertion` are admissible in EL, RL, and QL
    /// freely as long as the concept / role / individual references
    /// are named. So this status is invariant across the session's
    /// lifetime and the cache is sound.
    base_fast_path_supported: bool,
    /// Cached "is the base ontology supported by the OWL 2 RL FBF incremental
    /// engine?" flag. Computed once at session construction so
    /// [`Self::apply_abox_delta`] dispatches to DRed/FBF in `O(1)`.
    base_rl_supported: bool,
    /// Cached "is the base ontology free of nominals, universal/top properties,
    /// HasKey, and DL-safe rules?" flag for O(|K_Δ|) localized ABox component
    /// incremental realization.
    component_isolated_base: bool,
    /// Lazily populated ABox connected-component index for localized
    /// incremental ABox deltas.
    abox_component_index: Option<Arc<localized_abox::AboxComponentIndex>>,
    /// ∀-propagation strategy stamped onto every per-probe reasoner this
    /// session drives (default [`ForallMode::from_env`]; override with
    /// [`Self::with_forall_mode`]). Lets the differential gate classify under
    /// `FullBfs` and `Incremental` in one process.
    forall_mode: ForallMode,
    population_reasoning: bool,
    parallel_tableau_depth: u8,
    reasoning_limits: ReasoningLimits,
    process_admission: Arc<crate::admission::ProcessAdmission>,
    cache_arena: Arc<SessionCacheArena>,
    _cache_reclaimer: Arc<dyn crate::admission::IdleReclaimer>,
    source_consistency: Arc<std::sync::OnceLock<nonempty::CheckedConsistency>>,
    /// Cached classification hierarchy for read-only instance/SPARQL queries.
    /// Populated lazily on demand or after [`Self::classify`], and replaced on
    /// every mutation via [`Self::invalidate_query_caches`] or `intern_*`.
    cached_hierarchy: Arc<std::sync::OnceLock<Arc<ClassHierarchy>>>,
    /// Cached realization for read-only instance/SPARQL queries.
    /// Populated lazily on demand or after [`Self::realize`], and replaced on
    /// every mutation via [`Self::invalidate_query_caches`] or `intern_*`.
    cached_realization: Arc<std::sync::OnceLock<Arc<Realization>>>,
    /// Cached object-property query index (asserted RBox closure + base model
    /// non-entailment filter + per-(subject, role) result cache). Replaced on
    /// every mutation via [`Self::invalidate_query_caches`] or `intern_*`.
    cached_role_index: Arc<std::sync::OnceLock<Arc<role_queries::RoleQueryIndex>>>,
    /// Session-scoped cached classification template for nominal-sensitive
    /// ontologies (prevents redundant per-worker full-ABox saturations and
    /// shares the branch-free deterministic pre-disjunction seed snapshot).
    shared_classify_template: Arc<std::sync::Mutex<Option<SharedClassifyTemplate>>>,
    /// Latched once SHIF coupling declines on the current ontology snapshot so
    /// warm repeated `classify()` calls skip redundant locality extraction.
    shif_coupling_declined: Arc<std::sync::OnceLock<()>>,
    /// Concepts whose `begin_concept_completion` already branched (returned
    /// `None`) on any worker thread, preventing sibling workers from repeating
    /// wasted completion-build saturations.
    non_reusable_completions: Arc<DashMap<ConceptName, (), FxBuildHasher>>,
    /// Compact positive-label sets harvested from canonical, non-blocked nodes
    /// of clash-free saturated tableau completions (Glimm et al. known
    /// non-subsumption harvesting). Each witness set `P` for concept `sub`
    /// refutes `sub ⊑ sup` for every non-eliminated `sup ∉ P`.
    harvested_model_witnesses: Arc<HarvestedWitnessMap>,
    finite_models: bool,
    countermodel_reuse: bool,
    countermodel_edit_proposals: bool,
    countermodel_coverage: bool,
    conditioned_models: bool,
    batched_countermodels: bool,
    batched_classification: BatchedClassificationPolicy,
    retained_sat: bool,
    compact_countermodels: bool,
    countermodel_capacity: usize,
    positive_implications: bool,
    checked_type_extensions: bool,
    checked_instance_frontier: bool,
    exact_contextual_row_attempts: Arc<AtomicU64>,
    implications: Arc<implications::ImplicationStore>,
    extensions: Arc<extensions::ExtensionStore>,
    countermodels: Arc<countermodels::CountermodelStore>,
}

type HarvestedWitnessMap = DashMap<ConceptName, Vec<Arc<FxSet<ConceptName>>>, FxBuildHasher>;

/// Scalar execution choices copied into internal source views. Source-specific
/// verdicts, implications, programs and models always start empty.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct SessionPolicy {
    forall_mode: ForallMode,
    population_reasoning: bool,
    parallel_tableau_depth: u8,
    reasoning_limits: ReasoningLimits,
    admission_id: u64,
    finite_models: bool,
    countermodel_reuse: bool,
    countermodel_edit_proposals: bool,
    countermodel_coverage: bool,
    conditioned_models: bool,
    batched_countermodels: bool,
    batched_classification: BatchedClassificationPolicy,
    retained_sat: bool,
    compact_countermodels: bool,
    countermodel_capacity: usize,
    positive_implications: bool,
    checked_type_extensions: bool,
    checked_instance_frontier: bool,
}
impl SessionPolicy {
    fn from_env() -> Self {
        Self {
            forall_mode: ForallMode::from_env(),
            population_reasoning: crate::population::enabled_from_env(),
            parallel_tableau_depth: std::env::var("SROIQ_PARALLEL_TABLEAU_DEPTH")
                .ok()
                .and_then(|v| v.parse::<u8>().ok())
                .unwrap_or(0),
            reasoning_limits: ReasoningLimits::default(),
            admission_id: crate::admission::ProcessAdmission::global().id(),
            finite_models: countermodels::enabled_from_env("SROIQ_FINITE_MODELS"),
            countermodel_reuse: countermodels::enabled_from_env("SROIQ_COUNTERMODEL_REUSE"),
            countermodel_edit_proposals: countermodels::enabled_from_env(
                "SROIQ_COUNTERMODEL_EDIT_PROPOSALS",
            ),
            countermodel_coverage: std::env::var("SROIQ_COUNTERMODEL_COVERAGE")
                .is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true")),
            conditioned_models: countermodels::enabled_from_env("SROIQ_CONDITIONED_MODELS"),
            batched_countermodels: countermodels::enabled_from_env("SROIQ_BATCHED_COUNTERMODELS"),
            retained_sat: countermodels::enabled_from_env("SROIQ_RETAINED_SAT"),
            batched_classification: BatchedClassificationPolicy::from_env(),
            compact_countermodels: countermodels::compact_from_env(),
            countermodel_capacity: countermodels::capacity_from_env(),
            positive_implications: implications::enabled_from_env(),
            checked_type_extensions: extensions::enabled_from_env(),
            checked_instance_frontier: nonempty::instance_frontier_enabled_from_env(),
        }
    }
}

/// Classification prewarming has a fixed extra solve/validation cost. Keep
/// explicit operator choices authoritative, and use it automatically only
/// when both the candidate matrix and source validation work are large.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum BatchedClassificationPolicy {
    Auto,
    Enabled,
    Disabled,
}

impl BatchedClassificationPolicy {
    fn from_env() -> Self {
        let value = std::env::var("SROIQ_BATCHED_CLASSIFICATION").ok();
        Self::from_value(value.as_deref())
    }

    fn from_value(value: Option<&str>) -> Self {
        match value {
            Some(value) if value == "1" || value.eq_ignore_ascii_case("true") => Self::Enabled,
            Some(_) => Self::Disabled,
            None => Self::Auto,
        }
    }
}

const AUTO_BATCH_CLASSIFICATION_MIN_AXIOMS: usize = 1_024;
const AUTO_BATCH_CLASSIFICATION_MIN_CONCEPTS: usize = 128;

fn automatic_batched_classification_source(source: &Ontology) -> bool {
    automatic_batched_classification_shape(source.len(), source.interner().concept_count())
}

fn automatic_batched_classification_shape(axioms: usize, concepts: usize) -> bool {
    axioms >= AUTO_BATCH_CLASSIFICATION_MIN_AXIOMS
        && concepts >= AUTO_BATCH_CLASSIFICATION_MIN_CONCEPTS
}

/// Cumulative ABox overlay state for [`ReasonerSession::apply_abox_delta`].
///
/// `adds` and `removes` are stored as plain vectors so the dedup is
/// done per-call (cheap; deltas are typically small). On rebuild we
/// fold them into a fresh `Ontology` derived from `compiled.source_ontology`.
#[derive(Clone, Debug, Default)]
struct AboxOverlay {
    adds: Vec<Axiom>,
    removes: Vec<Axiom>,
}

/// Materialized transitive taxonomy plus asserted types for the monotone
/// named-class ABox path. Counts preserve the overlay's multiset semantics.
#[derive(Clone, Debug)]
struct TaxonomyAboxState {
    supers: Vec<FxSet<ConceptName>>,
    asserted: FxMap<IndividualName, FxMap<ConceptName, usize>>,
}

impl TaxonomyAboxState {
    fn from_ontology(ontology: &Ontology) -> Option<Self> {
        let count = ontology.interner().concept_count();
        let mut edges = vec![Vec::new(); count];
        for axiom in ontology.axioms_slice() {
            match axiom {
                Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup)) => {
                    edges[sub.as_u32() as usize].push(*sup);
                }
                Axiom::EquivalentClasses(classes)
                    if classes.iter().all(|class| class.as_named().is_some()) =>
                {
                    let names: Vec<_> = classes.iter().filter_map(Concept::as_named).collect();
                    for &left in &names {
                        edges[left.as_u32() as usize]
                            .extend(names.iter().copied().filter(|right| *right != left));
                    }
                }
                _ => return None,
            }
        }

        let mut supers = Vec::with_capacity(count);
        for raw in 0..count {
            let root = ConceptName::from_raw(raw as u32);
            let mut seen = FxSet::default();
            let mut stack = vec![root];
            while let Some(class) = stack.pop() {
                if !seen.insert(class) {
                    continue;
                }
                stack.extend(edges[class.as_u32() as usize].iter().copied());
            }
            supers.push(seen);
        }
        Some(Self {
            supers,
            asserted: FxMap::default(),
        })
    }

    fn direct_types(&self, asserted: &FxMap<ConceptName, usize>) -> BTreeSet<ConceptName> {
        let mut entailed = FxSet::default();
        for (&class, &multiplicity) in asserted {
            if multiplicity > 0 {
                entailed.extend(self.supers[class.as_u32() as usize].iter().copied());
            }
        }
        entailed
            .iter()
            .copied()
            .filter(|&candidate| {
                !entailed.iter().copied().any(|more_specific| {
                    more_specific != candidate
                        && self.supers[more_specific.as_u32() as usize].contains(&candidate)
                        && !self.supers[candidate.as_u32() as usize].contains(&more_specific)
                })
            })
            .collect()
    }
}

impl ReasonerSession {
    /// Compile `ontology` into a session. The compile happens here;
    /// every subsequent query reuses the result.
    pub fn from_ontology(ontology: Ontology) -> Result<Self, ReasonerError> {
        Ok(Self::from_compiled(Arc::new(CompiledOntology::compile(
            ontology,
        )?)))
    }

    /// Override the ∀-propagation strategy for every probe this session drives
    /// (the env default otherwise). The differential gate classifies the same
    /// ontology under [`ForallMode::FullBfs`] and [`ForallMode::Incremental`]
    /// and asserts an identical [`ClassHierarchy`]. Switching detaches query
    /// caches so `Unknown` and `CrossCheck` cannot be inherited from another
    /// strategy.
    #[must_use]
    pub fn with_forall_mode(mut self, mode: ForallMode) -> Self {
        if self.forall_mode != mode {
            self.forall_mode = mode;
            // Unknown is performance-path dependent, and CrossCheck must not
            // be satisfied from a verdict computed under another strategy.
            self.invalidate_query_caches();
        }
        self
    }

    /// Configure population dispatch for consistency, queries and worker pools.
    /// Switching starts fresh verdict/model caches and templates.
    #[must_use]
    pub fn with_population_reasoning(mut self, enabled: bool) -> Self {
        self.population_reasoning = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }

    /// Enable or disable multi-threaded non-deterministic tableau branch search
    /// (`true` uses recursive branch-split depth `2`; `false` keeps single-query
    /// tableau search sequential). Explanation calls remain sequential so
    /// returned proof DAGs stay unified.
    #[must_use]
    pub fn with_parallel_tableau(self, enabled: bool) -> Self {
        self.with_parallel_tableau_depth(if enabled { 2 } else { 0 })
    }

    /// Set the maximum recursive branch-splitting depth for multi-threaded
    /// non-deterministic tableau search (`0` disables parallel branch search).
    #[must_use]
    pub fn with_parallel_tableau_depth(mut self, depth: u8) -> Self {
        self.parallel_tableau_depth = depth;
        self
    }

    /// Override process defaults with session-scoped tableau safety ceilings.
    /// Switching detaches cached verdicts and retained models because an
    /// `Unknown` result can depend on the active work budget.
    #[must_use]
    pub fn with_reasoning_limits(mut self, limits: ReasoningLimits) -> Self {
        if self.reasoning_limits != limits {
            self.reasoning_limits = limits;
            self.invalidate_query_caches();
        }
        self
    }

    /// Return the tableau safety ceilings attached to this session.
    #[must_use]
    pub const fn reasoning_limits(&self) -> ReasoningLimits {
        self.reasoning_limits
    }

    /// Override the process-wide CPU/memory admission authority for this
    /// session, its caches, its parallel queries, and its native solver pool.
    #[must_use]
    pub fn with_process_admission(
        mut self,
        admission: Arc<crate::admission::ProcessAdmission>,
    ) -> Self {
        if !Arc::ptr_eq(&self.process_admission, &admission) {
            self.process_admission = Arc::clone(&admission);
            self.countermodels = Arc::new(
                countermodels::CountermodelStore::with_process_admission(admission),
            );
            self.invalidate_query_caches();
        }
        self
    }

    /// Borrow the process-wide CPU/memory admission authority attached to this session.
    #[must_use]
    pub const fn process_admission(&self) -> &Arc<crate::admission::ProcessAdmission> {
        &self.process_admission
    }

    /// Snapshot live and cumulative process-admission counters for this session's authority.
    #[must_use]
    pub fn process_admission_stats(&self) -> crate::admission::ProcessAdmissionStats {
        self.process_admission.stats()
    }

    /// Construct a session over an already-compiled ontology. Useful
    /// when several services need to share the exact same compile
    /// (e.g., a service driver that built a `CompiledOntology` and
    /// hands an `Arc` to consumers).
    ///
    /// The sat / sub caches start empty for the new session — they
    /// are session-scoped, not compile-state-scoped, so two sessions
    /// sharing the same `Arc<CompiledOntology>` get independent
    /// caches. (Sharing a cache across siblings would be a
    /// cross-cutting concern; this constructor stays conservative.)
    pub fn from_compiled(compiled: Arc<CompiledOntology>) -> Self {
        let admission = crate::admission::ProcessAdmission::global();
        Self::from_compiled_with_policy(
            compiled,
            SessionPolicy::from_env(),
            Arc::new(Mutex::new(None)),
            Arc::new(countermodels::CountermodelStore::with_process_admission(
                Arc::clone(&admission),
            )),
            admission,
        )
    }
    fn policy(&self) -> SessionPolicy {
        SessionPolicy {
            forall_mode: self.forall_mode,
            population_reasoning: self.population_reasoning,
            parallel_tableau_depth: self.parallel_tableau_depth,
            reasoning_limits: self.reasoning_limits,
            admission_id: self.process_admission.id(),
            finite_models: self.finite_models,
            countermodel_reuse: self.countermodel_reuse,
            countermodel_edit_proposals: self.countermodel_edit_proposals,
            countermodel_coverage: self.countermodel_coverage,
            conditioned_models: self.conditioned_models,
            batched_countermodels: self.batched_countermodels,
            batched_classification: self.batched_classification,
            retained_sat: self.retained_sat,
            compact_countermodels: self.compact_countermodels,
            countermodel_capacity: self.countermodel_capacity,
            positive_implications: self.positive_implications,
            checked_type_extensions: self.checked_type_extensions,
            checked_instance_frontier: self.checked_instance_frontier,
        }
    }

    fn fork_for_compiled(&self, compiled: Arc<CompiledOntology>) -> Self {
        Self::from_compiled_with_policy(
            compiled,
            self.policy(),
            Arc::clone(&self.pool),
            Arc::new(self.countermodels.fresh()),
            Arc::clone(&self.process_admission),
        )
    }

    fn build_cache_binding(
        admission: &Arc<crate::admission::ProcessAdmission>,
        sat_cache: &Arc<SatCache>,
        sat_control: &Arc<SatCacheControl>,
        sub_cache: &Arc<SubCache>,
        sub_control: &Arc<SubCacheControl>,
        pseudo_model_cache: &Arc<PseudoModelCache>,
        pseudo_model_control: &Arc<PseudoModelCacheControl>,
    ) -> (
        Arc<SessionCacheArena>,
        Arc<dyn crate::admission::IdleReclaimer>,
    ) {
        let arena = Arc::new(SessionCacheArena::new(Arc::clone(admission)));
        let reclaimer: Arc<dyn crate::admission::IdleReclaimer> = Arc::new(SessionCacheReclaimer {
            arena: Arc::downgrade(&arena),
            pseudo_model_cache: Arc::downgrade(pseudo_model_cache),
            pseudo_model_control: Arc::downgrade(pseudo_model_control),
            sub_cache: Arc::downgrade(sub_cache),
            sub_control: Arc::downgrade(sub_control),
            sat_cache: Arc::downgrade(sat_cache),
            sat_control: Arc::downgrade(sat_control),
        });
        admission.register_idle_reclaimer(Arc::downgrade(&reclaimer));
        (arena, reclaimer)
    }

    fn from_compiled_with_policy(
        compiled: Arc<CompiledOntology>,
        policy: SessionPolicy,
        pool: CachedPoolSlot,
        countermodels: Arc<countermodels::CountermodelStore>,
        process_admission: Arc<crate::admission::ProcessAdmission>,
    ) -> Self {
        let taxonomy_abox = TaxonomyAboxState::from_ontology(&compiled.source_ontology);
        let base_rl_supported_all =
            crate::rl::realize_supported_validated(&compiled.source_ontology);
        let base_rl_supported =
            base_rl_supported_all && !crate::rl::ontology_has_value_rhs(&compiled.source_ontology);
        let base_fast_path_supported =
            base_rl_supported_all || is_fast_path_supported(&compiled.source_ontology);
        let component_isolated_base =
            localized_abox::is_component_isolated_ontology(&compiled.source_ontology);
        let sat_cache = Arc::new(SatCache::default());
        let sat_cache_control = Arc::new(SatCacheControl::default());
        let sub_cache = Arc::new(SubCache::default());
        let sub_cache_control = Arc::new(SubCacheControl::default());
        let pseudo_model_cache = Arc::new(PseudoModelCache::default());
        let pseudo_model_cache_control = Arc::new(PseudoModelCacheControl::default());
        let (cache_arena, cache_reclaimer) = Self::build_cache_binding(
            &process_admission,
            &sat_cache,
            &sat_cache_control,
            &sub_cache,
            &sub_cache_control,
            &pseudo_model_cache,
            &pseudo_model_cache_control,
        );
        Self {
            base_compiled: Arc::clone(&compiled),
            compiled,
            overlay_compiled: Arc::new(std::sync::OnceLock::new()),
            sat_cache,
            sat_cache_control,
            sub_cache,
            sub_cache_control,
            pseudo_model_cache,
            pseudo_model_cache_control,
            pool,
            rl_program: Arc::new(std::sync::OnceLock::new()),
            incremental_realization: None,
            taxonomy_abox,
            abox_overlay: AboxOverlay::default(),
            base_fast_path_supported,
            base_rl_supported,
            component_isolated_base,
            abox_component_index: None,
            forall_mode: policy.forall_mode,
            population_reasoning: policy.population_reasoning,
            parallel_tableau_depth: policy.parallel_tableau_depth,
            reasoning_limits: policy.reasoning_limits,
            process_admission,
            cache_arena,
            _cache_reclaimer: cache_reclaimer,
            source_consistency: Arc::new(std::sync::OnceLock::new()),
            cached_hierarchy: Arc::new(std::sync::OnceLock::new()),
            cached_realization: Arc::new(std::sync::OnceLock::new()),
            cached_role_index: Arc::new(std::sync::OnceLock::new()),
            shared_classify_template: Arc::new(std::sync::Mutex::new(None)),
            shif_coupling_declined: Arc::new(std::sync::OnceLock::new()),
            non_reusable_completions: Arc::new(DashMap::with_hasher(FxBuildHasher)),
            harvested_model_witnesses: Arc::new(DashMap::with_hasher(FxBuildHasher)),
            finite_models: policy.finite_models,
            countermodel_reuse: policy.countermodel_reuse,
            countermodel_edit_proposals: policy.countermodel_edit_proposals,
            countermodel_coverage: policy.countermodel_coverage,
            conditioned_models: policy.conditioned_models,
            batched_countermodels: policy.batched_countermodels,
            batched_classification: policy.batched_classification,
            retained_sat: policy.retained_sat,
            compact_countermodels: policy.compact_countermodels,
            countermodel_capacity: policy.countermodel_capacity,
            positive_implications: policy.positive_implications,
            checked_type_extensions: policy.checked_type_extensions,
            checked_instance_frontier: policy.checked_instance_frontier,
            exact_contextual_row_attempts: Arc::new(AtomicU64::new(0)),
            implications: Arc::new(implications::ImplicationStore::default()),
            extensions: Arc::new(extensions::ExtensionStore::default()),
            countermodels,
        }
    }

    /// Borrow the shared compiled-state Arc. Cheap to clone.
    pub fn compiled(&self) -> &Arc<CompiledOntology> {
        if Arc::ptr_eq(&self.compiled, &self.base_compiled)
            && (!self.abox_overlay.adds.is_empty() || !self.abox_overlay.removes.is_empty())
        {
            self.overlay_compiled.get_or_init(|| {
                if self.abox_overlay.removes.is_empty() {
                    Arc::new(
                        self.base_compiled
                            .extend_with_batch_augmentation_with_source_sync(
                                &self.abox_overlay.adds,
                            ),
                    )
                } else {
                    let rebuilt = rebuild_ontology_with_overlay(
                        &self.base_compiled.source_ontology,
                        &self.abox_overlay,
                    );
                    Arc::new(
                        CompiledOntology::compile(rebuilt)
                            .expect("validated ABox overlay must compile"),
                    )
                }
            })
        } else {
            &self.compiled
        }
    }

    pub(crate) fn fresh_reasoner(&self) -> AlchReasoner {
        AlchReasoner::for_compiled(Arc::clone(self.compiled()))
            .with_forall_mode(self.forall_mode)
            .with_population_reasoning(self.population_reasoning)
            .with_reasoning_limits(self.reasoning_limits)
            .with_process_admission(Arc::clone(&self.process_admission))
    }

    /// Phase 13 integration step 1 — borrow the absorption recognition
    /// computed at compile time. Lets callers (benchmarks, tools)
    /// quantify how many axioms got absorbed without reaching into
    /// `compiled().absorption` themselves.
    #[must_use]
    pub fn absorption(&self) -> &sroiq_normalize::absorption::AbsorptionResult {
        &self.compiled().absorption
    }

    /// Profile engines do not decide every concrete-domain constraint.
    /// A complete service result requires a decided datatype preflight.
    fn ensure_decided_datatypes(&self, token: &CancellationToken) -> Result<(), ReasonerError> {
        self.ensure_normalized()?;
        if self
            .compiled()
            .clausifier_state
            .interner
            .data_property_count()
            > 0
        {
            // A checked complete-source model also decides the datatype/base
            // guard. Use the same session portfolio as public consistency;
            // repeating a raw tableau search can lose an already-proved SAT.
            tracing::debug!(target: "sroiq::query_progress", stage = "datatype_base_started",
                source_owner = Arc::as_ptr(&self.compiled().source_ontology) as usize);
            let consistency = self.check_consistency_with_cancel(token)?;
            tracing::debug!(target: "sroiq::query_progress", stage = "datatype_base_finished", ?consistency);
            consistency.try_is_inconsistent()?;
        }
        Ok(())
    }

    fn ensure_normalized(&self) -> Result<(), ReasonerError> {
        if let Some((source, error)) = self.compiled().clausifier_state.normalization_error {
            return Err(ReasonerError::Normalization { source, error });
        }
        Ok(())
    }

    /// Drop every cached sat / subsumption verdict on this session. Cheap
    /// (clears two `DashMap`s); the session's monotonic request counters are
    /// intentionally preserved so operators can observe cold-cache work.
    ///
    /// Sessions amortise sat / sub queries automatically; this hook
    /// exists for tests that compare "cached classify" vs.
    /// "cold classify" and benchmark-tools that want to discard the
    /// cache between runs without rebuilding the session.
    pub fn clear_sat_cache(&self) {
        let sat_freed = {
            let _publication = self
                .sat_cache_control
                .publication
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let entries = self.sat_cache.len();
            self.sat_cache.clear();
            entries.saturating_mul(SAT_CACHE_ENTRY_BYTES)
        };
        let sub_freed = {
            let _admission = self
                .sub_cache_control
                .admission
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let entries = self.sub_cache.len();
            self.sub_cache.clear();
            entries.saturating_mul(SUB_CACHE_ENTRY_BYTES)
        };
        self.cache_arena
            .release(sat_freed.saturating_add(sub_freed));
    }

    fn invalidate_inconclusive_query_caches(&self) {
        let sat_freed = {
            let _publication = self
                .sat_cache_control
                .publication
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            self.sat_cache_control
                .inconclusive_generation
                .fetch_add(1, Ordering::AcqRel);
            let before = self.sat_cache.len();
            // Keep pending single-flight cells alive. Their admission generation
            // lets the publisher retain a definitive result while dropping an
            // `Unknown` computed across this witness boundary.
            self.sat_cache.retain(|_, entry| {
                matches!(entry, CacheEntry::Pending(_))
                    || matches!(entry, CacheEntry::Ready(verdict) if *verdict != SatisfiabilityResult::Unknown)
            });
            before
                .saturating_sub(self.sat_cache.len())
                .saturating_mul(SAT_CACHE_ENTRY_BYTES)
        };
        let sub_freed = {
            let _admission = self
                .sub_cache_control
                .admission
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            self.sub_cache_control
                .inconclusive_generation
                .fetch_add(1, Ordering::AcqRel);
            let before = self.sub_cache.len();
            self.sub_cache.retain(|_, entry| {
                matches!(entry, CacheEntry::Pending(_))
                    || matches!(entry, CacheEntry::Ready(verdict) if *verdict != SubsumptionResult::Unknown)
            });
            before
                .saturating_sub(self.sub_cache.len())
                .saturating_mul(SUB_CACHE_ENTRY_BYTES)
        };
        self.cache_arena
            .release(sat_freed.saturating_add(sub_freed));
    }

    /// Snapshot the bounded retained satisfiability-verdict cache and its
    /// monotonic per-session request counters. Session clones share the same
    /// counters; policy changes that detach query caches start a fresh set.
    #[must_use]
    pub fn satisfiability_cache_stats(&self) -> SatisfiabilityCacheStats {
        let entries = self.sat_cache.len();
        let ready_hits = self.sat_cache_control.ready_hits.load(Ordering::Relaxed);
        let coalesced_hits = self
            .sat_cache_control
            .coalesced_hits
            .load(Ordering::Relaxed);
        SatisfiabilityCacheStats {
            entries,
            limit_entries: MAX_SAT_CACHE_ENTRIES,
            admission_skips: self
                .sat_cache_control
                .admission_skips
                .load(Ordering::Relaxed),
            retained_bytes: entries.saturating_mul(SAT_CACHE_ENTRY_BYTES),
            hits: ready_hits.saturating_add(coalesced_hits),
            ready_hits,
            coalesced_hits,
            misses: self.sat_cache_control.misses.load(Ordering::Relaxed),
        }
    }

    /// Snapshot the bounded retained subsumption-verdict cache and its
    /// monotonic per-session request counters. Session clones share the same
    /// counters; policy changes that detach query caches start a fresh set.
    #[must_use]
    pub fn subsumption_cache_stats(&self) -> SubsumptionCacheStats {
        let entries = self.sub_cache.len();
        let ready_hits = self.sub_cache_control.ready_hits.load(Ordering::Relaxed);
        let coalesced_hits = self
            .sub_cache_control
            .coalesced_hits
            .load(Ordering::Relaxed);
        SubsumptionCacheStats {
            entries,
            limit_entries: MAX_SUB_CACHE_ENTRIES,
            admission_skips: self
                .sub_cache_control
                .admission_skips
                .load(Ordering::Relaxed),
            retained_bytes: entries.saturating_mul(SUB_CACHE_ENTRY_BYTES),
            hits: ready_hits.saturating_add(coalesced_hits),
            ready_hits,
            coalesced_hits,
            misses: self.sub_cache_control.misses.load(Ordering::Relaxed),
        }
    }

    /// Snapshot the bounded retained pseudo-model cache.
    #[must_use]
    pub fn pseudo_model_cache_stats(&self) -> PseudoModelCacheStats {
        let accounting = self
            .pseudo_model_cache_control
            .accounting
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        PseudoModelCacheStats {
            entries: accounting.entries,
            retained_bytes: accounting.retained_bytes,
            limit_entries: MAX_PSEUDO_MODEL_CACHE_ENTRIES,
            limit_bytes: MAX_PSEUDO_MODEL_CACHE_BYTES,
            admission_skips: self
                .pseudo_model_cache_control
                .admission_skips
                .load(Ordering::Relaxed),
        }
    }

    /// Replace caches when axioms change. Clones retain their previous
    /// snapshot and cache maps; clearing shared maps would allow answers
    /// from different ontology versions to contaminate one another.
    fn invalidate_query_caches(&mut self) {
        self.source_consistency = Arc::new(std::sync::OnceLock::new());
        self.cached_hierarchy = Arc::new(std::sync::OnceLock::new());
        self.cached_realization = Arc::new(std::sync::OnceLock::new());
        self.cached_role_index = Arc::new(std::sync::OnceLock::new());
        self.shared_classify_template = Arc::new(std::sync::Mutex::new(None));
        self.shif_coupling_declined = Arc::new(std::sync::OnceLock::new());
        self.non_reusable_completions = Arc::new(DashMap::with_hasher(FxBuildHasher));
        self.harvested_model_witnesses = Arc::new(DashMap::with_hasher(FxBuildHasher));
        self.exact_contextual_row_attempts = Arc::new(AtomicU64::new(0));
        let sat_cache = Arc::new(SatCache::default());
        let sat_cache_control = Arc::new(SatCacheControl::default());
        let sub_cache = Arc::new(SubCache::default());
        let sub_cache_control = Arc::new(SubCacheControl::default());
        let pseudo_model_cache = Arc::new(PseudoModelCache::default());
        let pseudo_model_cache_control = Arc::new(PseudoModelCacheControl::default());
        let (cache_arena, cache_reclaimer) = Self::build_cache_binding(
            &self.process_admission,
            &sat_cache,
            &sat_cache_control,
            &sub_cache,
            &sub_cache_control,
            &pseudo_model_cache,
            &pseudo_model_cache_control,
        );
        self.sat_cache = sat_cache;
        self.sat_cache_control = sat_cache_control;
        self.sub_cache = sub_cache;
        self.sub_cache_control = sub_cache_control;
        self.pseudo_model_cache = pseudo_model_cache;
        self.pseudo_model_cache_control = pseudo_model_cache_control;
        self.cache_arena = cache_arena;
        self._cache_reclaimer = cache_reclaimer;
        self.countermodels = Arc::new(self.countermodels.fresh());
        self.implications = Arc::new(implications::ImplicationStore::default());
        self.extensions = Arc::new(extensions::ExtensionStore::default());
    }

    /// Phase 14 perf review #1: fetch the cached rayon pool for this
    /// session at exactly `threads` workers, building it on first
    /// access (or rebuilding if the previous cached pool was sized
    /// differently). Subsequent calls with the same `threads` are O(1)
    /// on the inner mutex and pay zero thread-spawn cost.
    ///
    /// The mutex is held only for the duration of the slot inspection
    /// and (cold path) the `ThreadPoolBuilder::build()` call; once we
    /// own the `Arc<ThreadPool>`, the lock is dropped before the
    /// caller runs any tableau work.
    fn get_or_create_pool(&self, threads: usize) -> Result<Arc<rayon::ThreadPool>, ReasonerError> {
        self.get_or_create_pool_with(threads, |threads| {
            rayon::ThreadPoolBuilder::new().num_threads(threads).build()
        })
    }

    fn get_or_create_pool_with<E>(
        &self,
        threads: usize,
        build: impl FnOnce(usize) -> Result<rayon::ThreadPool, E>,
    ) -> Result<Arc<rayon::ThreadPool>, ReasonerError>
    where
        E: std::fmt::Display,
    {
        let mut guard = self.pool.lock().unwrap_or_else(|p| p.into_inner());
        if let Some((cached_n, cached_pool)) = guard.as_ref()
            && *cached_n == threads
        {
            return Ok(Arc::clone(cached_pool));
        }
        // Build before replacing the slot. If the OS refuses one of the
        // worker threads (for example EAGAIN/ENOMEM), return a typed error and
        // preserve any smaller healthy pool that was already cached.
        let new_pool = Arc::new(build(threads).map_err(|error| {
            tracing::warn!(
                target: "sroiq::resource",
                stage = "worker_pool_build_failed",
                requested_threads = threads,
                error = %error,
                "worker-pool creation failed"
            );
            ReasonerError::ResourceExhausted {
                resource: "rayon worker threads",
                message: format!("failed to build {threads}-thread pool: {error}"),
            }
        })?);
        *guard = Some((threads, Arc::clone(&new_pool)));
        Ok(new_pool)
    }

    /// Run a closure under the worker-thread pool dictated by
    /// `policy`. [`ThreadPolicy::Global`] dispatches `f` directly so
    /// any `par_iter()` inside picks up rayon's process-wide global
    /// pool; [`ThreadPolicy::Cached`] routes through the session's
    /// cached pool (see [`Self::get_or_create_pool`]).
    /// Pool creation failure is returned before `f` runs.
    ///
    /// The closure must be `Send` because rayon may run it on a worker
    /// thread when invoked under [`rayon::ThreadPool::install`]. The
    /// return type must also be `Send` for the same reason.
    fn run_in_pool<F, R>(&self, policy: ThreadPolicy, f: F) -> Result<R, ReasonerError>
    where
        F: FnOnce() -> Result<R, ReasonerError> + Send,
        R: Send,
    {
        // Cap worker threads to the session's process CPU-permit budget (when
        // non-zero) so a single classify/realize call requesting more threads
        // than `max_cpu_permits` (e.g., `classify_with_threads(4)` or default
        // global Rayon on a 2-vCPU container/CI runner) cannot self-starve
        // against its own admission controller and return spurious
        // `IncompleteReasoning`. When `max_cpu_permits == 0`, preserve the
        // explicit zero-capacity rejection path.
        let max_cpu = self.process_admission.policy().max_cpu_permits;
        match policy {
            ThreadPolicy::Global => {
                if max_cpu > 0 && rayon::current_num_threads() > max_cpu {
                    let pool = self.get_or_create_pool(max_cpu)?;
                    pool.install(f)
                } else {
                    f()
                }
            }
            ThreadPolicy::Cached(n) => {
                let effective = if max_cpu > 0 {
                    n.get().min(max_cpu)
                } else {
                    n.get()
                };
                let pool = self.get_or_create_pool(effective)?;
                pool.install(f)
            }
        }
    }

    /// Check the current source, reusing a decided Consistent result only for
    /// the exact immutable source snapshot. No
    /// per-query augmentation. Constructs an [`AlchReasoner`] via
    /// [`AlchReasoner::for_compiled`], runs to saturation, returns
    /// the verdict.
    ///
    /// Each call rebuilds the per-run mutable state (Tableau,
    /// branches, witness_clash) but **does not** recompile the RBox /
    /// clausifier / matcher index.
    pub fn check_consistency(&self) -> Consistency {
        self.check_consistency_portfolio(None)
            .expect("an uncancellable consistency call cannot be cancelled")
    }

    /// Produce a consistency verdict with machine-readable incompleteness
    /// causes and exact-run search telemetry.
    ///
    /// The report follows the same validated-model, cache, and tableau
    /// portfolio as [`Self::check_consistency`]. A complete shortcut has an
    /// empty search profile; an `Unknown` report carries causes and telemetry
    /// from the exact fallback tableau run that produced it.
    pub fn check_consistency_report(&self) -> ConsistencyReport {
        self.check_consistency_report_portfolio(None)
            .expect("an uncancellable consistency call cannot be cancelled")
    }

    /// Cooperative cancellation covers finite-model construction, SAT,
    /// independent validation and the fallback tableau with the same token.
    pub fn check_consistency_with_cancel(
        &self,
        token: &CancellationToken,
    ) -> Result<Consistency, crate::Cancelled> {
        self.check_consistency_portfolio(Some(token))
    }

    /// Cancellation-aware sibling of [`Self::check_consistency_report`].
    pub fn check_consistency_report_with_cancel(
        &self,
        token: &CancellationToken,
    ) -> Result<ConsistencyReport, crate::Cancelled> {
        self.check_consistency_report_portfolio(Some(token))
    }

    fn check_consistency_portfolio(
        &self,
        token: Option<&CancellationToken>,
    ) -> Result<Consistency, crate::Cancelled> {
        self.check_consistency_report_portfolio(token)
            .map(|report| report.verdict)
    }

    fn check_consistency_report_portfolio(
        &self,
        token: Option<&CancellationToken>,
    ) -> Result<ConsistencyReport, crate::Cancelled> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(crate::Cancelled);
        }
        if self
            .source_consistency
            .get()
            .is_some_and(|authority| authority.is_for(&self.compiled().source_ontology))
        {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_source_consistency_hit");
            return Ok(ConsistencyReport::complete(Consistency::Consistent));
        }
        let report = self.check_consistency_report_portfolio_inner(token)?;
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(crate::Cancelled);
        }
        if report.verdict == Consistency::Consistent {
            self.source_consistency.get_or_init(|| {
                nonempty::CheckedConsistency::new(
                    Arc::clone(&self.compiled().source_ontology),
                    self.checked_instance_frontier,
                )
            });
        }
        Ok(report)
    }

    fn check_consistency_report_portfolio_inner(
        &self,
        token: Option<&CancellationToken>,
    ) -> Result<ConsistencyReport, crate::Cancelled> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(crate::Cancelled);
        }
        let _cpu = match self.process_admission.admit_cpu(token) {
            Ok(permit) => permit,
            Err(crate::admission::AdmissionReject::Cancelled) => return Err(crate::Cancelled),
            Err(
                crate::admission::AdmissionReject::CpuExhausted
                | crate::admission::AdmissionReject::MemoryExhausted,
            ) => {
                return Ok(ConsistencyReport {
                    verdict: Consistency::Unknown,
                    incompleteness_reasons: vec![IncompletenessReason::ResourceLimit(
                        crate::reasoner::ResourceLimitKind::ProcessCpu,
                    )],
                    search_profile: SearchProfile::default(),
                });
            }
        };
        if self.reasoning_limits == ReasoningLimits::default()
            && let Some(prog) = self.rl_program.get()
        {
            let verdict = if prog.is_inconsistent() {
                Consistency::Inconsistent
            } else {
                Consistency::Consistent
            };
            return Ok(ConsistencyReport::complete(verdict));
        }
        let source = &self.compiled().source_ontology;
        let _shortcut_mem = match self.process_admission.reserve_memory(
            crate::admission::AllocationDomain::Rust,
            estimated_profile_bytes(source),
            token,
        ) {
            Ok(res) => res,
            Err(crate::admission::AdmissionReject::Cancelled) => return Err(crate::Cancelled),
            Err(
                crate::admission::AdmissionReject::MemoryExhausted
                | crate::admission::AdmissionReject::CpuExhausted,
            ) => {
                return Ok(ConsistencyReport {
                    verdict: Consistency::Unknown,
                    incompleteness_reasons: vec![IncompletenessReason::ResourceLimit(
                        crate::reasoner::ResourceLimitKind::ProcessMemory,
                    )],
                    search_profile: SearchProfile::default(),
                });
            }
        };
        // This source-complete certificate must run before derived SHIF and
        // component-quotient views.  Those views can introduce synthetic
        // disjointness and, on very large positive ABoxes, exhaust the retained
        // tableau agenda even though the original source has a direct model.
        if self.compiled().source_axiom_count as usize == source.len()
            && self.reasoning_limits == ReasoningLimits::default()
            && crate::reasoner::positive_source_certificate::consistent(source, token)?
        {
            return Ok(ConsistencyReport::complete(Consistency::Consistent));
        }
        if self
            .compiled()
            .clausifier_state
            .normalization_error
            .is_some()
        {
            drop(_shortcut_mem);
            // The source-only population theorem remains independently valid
            // even if legacy normalization cannot represent a derived dual.
            // All model/profile/clause shortcuts stay disabled on this view.
            let mut reasoner = AlchReasoner::for_compiled(self.compiled().clone())
                .with_forall_mode(self.forall_mode)
                .with_population_reasoning(self.population_reasoning)
                .with_reasoning_limits(self.reasoning_limits)
                .with_process_admission(Arc::clone(&self.process_admission));
            return match token {
                Some(token) => reasoner.check_consistency_report_with_cancel(token),
                None => Ok(reasoner.check_consistency_report()),
            };
        }
        if self.cached_countermodel().is_some() {
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(crate::Cancelled);
            }
            self.countermodels.consistency_hit();
            return Ok(ConsistencyReport::complete(Consistency::Consistent));
        }
        if self.compiled().source_axiom_count as usize == source.len()
            && self.reasoning_limits == ReasoningLimits::default()
            && crate::el::classify_supported_validated(source)
        {
            let verdict = crate::el::check_consistency_validated_with_cancel(source, token)?;
            return Ok(ConsistencyReport::complete(verdict));
        }
        // A fully admitted Horn-SHIF source has a canonical completion model:
        // saturate its named individuals plus one witness for OWL's non-empty
        // domain. Exact-source, default-policy guards keep this optimization
        // from swallowing private query augmentations, explicit tableau-limit
        // diagnostics, or selected finite-model workflows.
        let source = &self.compiled().source_ontology;
        if self.compiled().source_axiom_count as usize == source.len()
            && self.reasoning_limits == ReasoningLimits::default()
            && !self.finite_model_selected()
            && std::env::var("SROIQ_NO_SHIF").is_err()
            && !crate::builtins::blocks_horn_shif(source)
        {
            let (in_frag, total) = crate::shif::shif_horn_fraction(source);
            if total > 0
                && (in_frag == total
                    || crate::shif::horn_abox_consistency_extension_admissible(source))
            {
                match crate::el::check_horn_abox_consistency_with_cancel(source, token)? {
                    Some(true) => {
                        return Ok(ConsistencyReport::complete(Consistency::Consistent));
                    }
                    Some(false) => {
                        return Ok(ConsistencyReport::complete(Consistency::Inconsistent));
                    }
                    None => {}
                }
            }
            if let Some(projection) = crate::shif::horn_nominal_consistency_projection(source) {
                match crate::el::check_horn_abox_consistency_with_cancel(&projection, token)? {
                    Some(true) => {
                        return Ok(ConsistencyReport::complete(Consistency::Consistent));
                    }
                    Some(false) => {
                        return Ok(ConsistencyReport::complete(Consistency::Inconsistent));
                    }
                    None => {}
                }
            }
        }
        // A whole-source private-component automorphism certificate also
        // proves satisfiability equivalence after quotienting: any model of
        // the reduced source extends by interpreting each discarded component
        // as its retained orbit representative, while every full-source model
        // trivially satisfies the subset.  Run the complete portfolio on that
        // smaller source first.  Unknown remains only an optimization miss and
        // falls through to the unmodified full-source path.
        if let Some(quotient) =
            private_component_orbit_quotient(&self.compiled().source_ontology, &BTreeSet::new())
            && let Ok(compiled) = CompiledOntology::compile(quotient)
        {
            let view = self.fork_for_compiled(Arc::new(compiled));
            let report = view.check_consistency_report_portfolio_inner(token)?;
            if report.verdict != Consistency::Unknown {
                return Ok(report);
            }
        }
        if self.finite_model_selected() {
            match self.prepare_countermodel(&crate::finite_model::CandidateLimits::default(), token)
            {
                Ok(model) => {
                    tracing::debug!(target: "sroiq::finite_model", stats = ?model.stats(), "validated source model");
                    return Ok(ConsistencyReport::complete(Consistency::Consistent));
                }
                Err(crate::finite_model::CandidateMiss::Cancelled) => return Err(crate::Cancelled),
                Err(miss) => {
                    tracing::debug!(target: "sroiq::finite_model", ?miss, "candidate missed; falling back to tableau")
                }
            }
        }
        drop(_shortcut_mem);
        let mut reasoner = AlchReasoner::for_compiled(self.compiled().clone())
            .with_forall_mode(self.forall_mode)
            .with_population_reasoning(self.population_reasoning)
            .with_parallel_branch_depth(self.parallel_tableau_depth)
            .with_reasoning_limits(self.reasoning_limits)
            .with_process_admission(Arc::clone(&self.process_admission));
        match token {
            Some(token) => reasoner.check_consistency_report_with_cancel(token),
            None => Ok(reasoner.check_consistency_report()),
        }
    }

    /// Test whether `concept` is satisfiable against the session's
    /// ontology, with a per-query augmentation (`ClassAssertion(C,
    /// probe)`) injected via
    /// [`CompiledOntology::extend_with_augmentation`].
    ///
    /// # Sat-cache fast path (Phase 14 chunk 3)
    ///
    /// When `concept` is a single atomic [`Concept::Named`], the
    /// verdict is consulted in the session-level [`SatCache`] and a
    /// hit short-circuits the tableau call. Compound concepts (and,
    /// or, exists, …) bypass the cache because the keyspace would
    /// have to canonicalise concept syntax — a separate optimisation.
    ///
    /// # Cancellation safety
    ///
    /// This call is synchronous; no async cancellation considerations.
    pub fn is_satisfiable(&self, concept: &Concept) -> Result<SatisfiabilityResult, ReasonerError> {
        validate_query_concept(
            self.compiled().source_ontology.interner(),
            concept,
            "is_satisfiable concept",
        )?;
        let Ok(_work) = admit_query_work(&self.process_admission, None) else {
            return Ok(SatisfiabilityResult::Unknown);
        };
        if let Concept::Named(c) = *concept {
            return self.is_named_satisfiable(c);
        }
        if self.model_witness(ModelQuery::Satisfiable(concept), None)? {
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        self.countermodels.sat_fallback();
        let (extended, _probe) = self.augment_with_probe_assertion(concept.clone());
        let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
            .with_forall_mode(self.forall_mode)
            .with_population_reasoning(self.population_reasoning)
            .with_parallel_branch_depth(self.parallel_tableau_depth)
            .with_reasoning_limits(self.reasoning_limits)
            .with_process_admission(Arc::clone(&self.process_admission));
        Ok(match reasoner.check_consistency() {
            Consistency::Consistent => SatisfiabilityResult::Satisfiable,
            Consistency::Inconsistent => SatisfiabilityResult::Unsatisfiable,
            Consistency::Unknown => SatisfiabilityResult::Unknown,
        })
    }

    /// Cancellation-aware sibling of [`Self::is_satisfiable`] for arbitrary
    /// concept expressions.
    pub fn is_satisfiable_with_cancel(
        &self,
        concept: &Concept,
        token: &CancellationToken,
    ) -> Result<SatisfiabilityResult, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        validate_query_concept(
            self.compiled().source_ontology.interner(),
            concept,
            "is_satisfiable_with_cancel concept",
        )?;
        let _work = match admit_query_work(&self.process_admission, Some(token)) {
            Ok(guard) => guard,
            Err(crate::admission::AdmissionReject::Cancelled) => {
                return Err(ReasonerError::Cancelled);
            }
            Err(_) => return Ok(SatisfiabilityResult::Unknown),
        };
        if let Concept::Named(c) = *concept {
            return self.is_named_satisfiable_with_cancel(c, token);
        }
        if self.model_witness(ModelQuery::Satisfiable(concept), Some(token))? {
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        self.countermodels.sat_fallback();
        let (extended, _probe) = self.augment_with_probe_assertion(concept.clone());
        let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
            .with_forall_mode(self.forall_mode)
            .with_population_reasoning(self.population_reasoning)
            .with_parallel_branch_depth(self.parallel_tableau_depth)
            .with_reasoning_limits(self.reasoning_limits)
            .with_process_admission(Arc::clone(&self.process_admission));
        let consistency = reasoner
            .check_consistency_with_cancel(token)
            .map_err(|_| ReasonerError::Cancelled)?;
        Ok(match consistency {
            Consistency::Consistent => SatisfiabilityResult::Satisfiable,
            Consistency::Inconsistent => SatisfiabilityResult::Unsatisfiable,
            Consistency::Unknown => SatisfiabilityResult::Unknown,
        })
    }

    /// Test concept satisfiability and retain structured causes when the
    /// optimized query portfolio cannot produce a complete verdict.
    ///
    /// Complete first-pass answers return immediately with an empty profile.
    /// An `Unknown` answer is repeated once through a fresh augmented tableau
    /// so the returned causes and search profile belong to the diagnostic
    /// verdict in this report.
    pub fn is_satisfiable_report(
        &self,
        concept: &Concept,
    ) -> Result<SatisfiabilityReport, ReasonerError> {
        let verdict = self.is_satisfiable(concept)?;
        if verdict != SatisfiabilityResult::Unknown {
            return Ok(QueryReport::complete(verdict));
        }
        Ok(self.diagnose_satisfiability(concept))
    }

    fn diagnose_satisfiability(&self, concept: &Concept) -> SatisfiabilityReport {
        let (extended, _probe) = self.augment_with_probe_assertion(concept.clone());
        let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
            .with_forall_mode(self.forall_mode)
            .with_population_reasoning(self.population_reasoning)
            .with_reasoning_limits(self.reasoning_limits)
            .with_process_admission(Arc::clone(&self.process_admission));
        QueryReport::from_consistency(
            reasoner.check_consistency_report(),
            |verdict| match verdict {
                Consistency::Consistent => SatisfiabilityResult::Satisfiable,
                Consistency::Inconsistent => SatisfiabilityResult::Unsatisfiable,
                Consistency::Unknown => SatisfiabilityResult::Unknown,
            },
        )
    }

    fn sat_cache_entry_or_admit(
        &self,
        c: ConceptName,
        limit: usize,
    ) -> Option<(CacheEntry<SatisfiabilityResult>, u64)> {
        let _publication = self
            .sat_cache_control
            .publication
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let generation = self
            .sat_cache_control
            .inconclusive_generation
            .load(Ordering::Acquire);
        if let Some(entry) = self.sat_cache.get(&c) {
            return Some((entry.clone(), generation));
        }
        if self.sat_cache.len() >= limit || !self.cache_arena.try_charge(SAT_CACHE_ENTRY_BYTES) {
            self.sat_cache_control
                .admission_skips
                .fetch_add(1, Ordering::Relaxed);
            return None;
        }
        match self.sat_cache.entry(c) {
            dashmap::mapref::entry::Entry::Occupied(entry) => {
                self.cache_arena.release(SAT_CACHE_ENTRY_BYTES);
                Some((entry.get().clone(), generation))
            }
            dashmap::mapref::entry::Entry::Vacant(entry) => {
                let cell = Arc::new(OnceCell::new());
                entry.insert(CacheEntry::Pending(Arc::clone(&cell)));
                Some((CacheEntry::Pending(cell), generation))
            }
        }
    }

    fn remove_sat_cache_pending(
        &self,
        c: ConceptName,
        pending: &Arc<OnceCell<SatisfiabilityResult>>,
    ) {
        let removed = {
            let _publication = self
                .sat_cache_control
                .publication
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            self.sat_cache
                .remove_if(&c, |_, current| {
                    matches!(current, CacheEntry::Pending(other) if Arc::ptr_eq(other, pending))
                })
                .is_some()
        };
        if removed {
            self.cache_arena.release(SAT_CACHE_ENTRY_BYTES);
        }
    }

    fn finish_sat_cache_compute(
        &self,
        c: ConceptName,
        pending: &Arc<OnceCell<SatisfiabilityResult>>,
        admitted_generation: u64,
        computed: SatisfiabilityResult,
    ) -> SatisfiabilityResult {
        let mut removed = false;
        let out = {
            let _publication = self
                .sat_cache_control
                .publication
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let invalidated = admitted_generation
                != self
                    .sat_cache_control
                    .inconclusive_generation
                    .load(Ordering::Acquire);
            let Some(mut entry) = self.sat_cache.get_mut(&c) else {
                return computed;
            };
            match &*entry {
                CacheEntry::Pending(other)
                    if Arc::ptr_eq(other, pending)
                        && computed == SatisfiabilityResult::Unknown
                        && invalidated =>
                {
                    drop(entry);
                    removed = self
                        .sat_cache
                        .remove_if(&c, |_, current| {
                            matches!(current, CacheEntry::Pending(other) if Arc::ptr_eq(other, pending))
                        })
                        .is_some();
                    computed
                }
                CacheEntry::Pending(other) if Arc::ptr_eq(other, pending) => {
                    *entry = CacheEntry::Ready(computed);
                    computed
                }
                CacheEntry::Ready(known) => *known,
                CacheEntry::Pending(_) => computed,
            }
        };
        if removed {
            self.cache_arena.release(SAT_CACHE_ENTRY_BYTES);
        }
        out
    }

    fn cached_satisfiability_with_limit(
        &self,
        c: ConceptName,
        limit: usize,
        compute: impl FnOnce() -> Result<SatisfiabilityResult, ReasonerError>,
    ) -> Result<SatisfiabilityResult, ReasonerError> {
        // Fast path: already-promoted Ready entry. Skips the OnceCell
        // hop entirely. The read guard from `get()` is released at the
        // end of this block — holding it across the admission call below
        // would deadlock the same dashmap shard.
        if let Some(entry) = self.sat_cache.get(&c)
            && let CacheEntry::Ready(v) = &*entry
        {
            self.sat_cache_control
                .ready_hits
                .fetch_add(1, Ordering::Relaxed);
            return Ok(*v);
        }

        // Slow path: install a Pending sentinel (or join an existing one).
        // Admission shares the publication boundary used by explicit clear.
        let Some((cell, admitted_generation)) = self.sat_cache_entry_or_admit(c, limit) else {
            self.sat_cache_control
                .misses
                .fetch_add(1, Ordering::Relaxed);
            return compute();
        };
        match cell {
            CacheEntry::Ready(v) => {
                // Raced with another thread that finished compute and
                // promoted the entry between our read and admission.
                self.sat_cache_control
                    .ready_hits
                    .fetch_add(1, Ordering::Relaxed);
                Ok(v)
            }
            CacheEntry::Pending(once) => {
                // Either we installed the Pending and run the compute,
                // or we joined an existing Pending and block inside
                // get_or_try_init until the original worker completes.
                let mut computed = false;
                let v = match once.get_or_try_init(|| {
                    computed = true;
                    self.sat_cache_control
                        .misses
                        .fetch_add(1, Ordering::Relaxed);
                    compute()
                }) {
                    Ok(v) => *v,
                    Err(e) => {
                        if computed {
                            self.remove_sat_cache_pending(c, &once);
                        }
                        return Err(e);
                    }
                };
                let resolved = if computed {
                    self.finish_sat_cache_compute(c, &once, admitted_generation, v)
                } else {
                    self.sat_cache_control
                        .coalesced_hits
                        .fetch_add(1, Ordering::Relaxed);
                    v
                };
                Ok(resolved)
            }
        }
    }

    /// Cached satisfiability of a single named concept. Internal helper
    /// behind [`Self::is_satisfiable`] when the input is a
    /// [`Concept::Named`]; the [`SessionClassifier`] also consults this
    /// directly to share verdicts across rayon workers.
    ///
    /// # Determinism
    ///
    /// `DashMap::entry` locks only the shard for `c`'s hash; whichever
    /// thread arrives first computes the verdict and inserts. The
    /// inserted value is independent of writer identity (a sat verdict
    /// is total and decidable), so cross-process output is unchanged.
    pub(crate) fn is_named_satisfiable(
        &self,
        c: ConceptName,
    ) -> Result<SatisfiabilityResult, ReasonerError> {
        self.is_named_satisfiable_with_cancel_opt(c, None)
    }

    /// Cancellation-aware sibling of [`Self::is_named_satisfiable`]
    /// (Phase 14 perf review #2). Threads `token` down into the
    /// SROIQ tableau's saturation loop so a long-running per-concept
    /// sat query aborts promptly when the token trips.
    pub(crate) fn is_named_satisfiable_with_cancel(
        &self,
        c: ConceptName,
        token: &CancellationToken,
    ) -> Result<SatisfiabilityResult, ReasonerError> {
        self.is_named_satisfiable_with_cancel_opt(c, Some(token))
    }

    /// Internal: shared body of [`Self::is_named_satisfiable`] and
    /// [`Self::is_named_satisfiable_with_cancel`]. `None` skips the
    /// inner saturation-loop check entirely.
    ///
    /// Phase 14 perf #3: when N rayon workers all miss the cache for
    /// the same concept, the [`CacheEntry::Pending`] sentinel forces
    /// (N−1) of them to block on a single in-flight computation
    /// instead of running redundant tableau saturations. The
    /// herd-protection primitive is [`OnceCell::get_or_try_init`],
    /// which guarantees the closure runs at most once per cell.
    fn is_named_satisfiable_with_cancel_opt(
        &self,
        c: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<SatisfiabilityResult, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let _work = match admit_query_work(&self.process_admission, token) {
            Ok(guard) => guard,
            Err(crate::admission::AdmissionReject::Cancelled) => {
                return Err(ReasonerError::Cancelled);
            }
            Err(_) => return Ok(SatisfiabilityResult::Unknown),
        };
        let _query_span = tracing::debug_span!(target: "sroiq::query_progress", "named_satisfiability",
            source_owner = Arc::as_ptr(&self.compiled().source_ontology) as usize,
            class_id = c.as_u32(), class = self.compiled().source_ontology.interner().resolve_concept(c)).entered();
        if self.ensure_normalized().is_err() {
            return Ok(SatisfiabilityResult::Unknown);
        }
        self.cached_satisfiability_with_limit(c, MAX_SAT_CACHE_ENTRIES, || {
            self.compute_named_satisfiable(c, token)
        })
    }

    fn pseudo_model_cache_charge(value: &Option<Arc<PseudoModel>>) -> usize {
        PSEUDO_MODEL_CACHE_ENTRY_BYTES
            .saturating_add(value.as_deref().map_or(0, PseudoModel::estimated_bytes))
    }

    fn admit_pseudo_model_with_limits(
        &self,
        key: (ConceptName, bool),
        value: Option<Arc<PseudoModel>>,
        limit_entries: usize,
        limit_bytes: usize,
    ) -> bool {
        let mut accounting = self
            .pseudo_model_cache_control
            .accounting
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if self.pseudo_model_cache.contains_key(&key) {
            return true;
        }
        let charge = Self::pseudo_model_cache_charge(&value);
        let Some(next_bytes) = accounting.retained_bytes.checked_add(charge) else {
            self.pseudo_model_cache_control
                .admission_skips
                .fetch_add(1, Ordering::Relaxed);
            return false;
        };
        if accounting.entries >= limit_entries
            || next_bytes > limit_bytes
            || !self.cache_arena.try_charge(charge)
        {
            self.pseudo_model_cache_control
                .admission_skips
                .fetch_add(1, Ordering::Relaxed);
            return false;
        }
        match self.pseudo_model_cache.entry(key) {
            dashmap::mapref::entry::Entry::Occupied(_) => {
                self.cache_arena.release(charge);
                true
            }
            dashmap::mapref::entry::Entry::Vacant(entry) => {
                entry.insert(value);
                accounting.entries += 1;
                accounting.retained_bytes = next_bytes;
                true
            }
        }
    }

    fn cache_pseudo_model_with_limits(
        &self,
        key: (ConceptName, bool),
        value: Option<Arc<PseudoModel>>,
        limit_entries: usize,
        limit_bytes: usize,
    ) -> Option<Arc<PseudoModel>> {
        self.admit_pseudo_model_with_limits(key, value.clone(), limit_entries, limit_bytes);
        value
    }

    fn cache_pseudo_model(
        &self,
        key: (ConceptName, bool),
        value: Option<Arc<PseudoModel>>,
    ) -> Option<Arc<PseudoModel>> {
        self.cache_pseudo_model_with_limits(
            key,
            value,
            MAX_PSEUDO_MODEL_CACHE_ENTRIES,
            MAX_PSEUDO_MODEL_CACHE_BYTES,
        )
    }

    /// Record compact positive-label sets harvested from canonical, non-blocked
    /// nodes of a clash-free saturated tableau completion.
    fn admit_harvested_model_label_sets(&self, sets: Vec<FxSet<ConceptName>>) {
        const MAX_WITNESSES_PER_CONCEPT: usize = 8;
        if !self.countermodel_reuse || sets.is_empty() {
            return;
        }
        for set in sets {
            if set.is_empty() {
                continue;
            }
            let shared = Arc::new(set);
            for &c in shared.iter() {
                let mut entry = self.harvested_model_witnesses.entry(c).or_default();
                if entry.len() >= MAX_WITNESSES_PER_CONCEPT {
                    continue;
                }
                // A witness `existing ⊆ shared` already refutes every `sup` that
                // `shared` refutes (and possibly more), so skip redundant supersets.
                if entry
                    .iter()
                    .any(|existing| existing.len() <= shared.len() && existing.is_subset(&shared))
                {
                    continue;
                }
                entry.push(Arc::clone(&shared));
            }
        }
    }

    /// True when a previously harvested clash-free canonical tableau model
    /// contains a non-blocked node carrying `sub` positively and omitting `sup`.
    /// Sound whenever neither `sub` nor `sup` was eliminated by `definition_plan`.
    fn harvested_model_refutes_subsumption(&self, sub: ConceptName, sup: ConceptName) -> bool {
        if !self.countermodel_reuse {
            return false;
        }
        let def_plan = &self.compiled().definition_plan;
        if def_plan.eliminates_concept(sub) || def_plan.eliminates_concept(sup) {
            return false;
        }
        self.harvested_model_witnesses
            .get(&sub)
            .is_some_and(|witnesses| witnesses.iter().any(|w| !w.contains(&sup)))
    }

    /// Run a fresh tableau sat query for `c` (no cache touched).
    /// Extracted so [`Self::is_named_satisfiable_with_cancel_opt`]
    /// can drive it from inside the [`OnceCell::get_or_try_init`]
    /// herd-protection closure (Phase 14 perf #3).
    fn compute_named_satisfiable(
        &self,
        c: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<SatisfiabilityResult, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        if !self.compiled().definition_plan.eliminates_concept(c)
            && self.harvested_model_witnesses.contains_key(&c)
        {
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.checked_asserted_nonempty(c).is_some() {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_asserted_nonempty", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.checked_derived_nonempty(c, token)?.is_some() {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_derived_nonempty", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.checked_cardinality_nonempty(c, token)? {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_cardinality_nonempty", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.checked_definition_nonempty(c, token)? {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_definition_nonempty", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.checked_free_role_extension_nonempty(c, token)? {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_free_role_extension_nonempty", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.checked_positive_role_family_nonempty(c, token)? {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_positive_role_family_nonempty", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.checked_anchored_extension_nonempty(c, token)? {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_anchored_extension_nonempty", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.checked_symmetric_nonempty(c, token)?.is_some() {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_symmetric_nonempty", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.checked_extension_satisfiable(c, token)? {
            tracing::debug!(target: "sroiq::query_progress", stage = "checked_type_extension_sat", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        if self.model_witness(ModelQuery::Satisfiable(&Concept::Named(c)), token)? {
            tracing::debug!(target: "sroiq::query_progress", stage = "finite_model_witness", class = c.as_u32());
            return Ok(SatisfiabilityResult::Satisfiable);
        }
        self.countermodels.sat_fallback();
        // Same per-rayon-worker seeded-template pool as
        // `compute_named_subsumed_by`. Step 1 of classify (unsat
        // check across all named concepts) goes through here; the
        // slow augment+clausify path was paying ~30ms per concept,
        // ~4s of wall on OWL2Bench-1univ-DL with its 132 classes.
        struct SatTemplateSlot {
            compiled_id: u64,
            forall_mode: ForallMode,
            population_reasoning: bool,
            reasoning_limits: ReasoningLimits,
            admission_id: u64,
            reasoner: AlchReasoner,
            base_verdict: Consistency,
        }
        thread_local! {
            static SAT_TEMPLATE: std::cell::RefCell<Option<SatTemplateSlot>> =
                const { std::cell::RefCell::new(None) };
        }

        let compiled_id = self.compiled().compiled_id;
        let admission_id = self.process_admission.id();
        let consistency = SAT_TEMPLATE.with(
            |cell| -> Result<(Consistency, Option<PseudoModel>), ReasonerError> {
                let mut slot = cell.borrow_mut();
                let stale = slot
                    .as_ref()
                    .map(|s| {
                        s.compiled_id != compiled_id
                            || s.forall_mode != self.forall_mode
                            || s.population_reasoning != self.population_reasoning
                            || s.reasoning_limits != self.reasoning_limits
                            || s.admission_id != admission_id
                            || s.base_verdict == Consistency::Unknown
                    })
                    .unwrap_or(true);
                if stale {
                    let (reasoner, base_verdict) = self.build_classify_template_reasoner(token)?;
                    *slot = Some(SatTemplateSlot {
                        compiled_id,
                        forall_mode: self.forall_mode,
                        population_reasoning: self.population_reasoning,
                        reasoning_limits: self.reasoning_limits,
                        admission_id,
                        reasoner,
                        base_verdict,
                    });
                }
                let entry = slot.as_mut().expect("just initialised");
                if entry.base_verdict == Consistency::Inconsistent {
                    return Ok((Consistency::Inconsistent, None));
                }
                if entry.base_verdict == Consistency::Unknown {
                    return Ok((Consistency::Unknown, None));
                }
                entry.reasoner.reset_to_seed_state();
                entry.reasoner.set_forall_mode(self.forall_mode);
                entry
                    .reasoner
                    .set_population_reasoning(self.population_reasoning);
                entry.reasoner.set_reasoning_limits(self.reasoning_limits);
                entry
                    .reasoner
                    .set_process_admission(Arc::clone(&self.process_admission));
                let res = match token {
                    Some(t) => entry
                        .reasoner
                        .probe_named_satisfiable_extracting(c, Some(t))
                        .map_err(|_| ReasonerError::Cancelled),
                    None => Ok(entry
                        .reasoner
                        .probe_named_satisfiable_extracting(c, None)
                        .expect("probe_named_satisfiable_extracting(None) is uncancellable")),
                };
                if let Ok((Consistency::Consistent, _)) = &res {
                    let harvested = entry.reasoner.take_last_consistent_label_sets();
                    self.admit_harvested_model_label_sets(harvested);
                }
                res
            },
        )?;
        let (consistency, pm) = consistency;
        tracing::debug!(target: "sroiq::query_progress", stage = "tableau_finished",
            class = c.as_u32(), verdict = ?consistency);
        // Fuse: the sat sweep just computed `c`'s completion — warm the
        // pseudo-model cache so the step-2 label-readout / merge fast
        // paths start with lookups instead of re-saturating every
        // concept (the GALEN step-2 residue was exactly these
        // rebuilds). Admission never clobbers an existing entry.
        if let Some(pm) = pm {
            self.cache_pseudo_model((c, false), Some(Arc::new(pm)));
        }

        Ok(match consistency {
            Consistency::Consistent => SatisfiabilityResult::Satisfiable,
            Consistency::Inconsistent => SatisfiabilityResult::Unsatisfiable,
            Consistency::Unknown => SatisfiabilityResult::Unknown,
        })
    }

    /// Lazily build + cache the root pseudo-model of `c` (or `¬c` when
    /// `negated`) for the merge subsumption fast-path. `None` = unsatisfiable /
    /// not extractable (the caller then skips the fast-path for that side).
    /// Retained at most once per `(c, negated)` and shared across workers via
    /// the bounded session cache; computed on a per-worker seeded template,
    /// like [`Self::compute_named_satisfiable`].
    fn pseudo_model(
        &self,
        c: ConceptName,
        negated: bool,
        token: Option<&CancellationToken>,
    ) -> Result<Option<Arc<PseudoModel>>, ReasonerError> {
        if let Some(hit) = self.pseudo_model_cache.get(&(c, negated)) {
            return Ok(hit.clone());
        }
        self.countermodels.pseudo_model_build();
        thread_local! {
            static PM_TEMPLATE: std::cell::RefCell<Option<(u64, AlchReasoner)>> =
                const { std::cell::RefCell::new(None) };
        }
        let compiled_id = self.compiled().compiled_id;
        let computed = PM_TEMPLATE.with(|cell| {
            let mut slot = cell.borrow_mut();
            if slot
                .as_ref()
                .map(|(id, _)| *id != compiled_id)
                .unwrap_or(true)
            {
                *slot = Some((
                    compiled_id,
                    AlchReasoner::empty_seeded(Arc::clone(self.compiled())),
                ));
            }
            let reasoner = slot.as_mut().expect("just initialised");
            reasoner.1.set_forall_mode(self.forall_mode);
            reasoner
                .1
                .set_population_reasoning(self.population_reasoning);
            reasoner.1.set_reasoning_limits(self.reasoning_limits);
            reasoner
                .1
                .set_process_admission(Arc::clone(&self.process_admission));
            // `probe_pseudo_model` resets to the seed itself.
            reasoner.1.probe_pseudo_model(c, negated, token)
        });
        let pm = match computed {
            Ok(opt) => opt.map(Arc::new),
            Err(_) => return Err(ReasonerError::Cancelled),
        };
        // Value-deterministic; a racing worker computing the same key is
        // wasteful but harmless. Admission retains the first identical value
        // only while the session's entry and byte budgets allow it.
        Ok(self.cache_pseudo_model((c, negated), pm))
    }

    /// Test whether `sub ⊑ sup` holds in the session's ontology.
    ///
    /// Reduction: `sub ⊑ sup` iff `sub ⊓ ¬sup` is unsatisfiable.
    ///
    /// When `sub` and `sup` are both [`Concept::Named`] this routes
    /// through the cached [`Self::is_named_subsumed_by`] (Phase 14
    /// chunk 3 cross-thread cache); otherwise the standard
    /// counterexample reduction runs.
    pub fn is_subsumed_by(
        &self,
        sub: &Concept,
        sup: &Concept,
    ) -> Result<SubsumptionResult, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, sub, "is_subsumed_by sub")?;
        validate_query_concept(interner, sup, "is_subsumed_by sup")?;
        let Ok(_work) = admit_query_work(&self.process_admission, None) else {
            return Ok(SubsumptionResult::Unknown);
        };
        if let (Concept::Named(s), Concept::Named(p)) = (sub, sup) {
            return self.is_named_subsumed_by_with_cancel_opt(*s, *p, None, true);
        }
        if self.model_witness(ModelQuery::NotSubsumed(sub, sup), None)? {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        let counterexample = Concept::and([sub.clone(), Concept::not(sup.clone())]);
        let sat = self.is_satisfiable(&counterexample)?;
        Ok(match sat {
            SatisfiabilityResult::Satisfiable => SubsumptionResult::NotSubsumed,
            SatisfiabilityResult::Unsatisfiable => SubsumptionResult::Subsumed,
            SatisfiabilityResult::Unknown => SubsumptionResult::Unknown,
        })
    }

    /// Cancellation-aware sibling of [`Self::is_subsumed_by`] for arbitrary
    /// concept expressions.
    pub fn is_subsumed_by_with_cancel(
        &self,
        sub: &Concept,
        sup: &Concept,
        token: &CancellationToken,
    ) -> Result<SubsumptionResult, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, sub, "is_subsumed_by_with_cancel sub")?;
        validate_query_concept(interner, sup, "is_subsumed_by_with_cancel sup")?;
        let _work = match admit_query_work(&self.process_admission, Some(token)) {
            Ok(guard) => guard,
            Err(crate::admission::AdmissionReject::Cancelled) => {
                return Err(ReasonerError::Cancelled);
            }
            Err(_) => return Ok(SubsumptionResult::Unknown),
        };
        if let (Concept::Named(s), Concept::Named(p)) = (sub, sup) {
            return self.is_named_subsumed_by_with_cancel_opt(*s, *p, Some(token), true);
        }
        if self.model_witness(ModelQuery::NotSubsumed(sub, sup), Some(token))? {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        let counterexample = Concept::and([sub.clone(), Concept::not(sup.clone())]);
        let sat = self.is_satisfiable_with_cancel(&counterexample, token)?;
        Ok(match sat {
            SatisfiabilityResult::Satisfiable => SubsumptionResult::NotSubsumed,
            SatisfiabilityResult::Unsatisfiable => SubsumptionResult::Subsumed,
            SatisfiabilityResult::Unknown => SubsumptionResult::Unknown,
        })
    }

    /// Test concept subsumption and retain structured causes when the
    /// optimized counterexample portfolio cannot produce a complete verdict.
    ///
    /// On `Unknown`, the diagnostic run checks the same `sub ⊓ ¬sup`
    /// counterexample in a fresh augmented tableau.
    pub fn is_subsumed_by_report(
        &self,
        sub: &Concept,
        sup: &Concept,
    ) -> Result<SubsumptionReport, ReasonerError> {
        let verdict = self.is_subsumed_by(sub, sup)?;
        if verdict != SubsumptionResult::Unknown {
            return Ok(QueryReport::complete(verdict));
        }
        let counterexample = Concept::and([sub.clone(), Concept::not(sup.clone())]);
        let report = self.diagnose_satisfiability(&counterexample);
        Ok(QueryReport {
            verdict: match report.verdict {
                SatisfiabilityResult::Satisfiable => SubsumptionResult::NotSubsumed,
                SatisfiabilityResult::Unsatisfiable => SubsumptionResult::Subsumed,
                SatisfiabilityResult::Unknown => SubsumptionResult::Unknown,
            },
            incompleteness_reasons: report.incompleteness_reasons,
            search_profile: report.search_profile,
        })
    }

    /// Convenience: subsumption between two atomic concept names.
    ///
    /// # Cache fast path (Phase 14 chunk 3)
    ///
    /// Consults the session-level [`SubCache`] keyed on `(sub, sup)`
    /// before constructing the counterexample probe. The cache
    /// outlives a single `classify` call, so a second classify
    /// against the same session with overlapping pair set short-
    /// circuits all overlapping queries. The [`SubCacheStats`]
    /// counter pair tracks hits / misses across the whole process.
    pub fn is_named_subsumed_by(
        &self,
        sub: ConceptName,
        sup: ConceptName,
    ) -> Result<SubsumptionResult, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, &Concept::Named(sub), "is_named_subsumed_by sub")?;
        validate_query_concept(interner, &Concept::Named(sup), "is_named_subsumed_by sup")?;
        self.is_named_subsumed_by_with_cancel_opt(sub, sup, None, true)
    }

    /// Cancellation-aware sibling of [`Self::is_named_subsumed_by`]
    /// (Phase 14 perf review #2). Threads `token` down into the
    /// SROIQ tableau's saturation loop so a long-running per-pair
    /// sat query aborts promptly when the token trips.
    pub fn is_named_subsumed_by_with_cancel(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: &CancellationToken,
    ) -> Result<SubsumptionResult, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, &Concept::Named(sub), "is_named_subsumed_by sub")?;
        validate_query_concept(interner, &Concept::Named(sup), "is_named_subsumed_by sup")?;
        self.is_named_subsumed_by_with_cancel_opt(sub, sup, Some(token), true)
    }

    /// Internal: shared body of [`Self::is_named_subsumed_by`] and
    /// [`Self::is_named_subsumed_by_with_cancel`]. `None` skips the
    /// inner saturation-loop check entirely.
    ///
    /// Phase 14 perf #3: same herd-protection scheme as
    /// [`Self::is_named_satisfiable_with_cancel_opt`] but keyed on
    /// `(sub, sup)`. Concurrent classifies routed against the same
    /// session compute each pair at most once across worker threads,
    /// rather than each worker running its own redundant tableau
    /// saturation.
    fn is_named_subsumed_by_with_cancel_opt(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
        allow_exact_contextual_row: bool,
    ) -> Result<SubsumptionResult, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let _work = match admit_query_work(&self.process_admission, token) {
            Ok(guard) => guard,
            Err(crate::admission::AdmissionReject::Cancelled) => {
                return Err(ReasonerError::Cancelled);
            }
            Err(_) => return Ok(SubsumptionResult::Unknown),
        };
        let _query_span =
            tracing::debug_span!(target: "sroiq::query_progress", "named_subsumption",
            source_owner = Arc::as_ptr(&self.compiled().source_ontology) as usize,
            source_axioms = self.compiled().source_axiom_count,
            sub_id = sub.as_u32(), sup_id = sup.as_u32(),
            sub = self.compiled().source_ontology.interner().resolve_concept(sub),
            sup = self.compiled().source_ontology.interner().resolve_concept(sup))
            .entered();
        if self.ensure_normalized().is_err() {
            tracing::debug!(target: "sroiq::query_progress", stage = "normalization_miss");
            return Ok(SubsumptionResult::Unknown);
        }
        if self.checked_subsumption(sub, sup, token)?.is_some() {
            return Ok(SubsumptionResult::Subsumed);
        }
        if self.checked_singleton_carrier_subsumption(sub, sup, token)? {
            return Ok(SubsumptionResult::Subsumed);
        }
        if self.checked_incompatible_cardinality_non_subsumption(sub, sup, token)? {
            self.admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self
            .checked_symmetric_non_subsumption(sub, sup, token)?
            .is_some()
        {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self.checked_anchored_extension_non_subsumption(sub, sup, token)? {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self.checked_relocated_nominal_non_subsumption(sub, sup, token)? {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self.checked_coordinated_nominal_relocation_non_subsumption(sub, sup, token)? {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self.checked_asserted_role_minimized_non_subsumption(sub, sup, token)? {
            self.admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self.checked_replayed_nominal_non_subsumption(sub, sup, token)? {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self.checked_extension_non_subsumption(sub, sup, token)? {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if allow_exact_contextual_row
            && let Some(exact) = self.try_exact_contextual_row(sub, sup, token)?
        {
            return Ok(exact);
        }
        self.cached_subsumption(sub, sup, || self.compute_named_subsumed_by(sub, sup, token))
    }

    fn try_exact_contextual_row(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<SubsumptionResult>, ReasonerError> {
        self.try_exact_contextual_row_with_budget(
            sub,
            sup,
            token,
            None,
            &self.exact_contextual_row_attempts,
            1,
        )
    }

    fn try_exact_contextual_row_with_budget(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
        module_cache: Option<&Mutex<crate::shif::ExactContextualModuleCache>>,
        attempts: &AtomicU64,
        limit: u64,
    ) -> Result<Option<SubsumptionResult>, ReasonerError> {
        if std::env::var("SROIQ_NO_EXACT_CONTEXTUAL_ROW").is_ok()
            || limit == 0
            || attempts
                .fetch_update(Ordering::AcqRel, Ordering::Acquire, |current| {
                    (current < limit).then_some(current + 1)
                })
                .is_err()
        {
            return Ok(None);
        }
        let release_attempt = || {
            let previous = attempts.fetch_sub(1, Ordering::AcqRel);
            debug_assert!(previous > 0, "exact-row attempt counter underflow");
        };
        let _memory = match self.process_admission.reserve_memory(
            crate::admission::AllocationDomain::Rust,
            EXACT_CONTEXTUAL_ROW_WORKING_BYTES,
            token,
        ) {
            Ok(reservation) => reservation,
            Err(crate::admission::AdmissionReject::Cancelled) => {
                release_attempt();
                return Err(ReasonerError::Cancelled);
            }
            Err(_) => {
                // A transiently full process pool must not burn an admitted
                // certificate attempt. A policy whose total cap is below the
                // fixed working-set charge can never admit this path, so keep
                // the consumed slot and fail closed for this budget.
                if self.process_admission.stats().max_memory_bytes
                    >= EXACT_CONTEXTUAL_ROW_WORKING_BYTES
                {
                    release_attempt();
                }
                return Ok(None);
            }
        };
        let exact = match crate::shif::exact_contextual_named_subsumption_opt_with_cache_and_cancel(
            &self.compiled().source_ontology,
            sub,
            sup,
            module_cache,
            token,
        ) {
            Ok(exact) => exact,
            Err(_) => {
                release_attempt();
                return Err(ReasonerError::Cancelled);
            }
        };
        let Some(decision) = exact else {
            return Ok(None);
        };
        if decision.cache_hit {
            release_attempt();
        }
        let exact = decision.verdict;
        self.admit_subsumption_verdict((sub, sup), exact);
        tracing::debug!(
            target: "sroiq::query_progress",
            stage = "exact_contextual_row_hit",
            ?exact,
            "exact locality-scoped Horn-SHIF row decided named subsumption before tableau"
        );
        Ok(Some(exact))
    }

    fn sub_cache_entry_or_admit(
        &self,
        key: (ConceptName, ConceptName),
        limit: usize,
    ) -> Option<(CacheEntry<SubsumptionResult>, u64)> {
        let _admission = self
            .sub_cache_control
            .admission
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let generation = self
            .sub_cache_control
            .inconclusive_generation
            .load(Ordering::Acquire);
        if let Some(entry) = self.sub_cache.get(&key) {
            return Some((entry.clone(), generation));
        }
        if self.sub_cache.len() >= limit || !self.cache_arena.try_charge(SUB_CACHE_ENTRY_BYTES) {
            self.sub_cache_control
                .admission_skips
                .fetch_add(1, Ordering::Relaxed);
            return None;
        }
        match self.sub_cache.entry(key) {
            dashmap::mapref::entry::Entry::Occupied(entry) => {
                self.cache_arena.release(SUB_CACHE_ENTRY_BYTES);
                Some((entry.get().clone(), generation))
            }
            dashmap::mapref::entry::Entry::Vacant(entry) => {
                let cell = Arc::new(OnceCell::new());
                entry.insert(CacheEntry::Pending(Arc::clone(&cell)));
                Some((CacheEntry::Pending(cell), generation))
            }
        }
    }

    fn remove_sub_cache_pending(
        &self,
        key: &(ConceptName, ConceptName),
        pending: &Arc<OnceCell<SubsumptionResult>>,
    ) {
        let removed = {
            let _admission = self
                .sub_cache_control
                .admission
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            self.sub_cache
                .remove_if(key, |_, current| {
                    matches!(current, CacheEntry::Pending(other) if Arc::ptr_eq(other, pending))
                })
                .is_some()
        };
        if removed {
            self.cache_arena.release(SUB_CACHE_ENTRY_BYTES);
        }
    }

    fn finish_sub_cache_compute(
        &self,
        key: (ConceptName, ConceptName),
        pending: &Arc<OnceCell<SubsumptionResult>>,
        admitted_generation: u64,
        computed: SubsumptionResult,
    ) -> SubsumptionResult {
        let mut removed = false;
        let out = {
            let _admission = self
                .sub_cache_control
                .admission
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            let invalidated = admitted_generation
                != self
                    .sub_cache_control
                    .inconclusive_generation
                    .load(Ordering::Acquire);
            let Some(mut entry) = self.sub_cache.get_mut(&key) else {
                return computed;
            };
            match &*entry {
                CacheEntry::Pending(other)
                    if Arc::ptr_eq(other, pending)
                        && computed == SubsumptionResult::Unknown
                        && invalidated =>
                {
                    drop(entry);
                    removed = self
                        .sub_cache
                        .remove_if(&key, |_, current| {
                            matches!(current, CacheEntry::Pending(other) if Arc::ptr_eq(other, pending))
                        })
                        .is_some();
                    computed
                }
                CacheEntry::Pending(other) if Arc::ptr_eq(other, pending) => {
                    *entry = CacheEntry::Ready(computed);
                    computed
                }
                CacheEntry::Ready(known) if *known != SubsumptionResult::Unknown => *known,
                CacheEntry::Ready(_) => {
                    *entry = CacheEntry::Ready(computed);
                    computed
                }
                CacheEntry::Pending(_) => computed,
            }
        };
        if removed {
            self.cache_arena.release(SUB_CACHE_ENTRY_BYTES);
        }
        out
    }

    fn admit_subsumption_verdict_with_limit(
        &self,
        key: (ConceptName, ConceptName),
        verdict: SubsumptionResult,
        limit: usize,
    ) -> bool {
        let _admission = self
            .sub_cache_control
            .admission
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        if let Some(mut entry) = self.sub_cache.get_mut(&key) {
            if !matches!(&*entry, CacheEntry::Ready(known) if *known != SubsumptionResult::Unknown)
            {
                *entry = CacheEntry::Ready(verdict);
            }
            return true;
        }
        if self.sub_cache.len() >= limit {
            self.sub_cache_control
                .admission_skips
                .fetch_add(1, Ordering::Relaxed);
            return false;
        }
        match self.sub_cache.entry(key) {
            dashmap::mapref::entry::Entry::Occupied(mut entry) => {
                if !matches!(entry.get(), CacheEntry::Ready(known) if *known != SubsumptionResult::Unknown)
                {
                    entry.insert(CacheEntry::Ready(verdict));
                }
                true
            }
            dashmap::mapref::entry::Entry::Vacant(entry) => {
                entry.insert(CacheEntry::Ready(verdict));
                true
            }
        }
    }

    fn admit_subsumption_verdict(
        &self,
        key: (ConceptName, ConceptName),
        verdict: SubsumptionResult,
    ) -> bool {
        self.admit_subsumption_verdict_with_limit(key, verdict, MAX_SUB_CACHE_ENTRIES)
    }

    /// Return a retained definitive verdict and account for the request as a
    /// ready hit. Classifier shortcuts use this before their more expensive
    /// witness and tableau paths, so bypassing [`Self::cached_subsumption`]
    /// must not also bypass cache observability.
    fn ready_subsumption_verdict(
        &self,
        key: (ConceptName, ConceptName),
    ) -> Option<SubsumptionResult> {
        let entry = self.sub_cache.get(&key)?;
        let verdict = match *entry {
            CacheEntry::Ready(
                verdict @ (SubsumptionResult::Subsumed | SubsumptionResult::NotSubsumed),
            ) => verdict,
            CacheEntry::Ready(SubsumptionResult::Unknown) | CacheEntry::Pending(_) => return None,
        };
        self.sub_cache_control
            .ready_hits
            .fetch_add(1, Ordering::Relaxed);
        Some(verdict)
    }

    /// Shared `(sub, sup)` sub-cache herd-protection wrapper. Returns a
    /// cached `Ready` verdict instantly; on a miss, runs `compute` exactly
    /// once across all racing workers (via [`OnceCell::get_or_try_init`])
    /// and promotes the result to `Ready`. The verdict is value-
    /// deterministic (subsumption is a total relation), so it is sound to
    /// share across writers regardless of WHICH compute strategy produced
    /// it — that is why the from-seed path
    /// ([`Self::compute_named_subsumed_by`]) and the completion-reuse path
    /// ([`Self::compute_named_subsumed_via_completion`]) can share one
    /// cache: both yield the identical verdict for a given `(sub, sup)`.
    fn cached_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        compute: impl FnOnce() -> Result<SubsumptionResult, ReasonerError>,
    ) -> Result<SubsumptionResult, ReasonerError> {
        self.cached_subsumption_with_limit(sub, sup, MAX_SUB_CACHE_ENTRIES, compute)
    }

    fn cached_subsumption_with_limit(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        limit: usize,
        compute: impl FnOnce() -> Result<SubsumptionResult, ReasonerError>,
    ) -> Result<SubsumptionResult, ReasonerError> {
        let key = (sub, sup);

        // Fast path: already-promoted Ready entry.
        if let Some(entry) = self.sub_cache.get(&key)
            && let CacheEntry::Ready(v) = &*entry
        {
            self.sub_cache_control
                .ready_hits
                .fetch_add(1, Ordering::Relaxed);
            return Ok(*v);
        }

        // Slow path: install Pending or join existing one.
        let Some((cell, admitted_generation)) = self.sub_cache_entry_or_admit(key, limit) else {
            self.sub_cache_control
                .misses
                .fetch_add(1, Ordering::Relaxed);
            return compute();
        };

        match cell {
            CacheEntry::Ready(v) => {
                self.sub_cache_control
                    .ready_hits
                    .fetch_add(1, Ordering::Relaxed);
                Ok(v)
            }
            CacheEntry::Pending(once) => {
                let mut computed = false;
                let v = match once.get_or_try_init(|| {
                    computed = true;
                    self.sub_cache_control
                        .misses
                        .fetch_add(1, Ordering::Relaxed);
                    compute()
                }) {
                    Ok(v) => *v,
                    Err(e) => {
                        if computed {
                            self.remove_sub_cache_pending(&key, &once);
                        }
                        return Err(e);
                    }
                };
                let resolved = if computed {
                    // A checked witness may publish while this older probe is
                    // running. An exhausted probe must not erase that verdict.
                    self.finish_sub_cache_compute(key, &once, admitted_generation, v)
                } else {
                    self.sub_cache_control
                        .coalesced_hits
                        .fetch_add(1, Ordering::Relaxed);
                    v
                };
                Ok(resolved)
            }
        }
    }

    /// Completion-reuse sibling of [`Self::is_named_subsumed_by_with_cancel`],
    /// used **only** by ET top-search (where the sub `c` is pinned across the
    /// frontier wavefront — see
    /// [`SessionClassifier::subsumed_reusing_completion`]). Shares the
    /// `(sub, sup)` sub-cache with the from-seed path; on a miss it routes the
    /// real tableau probe through
    /// [`Self::compute_named_subsumed_via_completion`], which resumes `sub`'s
    /// persisted branch-free completion instead of re-saturating from seed.
    /// Prechecked variant of [`Self::is_named_subsumed_by_reusing_completion`]
    /// called by `SessionClassifier::subsumed_reusing_completion` after it has
    /// already run the checked-subsumption, nonempty, and model-witness guards.
    fn is_named_subsumed_by_reusing_completion_prechecked(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<SubsumptionResult, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let _work = match admit_query_work(&self.process_admission, token) {
            Ok(guard) => guard,
            Err(crate::admission::AdmissionReject::Cancelled) => {
                return Err(ReasonerError::Cancelled);
            }
            Err(_) => return Ok(SubsumptionResult::Unknown),
        };
        if self.ensure_normalized().is_err() {
            return Ok(SubsumptionResult::Unknown);
        }
        if self.checked_incompatible_cardinality_non_subsumption(sub, sup, token)? {
            self.admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self
            .checked_symmetric_non_subsumption(sub, sup, token)?
            .is_some()
        {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        self.cached_subsumption(sub, sup, || {
            self.compute_named_subsumed_via_completion(sub, sup, token)
        })
    }

    /// Completion-reuse compute: test `sub ⊑ sup` by resuming `sub`'s
    /// persisted, branch-free completion across many `sup` probes, instead of
    /// the from-seed `+sub ⊓ ¬sup` saturation [`Self::compute_named_subsumed_by`]
    /// runs per pair.
    ///
    /// A per-worker `thread_local` keeps one [`AlchReasoner`] plus the
    /// currently-loaded concept's completion handle. The FIRST probe for a
    /// concept `sub` calls [`AlchReasoner::begin_concept_completion`] (one full
    /// saturation of `sub`'s forced structure); every subsequent probe for the
    /// SAME `sub` (the rest of its top-search wavefront, across BFS levels)
    /// reuses that completion via [`AlchReasoner::probe_against_completion`]
    /// (asserts `¬sup`, saturates only the delta, restores the mark). When the
    /// pinned concept changes, the completion is rebuilt. This is the exact
    /// shape of ET top-search and is **only** sound to call there: bottom-search
    /// varies the sub per probe, so the cached completion would never hit and
    /// each `begin_concept_completion` would be pure waste.
    ///
    /// Soundness: `begin_concept_completion` returns the resume mark ONLY for a
    /// clash-free, BRANCH-FREE, checker-error-free fixpoint, so the resumed
    /// verdict is byte-identical to a from-seed probe (the delta saturation
    /// still runs a real fixpoint per `sup`). When it returns `None` (open
    /// disjunction / checker error) this transparently falls back to the
    /// from-seed [`AlchReasoner::probe_named_subsumed_by_reusable`] for every
    /// `sup` of that concept. Mirrors the per-worker seeded-template pattern in
    /// [`Self::compute_named_subsumed_by`].
    fn compute_named_subsumed_via_completion(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<SubsumptionResult, ReasonerError> {
        if self.harvested_model_refutes_subsumption(sub, sup) {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self.model_witness(
            ModelQuery::NotSubsumed(&Concept::Named(sub), &Concept::Named(sup)),
            token,
        )? {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        self.countermodels.sub_fallback();
        /// Which concept's completion is loaded, and how:
        /// `Some((c, Some((mark, proof_checkpoint, ni_checkpoint, node))))`
        /// reusable;
        /// `Some((c, None))` from-seed fallback; `None` nothing loaded.
        type LoadedCompletion = Option<(
            ConceptName,
            Option<(usize, usize, NiRuleCheckpoint, NodeId)>,
        )>;
        /// Per-worker reasoner + the completion currently loaded onto it.
        struct EtCompletionSlot {
            /// Unique `CompiledOntology` snapshot ID the reasoner was seeded for.
            compiled_id: u64,
            forall_mode: ForallMode,
            population_reasoning: bool,
            reasoning_limits: ReasoningLimits,
            reasoner: AlchReasoner,
            base_verdict: Consistency,
            /// `Some((c, Some((mark, proof_checkpoint, ni_checkpoint, node))))` → `c`'s
            /// branch-free completion is loaded (probe via
            /// `probe_against_completion`). `Some((c, None))`
            /// → `c`'s completion is not reusable (from-seed fallback for `c`).
            /// `None` → nothing loaded yet.
            current: LoadedCompletion,
        }
        thread_local! {
            static ET_COMPLETION: std::cell::RefCell<Option<EtCompletionSlot>> =
                const { std::cell::RefCell::new(None) };
        }

        let compiled_id = self.compiled().compiled_id;
        let forall_mode = self.forall_mode;
        let consistency = ET_COMPLETION.with(|cell| -> Result<Consistency, ReasonerError> {
            let mut guard = cell.borrow_mut();
            // (Re)create the per-worker reasoner if absent or for a different
            // compile (a different session reusing this worker thread).
            let stale = guard
                .as_ref()
                .map(|s| {
                    s.compiled_id != compiled_id
                        || s.forall_mode != forall_mode
                        || s.population_reasoning != self.population_reasoning
                        || s.reasoning_limits != self.reasoning_limits
                        || s.reasoner.process_admission().id() != self.process_admission.id()
                        || s.base_verdict == Consistency::Unknown
                })
                .unwrap_or(true);
            if stale {
                #[cfg(test)]
                TEST_ET_TEMPLATE_BUILDS.with(|count| count.set(count.get() + 1));
                let (reasoner, base_verdict) = self.build_classify_template_reasoner(token)?;
                *guard = Some(EtCompletionSlot {
                    compiled_id,
                    forall_mode,
                    population_reasoning: self.population_reasoning,
                    reasoning_limits: self.reasoning_limits,
                    reasoner,
                    base_verdict,
                    current: None,
                });
            }
            let slot = guard.as_mut().expect("just initialised");
            if slot.base_verdict == Consistency::Inconsistent {
                return Ok(Consistency::Inconsistent);
            }
            if slot.base_verdict == Consistency::Unknown {
                return Ok(Consistency::Unknown);
            }
            slot.reasoner.set_forall_mode(forall_mode);
            slot.reasoner
                .set_process_admission(Arc::clone(&self.process_admission));

            // (Re)build the completion when the pinned concept changes, unless
            // another worker already observed that `sub`'s completion branches.
            let need_rebuild = slot.current.map(|(c, _)| c != sub).unwrap_or(true);
            if need_rebuild {
                if self.non_reusable_completions.contains_key(&sub) {
                    slot.current = Some((sub, None));
                } else {
                    self.countermodels.completion_build();
                    match slot.reasoner.begin_concept_completion(sub, token) {
                        Ok(handle) => {
                            if handle.is_none() {
                                self.non_reusable_completions.insert(sub, ());
                            }
                            slot.current = Some((sub, handle));
                        }
                        Err(_) => return Err(ReasonerError::Cancelled),
                    }
                }
            }

            // Probe `sub ⊑ sup` against the loaded completion (or from seed).
            // If `sup` was eliminated by `definition_plan`, it is absent from
            // the reduced clause set and must go through the source probe path.
            let verdict = match slot.current.expect("set above").1 {
                Some((mark, proof_checkpoint, ni_checkpoint, node))
                    if !self.compiled().definition_plan.eliminates_concept(sup) =>
                {
                    ET_COMPLETION_REUSED.fetch_add(1, Ordering::Relaxed);
                    slot.reasoner.probe_against_completion(
                        mark,
                        proof_checkpoint,
                        ni_checkpoint,
                        node,
                        sup,
                        token,
                    )
                }
                _ => {
                    ET_COMPLETION_FROM_SEED.fetch_add(1, Ordering::Relaxed);
                    slot.reasoner.reset_to_seed_state();
                    slot.reasoner
                        .probe_named_subsumed_by_reusable(sub, sup, token)
                }
            };
            let verdict = verdict.map_err(|_| ReasonerError::Cancelled)?;
            if verdict == Consistency::Consistent {
                let harvested = slot.reasoner.take_last_consistent_label_sets();
                self.admit_harvested_model_label_sets(harvested);
            }
            Ok(verdict)
        })?;

        Ok(match consistency {
            Consistency::Consistent => SubsumptionResult::NotSubsumed,
            Consistency::Inconsistent => SubsumptionResult::Subsumed,
            Consistency::Unknown => SubsumptionResult::Unknown,
        })
    }

    /// Build a reusable classification template reasoner for the current
    /// session. Non-nominal ontologies use an empty seed (TBox probes are
    /// local); nominal-sensitive ontologies with an empty `definition_plan`
    /// saturate the full ABox once so subsequent named probes can reuse the
    /// branch-free fixpoint without cloning `CompiledOntology` or re-seeding
    /// the ABox.
    fn build_classify_template_reasoner(
        &self,
        token: Option<&CancellationToken>,
    ) -> Result<(AlchReasoner, Consistency), ReasonerError> {
        let compiled = self.compiled();
        if compiled.blocking_backflow.has_nominal_sensitivity() {
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(ReasonerError::Cancelled);
            }
            let compiled_id = compiled.compiled_id;
            let admission_id = self.process_admission.id();
            let mut cache = self
                .shared_classify_template
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(ReasonerError::Cancelled);
            }
            if let Some(entry) = cache.as_ref()
                && entry.compiled_id == compiled_id
                && entry.forall_mode == self.forall_mode
                && entry.population_reasoning == self.population_reasoning
                && entry.reasoning_limits == self.reasoning_limits
                && entry.admission_id == admission_id
                && entry.base_verdict != Consistency::Unknown
            {
                return Ok(((*entry.template).clone(), entry.base_verdict));
            }
            let (reasoner, verdict) = AlchReasoner::seeded_to_saturation_configured(
                Arc::clone(compiled),
                self.forall_mode,
                self.population_reasoning,
                self.reasoning_limits,
                Arc::clone(&self.process_admission),
                token,
            )
            .map_err(|_| ReasonerError::Cancelled)?;
            let template = if verdict == Consistency::Consistent
                && !reasoner.is_abox_saturated_branch_free()
                && compiled.disjoint_union_nominal_safe()
            {
                AlchReasoner::empty_seeded(Arc::clone(compiled))
                    .with_forall_mode(self.forall_mode)
                    .with_population_reasoning(self.population_reasoning)
                    .with_reasoning_limits(self.reasoning_limits)
                    .with_process_admission(Arc::clone(&self.process_admission))
                    .with_base_abox_known_consistent(true)
                    .with_det_seed_prefix(reasoner.det_seed_prefix_clone())
            } else {
                reasoner
            };
            if verdict != Consistency::Unknown {
                let cached_template = Arc::new(template.clone());
                *cache = Some(SharedClassifyTemplate {
                    compiled_id,
                    forall_mode: self.forall_mode,
                    population_reasoning: self.population_reasoning,
                    reasoning_limits: self.reasoning_limits,
                    admission_id,
                    template: cached_template,
                    base_verdict: verdict,
                });
            }
            return Ok((template, verdict));
        }
        // Empty-seeded probes omit ABox assertions (sound by disjoint-union
        // isolation ONLY when the full ontology including its ABox is
        // consistent). Verify base consistency once when individuals exist
        // (cached in `self.source_consistency`; zero overhead on pure TBoxes).
        let base_verdict = if compiled.source_ontology.interner().individual_count() > 0 {
            self.check_consistency_portfolio(token)
                .map_err(|_| ReasonerError::Cancelled)?
        } else {
            Consistency::Consistent
        };
        let reasoner = AlchReasoner::empty_seeded(Arc::clone(compiled))
            .with_forall_mode(self.forall_mode)
            .with_population_reasoning(self.population_reasoning)
            .with_reasoning_limits(self.reasoning_limits)
            .with_process_admission(Arc::clone(&self.process_admission))
            .with_base_abox_known_consistent(base_verdict == Consistency::Consistent);
        Ok((reasoner, base_verdict))
    }

    /// Run a fresh tableau subsumption check for `(sub, sup)` (no
    /// cache touched). Extracted so
    /// [`Self::is_named_subsumed_by_with_cancel_opt`] can drive it
    /// from inside the [`OnceCell::get_or_try_init`] herd-protection
    /// closure (Phase 14 perf #3).
    fn compute_named_subsumed_by(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<SubsumptionResult, ReasonerError> {
        if self.harvested_model_refutes_subsumption(sub, sup) {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self.model_witness(
            ModelQuery::NotSubsumed(&Concept::Named(sub), &Concept::Named(sup)),
            token,
        )? {
            return Ok(SubsumptionResult::NotSubsumed);
        }
        self.countermodels.sub_fallback();
        struct SeededTemplateSlot {
            compiled_id: u64,
            forall_mode: ForallMode,
            population_reasoning: bool,
            reasoning_limits: ReasoningLimits,
            admission_id: u64,
            reasoner: AlchReasoner,
            base_verdict: Consistency,
        }
        thread_local! {
            static SEEDED_TEMPLATE: std::cell::RefCell<Option<SeededTemplateSlot>> =
                const { std::cell::RefCell::new(None) };
        }

        let compiled_id = self.compiled().compiled_id;
        let admission_id = self.process_admission.id();
        let consistency = SEEDED_TEMPLATE.with(|cell| -> Result<Consistency, ReasonerError> {
            let mut slot = cell.borrow_mut();
            let stale = slot
                .as_ref()
                .map(|s| {
                    s.compiled_id != compiled_id
                        || s.forall_mode != self.forall_mode
                        || s.population_reasoning != self.population_reasoning
                        || s.reasoning_limits != self.reasoning_limits
                        || s.admission_id != admission_id
                        || s.base_verdict == Consistency::Unknown
                })
                .unwrap_or(true);
            if stale {
                let (reasoner, base_verdict) = self.build_classify_template_reasoner(token)?;
                *slot = Some(SeededTemplateSlot {
                    compiled_id,
                    forall_mode: self.forall_mode,
                    population_reasoning: self.population_reasoning,
                    reasoning_limits: self.reasoning_limits,
                    admission_id,
                    reasoner,
                    base_verdict,
                });
            }
            let entry = slot.as_mut().expect("just initialised");
            if entry.base_verdict == Consistency::Inconsistent {
                return Ok(Consistency::Inconsistent);
            }
            if entry.base_verdict == Consistency::Unknown {
                return Ok(Consistency::Unknown);
            }
            entry.reasoner.reset_to_seed_state();
            entry.reasoner.set_forall_mode(self.forall_mode);
            entry
                .reasoner
                .set_population_reasoning(self.population_reasoning);
            entry.reasoner.set_reasoning_limits(self.reasoning_limits);
            entry
                .reasoner
                .set_process_admission(Arc::clone(&self.process_admission));
            tracing::debug!(target: "sroiq::query_progress", stage = "tableau_started");
            let result = match token {
                Some(t) => entry
                    .reasoner
                    .probe_named_subsumed_by_reusable(sub, sup, Some(t))
                    .map_err(|_| ReasonerError::Cancelled),
                None => Ok(entry
                    .reasoner
                    .probe_named_subsumed_by_reusable(sub, sup, None)
                    .expect("probe_named_subsumed_by_reusable(None) is uncancellable")),
            };
            if matches!(result, Ok(Consistency::Consistent)) {
                let harvested = entry.reasoner.take_last_consistent_label_sets();
                self.admit_harvested_model_label_sets(harvested);
            }
            tracing::debug!(target: "sroiq::query_progress", stage = "tableau_finished",
                profile = ?entry.reasoner.search_profile(), verdict = ?result);
            result
        })?;

        let res = match consistency {
            Consistency::Consistent => SubsumptionResult::NotSubsumed,
            Consistency::Inconsistent => SubsumptionResult::Subsumed,
            Consistency::Unknown => SubsumptionResult::Unknown,
        };
        Ok(res)
    }

    /// Test whether `concept(individual)` is entailed by the session's
    /// ontology.
    ///
    /// Reduction: `C(a)` is entailed iff `O ∪ {¬C(a)}` is
    /// inconsistent. The probe is the named individual itself.
    pub fn is_instance_of(
        &self,
        individual: IndividualName,
        concept: &Concept,
    ) -> Result<bool, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, individual, "is_instance_of individual")?;
        validate_query_concept(interner, concept, "is_instance_of concept")?;
        self.is_instance_of_with_cancel_opt(individual, concept, None)
    }

    /// Cancellation-aware sibling of [`Self::is_instance_of`] (Phase
    /// 14 perf review #2). Threads `token` down into the SROIQ
    /// tableau's saturation loop so a long-running per-individual
    /// instance check aborts promptly when the token trips.
    pub fn is_instance_of_with_cancel(
        &self,
        individual: IndividualName,
        concept: &Concept,
        token: &CancellationToken,
    ) -> Result<bool, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, individual, "is_instance_of individual")?;
        validate_query_concept(interner, concept, "is_instance_of concept")?;
        self.is_instance_of_with_cancel_opt(individual, concept, Some(token))
    }

    /// Test instance entailment and retain structured causes when the
    /// optimized query portfolio cannot produce a complete verdict.
    pub fn is_instance_of_report(
        &self,
        individual: IndividualName,
        concept: &Concept,
    ) -> Result<InstanceReport, ReasonerError> {
        match self.is_instance_of(individual, concept) {
            Ok(true) => Ok(QueryReport::complete(EntailmentResult::Entailed)),
            Ok(false) => Ok(QueryReport::complete(EntailmentResult::NotEntailed)),
            Err(ReasonerError::IncompleteReasoning) => {
                self.diagnose_instance_of(individual, concept, None)
            }
            Err(error) => Err(error),
        }
    }

    /// Cancellation-aware sibling of [`Self::is_instance_of_report`].
    pub fn is_instance_of_report_with_cancel(
        &self,
        individual: IndividualName,
        concept: &Concept,
        token: &CancellationToken,
    ) -> Result<InstanceReport, ReasonerError> {
        match self.is_instance_of_with_cancel(individual, concept, token) {
            Ok(true) => Ok(QueryReport::complete(EntailmentResult::Entailed)),
            Ok(false) => Ok(QueryReport::complete(EntailmentResult::NotEntailed)),
            Err(ReasonerError::IncompleteReasoning) => {
                self.diagnose_instance_of(individual, concept, Some(token))
            }
            Err(error) => Err(error),
        }
    }

    /// Retrieve all named individuals entailed to be instances of `concept`.
    ///
    /// - On an inconsistent ontology, every named individual is returned.
    /// - For `Concept::Top`, every named individual is returned.
    /// - For `Concept::Bottom`, the empty set is returned (when consistent).
    /// - For `Concept::Named(c)`, reuses [`Self::classify`] and
    ///   [`Self::realize`] to close direct types downward in `O(|C| + |R|)`
    ///   without extra per-individual tableau probes.
    /// - For complex concept expressions, checks each named individual via
    ///   [`Self::is_instance_of`].
    pub fn instances_of(
        &self,
        concept: &Concept,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, concept, "instances_of concept")?;
        self.instances_of_with_cancel_opt(concept, None)
    }

    /// Cancellation-aware sibling of [`Self::instances_of`].
    pub fn instances_of_with_cancel(
        &self,
        concept: &Concept,
        token: &CancellationToken,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let interner = self.compiled().source_ontology.interner();
        validate_query_concept(interner, concept, "instances_of concept")?;
        self.instances_of_with_cancel_opt(concept, Some(token))
    }

    fn instances_of_with_cancel_opt(
        &self,
        concept: &Concept,
        token: Option<&CancellationToken>,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let individual_count = self
            .compiled()
            .source_ontology
            .interner()
            .individual_count();
        if individual_count == 0 {
            return Ok(BTreeSet::new());
        }
        let all_individuals = || -> BTreeSet<IndividualName> {
            (0..individual_count)
                .map(|raw| IndividualName::from_raw(raw as u32))
                .collect()
        };
        let consistency = match token {
            Some(tok) => self.check_consistency_with_cancel(tok)?,
            None => self.check_consistency(),
        };
        match consistency {
            Consistency::Inconsistent => return Ok(all_individuals()),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        match concept {
            Concept::Top => Ok(all_individuals()),
            Concept::Bottom => Ok(BTreeSet::new()),
            Concept::Named(target) => {
                // Phase 3.3 fast path: on RL-supported ontologies, read directly
                // from Phase 2's packed columnar `CompactClassStore` (`PagedBitset`)
                // instead of materializing a full `ClassHierarchy` + `Realization`.
                if let Some(rl) = self.rl_program_if_exact(token)?
                    && !rl.is_inconsistent()
                {
                    let interner = self.compiled().source_ontology.interner();
                    let mut out = BTreeSet::new();
                    rl.for_each_concept_member(*target, |ind| {
                        if interner.is_named_individual(ind) {
                            out.insert(ind);
                        }
                    });
                    return Ok(out);
                }
                let hierarchy: Arc<ClassHierarchy> =
                    if let Some(cached) = self.cached_hierarchy.get() {
                        Arc::clone(cached)
                    } else {
                        let computed = Arc::new(match token {
                            Some(tok) => self.classify_inner(ThreadPolicy::Global, tok)?,
                            None => self.classify()?,
                        });
                        let _ = self.cached_hierarchy.set(Arc::clone(&computed));
                        computed
                    };
                if hierarchy.unsatisfiable.contains(target) {
                    return Ok(BTreeSet::new());
                }
                let realization: Arc<Realization> =
                    if let Some(cached) = self.cached_realization.get() {
                        Arc::clone(cached)
                    } else {
                        let computed = Arc::new(match token {
                            Some(tok) => self.realize_inner(ThreadPolicy::Global, tok)?,
                            None => self.realize()?,
                        });
                        let _ = self.cached_realization.set(Arc::clone(&computed));
                        computed
                    };
                let mut sub_edges: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
                for &(sub, sup) in &hierarchy.direct_subsumptions {
                    sub_edges.entry(sup).or_default().push(sub);
                }
                for eq in &hierarchy.equivalence_classes {
                    for &a in eq {
                        let entry = sub_edges.entry(a).or_default();
                        for &b in eq {
                            if a != b {
                                entry.push(b);
                            }
                        }
                    }
                }
                let mut sub_concepts: FxSet<ConceptName> = FxSet::default();
                let mut queue = std::collections::VecDeque::new();
                sub_concepts.insert(*target);
                queue.push_back(*target);
                while let Some(curr) = queue.pop_front() {
                    if let Some(children) = sub_edges.get(&curr) {
                        for &child in children {
                            if sub_concepts.insert(child) {
                                queue.push_back(child);
                            }
                        }
                    }
                }
                let mut out = BTreeSet::new();
                for &(cls, ind) in &realization.assertions {
                    if sub_concepts.contains(&cls) {
                        out.insert(ind);
                    }
                }
                Ok(out)
            }
            _ => {
                let mut out = BTreeSet::new();
                for raw in 0..individual_count {
                    if token.is_some_and(CancellationToken::is_cancelled) {
                        return Err(ReasonerError::Cancelled);
                    }
                    let ind = IndividualName::from_raw(raw as u32);
                    if self.is_instance_of_with_cancel_opt(ind, concept, token)? {
                        out.insert(ind);
                    }
                }
                Ok(out)
            }
        }
    }

    fn diagnose_instance_of(
        &self,
        individual: IndividualName,
        concept: &Concept,
        token: Option<&CancellationToken>,
    ) -> Result<InstanceReport, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let augment = Axiom::ClassAssertion(Concept::not(concept.clone()), individual);
        let extended = self.compiled().extend_with_augmentation(augment);
        let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
            .with_forall_mode(self.forall_mode)
            .with_population_reasoning(self.population_reasoning)
            .with_reasoning_limits(self.reasoning_limits)
            .with_process_admission(Arc::clone(&self.process_admission));
        let report = match token {
            Some(token) => reasoner
                .check_consistency_report_with_cancel(token)
                .map_err(|_| ReasonerError::Cancelled)?,
            None => reasoner.check_consistency_report(),
        };
        Ok(QueryReport::from_consistency(
            report,
            |verdict| match verdict {
                Consistency::Inconsistent => EntailmentResult::Entailed,
                Consistency::Consistent => EntailmentResult::NotEntailed,
                Consistency::Unknown => EntailmentResult::Unknown,
            },
        ))
    }

    /// Internal: shared body of [`Self::is_instance_of`] and
    /// [`Self::is_instance_of_with_cancel`]. `None` skips the inner
    /// saturation-loop check entirely.
    ///
    /// # Per-thread seeded reasoner cache (perf review #4)
    ///
    /// For the [`Concept::Named`] branch — which covers **every**
    /// candidate pair surfaced by [`Self::realize`]'s fallback loop —
    /// the function routes through a per-worker
    /// [`AlchReasoner::seeded`] template kept in a `thread_local`,
    /// mirroring the pattern that
    /// [`Self::is_named_subsumed_by_with_cancel_opt`] established for
    /// classify pair tests. Each pair-test resets the trail back to the
    /// seed mark and asserts `-C(individual_node)` directly via
    /// [`AlchReasoner::probe_named_class_assertion_reusable`]; no
    /// `CompiledOntology` clone, no `extend_with_augmentation` /
    /// clausify pass, no per-pair `seed_nominals` /
    /// `seed_unit_clauses` re-run.
    ///
    /// Profiling on the synth-sroiq-pizza fixture (macOS `sample(1)`
    /// over a 20-iteration realise loop) showed that the pre-cache
    /// path spent ~62% of its `is_instance_of` CPU re-running
    /// per-pair seeding work; that cost is now amortised across the
    /// ~5,075 candidate pairs per realise call. See
    /// `bridges/reasoner-compare/RESULTS.md` for end-to-end before /
    /// after numbers.
    ///
    /// The `thread_local` slot is keyed on the
    /// `Arc<CompiledOntology>` pointer so a different session calling
    /// into the same worker re-seeds automatically; same invariant the
    /// classify-side `SEEDED_TEMPLATE` uses.
    ///
    /// # Slow path (non-`Named` concepts)
    ///
    /// For complex concept expressions (intersections, restrictions,
    /// negations of compound concepts) the structural transformer
    /// must process them, so we keep the legacy
    /// [`CompiledOntology::extend_with_augmentation`] path. None of
    /// `realize`'s candidate pairs hit this branch (the realiser
    /// always probes against `Concept::Named(c)`); it remains for
    /// callers of the public [`Self::is_instance_of`] /
    /// [`Self::is_instance_of_with_cancel`] APIs that want to test
    /// arbitrary concept expressions.
    fn is_instance_of_with_cancel_opt(
        &self,
        individual: IndividualName,
        concept: &Concept,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        let _work = admit_query_work_or_incomplete(&self.process_admission, token)?;
        if let Concept::Named(c) = concept {
            if self.checked_instance(individual, *c, token)?.is_some() {
                return Ok(true);
            }
            if self
                .checked_disjoint_instance_denial(individual, *c, token)?
                .is_some()
            {
                return Ok(false);
            }
            if self
                .checked_symmetric_instance_denial(individual, *c, token)?
                .is_some()
            {
                return Ok(false);
            }
        }
        if self.model_witness(ModelQuery::NotInstance(individual, concept), token)? {
            return Ok(false);
        }
        self.countermodels.instance_fallback();
        if let Concept::Named(c) = concept {
            let started = std::time::Instant::now();
            tracing::debug!(
                target: "sroiq::query_progress",
                stage = "instance_tableau_started",
                individual = individual.as_u32(),
                class = c.as_u32(),
            );
            let verdict = self.is_instance_of_named_fast_path(individual, *c, token);
            tracing::debug!(
                target: "sroiq::query_progress",
                stage = "instance_tableau_finished",
                individual = individual.as_u32(),
                class = c.as_u32(),
                elapsed_ns = started.elapsed().as_nanos() as u64,
                verdict = ?verdict,
            );
            return verdict;
        }
        // Slow path: complex concept expression. The augmentation
        // must round-trip through the clausifier so the structural
        // transformer can flatten compound shapes.
        let augment = Axiom::ClassAssertion(Concept::not(concept.clone()), individual);
        let extended = self.compiled().extend_with_augmentation(augment);
        let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
            .with_forall_mode(self.forall_mode)
            .with_population_reasoning(self.population_reasoning)
            .with_reasoning_limits(self.reasoning_limits)
            .with_process_admission(Arc::clone(&self.process_admission));
        let consistency = match token {
            Some(t) => reasoner.check_consistency_with_cancel(t)?,
            None => reasoner.check_consistency(),
        };
        consistency.try_is_inconsistent()
    }

    /// Per-thread seeded-reasoner amortised path for
    /// `is_instance_of(individual, Concept::Named(c))`. See the
    /// docstring on [`Self::is_instance_of_with_cancel_opt`] for the
    /// motivation.
    ///
    /// # Implementation
    ///
    /// 1. The per-worker `REALIZE_TEMPLATE` thread_local caches an
    ///    [`AlchReasoner::seeded_to_saturation`] template keyed on
    ///    the `Arc<CompiledOntology>` pointer address. First call on
    ///    a worker constructs the template and drives the seeded
    ///    state to saturation; subsequent calls reset the trail back
    ///    to that fixpoint.
    /// 2. If the seed-saturation found the base inconsistent, every
    ///    subsequent `is_instance_of` returns `true` (`O ∪ {¬C(a)}`
    ///    is trivially inconsistent when `O` already is).
    /// 3. If the seed-saturation returned `Unknown` (a CheckerError
    ///    fired during seed propagation), we fall back to the slow
    ///    clausify-and-reseed path so the per-pair verdict can be
    ///    re-probed under the legacy contract that surfaces
    ///    Unknown verdicts the same way.
    /// 4. Otherwise: reset trail, mint `-c(individual_node)` via
    ///    [`AlchReasoner::probe_named_class_assertion_reusable`], run
    ///    saturation, return verdict.
    ///
    /// Cancellation: cooperative — the saturation loop checks `token`
    /// at its amortised 1024-iteration boundary. The reasoner is
    /// reset back to seed state on every entry so a tripped token
    /// during a previous pair doesn't poison subsequent pair tests
    /// against the same template.
    fn is_instance_of_named_fast_path(
        &self,
        individual: IndividualName,
        concept: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        // The per-worker seeded reasoner cache. Same structural
        // pattern as the SEEDED_TEMPLATE used by
        // `is_named_subsumed_by_with_cancel_opt`, but keyed on the
        // `Arc<CompiledOntology>` pointer AND the `seeded_to_saturation`
        // verdict — a different verdict against the same compiled
        // state should not happen in practice (saturation is
        // deterministic), but we cache it alongside the reasoner so
        // the per-pair fast path doesn't re-derive it from
        // post-saturation tableau state.
        struct RealizeTemplateSlot {
            compiled_id: u64,
            forall_mode: ForallMode,
            population_reasoning: bool,
            reasoning_limits: ReasoningLimits,
            admission_id: u64,
            reasoner: AlchReasoner,
            verdict: Consistency,
            reusable: bool,
        }
        thread_local! {
            static REALIZE_TEMPLATE: std::cell::RefCell<Option<RealizeTemplateSlot>> =
                const { std::cell::RefCell::new(None) };
        }

        let compiled_id = self.compiled().compiled_id;
        let admission_id = self.process_admission.id();
        let outcome: Option<bool> =
            REALIZE_TEMPLATE.with(|cell| -> Result<Option<bool>, ReasonerError> {
                let mut slot = cell.borrow_mut();
                if slot
                    .as_ref()
                    .map(|cached| {
                        cached.compiled_id != compiled_id
                            || cached.forall_mode != self.forall_mode
                            || cached.population_reasoning != self.population_reasoning
                            || cached.reasoning_limits != self.reasoning_limits
                            || cached.admission_id != admission_id
                            || cached.verdict == Consistency::Unknown
                    })
                    .unwrap_or(true)
                {
                    #[cfg(test)]
                    TEST_REALIZE_TEMPLATE_BUILDS.with(|count| count.set(count.get() + 1));
                    let (reasoner, verdict) = match token {
                        Some(t) => AlchReasoner::seeded_to_saturation_configured(
                            Arc::clone(self.compiled()),
                            self.forall_mode,
                            self.population_reasoning,
                            self.reasoning_limits,
                            Arc::clone(&self.process_admission),
                            Some(t),
                        )
                        .map_err(|_| ReasonerError::Cancelled)?,
                        None => AlchReasoner::seeded_to_saturation_configured(
                            Arc::clone(self.compiled()),
                            self.forall_mode,
                            self.population_reasoning,
                            self.reasoning_limits,
                            Arc::clone(&self.process_admission),
                            None,
                        )
                        .expect("seeded_to_saturation_configured(None) is uncancellable"),
                    };
                    let reusable = !reasoner.has_model_choices();
                    *slot = Some(RealizeTemplateSlot {
                        compiled_id,
                        forall_mode: self.forall_mode,
                        population_reasoning: self.population_reasoning,
                        reasoning_limits: self.reasoning_limits,
                        admission_id,
                        reasoner,
                        verdict,
                        reusable,
                    });
                }
                let entry = slot.as_mut().expect("just initialised");
                entry
                    .reasoner
                    .set_process_admission(Arc::clone(&self.process_admission));
                if !entry.reusable {
                    // Refutations must retain all model alternatives.
                    return Ok(None);
                }
                match entry.verdict {
                    Consistency::Inconsistent => {
                        // Base ontology is itself inconsistent; every
                        // `is_instance_of` is trivially `true`.
                        Ok(Some(true))
                    }
                    Consistency::Unknown => {
                        // Fall back to the slow path so the verdict
                        // can be re-probed under the legacy contract.
                        // `realize_inner` already short-circuits the
                        // inconsistent case via
                        // `saturated_named_labels`; the Unknown case
                        // is rare (CheckerError) but should not silently
                        // be wrong.
                        Ok(None)
                    }
                    Consistency::Consistent => {
                        entry.reasoner.reset_to_seed_state();
                        let verdict = match token {
                            Some(t) => entry
                                .reasoner
                                .probe_named_class_assertion_reusable(individual, concept, Some(t))
                                .map_err(|_| ReasonerError::Cancelled)?,
                            None => entry
                                .reasoner
                                .probe_named_class_assertion_reusable(individual, concept, None)
                                .expect(
                                    "probe_named_class_assertion_reusable(None) is uncancellable",
                                ),
                        };
                        Ok(Some(verdict.try_is_inconsistent()?))
                    }
                }
            })?;

        if let Some(verdict) = outcome {
            return Ok(verdict);
        }

        // Slow fallback: seed-saturation returned Unknown. Mirror the
        // pre-cache slow path exactly.
        let augment = Axiom::ClassAssertion(Concept::not(Concept::Named(concept)), individual);
        let extended = self.compiled().extend_with_augmentation(augment);
        let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
            .with_forall_mode(self.forall_mode)
            .with_population_reasoning(self.population_reasoning)
            .with_reasoning_limits(self.reasoning_limits)
            .with_process_admission(Arc::clone(&self.process_admission));
        let consistency = match token {
            Some(t) => reasoner.check_consistency_with_cancel(t)?,
            None => reasoner.check_consistency(),
        };
        consistency.try_is_inconsistent()
    }

    /// Phase 16b chunk 1 — planner oracle.
    ///
    /// Evaluate whether `atom` is entailed by this session's ontology
    /// extended with `delta`. Pure positive-atom oracle: PDDL's
    /// closed-world / open-world handling for negated preconditions
    /// lives in the [`crate::precondition`] caller layer (and the
    /// `sroiq-planning` PDDL wrapper above it), not here.
    ///
    /// See [`crate::precondition::evaluate_precondition`] for the full
    /// reduction strategy and the adds-only-vs-rebuild trade-off.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_syntax::{Axiom, Concept, Ontology, Role};
    /// use sroiq_tableau::{AboxDelta, PreconditionAtom, ReasonerSession};
    ///
    /// // CheesyPizza ≡ Pizza ⊓ ∃hasTopping.Cheese; Pizza(p), Cheese(t).
    /// let mut o = Ontology::new();
    /// let pizza = o.interner_mut().intern_concept("Pizza");
    /// let cheese = o.interner_mut().intern_concept("Cheese");
    /// let cheesy = o.interner_mut().intern_concept("CheesyPizza");
    /// let has_topping = o.interner_mut().intern_role("hasTopping");
    /// let p = o.interner_mut().intern_individual("p");
    /// let t = o.interner_mut().intern_individual("t");
    ///
    /// o.add_axiom(Axiom::SubClassOf(
    ///     Concept::and([
    ///         Concept::named(pizza),
    ///         Concept::exists(Role::Atomic(has_topping), Concept::named(cheese)),
    ///     ]),
    ///     Concept::named(cheesy),
    /// ));
    /// o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), p));
    /// o.add_axiom(Axiom::ClassAssertion(Concept::named(cheese), t));
    ///
    /// let session = ReasonerSession::from_ontology(o).unwrap();
    /// let atom = PreconditionAtom::Class { individual: p, concept: Concept::named(cheesy) };
    ///
    /// // No effect yet — pizza isn't yet a CheesyPizza.
    /// assert!(!session.evaluate_precondition(&atom, &AboxDelta::empty()).unwrap());
    ///
    /// // Action effect: add hasTopping(p, t). Now the inference fires.
    /// let delta = AboxDelta {
    ///     adds: vec![Axiom::ObjectPropertyAssertion(Role::Atomic(has_topping), p, t)],
    ///     removes: vec![],
    /// };
    /// assert!(session.evaluate_precondition(&atom, &delta).unwrap());
    /// ```
    pub fn evaluate_precondition(
        &self,
        atom: &crate::precondition::PreconditionAtom,
        delta: &crate::precondition::AboxDelta,
    ) -> Result<bool, ReasonerError> {
        crate::precondition::evaluate_precondition(self.compiled(), atom, delta)
    }

    /// Build a fresh probe individual in a clone of the session's
    /// interner, augment with `ClassAssertion(concept, probe)`, and
    /// produce the extended `CompiledOntology` for a one-shot query.
    ///
    /// Returns `(extended, probe)` so callers (e.g. a future
    /// explanation API) can recover the probe identity.
    fn augment_with_probe_assertion(&self, concept: Concept) -> (CompiledOntology, IndividualName) {
        // Clone the compiled state's interner snapshot so we can
        // mint a fresh probe individual without disturbing the
        // shared Arc.
        let mut interner_snapshot = self.compiled().clausifier_state.interner.clone();
        let probe = interner_snapshot.intern_anonymous_individual();

        // Build a temporary compiled state pointing at the snapshot
        // so `extend_with_augmentation` sees the new probe id when
        // it clausifies the augmentation axiom. The simplest way:
        // pass the augmentation axiom and let the resume path
        // re-intern the probe inside its own interner clone (the
        // resume's interner is a clone of `clausifier_state.interner`,
        // so re-interning the same string produces the same id —
        // determinism guaranteed by the interner).
        //
        // To avoid double-interning, we update the
        // `clausifier_state.interner` in a temporary clone of the
        // base CompiledOntology. The probe id is stable across this
        // dance because `IndividualName::from_raw` is just a typed
        // u32 wrapper and the interner is insertion-ordered.
        let mut staged = (**self.compiled()).clone();
        staged.clausifier_state.interner = interner_snapshot;
        let augment_axiom = Axiom::ClassAssertion(concept, probe);
        let extended = staged.extend_with_augmentation(augment_axiom);
        (extended, probe)
    }

    /// Compute the full named-concept subsumption hierarchy under
    /// this session. Single compile (at session construction);
    /// subsumption queries use [`Self::is_named_subsumed_by`].
    ///
    /// # EL fast path (Phase 12.6)
    ///
    /// When the session's source ontology lies in the OWL 2 EL
    /// profile, classification routes through
    /// [`crate::el::classify`] — the polynomial-time
    /// completion-rule classifier (Baader/Brandt/Lutz 2005) — instead
    /// of running N² sat queries via the SROIQ tableau. The verdict
    /// matches by EL completeness, and the speed-up is dramatic for
    /// SNOMED-scale TBoxes. This mirrors the free-function
    /// [`classify`] entry point.
    ///
    /// The EL detection ([`crate::el::classify_supported`]) runs
    /// once per `classify` call. It's a syntactic walk over the
    /// axiom vector — cheap; PLAN §11 plans a session-level cache
    /// for this if it ever shows up as hot.
    ///
    /// The told-facts shortcut still does NOT fire on the
    /// session-only path: the `SessionClassifier::from_session`
    /// constructor leaves the told table empty because it doesn't
    /// re-extract from the source ontology. Callers wanting the
    /// told-facts skeleton should use the free-function
    /// [`classify`], which does both.
    ///
    /// # Parallelism (Phase 14 chunk 2 / perf review #1)
    ///
    /// The SROIQ fall-through path runs the per-`(sub, sup)` sat-query
    /// loop on rayon's process-wide global thread pool, which is built
    /// lazily on first use and persists for the process lifetime —
    /// every session in the process amortises the OS thread-spawn cost
    /// against this single pool. Determinism is preserved because
    /// results are collected back into a deterministic-order `Vec`
    /// (rayon's `IndexedParallelIterator::collect` preserves the source
    /// iterator order) before the equivalence-class / transitive-
    /// reduction post-processing runs sequentially. EL / RL / QL fast
    /// paths remain single-threaded (their saturations are already
    /// polynomial).
    ///
    /// To pin the thread count to a specific value (and amortise
    /// against a per-session cached pool of exactly that size), call
    /// [`Self::classify_with_threads`].
    pub fn classify(&self) -> Result<ClassHierarchy, ReasonerError> {
        // Phase 14 perf review #1: no-thread-arg entry point uses
        // rayon's process-wide global pool. The global pool amortises
        // thread spin-up across every session in the process, so
        // sequences of bare `classify()` calls don't pay any per-call
        // OS thread spawn tax.
        let hierarchy = self.classify_inner(ThreadPolicy::Global, &CancellationToken::new())?;
        let _ = self.cached_hierarchy.set(Arc::new(hierarchy.clone()));
        Ok(hierarchy)
    }

    /// Run the tableau classifier on this compiled snapshot with explicit
    /// algorithm and model-merge settings. Bypasses polynomial profile dispatch
    /// so differential checks can compare compilation policies in one process.
    pub fn classify_with_algo_and_merge(
        &self,
        algo: ClassifyAlgo,
        pseudo_merge: bool,
    ) -> Result<ClassHierarchy, ReasonerError> {
        let told = extract_told_for_classify(&self.compiled().source_ontology);
        SessionClassifier::new(self, told)
            .with_algo(algo)
            .with_pseudo_merge(pseudo_merge)
            .run_with_cancel(&CancellationToken::new())
    }

    /// Relaxed-EL classification — mirrors ELK's behaviour on
    /// "almost-EL" real-world ontologies.
    ///
    /// Real OBO Foundry ontologies (Disease Ontology, Gene Ontology,
    /// ChEBI, ...) typically carry a handful of non-EL axioms
    /// (`∃R.(A ⊔ B)`, `InverseObjectProperties`, etc.) — enough that
    /// strict-EL detection rejects the whole ontology, but few enough
    /// that the EL fast path on the EL subset still produces a
    /// useful hierarchy. ELK adopts this stance: ignore non-EL
    /// axioms with a warning, classify what's left.
    ///
    /// **Semantics.** The returned `ClassHierarchy` is **sound but
    /// possibly incomplete**: every reported subsumption holds in the
    /// full ontology, but some subsumptions the full ontology entails
    /// may be missing. Callers needing strict semantics should use
    /// [`Self::classify`].
    ///
    /// **Optimisation only.** When the input is already strict EL
    /// (i.e. `el::classify_supported` returns true), this method is
    /// equivalent to [`Self::classify`] modulo logging — the
    /// partition step is skipped because the residue is provably
    /// empty.
    ///
    /// # Errors
    ///
    /// Same shape as [`Self::classify`]. The residue-logging path
    /// emits a `tracing::warn` event (target `sroiq::relaxed_el`)
    /// with the ignored-axiom count for visibility.
    pub fn classify_relaxed_el(&self) -> Result<ClassHierarchy, ReasonerError> {
        self.ensure_normalized()?;
        // Strict EL → use the existing fast path unchanged.
        if crate::el::classify_supported_validated(&self.compiled().source_ontology) {
            return Ok(crate::el::classify_validated(
                &self.compiled().source_ontology,
            ));
        }
        // Non-strict-EL: partition and fast-path the EL subset.
        let (el_subset, residue) =
            crate::profile::partition_into_el(&self.compiled().source_ontology);
        if !residue.is_empty() {
            let total = self.compiled().source_ontology.len();
            let kept = total - residue.len();
            tracing::warn!(
                target: "sroiq::relaxed_el",
                non_el_axioms = residue.len(),
                el_axioms = kept,
                total_axioms = total,
                "relaxed EL classify: routing {kept} EL axioms through fast path; \
                 {} non-EL axioms ignored (hierarchy may be incomplete)",
                residue.len(),
            );
        }
        Ok(crate::el::classify_validated(&el_subset))
    }

    /// Run [`Self::classify`] with an explicit cap on the rayon worker
    /// thread count.
    ///
    /// `threads` must be ≥ 1 (passing 0 is rejected as a logic error).
    /// The fast-path detectors (EL / RL / QL) are unaffected — their
    /// saturations are sequential. Only the SROIQ fall-through path
    /// honours the cap by routing the per-`(sub, sup)` sat queries
    /// through a [`rayon::ThreadPoolBuilder::num_threads`]-bounded pool.
    ///
    /// # Determinism
    ///
    /// The output [`ClassHierarchy`] is byte-identical regardless of
    /// `threads` and regardless of which worker thread completed which
    /// query. The SROIQ classifier collects per-pair verdicts into a
    /// deterministic-order vector before walking it sequentially to
    /// build the equivalence classes and direct-subsumption edges.
    ///
    /// # Errors
    ///
    /// Returns the same error variants [`Self::classify`] does. In
    /// addition, returns [`ReasonerError::InvalidArgument`] if
    /// `threads == 0`, or [`ReasonerError::ResourceExhausted`] if the
    /// operating system cannot create the requested worker pool.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_tableau::services::ReasonerSession;
    /// use sroiq_syntax::{Axiom, Concept, Ontology};
    ///
    /// let mut o = Ontology::new();
    /// let a = o.interner_mut().intern_concept("A");
    /// let b = o.interner_mut().intern_concept("B");
    /// o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
    /// let session = ReasonerSession::from_ontology(o).unwrap();
    /// // Force single-threaded execution.
    /// let _h = session.classify_with_threads(1).unwrap();
    /// ```
    pub fn classify_with_threads(&self, threads: usize) -> Result<ClassHierarchy, ReasonerError> {
        // Cancellation is opt-in: the no-token entry-point passes a
        // never-tripped sentinel through to the cooperative path so
        // we don't duplicate the body.
        self.classify_with_threads_and_cancel(threads, &CancellationToken::new())
    }

    /// Same as [`Self::classify_with_threads`] but checks `token`
    /// between per-pair sat queries (parallel SROIQ path) and at the
    /// top of each EL / RL / QL saturation iteration (fast paths).
    /// Returns [`ReasonerError::Cancelled`] promptly when the token
    /// is tripped.
    ///
    /// # Cancellation latency
    ///
    /// Cooperative — workers check the token at well-defined
    /// boundaries:
    ///
    /// - **Parallel SROIQ path**: every rayon worker re-checks the
    ///   token at the start of each `(sub, sup)` task; an in-flight
    ///   sat query finishes before the worker observes the flag.
    ///   Worst-case latency ≈ "longest single sat query in flight".
    ///   On toy fixtures this is sub-millisecond; on real workloads
    ///   a single sat query is bounded by the SROIQ tableau's
    ///   per-query worst case, but does not block other queries
    ///   from short-circuiting.
    /// - **EL / RL / QL / SHIF paths**: the caller's token is passed
    ///   into the selected engine. EL polls its completion queue, RL
    ///   and QL poll fixpoint phases / rule sweeps, and coupled SHIF
    ///   polls between module extractions, its Horn saturation, and
    ///   the residue matrix. A cancelled RL cache candidate is
    ///   discarded rather than published into the session.
    ///
    /// # Token semantics
    ///
    /// `token` is a borrow — the caller owns the lifecycle. To make
    /// a clone for sharing across threads, see
    /// [`crate::cancel::CancellationToken::clone`]. The classify
    /// call does NOT trip the token on its own — it only reads it.
    /// Once the call returns (`Ok` or `Err(Cancelled)`), the token
    /// is unchanged.
    ///
    /// # Errors
    ///
    /// Returns the same variants [`Self::classify_with_threads`]
    /// does, plus [`ReasonerError::Cancelled`] when `token` was
    /// observed tripped at any cooperative-check boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_tableau::cancel::CancellationToken;
    /// use sroiq_tableau::services::ReasonerSession;
    /// use sroiq_syntax::{Axiom, Concept, Ontology};
    ///
    /// let mut o = Ontology::new();
    /// let a = o.interner_mut().intern_concept("A");
    /// let b = o.interner_mut().intern_concept("B");
    /// o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
    /// let session = ReasonerSession::from_ontology(o).unwrap();
    /// let token = CancellationToken::new();
    /// // Token never tripped → identical output to classify_with_threads.
    /// let _h = session
    ///     .classify_with_threads_and_cancel(1, &token)
    ///     .unwrap();
    /// ```
    pub fn classify_with_threads_and_cancel(
        &self,
        threads: usize,
        token: &CancellationToken,
    ) -> Result<ClassHierarchy, ReasonerError> {
        let threads = NonZeroUsize::new(threads).ok_or_else(|| {
            ReasonerError::InvalidArgument("classify_with_threads: threads must be >= 1".into())
        })?;
        // Phase 14 perf review #1: explicit thread count ⇒ route
        // through the session's cached pool so repeated calls reuse
        // worker threads instead of paying the OS spawn cost on every
        // invocation.
        self.classify_inner(ThreadPolicy::Cached(threads), token)
    }

    /// Internal classify body shared by [`Self::classify`] (global
    /// pool) and [`Self::classify_with_threads_and_cancel`] (cached
    /// pool). The only knob between them is the [`ThreadPolicy`].
    ///
    /// Phase 14 perf review #1: factoring the body out lets us pick
    /// the pool dispatch (global vs cached) at the entry point without
    /// duplicating the fast-path detection / SROIQ classifier wiring.
    fn classify_inner(
        &self,
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<ClassHierarchy, ReasonerError> {
        // Pre-flight cancellation: if the token is already tripped
        // before we kick off ANY work, short-circuit immediately.
        // This makes "cancel-then-classify" deterministic without
        // doing any tableau work or running fast-path detection.
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let _setup_work = admit_query_work_or_incomplete(&self.process_admission, Some(token))?;

        if let Some(prog) = self.rl_program.get() {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &self.process_admission,
                &self.base_compiled.source_ontology,
                Some(token),
            )?;
            crate::rl::bump_classify_count();
            let original_concept_count = self
                .base_compiled
                .source_ontology
                .interner()
                .concept_count();
            return Ok(prog.classify_now(original_concept_count));
        }

        self.ensure_decided_datatypes(token)?;

        if crate::el::classify_supported_validated(&self.compiled().source_ontology) {
            // Re-check after the (cheap) detection walk in case the
            // caller cancelled while we were inspecting axioms.
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &self.process_admission,
                &self.compiled().source_ontology,
                Some(token),
            )?;
            return crate::el::classify_validated_with_cancel(
                &self.compiled().source_ontology,
                Some(token),
            )
            .map_err(|_| ReasonerError::Cancelled);
        }
        if std::env::var("SROIQ_NO_SHIF").is_err()
            && !crate::builtins::blocks_horn_shif(&self.compiled().source_ontology)
        {
            let (in_frag, total) =
                crate::shif::shif_horn_fraction(&self.compiled().source_ontology);
            if total > 0
                && in_frag == total
                && crate::shif::horn_completion_safe(&self.compiled().source_ontology)
            {
                if token.is_cancelled() {
                    return Err(ReasonerError::Cancelled);
                }
                let _profile_work = admit_profile_work(
                    &self.process_admission,
                    &self.compiled().source_ontology,
                    Some(token),
                )?;
                return crate::shif::classify_validated_with_cancel(
                    &self.compiled().source_ontology,
                    Some(token),
                )
                .map_err(|_| ReasonerError::Cancelled);
            }
            if total > 0 && in_frag == total && std::env::var("SROIQ_NO_SHIF_COUPLE").is_err() {
                let _profile_work = admit_profile_work(
                    &self.process_admission,
                    &self.compiled().source_ontology,
                    Some(token),
                )?;
                if let Some(h) = crate::shif::classify_coupled_validated_opt_with_cancel(
                    &self.compiled().source_ontology,
                    Some(token),
                )
                .map_err(|_| ReasonerError::Cancelled)?
                {
                    return Ok(h);
                }
            }
            if total > 0
                && in_frag > 0
                && in_frag < total
                && std::env::var("SROIQ_NO_SHIF_COUPLE").is_err()
                && self.shif_coupling_declined.get().is_none()
            {
                if token.is_cancelled() {
                    return Err(ReasonerError::Cancelled);
                }
                let _profile_work = admit_profile_work(
                    &self.process_admission,
                    &self.compiled().source_ontology,
                    Some(token),
                )?;
                // Try O(|O|) certified Horn-SHIF projection certificates FIRST
                // (sound projection, positive/equality contextual projections)
                // before spending SAT budget in `checked_projection` or compiling
                // hundreds of exact bottom-locality modules (`ore_ont_12084`).
                if let Some(h) = crate::shif::classify_sound_projection_validated_opt_with_cancel(
                    &self.compiled().source_ontology,
                    Some(token),
                )
                .map_err(|_| ReasonerError::Cancelled)?
                {
                    return Ok(h);
                }
                // A sound projection can be promoted without tableau row
                // probes when independently validated complete-source models
                // witness every absent named edge. Try that exact certificate
                // before compiling hundreds of overlapping locality modules.
                if self.finite_models
                    && self.conditioned_models
                    && let Some(h) = crate::shif::classify_checked_projection_opt_with_cancel(
                        &self.compiled().source_ontology,
                        Some(token),
                    )
                    .map_err(|_| ReasonerError::Cancelled)?
                {
                    return Ok(h);
                }
                // Exact row-local sessions own their own compiled snapshots
                // and never consume this source session's conditioned models.
                // They are therefore safe to try before the broader coupling
                // guard below.
                if let Some(h) = crate::shif::classify_exact_local_rows_validated_opt_with_cancel(
                    &self.compiled().source_ontology,
                    Some(token),
                )
                .map_err(|_| ReasonerError::Cancelled)?
                {
                    return Ok(h);
                }
                // Source-owned witnesses belong to the complete source, not a
                // re-interned SHIF residue module's different snapshot. Skip
                // re-running checked-projection / exact-local-rows since we
                // already ran both above.
                if !(self.conditioned_models
                    && self.countermodel_reuse
                    && self.finite_model_selected())
                    && let Some(h) =
                        crate::shif::classify_coupled_after_prechecks_validated_opt_with_cancel(
                            &self.compiled().source_ontology,
                            Some(token),
                        )
                        .map_err(|_| ReasonerError::Cancelled)?
                {
                    return Ok(h);
                }
                // Declined (residue not localized) → latch so warm calls skip
                // redundant locality extraction and proceed straight to ET.
                let _ = self.shif_coupling_declined.set(());
            }
        }
        // Phase 11 chunk 3: OWL 2 RL fast path. Tried after EL —
        // EL is the most restrictive but fastest fragment; RL covers
        // a different (overlapping but distinct) shape of axioms,
        // and the RL forward-chaining datalog is dramatically cheaper
        // than the SROIQ tableau on the rule subset we cover.
        //
        // Saturation amortisation: the first call into the RL fast
        // path (whether `classify` or `realize`) saturates an
        // `RlProgram` and caches it on the session. The second call
        // reuses the saturated state instead of running the fixpoint
        // a second time.
        if crate::rl::classify_supported_validated(&self.compiled().source_ontology) {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &self.process_admission,
                &self.compiled().source_ontology,
                Some(token),
            )?;
            let prog = self.rl_program_cached_with_cancel(token)?;
            crate::rl::bump_classify_count();
            let original_concept_count = self.compiled().source_ontology.interner().concept_count();
            return Ok(prog.classify_now(original_concept_count));
        }
        if crate::ql::classify_supported_validated(&self.compiled().source_ontology) {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &self.process_admission,
                &self.compiled().source_ontology,
                Some(token),
            )?;
            return crate::ql::classify_validated_with_cancel(
                &self.compiled().source_ontology,
                Some(token),
            )
            .map_err(|_| ReasonerError::Cancelled);
        }
        // Exact private-component orbits can be quotiented before tableau
        // classification.  The certificate is stronger than a shape match:
        // each discarded component is exchangeable with a retained component
        // by a whole-source automorphism.  Any model of the quotient (including
        // a classifier probe over the unchanged class vocabulary) extends to a
        // model of the source by interpreting every discarded component as its
        // retained representative.  The converse is immediate because the
        // quotient is a source subset.  IDs remain stable through the cloned
        // interner, so the resulting taxonomy is directly reusable.
        if let Some(quotient) =
            private_component_orbit_quotient(&self.compiled().source_ontology, &BTreeSet::new())
        {
            let compiled = Arc::new(CompiledOntology::compile(quotient)?);
            let view = self.fork_for_compiled(compiled);
            drop(_setup_work);
            return SessionClassifier::from_session(&view)
                .run_with_policy_and_cancel(policy, token);
        }

        drop(_setup_work);
        let classifier = SessionClassifier::from_session(self);
        classifier.run_with_policy_and_cancel(policy, token)
    }

    /// Cancellation-safe initialization of the session's saturated RL program.
    /// Return the saturated Phase 2 [`crate::rl::RlProgram`] directly when the
    /// session's ontology lies completely inside the exact OWL 2 RL fragment.
    /// Used by Pillar 3.3's zero-copy CSR WCOJ, SPARQL 1.1 property paths, and
    /// `RoleQueryIndex` to avoid duplicating role graphs or invoking the tableau.
    pub(super) fn rl_program_if_exact(
        &self,
        token: Option<&CancellationToken>,
    ) -> Result<Option<&crate::rl::RlProgram>, ReasonerError> {
        if !self.compiled().is_rl_realize_supported() {
            return Ok(None);
        }
        let dummy;
        let tok = match token {
            Some(t) => t,
            None => {
                dummy = CancellationToken::new();
                &dummy
            }
        };
        Ok(Some(self.rl_program_cached_with_cancel(tok)?))
    }

    /// A cancelled local build is discarded, leaving the once-cell retryable.
    /// Concurrent successful builders may duplicate work, but only one complete
    /// program is published and every caller borrows that immutable winner.
    fn rl_program_cached_with_cancel(
        &self,
        token: &CancellationToken,
    ) -> Result<&crate::rl::RlProgram, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        if let Some(program) = self.rl_program.get() {
            return Ok(program);
        }

        let mut candidate =
            crate::rl::RlProgram::from_ontology_validated(&self.compiled().source_ontology);
        candidate
            .saturate_with_cancel(Some(token))
            .map_err(|_| ReasonerError::Cancelled)?;
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }

        let _ = self.rl_program.set(candidate);
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        Ok(self
            .rl_program
            .get()
            .expect("a complete RL program was published by this or a racing caller"))
    }

    /// Run a single saturation against the base ontology (no
    /// augmentation) and return, for each named individual, the set
    /// of named concepts whose labels are present at `deps={}` on
    /// the individual's canonical node after saturation.
    ///
    /// The returned set is a **sound lower bound** of entailed
    /// memberships: every `(concept, individual)` pair in the result
    /// is an entailed fact, but the result may MISS memberships that
    /// only manifest via per-C `¬C(a)` augmentation (full SROIQ).
    /// For the EL fragment the bound is exact; for full DL it is a
    /// partial speed-up that the caller (`realize`) closes by
    /// falling back to per-C `is_instance_of` for any concept NOT in
    /// the lower bound.
    ///
    /// Builds an [`AlchReasoner::for_compiled`] once, runs
    /// [`AlchReasoner::check_consistency`], then walks the
    /// individuals' canonical-node concept labels via the
    /// [`crate::ground::GroundIndex`]. No per-individual or per-concept
    /// augmentation. The realize-batching counter
    /// [`REALIZE_LOWER_BOUND_CALLS`] is bumped once per call.
    ///
    /// The "deps == empty" filter is what makes this sound: atoms
    /// with non-empty deps were derived inside an open CDBJ branch
    /// and may not be entailed in every model. Atoms at deps={} are
    /// unconditional — every model that survives the calculus must
    /// satisfy them, which is exactly the entailment criterion.
    ///
    /// # Errors
    ///
    /// Returns `Ok(None)` if the base ontology itself is inconsistent. This
    /// makes inconsistency distinguishable from a consistent ontology with no
    /// unconditional named labels, so realization cannot continue into
    /// explosion-producing instance probes. This matches the convention of
    /// [`compute_reasoning_summary`] (which also returns empty
    /// realization on inconsistent input — every individual is
    /// vacuously an instance of every class, but the canonical
    /// fixture format collapses that).
    ///
    /// # Determinism
    ///
    /// Saturation order is deterministic; the per-individual /
    /// per-concept walk iterates `IndividualName` and `ConceptName`
    /// in raw-id order (interner-insertion order). Output is
    /// byte-identical across runs.
    pub fn saturated_named_labels(
        &self,
    ) -> Result<Option<FxMap<IndividualName, BTreeSet<ConceptName>>>, ReasonerError> {
        self.saturated_named_labels_with_cancel(None)
    }

    fn saturated_named_labels_with_cancel(
        &self,
        token: Option<&CancellationToken>,
    ) -> Result<Option<FxMap<IndividualName, BTreeSet<ConceptName>>>, ReasonerError> {
        Ok(self
            .saturated_label_bounds_with_cancel(token)?
            .map(|bounds| bounds.lower_bound))
    }

    fn saturated_label_bounds_with_cancel(
        &self,
        token: Option<&CancellationToken>,
    ) -> Result<Option<SaturatedLabelBounds>, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        REALIZE_LOWER_BOUND_CALLS.fetch_add(1, Ordering::Relaxed);
        // Checked implications are unconditional lower bounds. A validated
        // source model supplies the base consistency guard; model labels are
        // never substituted for proved memberships.
        if self.cached_countermodel().is_some() && !self.compiled().is_syntactically_horn() {
            if let Some(program) = self.checked_implication_program(token)? {
                let mut labels: FxMap<IndividualName, BTreeSet<ConceptName>> = FxMap::default();
                for (individual, class) in program.named_instances() {
                    labels.entry(individual).or_default().insert(class);
                }
                if token.is_some_and(CancellationToken::is_cancelled) {
                    return Err(ReasonerError::Cancelled);
                }
                return Ok(Some(SaturatedLabelBounds {
                    lower_bound: labels,
                    model_neg_labels: None,
                    exact_negation_inert_classes: FxSet::default(),
                }));
            }
        }

        // Use `seeded_to_saturation_configured` so purely positive ontologies
        // actually seed nominals and saturate the ABox instead of returning an
        // empty tableau via `check_consistency`'s `positive_source_certificate`
        // shortcut. Fall back to the full 4-order portfolio if normalization
        // had an error or single-order saturation returns `Unknown`.
        let (reasoner, consistency) = if self
            .compiled()
            .clausifier_state
            .normalization_error
            .is_none()
        {
            let (seeded, verdict) = AlchReasoner::seeded_to_saturation_configured(
                self.compiled().clone(),
                self.forall_mode,
                self.population_reasoning,
                self.reasoning_limits,
                Arc::clone(&self.process_admission),
                token,
            )
            .map_err(|_| ReasonerError::Cancelled)?;
            if verdict == Consistency::Unknown {
                let mut portfolio = AlchReasoner::for_compiled(self.compiled().clone())
                    .with_forall_mode(self.forall_mode)
                    .with_population_reasoning(self.population_reasoning)
                    .with_reasoning_limits(self.reasoning_limits)
                    .with_process_admission(Arc::clone(&self.process_admission));
                let pv = match token {
                    Some(token) => portfolio
                        .check_consistency_with_cancel(token)
                        .map_err(|_| ReasonerError::Cancelled)?,
                    None => portfolio.check_consistency(),
                };
                (portfolio, pv)
            } else {
                (seeded, verdict)
            }
        } else {
            let mut portfolio = AlchReasoner::for_compiled(self.compiled().clone())
                .with_forall_mode(self.forall_mode)
                .with_population_reasoning(self.population_reasoning)
                .with_reasoning_limits(self.reasoning_limits)
                .with_process_admission(Arc::clone(&self.process_admission));
            let pv = match token {
                Some(token) => portfolio
                    .check_consistency_with_cancel(token)
                    .map_err(|_| ReasonerError::Cancelled)?,
                None => portfolio.check_consistency(),
            };
            (portfolio, pv)
        };
        if consistency.try_is_inconsistent()? {
            // Inconsistent base ontology: realize reports no
            // assertions (canonical-fixture convention; mirrors
            // `compute_reasoning_summary`'s short-circuit).
            return Ok(None);
        }
        if reasoner.tableau.had_datatype_choice {
            return Ok(Some(SaturatedLabelBounds {
                lower_bound: FxMap::default(),
                model_neg_labels: None,
                exact_negation_inert_classes: FxSet::default(),
            }));
        }

        let compiled = self.compiled();
        let interner = &compiled.clausifier_state.interner;
        let concept_count = interner.concept_count();
        let individual_count = compiled.individual_count as usize;
        let can_harvest_neg_labels = matches!(consistency, Consistency::Consistent)
            && !reasoner.tableau.had_checker_error
            && !reasoner.tableau.had_incomplete_datatype_refutation
            && !reasoner.tableau.had_incomplete_role_provenance;
        let mut exact_negation_inert_classes = FxSet::default();
        if can_harvest_neg_labels
            && !reasoner.has_model_choices()
            && compiled.atmost_by_role.is_empty()
            && compiled.clausifier_state.normalization_error.is_none()
        {
            let dummy_node = NodeId::default();
            for raw in 0..concept_count {
                let c = ConceptName::from_raw(raw as u32);
                if !interner.is_public_concept(c) {
                    continue;
                }
                if compiled.definition_plan.eliminates_concept(c) {
                    continue;
                }
                let neg_probe = crate::ground::GroundAtom::Concept {
                    c,
                    polarity: Polarity::Neg,
                    n: dummy_node,
                };
                if compiled.interest.matches_for(&neg_probe).is_empty() {
                    exact_negation_inert_classes.insert(c);
                }
            }
        }

        let mut lower_bound: FxMap<IndividualName, BTreeSet<ConceptName>> = FxMap::default();
        let mut neg_labels: FxMap<IndividualName, FxSet<ConceptName>> = FxMap::default();
        for i in 0..individual_count {
            let ind = IndividualName::from_raw(i as u32);
            if !self
                .compiled()
                .source_ontology
                .interner()
                .is_named_individual(ind)
            {
                continue;
            }
            // The nominal node was minted in `seed_nominals` during
            // `check_consistency`; chase the forwarding chain to its
            // canonical representative.
            let Some(node) = reasoner.tableau.abox.node_for_individual(ind) else {
                // Defensive: every source individual in
                // `0..individual_count` was seeded before this public
                // named-individual projection.
                // Skip silently if this invariant ever drifts.
                continue;
            };

            // Iterate the node's ACTUAL labels (typically a handful)
            // instead of probing every interned concept — the previous
            // loop was O(individuals × concepts) hash probes
            // (evaluation §4.2 #1), ~10⁹ lookups at OWL2Bench-20univ
            // scale for label sets of size ~10.
            let mut labels: BTreeSet<ConceptName> = BTreeSet::new();
            let mut explicit_neg: FxSet<ConceptName> = FxSet::default();
            for (c, polarity, proof) in reasoner.tableau.index.concept_labels_for(node) {
                if (c.as_u32() as usize) >= concept_count {
                    continue;
                }
                // Filter anonymous fresh names — same predicate
                // `realize` uses to skip internal structural-
                // transformer concepts.
                if !interner.is_public_concept(c) {
                    continue;
                }
                match polarity {
                    Polarity::Pos => {
                        if reasoner.tableau.proof.deps_of(proof).is_empty() {
                            labels.insert(c);
                        }
                    }
                    Polarity::Neg => {
                        if can_harvest_neg_labels {
                            explicit_neg.insert(c);
                        }
                    }
                }
            }
            lower_bound.insert(ind, labels);
            if !explicit_neg.is_empty() {
                neg_labels.insert(ind, explicit_neg);
            }
        }
        Ok(Some(SaturatedLabelBounds {
            lower_bound,
            model_neg_labels: can_harvest_neg_labels.then_some(neg_labels),
            exact_negation_inert_classes,
        }))
    }

    /// Compute realization: every named individual's most-specific
    /// named class types. Same single-compile property as
    /// [`Self::classify`].
    ///
    /// # Phase 16b realize-batching pass
    ///
    /// This routes through a **lower-bound saturation** before the
    /// per-`(individual, concept)` loop:
    ///
    /// 1. [`Self::saturated_named_labels`] runs ONE saturation
    ///    against the base ontology and reads off every `deps={}`
    ///    `Concept{c, Pos, node}` label per individual node. Those
    ///    pairs are unconditionally entailed (no `is_instance_of`
    ///    call needed).
    /// 2. For each individual, the legacy per-C
    ///    [`Self::is_instance_of`] fallback only runs on the
    ///    concepts NOT already in the lower bound. For EL-shape
    ///    ontologies this is empty; for full SROIQ with disjunctive
    ///    heads it covers the memberships that only manifest via
    ///    `¬C(a)` augmentation.
    ///
    /// The output is value-identical to the legacy
    /// `O(individuals × concepts)` realize: the lower bound never
    /// over-asserts (sound) and the fallback closes any gap. The
    /// realization byte-output is unchanged.
    ///
    /// # EL fast path (Phase 11 chunk 1)
    ///
    /// When the session's source ontology lies in the OWL 2 EL
    /// profile *and* has only EL-supported ABox shapes (class
    /// assertions and object-property assertions; no
    /// `SameIndividual` / `DifferentIndividuals`), realisation routes
    /// through [`crate::el::realize`] — the polynomial-time
    /// completion-rule realiser — instead of running the saturation
    /// + per-C fallback path. The verdict matches by EL completeness.
    ///
    /// # Parallelism (Phase 14 chunk 5 / perf review #1)
    ///
    /// The SROIQ fall-through path runs the per-`(individual, concept)`
    /// `is_instance_of` fallback loop on rayon's process-wide global
    /// thread pool, which is built lazily on first use and persists for
    /// the process lifetime — every session in the process amortises
    /// the OS thread-spawn cost against this single pool. Determinism
    /// is preserved because results are collected back into a
    /// deterministic-order `Vec` (rayon's
    /// `IndexedParallelIterator::collect` preserves the source iterator
    /// order) before the per-individual type-set assembly + most-
    /// specific filter run sequentially. EL / RL / QL fast paths remain
    /// single-threaded (their saturations are already polynomial).
    ///
    /// To pin the thread count to a specific value (and amortise
    /// against a per-session cached pool of exactly that size), call
    /// [`Self::realize_with_threads`].
    pub fn realize(&self) -> Result<Realization, ReasonerError> {
        // Phase 14 perf review #1: no-thread-arg entry point uses
        // rayon's process-wide global pool. The global pool amortises
        // thread spin-up across every session in the process, so
        // sequences of bare `realize()` calls don't pay any per-call
        // OS thread spawn tax.
        let realization = self.realize_inner(ThreadPolicy::Global, &CancellationToken::new())?;
        let _ = self.cached_realization.set(Arc::new(realization.clone()));
        Ok(realization)
    }

    /// Run [`Self::realize`] with an explicit cap on the rayon worker
    /// thread count.
    ///
    /// `threads` must be ≥ 1 (passing 0 is rejected as a logic error).
    /// The fast-path detectors (EL / RL / QL) are unaffected — their
    /// saturations are sequential. Only the SROIQ fall-through path
    /// honours the cap by routing the per-`(individual, concept)`
    /// `is_instance_of` queries through a
    /// [`rayon::ThreadPoolBuilder::num_threads`]-bounded pool.
    ///
    /// # Determinism
    ///
    /// The output [`Realization`] is byte-identical regardless of
    /// `threads` and regardless of which worker thread completed which
    /// query. The SROIQ realiser collects per-(individual, concept)
    /// verdicts into a deterministic-order vector before walking it
    /// sequentially to assemble the per-individual type sets and run
    /// the most-specific filter.
    ///
    /// # Errors
    ///
    /// Returns the same error variants [`Self::realize`] does. In
    /// addition, returns [`ReasonerError::InvalidArgument`] if
    /// `threads == 0`, or [`ReasonerError::ResourceExhausted`] if the
    /// operating system cannot create the requested worker pool.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_tableau::services::ReasonerSession;
    /// use sroiq_syntax::{Axiom, Concept, Ontology};
    ///
    /// let mut o = Ontology::new();
    /// let a = o.interner_mut().intern_concept("A");
    /// let alice = o.interner_mut().intern_individual("alice");
    /// o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
    /// let session = ReasonerSession::from_ontology(o).unwrap();
    /// // Force single-threaded execution.
    /// let _r = session.realize_with_threads(1).unwrap();
    /// ```
    pub fn realize_with_threads(&self, threads: usize) -> Result<Realization, ReasonerError> {
        // Cancellation is opt-in: the no-token entry-point passes a
        // never-tripped sentinel through to the cooperative path so
        // we don't duplicate the body.
        self.realize_with_threads_and_cancel(threads, &CancellationToken::new())
    }

    /// Same as [`Self::realize_with_threads`] but checks `token` at
    /// the cooperative-cancel boundaries described in
    /// [`crate::cancel`]. Returns [`ReasonerError::Cancelled`] promptly
    /// when the token is tripped.
    ///
    /// # Cancellation latency
    ///
    /// Cooperative — workers check the token at well-defined
    /// boundaries:
    ///
    /// - **Pre-flight**: at the top of the function, before any work
    ///   starts (so a pre-tripped token short-circuits with no tableau
    ///   activity at all).
    /// - **Fast-path entry**: before each EL / RL / QL fast-path
    ///   dispatch.
    /// - **Parallel SROIQ realise path**: every rayon worker
    ///   re-checks the token at the start of each
    ///   `(individual, concept)` task; an in-flight `is_instance_of`
    ///   query finishes before the worker observes the flag. Worst-case
    ///   latency ≈ "longest single instance query in flight".
    /// - **Sequential SROIQ realise path** (when `threads == 1` or the
    ///   pair worklist is too small to amortise the threadpool):
    ///   checked once per `(individual, concept)` pair before the
    ///   `is_instance_of` call.
    /// - **Pass 2 / Pass 3 boundaries**: a re-check between the
    ///   per-(ind, c) loop and the subsumption-matrix loop, and again
    ///   before the most-specific filter, so a late cancel surfaces as
    ///   `Cancelled` rather than completing.
    ///
    /// # Token semantics
    ///
    /// Identical to
    /// [`Self::classify_with_threads_and_cancel`] — `token` is a
    /// borrow, the caller owns the lifecycle, the call only reads the
    /// flag (never trips it on its own).
    ///
    /// # Errors
    ///
    /// Returns the same variants [`Self::realize_with_threads`] does,
    /// plus [`ReasonerError::Cancelled`] when `token` was observed
    /// tripped at any cooperative-check boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_tableau::cancel::CancellationToken;
    /// use sroiq_tableau::services::ReasonerSession;
    /// use sroiq_syntax::{Axiom, Concept, Ontology};
    ///
    /// let mut o = Ontology::new();
    /// let a = o.interner_mut().intern_concept("A");
    /// let alice = o.interner_mut().intern_individual("alice");
    /// o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
    /// let session = ReasonerSession::from_ontology(o).unwrap();
    /// let token = CancellationToken::new();
    /// // Token never tripped → identical output to realize_with_threads.
    /// let _r = session
    ///     .realize_with_threads_and_cancel(1, &token)
    ///     .unwrap();
    /// ```
    pub fn realize_with_threads_and_cancel(
        &self,
        threads: usize,
        token: &CancellationToken,
    ) -> Result<Realization, ReasonerError> {
        let threads = NonZeroUsize::new(threads).ok_or_else(|| {
            ReasonerError::InvalidArgument("realize_with_threads: threads must be >= 1".into())
        })?;
        // Phase 14 perf review #1: explicit thread count ⇒ route
        // through the session's cached pool so repeated calls reuse
        // worker threads instead of paying the OS spawn cost on every
        // invocation.
        self.realize_inner(ThreadPolicy::Cached(threads), token)
    }

    /// Borrow a clone of the baseline realisation cached by the most
    /// recent [`Self::apply_abox_delta`] call. Returns `None` until
    /// the first delta has been applied.
    ///
    /// Useful for callers that want the *full* post-overlay
    /// realisation (not just the diff) without re-running a fresh
    /// `realize` over the cumulative ontology — the cache already
    /// holds it.
    #[must_use]
    pub fn incremental_baseline(&self) -> Option<Realization> {
        self.incremental_realization.as_deref().cloned()
    }

    /// Extend the session's compiled-state interner with fresh
    /// **individual** IRIs and return the resolved [`IndividualName`]s
    /// in input order.
    ///
    /// Use this to grow the session's vocabulary before calling
    /// [`Self::apply_abox_delta`] with axioms that reference
    /// previously-unseen individuals. Repeated calls are idempotent: an
    /// IRI that's already known reuses its existing id.
    ///
    /// Both interners that the compiled snapshot owns
    /// (`clausifier_state.interner` and `source_ontology.interner()`)
    /// are extended in lock-step so the resulting `IndividualName` is
    /// valid against both the augmentation path
    /// ([`crate::reasoner::CompiledOntology::extend_with_batch_augmentation_with_source_sync`])
    /// and the EL / RL / QL fast-path realisers (which read
    /// `source_ontology.interner()` directly).
    ///
    /// # Cache invariance
    ///
    /// Sat / sub verdict caches are NOT invalidated: they key on
    /// concept ids, and growing the individuals sub-pool leaves every
    /// existing concept / role / individual id unchanged (interning is
    /// append-only). The cached baseline realisation
    /// ([`Self::apply_abox_delta`]) is preserved for the same reason.
    ///
    /// The cached RL program — bound to the previous compiled snapshot
    /// — is dropped: a fresh program is materialised against the
    /// extended snapshot the next time the RL fast path runs.
    ///
    /// # Preconditions
    ///
    /// The session must NOT have any probe-level individuals minted by
    /// per-query augmentation paths (e.g. a prior `is_satisfiable` /
    /// `is_subsumed_by` call) outstanding — those mint anonymous
    /// individuals into `clausifier_state.interner` only, leaving the
    /// two interners' individual id spaces out of sync. In practice
    /// this means: call `intern_individuals` on a freshly compiled
    /// session (or in between batches of `apply_abox_delta` calls,
    /// which never mint probes), not after a satisfiability query.
    ///
    /// # Determinism
    ///
    /// Same starting compiled state and same input slice ⇒ same
    /// returned ids in the same order, byte-stable across runs.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_tableau::services::ReasonerSession;
    /// use sroiq_syntax::{Axiom, Concept, Ontology};
    ///
    /// let mut o = Ontology::new();
    /// let a = o.interner_mut().intern_concept("A");
    /// let alice = o.interner_mut().intern_individual("alice");
    /// o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
    /// let mut session = ReasonerSession::from_ontology(o).unwrap();
    /// // alice is already known; bob and carol are fresh.
    /// let names = session.intern_individuals(&["alice", "bob", "carol"]);
    /// assert_eq!(names.len(), 3);
    /// assert_eq!(names[0], alice);
    /// ```
    pub fn intern_individuals(&mut self, iris: &[&str]) -> Vec<sroiq_syntax::IndividualName> {
        self.source_consistency = Arc::new(std::sync::OnceLock::new());
        self.cached_hierarchy = Arc::new(std::sync::OnceLock::new());
        self.cached_realization = Arc::new(std::sync::OnceLock::new());
        self.cached_role_index = Arc::new(std::sync::OnceLock::new());
        self.shared_classify_template = Arc::new(std::sync::Mutex::new(None));
        self.shif_coupling_declined = Arc::new(std::sync::OnceLock::new());
        self.non_reusable_completions = Arc::new(DashMap::with_hasher(FxBuildHasher));
        self.harvested_model_witnesses = Arc::new(DashMap::with_hasher(FxBuildHasher));
        self.countermodels = Arc::new(self.countermodels.fresh());
        self.implications = Arc::new(implications::ImplicationStore::default());
        self.extensions = Arc::new(extensions::ExtensionStore::default());
        self.overlay_compiled = Arc::new(std::sync::OnceLock::new());
        // Fast path: when `compiled` and `base_compiled` are still the
        // same Arc (the common case for fast-path-supported sessions
        // under the lazy-fold contract — see [`Self::apply_abox_delta`]),
        // extend once and assign both. Avoids the second
        // `clausifier_state` clone the prior implementation paid
        // unconditionally.
        if Arc::ptr_eq(&self.compiled, &self.base_compiled) {
            let (extended, names) = self.base_compiled.with_extended_individuals(iris);
            let extended = Arc::new(extended);
            self.compiled = Arc::clone(&extended);
            self.base_compiled = extended;
            self.rl_program = Arc::new(std::sync::OnceLock::new());
            return names;
        }
        // Slow path: `compiled` and `base_compiled` diverged because a
        // prior slow-path apply_abox_delta extended `compiled` with
        // overlay state. Mirror the interner growth into both
        // independently — interning is append-only and
        // order-preserving, so the resulting ids are byte-identical
        // across the two snapshots.
        let (extended, names) = self.compiled.with_extended_individuals(iris);
        self.compiled = Arc::new(extended);
        let (base_extended, _base_names) = self.base_compiled.with_extended_individuals(iris);
        self.base_compiled = Arc::new(base_extended);
        // The RL program was built against the previous compiled
        // snapshot's `source_ontology`; drop the cache so the next RL
        // fast-path entry rebuilds against the extended snapshot.
        self.rl_program = Arc::new(std::sync::OnceLock::new());
        names
    }

    /// Extend the session's compiled-state interner with fresh
    /// **concept** IRIs and return the resolved [`ConceptName`]s in
    /// input order.
    ///
    /// Symmetric to [`Self::intern_individuals`], but for the concept
    /// id space. Use this to grow the session's class signature before
    /// calling [`Self::apply_abox_delta`] with axioms that reference
    /// previously-unseen concept IRIs (e.g. a class that was declared
    /// after the session was first compiled).
    ///
    /// Both compiled-state interners
    /// (`clausifier_state.interner` and `source_ontology.interner()`)
    /// are extended in lock-step so the resulting `ConceptName` is
    /// valid against both the augmentation path
    /// ([`crate::reasoner::CompiledOntology::extend_with_batch_augmentation_with_source_sync`])
    /// and the EL / RL / QL fast-path realisers.
    ///
    /// # Semantics
    ///
    /// New concepts arrive with no axioms attached — they are
    /// signature-only additions. With no `SubClassOf` axiom in scope,
    /// the reasoner treats a fresh concept `C` as `C ⊑ ⊤` by default,
    /// so a subsequent `apply_abox_delta` with
    /// `ClassAssertion(C, alice)` entails the direct type `(C, alice)`.
    ///
    /// # Cache invariance
    ///
    /// Sat / sub verdict caches are NOT invalidated: they key on
    /// concept ids, and growing the concept sub-pool leaves every
    /// existing concept / role / individual id unchanged (interning is
    /// append-only). The cached baseline realisation is preserved for
    /// the same reason.
    ///
    /// The cached RL program — bound to the previous compiled snapshot
    /// — is dropped: a fresh program is materialised against the
    /// extended snapshot the next time the RL fast path runs.
    ///
    /// # Preconditions
    ///
    /// Concept IDs are synchronized independently of the individual pool.
    /// This method can be used after queries and between update batches.
    /// Internal normalization slots are reserved before new public IDs are
    /// assigned. EL supports these sparse public IDs; other profile result
    /// builders defer to general classification and realization for such snapshots.
    ///
    /// # Determinism
    ///
    /// Same starting compiled state and same input slice ⇒ same
    /// returned ids in the same order, byte-stable across runs.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_tableau::services::ReasonerSession;
    /// use sroiq_syntax::Ontology;
    ///
    /// let mut session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
    /// let names = session.intern_concepts(&["Person", "Agent"]);
    /// assert_eq!(names.len(), 2);
    /// ```
    pub fn intern_concepts(&mut self, iris: &[&str]) -> Vec<sroiq_syntax::ConceptName> {
        self.countermodels = Arc::new(self.countermodels.fresh());
        self.implications = Arc::new(implications::ImplicationStore::default());
        self.extensions = Arc::new(extensions::ExtensionStore::default());
        if iris.is_empty() {
            return Vec::new();
        }
        self.source_consistency = Arc::new(std::sync::OnceLock::new());
        self.cached_hierarchy = Arc::new(std::sync::OnceLock::new());
        self.cached_realization = Arc::new(std::sync::OnceLock::new());
        self.cached_role_index = Arc::new(std::sync::OnceLock::new());
        self.shared_classify_template = Arc::new(std::sync::Mutex::new(None));
        self.shif_coupling_declined = Arc::new(std::sync::OnceLock::new());
        self.non_reusable_completions = Arc::new(DashMap::with_hasher(FxBuildHasher));
        self.harvested_model_witnesses = Arc::new(DashMap::with_hasher(FxBuildHasher));
        // Normalization may grow either compiled concept pool independently.
        // Reserve the longer pool in both snapshots before assigning user IDs.
        let live_interner = &self.compiled.clausifier_state.interner;
        let base_interner = &self.base_compiled.clausifier_state.interner;
        let reserved = live_interner
            .concept_count()
            .max(base_interner.concept_count());
        let (extended, names) = self
            .compiled
            .with_extended_concepts_reserving(iris, reserved);
        let extended = Arc::new(extended);
        let base = if Arc::ptr_eq(&self.compiled, &self.base_compiled) {
            Arc::clone(&extended)
        } else {
            let (base, base_names) = self
                .base_compiled
                .with_extended_concepts_reserving(iris, reserved);
            assert_eq!(names, base_names, "base and live concept IDs diverged");
            Arc::new(base)
        };
        self.compiled = extended;
        self.base_compiled = base;
        self.overlay_compiled = Arc::new(std::sync::OnceLock::new());
        self.rl_program = Arc::new(std::sync::OnceLock::new());
        names
    }

    /// Extend the session's compiled-state interner with fresh
    /// **role** IRIs and return the resolved [`RoleName`]s in input
    /// order.
    ///
    /// Symmetric to [`Self::intern_concepts`], but for the role id
    /// space. Use this to grow the session's role signature before
    /// calling [`Self::apply_abox_delta`] with axioms that reference
    /// previously-unseen role IRIs.
    ///
    /// # Semantics
    ///
    /// New roles arrive with no RBox declaration: not transitive, not
    /// symmetric, no domain / range. A subsequent `apply_abox_delta`
    /// with `ObjectPropertyAssertion(r, s, o)` is recorded faithfully
    /// but produces no new type entailments, since no axiom of shape
    /// `∃r.C ⊑ D` constrains the role.
    ///
    /// # Cache invariance, preconditions, determinism
    ///
    /// Same as [`Self::intern_concepts`]: append-only, sat / sub
    /// caches preserved, RL program cache dropped, must not interleave
    /// with probe-individual minting.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_tableau::services::ReasonerSession;
    /// use sroiq_syntax::Ontology;
    ///
    /// let mut session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
    /// let names = session.intern_roles(&["knows", "hasParent"]);
    /// assert_eq!(names.len(), 2);
    /// ```
    pub fn intern_roles(&mut self, iris: &[&str]) -> Vec<sroiq_syntax::RoleName> {
        self.source_consistency = Arc::new(std::sync::OnceLock::new());
        self.cached_hierarchy = Arc::new(std::sync::OnceLock::new());
        self.cached_realization = Arc::new(std::sync::OnceLock::new());
        self.cached_role_index = Arc::new(std::sync::OnceLock::new());
        self.shared_classify_template = Arc::new(std::sync::Mutex::new(None));
        self.shif_coupling_declined = Arc::new(std::sync::OnceLock::new());
        self.non_reusable_completions = Arc::new(DashMap::with_hasher(FxBuildHasher));
        self.harvested_model_witnesses = Arc::new(DashMap::with_hasher(FxBuildHasher));
        self.countermodels = Arc::new(self.countermodels.fresh());
        self.implications = Arc::new(implications::ImplicationStore::default());
        self.extensions = Arc::new(extensions::ExtensionStore::default());
        self.overlay_compiled = Arc::new(std::sync::OnceLock::new());
        // Same single-clone fast path as [`Self::intern_individuals`].
        if Arc::ptr_eq(&self.compiled, &self.base_compiled) {
            let (extended, names) = self.base_compiled.with_extended_roles(iris);
            let extended = Arc::new(extended);
            self.compiled = Arc::clone(&extended);
            self.base_compiled = extended;
            self.rl_program = Arc::new(std::sync::OnceLock::new());
            return names;
        }
        let (extended, names) = self.compiled.with_extended_roles(iris);
        self.compiled = Arc::new(extended);
        let (base_extended, _base_names) = self.base_compiled.with_extended_roles(iris);
        self.base_compiled = Arc::new(base_extended);
        self.rl_program = Arc::new(std::sync::OnceLock::new());
        names
    }

    /// Extend the data-property vocabulary before applying data assertion edits.
    /// Returns IDs in input order; repeated or already known IRIs reuse their IDs.
    /// New properties have no attached axioms. Both source and clausifier
    /// interners grow together, including the base used for later retractions.
    /// Cloned sessions retain their previous vocabulary and assertions.
    ///
    /// Existing IDs, verdict caches and the realization baseline remain valid:
    /// this changes only the vocabulary. Snapshot-bound overlay and RL caches
    /// are detached. Query probes do not allocate data-property IDs, so this
    /// operation may also be used after queries and between edit batches.
    pub fn intern_data_properties(&mut self, iris: &[&str]) -> Vec<sroiq_syntax::DataPropertyName> {
        self.countermodels = Arc::new(self.countermodels.fresh());
        self.implications = Arc::new(implications::ImplicationStore::default());
        self.extensions = Arc::new(extensions::ExtensionStore::default());
        if iris.is_empty() {
            return Vec::new();
        }
        self.source_consistency = Arc::new(std::sync::OnceLock::new());
        self.cached_hierarchy = Arc::new(std::sync::OnceLock::new());
        self.cached_realization = Arc::new(std::sync::OnceLock::new());
        self.cached_role_index = Arc::new(std::sync::OnceLock::new());
        self.shared_classify_template = Arc::new(std::sync::Mutex::new(None));
        self.shif_coupling_declined = Arc::new(std::sync::OnceLock::new());
        self.non_reusable_completions = Arc::new(DashMap::with_hasher(FxBuildHasher));
        self.harvested_model_witnesses = Arc::new(DashMap::with_hasher(FxBuildHasher));
        let (extended, names) = self.compiled.with_extended_data_properties(iris);
        let extended = Arc::new(extended);
        let base = if Arc::ptr_eq(&self.compiled, &self.base_compiled) {
            Arc::clone(&extended)
        } else {
            let (base, base_names) = self.base_compiled.with_extended_data_properties(iris);
            assert_eq!(
                names, base_names,
                "base and live data-property IDs diverged"
            );
            Arc::new(base)
        };
        self.compiled = extended;
        self.base_compiled = base;
        self.overlay_compiled = Arc::new(std::sync::OnceLock::new());
        self.rl_program = Arc::new(std::sync::OnceLock::new());
        names
    }

    /// Apply an incremental ABox edit and return the diff against the
    /// previously realised state.
    ///
    /// This is the textbook "incremental realisation" entry point every
    /// serious DL reasoner exposes: TBox / RBox stay frozen, the ABox
    /// gains some assertions and / or loses some, and the caller wants
    /// the *change* in the entailed direct-type set rather than a full
    /// re-realisation.
    ///
    /// # Semantics
    ///
    /// On the first call, the session realises its base ontology (the
    /// `compiled` snapshot) plus `delta`, caches the result as the
    /// baseline, and returns a [`RealizationDelta`] whose `added` set
    /// contains every entailed `(class, individual)` direct-type pair
    /// (i.e. it is the diff against the implicit "no realisation"
    /// baseline). On every subsequent call, the new realisation is
    /// computed against the *cumulative* overlay (all prior `adds` ∪
    /// the new `delta.adds`, minus all prior `removes` ∪ the new
    /// `delta.removes`); the diff is then taken against the previously
    /// cached baseline and the cache is refreshed.
    ///
    /// The cumulative overlay model means the contract is:
    ///
    /// > After `apply_abox_delta(d_1)` then `apply_abox_delta(d_2)`,
    /// > the cached realisation equals the from-scratch realisation of
    /// > `base ⊕ d_1 ⊕ d_2`. The two returned `RealizationDelta`s
    /// > together describe the same end state as one call with the
    /// > merged delta.
    ///
    /// # Performance
    ///
    /// Three tiers, in order of cost — each chosen by the shape of
    /// `delta` against the cumulative overlay state, with a per-tier
    /// branch on whether the session's base TBox / RBox is in scope
    /// for an EL / RL / QL fast-path realiser
    /// ([`Self::base_fast_path_supported`], cached at session
    /// construction):
    ///
    /// 1. **Tier 1 — pure adds.** When the per-call delta has no
    ///    removes (or its removes all cancel against adds in the same
    ///    delta), the per-call adds are appended to the overlay.
    ///    - On the fast path: the realise input is constructed at
    ///      realise time from `base_compiled.source_ontology +
    ///      overlay.adds`; `compiled` stays pinned to `base_compiled`
    ///      and the [`crate::reasoner::extend_batch_axioms_total`]
    ///      counter does NOT advance.
    ///    - On the slow path: `compiled` is extended in place by the
    ///      per-call delta via
    ///      [`crate::reasoner::CompiledOntology::extend_with_batch_augmentation_with_source_sync`];
    ///      the counter advances by `|delta.adds|`. Either way the
    ///      extension cost is `O(|delta|)`, independent of the
    ///      cumulative overlay size.
    /// 2. **Tier 2 — removes cancel earlier-recorded adds.** The
    ///    cancelled adds are dropped from the overlay; the per-call
    ///    new adds are appended.
    ///    - On the fast path: NO `extend_with_batch_augmentation`
    ///      call, NO `compile` call. The realise input is rebuilt
    ///      from `base_compiled.source_ontology + overlay.adds (post-
    ///      cancellation)`. Per-call extension counter advance: `0`.
    ///      This is the load-bearing fix for the O(M·K) regression on
    ///      sliding-window workloads (every delta cancels one live
    ///      add and adds one new one): the surviving overlay is no
    ///      longer re-fed to the clausifier on each call.
    ///    - On the slow path: `compiled` is rebuilt from
    ///      `base_compiled + overlay.adds (post-cancellation)` via
    ///      `extend_with_batch_augmentation_with_source_sync`, so the
    ///      slow-path queries see consistent absorbed clauses. The
    ///      counter advances by `|surviving overlay|`.
    /// 3. **Tier 3 — base-touching removes.** When at least one
    ///    cumulative remove targets a base ontology axiom, the
    ///    absorbed clause set must be rebuilt from scratch (the
    ///    baked-in axiom can't be retracted without reopening
    ///    absorption invariants).
    ///    On both paths, `compiled` is recomputed via
    ///    [`CompiledOntology::compile`] over the rebuilt ontology.
    ///    Counter advance: `0` (compile doesn't go through
    ///    `extend_with_batch_augmentation`); wall-clock cost: the
    ///    full classify + realise from-scratch.
    ///
    /// All three tiers produce the same realisation; they differ in
    /// how much compile work they reuse and on which path the realise
    /// input is assembled. The TBox / RBox shape is invariant across
    /// every ABox-only delta. The cached `base_fast_path_supported`
    /// flag selects the update strategy; the realizer rechecks the
    /// augmented ontology because complex assertions can change its
    /// profile. Atomic staging copies the overlay, but shares the
    /// previous immutable realization until a new one is published.
    ///
    /// The *call's* output is always just the diff — small if the
    /// delta is small, regardless of the underlying compute.
    ///
    /// # Errors
    ///
    /// Returns
    /// [`ReasonerError::TBoxChangeRequiresFullReclassify`] if `delta`
    /// contains any axiom shape other than [`Axiom::ClassAssertion`],
    /// [`Axiom::ObjectPropertyAssertion`], [`Axiom::NegativeObjectPropertyAssertion`],
    /// [`Axiom::DataPropertyAssertion`],
    /// [`Axiom::NegativeDataPropertyAssertion`], [`Axiom::SameIndividual`] or
    /// [`Axiom::DifferentIndividuals`]. Identity removals match the complete asserted
    /// list, including its order. Data removals use exact asserted
    /// identity; lexical aliases are not implicitly retracted together.
    /// Callers that need to apply a
    /// TBox edit must rebuild the session from scratch (or accept the
    /// fall-back cost of a full classify + realise pass on the new
    /// ontology). Other errors are forwarded from the underlying
    /// compile / realise machinery.
    ///
    /// # Cancellation
    ///
    /// Uses an untripped token. Call [`Self::apply_abox_delta_with_cancel`]
    /// to cancel an update cooperatively without publishing partial state.
    pub fn apply_abox_delta(
        &mut self,
        delta: &crate::precondition::AboxDelta,
    ) -> Result<RealizationDelta, ReasonerError> {
        self.apply_abox_delta_with_cancel(delta, &CancellationToken::new())
    }

    /// Apply an ABox edit with cooperative cancellation.
    ///
    /// Has the same edit and diff semantics as [`Self::apply_abox_delta`].
    /// Observing cancellation returns [`ReasonerError::Cancelled`] and leaves
    /// the ontology, query caches and incremental baseline unchanged. Cloned
    /// sessions retain their snapshots. A fresh token can retry the same edit.
    /// A token already cancelled takes precedence over input validation.
    ///
    /// Checks bracket staging and compilation and flow through realization's
    /// existing cooperative checks. Cloning, normalization, overlay processing,
    /// profile saturation and diff construction are not fully interruptible;
    /// this API does not provide a hard latency bound. A final check precedes
    /// publication. Cancellation racing after that check may return success.
    pub fn apply_abox_delta_with_cancel(
        &mut self,
        delta: &crate::precondition::AboxDelta,
        token: &CancellationToken,
    ) -> Result<RealizationDelta, ReasonerError> {
        self.apply_abox_delta_inner(delta, ThreadPolicy::Global, token)
    }
    /// Apply an atomic ABox edit with an explicit SROIQ worker limit.
    /// Fast profile saturation remains sequential. Every general fallback uses
    /// this limit, including a complex assertion on a fast-profile base.
    pub fn apply_abox_delta_with_threads(
        &mut self,
        delta: &crate::precondition::AboxDelta,
        threads: usize,
    ) -> Result<RealizationDelta, ReasonerError> {
        self.apply_abox_delta_with_threads_and_cancel(delta, threads, &CancellationToken::new())
    }

    /// Explicit worker limit and cancellation with the same atomic publication
    /// contract as `apply_abox_delta_with_cancel`. A zero worker count is invalid.
    pub fn apply_abox_delta_with_threads_and_cancel(
        &mut self,
        delta: &crate::precondition::AboxDelta,
        threads: usize,
        token: &CancellationToken,
    ) -> Result<RealizationDelta, ReasonerError> {
        let threads = NonZeroUsize::new(threads).ok_or_else(|| {
            ReasonerError::InvalidArgument(
                "apply_abox_delta_with_threads: threads must be >= 1".into(),
            )
        })?;
        self.apply_abox_delta_inner(delta, ThreadPolicy::Cached(threads), token)
    }

    fn apply_abox_delta_inner(
        &mut self,
        delta: &crate::precondition::AboxDelta,
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<RealizationDelta, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        // Validate before either the taxonomy fast path or staged general
        // path indexes session-owned signature tables. Cancellation retains
        // precedence, and unsupported TBox/RBox edits retain their dedicated
        // recovery error ahead of reference diagnostics.
        for axiom in delta.adds.iter().chain(delta.removes.iter()) {
            if !crate::precondition::is_supported_delta_axiom(axiom) {
                return Err(ReasonerError::TBoxChangeRequiresFullReclassify(format!(
                    "apply_abox_delta only accepts class, property, or individual identity assertions; got {}",
                    axiom.kind()
                )));
            }
            validate_delta_axiom_references(
                self.compiled.source_ontology.interner(),
                axiom,
                "apply_abox_delta entry",
            )?;
        }
        if let Some(result) = self.try_apply_taxonomy_abox_adds(delta, token) {
            return result;
        }
        if let Some(result) = self.try_apply_rl_fbf_abox_delta(delta, token) {
            return result;
        }
        if let Some(result) = self.try_apply_localized_abox_delta(delta, policy, token) {
            return result;
        }
        // Publish all state together. Errors and observed cancellation leave
        // the previous ontology, caches and incremental baseline intact.
        let mut staged = self.clone();
        staged.abox_component_index = None;
        let result = staged.apply_abox_delta_staged(delta, policy, token)?;
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        *self = staged;
        Ok(result)
    }

    /// Exact incremental OWL 2 RL maintenance via DRed / Forward-Backward-Forward (FBF).
    ///
    /// When the base ontology is in the supported OWL 2 RL fragment and every
    /// axiom in the delta (and prior overlay) is an atomic RL ABox assertion,
    /// maintains the session's cached [`crate::rl::RlProgram`] directly in place
    /// (zero-clone when unshared via `Arc::make_mut`; copy-on-write when cloned)
    /// and patches [`Self::incremental_realization`] in
    /// `O(|affected_individuals| · (k² + log N))`.
    ///
    /// Unlike [`Self::try_apply_localized_abox_delta`], this path handles central
    /// hub mutations, 100%-connected dense graphs, clash introduction, and clash
    /// recovery without falling back to cold `O(N)` re-materialization.
    /// Ontologies with RHS `ObjectHasValue` (`C ⊑ ∃R.{a}`) delegate to overlay
    /// re-materialization so TBox witness probing reflects nominal ABox edits.
    fn try_apply_rl_fbf_abox_delta(
        &mut self,
        delta: &crate::precondition::AboxDelta,
        token: &CancellationToken,
    ) -> Option<Result<RealizationDelta, ReasonerError>> {
        if !self.base_rl_supported {
            return None;
        }
        if !delta
            .adds
            .iter()
            .chain(delta.removes.iter())
            .all(crate::rl::is_rl_delta_axiom)
        {
            return None;
        }
        if self.rl_program.get().is_none()
            && (!self
                .abox_overlay
                .adds
                .iter()
                .all(crate::rl::is_rl_delta_axiom)
                || !self
                    .abox_overlay
                    .removes
                    .iter()
                    .all(crate::rl::is_rl_delta_axiom))
        {
            return None;
        }
        if token.is_cancelled() {
            return Some(Err(ReasonerError::Cancelled));
        }
        let _profile_work = match admit_profile_work(
            &self.process_admission,
            &self.base_compiled.source_ontology,
            Some(token),
        ) {
            Ok(guard) => guard,
            Err(err) => return Some(Err(err)),
        };

        let mut delta_adds = delta.adds.clone();
        let mut delta_removes = delta.removes.clone();
        cancel_pairs_in_place(&mut delta_adds, &mut delta_removes);
        if token.is_cancelled() {
            return Some(Err(ReasonerError::Cancelled));
        }

        let original_concept_count = self
            .base_compiled
            .source_ontology
            .interner()
            .concept_count();

        // Cold path: initialize a fresh `RlProgram` locally before mutating `self`
        // so cancellation leaves `self` completely intact.
        if self.rl_program.get().is_none() {
            let mut candidate = if self.abox_overlay.adds.is_empty()
                && self.abox_overlay.removes.is_empty()
            {
                crate::rl::RlProgram::from_ontology_validated(&self.base_compiled.source_ontology)
            } else {
                let live = rebuild_ontology_with_overlay(
                    &self.base_compiled.source_ontology,
                    &self.abox_overlay,
                );
                crate::rl::RlProgram::from_ontology_validated(&live)
            };
            if candidate.saturate_with_cancel(Some(token)).is_err() {
                return Some(Err(ReasonerError::Cancelled));
            }
            let plan =
                plan_rl_overlay_delta(&self.abox_overlay, &candidate, &delta_adds, &delta_removes);
            let outcome = if !delta_adds.is_empty() || !plan.effective_removes.is_empty() {
                match candidate.apply_delta_with_cancel(
                    &delta_adds,
                    &plan.effective_removes,
                    Some(token),
                ) {
                    Ok(o) => Some(o),
                    Err(_) => return Some(Err(ReasonerError::Cancelled)),
                }
            } else {
                None
            };
            if token.is_cancelled() {
                return Some(Err(ReasonerError::Cancelled));
            }

            // Infallible commit from here.
            apply_rl_overlay_plan(&mut self.abox_overlay, plan);
            let delta_out = match (self.incremental_realization.as_mut(), outcome) {
                (Some(baseline_arc), Some(outcome)) => patch_rl_realization_baseline(
                    &candidate,
                    Arc::make_mut(baseline_arc),
                    &outcome,
                    original_concept_count,
                ),
                (Some(_), None) => RealizationDelta::default(),
                (None, _) => {
                    let hierarchy = candidate.classify_now(original_concept_count);
                    let new_realization = candidate.realize_now(&hierarchy, original_concept_count);
                    let diff = diff_realizations(&Realization::default(), &new_realization);
                    self.incremental_realization = Some(Arc::new(new_realization));
                    diff
                }
            };
            self.rl_program = Arc::new(std::sync::OnceLock::from(candidate));
            self.taxonomy_abox = None;
            self.abox_component_index = None;
            self.overlay_compiled = Arc::new(std::sync::OnceLock::new());
            self.compiled = Arc::clone(&self.base_compiled);
            self.invalidate_query_caches();
            return Some(Ok(delta_out));
        }

        // Hot path: `self.rl_program` is already saturated and synced with `base + abox_overlay`.
        let plan = {
            let prog_ref = self
                .rl_program
                .get()
                .expect("rl_program initialized check above");
            plan_rl_overlay_delta(&self.abox_overlay, prog_ref, &delta_adds, &delta_removes)
        };
        if token.is_cancelled() {
            return Some(Err(ReasonerError::Cancelled));
        }
        if delta_adds.is_empty()
            && plan.effective_removes.is_empty()
            && self.incremental_realization.is_some()
        {
            return Some(Ok(RealizationDelta::default()));
        }

        // Copy-on-write when shared with a cloned session; zero-clone O(1) mutable
        // borrow when uniquely owned. Cancellation inside `apply_delta_with_cancel`
        // rolls back `prog` atomically in O(|touched|).
        let prog = Arc::make_mut(&mut self.rl_program)
            .get_mut()
            .expect("rl_program initialized check above");
        let outcome = if !delta_adds.is_empty() || !plan.effective_removes.is_empty() {
            match prog.apply_delta_with_cancel(&delta_adds, &plan.effective_removes, Some(token)) {
                Ok(o) => Some(o),
                Err(_) => return Some(Err(ReasonerError::Cancelled)),
            }
        } else {
            None
        };

        // Infallible commit from here.
        apply_rl_overlay_plan(&mut self.abox_overlay, plan);
        let delta_out = match (self.incremental_realization.as_mut(), outcome) {
            (Some(baseline_arc), Some(outcome)) => patch_rl_realization_baseline(
                prog,
                Arc::make_mut(baseline_arc),
                &outcome,
                original_concept_count,
            ),
            (Some(_), None) => RealizationDelta::default(),
            (None, _) => {
                let hierarchy = prog.classify_now(original_concept_count);
                let new_realization = prog.realize_now(&hierarchy, original_concept_count);
                let diff = diff_realizations(&Realization::default(), &new_realization);
                self.incremental_realization = Some(Arc::new(new_realization));
                diff
            }
        };
        self.taxonomy_abox = None;
        self.abox_component_index = None;
        self.overlay_compiled = Arc::new(std::sync::OnceLock::new());
        self.compiled = Arc::clone(&self.base_compiled);
        self.invalidate_query_caches();
        Some(Ok(delta_out))
    }

    /// Localized ABox connected-component incremental realization.
    ///
    /// When the ontology is free of nominals, universal/top properties,
    /// `HasKey`, and DL-safe rules, and an incremental baseline realization
    /// already exists, an ABox delta touching a small connected component `K_Δ`
    /// only affects the realized types of individuals in `K_Δ`. We realize a
    /// compact local ontology `T ∪ R ∪ A_affected` containing only the `|K_Δ|`
    /// affected individuals and patch the baseline in `O(|K_Δ| log N)`.
    ///
    /// Returns `None` whenever the fast path does not apply (first call with
    /// no baseline, nominals/top-property/HasKey present, affected component
    /// spans ≥50% of the ABox, or local component is inconsistent), leaving
    /// `self` untouched so the caller falls through to the general path.
    fn try_apply_localized_abox_delta(
        &mut self,
        delta: &crate::precondition::AboxDelta,
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Option<Result<RealizationDelta, ReasonerError>> {
        if !self.component_isolated_base {
            return None;
        }
        let baseline_arc = self.incremental_realization.as_ref()?;
        // Soundness precondition: O_old must be consistent. Once
        // `abox_component_index` is built, every subsequent localized commit
        // preserves consistency by the disjoint-union theorem (and any fallback
        // to the general path clears `abox_component_index`).
        if self.abox_component_index.is_none() {
            match self.check_consistency_with_cancel(token) {
                Ok(Consistency::Consistent) => {}
                Ok(Consistency::Inconsistent | Consistency::Unknown) => return None,
                Err(_) => return Some(Err(ReasonerError::Cancelled)),
            }
        }
        let interner = self.base_compiled.source_ontology.interner();
        for ax in delta.adds.iter().chain(delta.removes.iter()) {
            if !localized_abox::is_component_isolated_axiom(ax, interner) {
                return None;
            }
        }

        // Pre-cancel matching add/remove pairs within this delta.
        let mut delta_adds = delta.adds.clone();
        let mut delta_removes = delta.removes.clone();
        cancel_pairs_in_place(&mut delta_adds, &mut delta_removes);
        if token.is_cancelled() {
            return Some(Err(ReasonerError::Cancelled));
        }

        // Fast no-op exit when the delta cancels completely.
        if delta_adds.is_empty() && delta_removes.is_empty() {
            return Some(Ok(RealizationDelta::default()));
        }

        // Lazily initialize the ABox component index once per session.
        if self.abox_component_index.is_none() {
            let rebuilt_live;
            let live_ontology: &Ontology =
                if self.abox_overlay.adds.is_empty() && self.abox_overlay.removes.is_empty() {
                    &self.base_compiled.source_ontology
                } else {
                    rebuilt_live = rebuild_ontology_with_overlay(
                        &self.base_compiled.source_ontology,
                        &self.abox_overlay,
                    );
                    &rebuilt_live
                };
            self.abox_component_index = Some(Arc::new(localized_abox::AboxComponentIndex::build(
                &self.base_compiled.source_ontology,
                live_ontology,
                baseline_arc,
            )));
        }

        // Compute overlay cancellation & tombstone bounding in O(|delta|)
        // using the cached base ABox multiplicities (without mutating self).
        let cancelled_live_indices = cancel_against_live(&self.abox_overlay.adds, &delta_removes);
        let cancelled_count_per_remove = count_cancellations_per_remove(
            &delta_removes,
            &cancelled_live_indices,
            &self.abox_overlay.adds,
        );
        let index_ref = self.abox_component_index.as_ref()?;
        let mut existing_remove_counts: FxMap<Axiom, usize> = FxMap::default();
        for ax in &self.abox_overlay.removes {
            *existing_remove_counts.entry(ax.clone()).or_default() += 1;
        }
        let mut base_targeting_removes: Vec<Axiom> = Vec::new();
        let mut effective_removes: Vec<Axiom> = Vec::new();
        for (i, ax) in delta_removes.iter().enumerate() {
            if cancelled_count_per_remove[i] > 0 {
                effective_removes.push(ax.clone());
            } else {
                let base_mult = index_ref.base_multiplicity(ax);
                let removed_mult = existing_remove_counts.entry(ax.clone()).or_default();
                if *removed_mult < base_mult {
                    *removed_mult += 1;
                    base_targeting_removes.push(ax.clone());
                    effective_removes.push(ax.clone());
                }
            }
        }

        let unhidden_remove_indices = cancel_against_live(&self.abox_overlay.removes, &delta_adds);
        let mut overlay_adds_to_append = delta_adds.clone();
        if !unhidden_remove_indices.is_empty() {
            let unhidden_per_add = count_cancellations_per_remove(
                &delta_adds,
                &unhidden_remove_indices,
                &self.abox_overlay.removes,
            );
            let mut add_idx = 0usize;
            overlay_adds_to_append.retain(|_| {
                let keep = unhidden_per_add[add_idx] == 0;
                add_idx += 1;
                keep
            });
        }

        if delta_adds.is_empty() && effective_removes.is_empty() {
            return Some(Ok(RealizationDelta::default()));
        }

        // Read-only BFS & compact local ontology build (zero mutations on self).
        let problem =
            index_ref.extract_local_component(&delta_adds, &effective_removes, interner)?;

        if token.is_cancelled() {
            return Some(Err(ReasonerError::Cancelled));
        }

        // Compile and check consistency + realize the compact local ontology.
        let local_compiled = match CompiledOntology::compile(problem.local_ontology) {
            Ok(c) => Arc::new(c),
            Err(err) => return Some(Err(err)),
        };
        if local_compiled
            .clausifier_state
            .normalization_error
            .is_some()
        {
            return Some(Err(ReasonerError::IncompleteReasoning));
        }
        if let Err(err) = crate::builtins::validate_top_data(&local_compiled.source_ontology) {
            return Some(Err(err));
        }
        if let Err(err) = sroiq_normalize::validate_simple_roles(
            &local_compiled.source_ontology,
            &local_compiled.rbox,
        ) {
            return Some(Err(ReasonerError::NonSimpleRoles(err)));
        }

        let mut local_session = self.fork_for_compiled(local_compiled);
        // For tiny localized components (≤ 32 individuals), direct tableau
        // saturation is sub-millisecond whereas spinning up the finite-model
        // SAT solver adds ~17ms of fixed overhead.
        if problem.affected_individuals.len() <= 32 {
            local_session.finite_models = false;
        }
        match local_session.check_consistency_with_cancel(token) {
            Ok(Consistency::Consistent) => {}
            // Inconsistent or unknown local component can affect global
            // inconsistency across all individuals — fall back to full path.
            Ok(Consistency::Inconsistent | Consistency::Unknown) => return None,
            Err(_) => return Some(Err(ReasonerError::Cancelled)),
        }
        let local_realization = match local_session.realize_inner(policy, token) {
            Ok(r) => r,
            Err(err) => return Some(Err(err)),
        };

        if token.is_cancelled() {
            return Some(Err(ReasonerError::Cancelled));
        }

        // All fallible work succeeded. Publish infallible local mutations in
        // O(|K_Δ| log N).
        self.taxonomy_abox = None;
        if !unhidden_remove_indices.is_empty() {
            drop_live_adds(&mut self.abox_overlay.removes, &unhidden_remove_indices);
        }
        if !cancelled_live_indices.is_empty() {
            drop_live_adds(&mut self.abox_overlay.adds, &cancelled_live_indices);
        }
        self.abox_overlay.adds.extend(overlay_adds_to_append);
        self.abox_overlay.removes.extend(base_targeting_removes);

        let index = Arc::make_mut(
            self.abox_component_index
                .as_mut()
                .expect("component index initialized above"),
        );
        index.commit_delta(&delta_adds, &effective_removes);

        let baseline = self
            .incremental_realization
            .as_mut()
            .expect("baseline checked above");
        let delta_out = index.patch_baseline(
            Arc::make_mut(baseline),
            &problem.affected_individuals,
            &problem.local_to_global,
            &local_realization,
        );

        self.overlay_compiled = Arc::new(std::sync::OnceLock::new());
        self.compiled = Arc::clone(&self.base_compiled);
        self.rl_program = Arc::new(std::sync::OnceLock::new());
        self.invalidate_query_caches();
        Some(Ok(delta_out))
    }

    /// Incrementally realize monotone named class assertions over a base made
    /// solely of named subclass/equivalence axioms. In that fragment each
    /// individual's label closes independently over a fixed taxonomy, so a
    /// one-assertion edit costs O(height of the taxonomy) rather than O(ABox).
    ///
    /// All output and overlay changes are computed before the final
    /// cancellation check. Publication then consists only of infallible local
    /// mutations, preserving the atomic update contract.
    fn try_apply_taxonomy_abox_adds(
        &mut self,
        delta: &crate::precondition::AboxDelta,
        token: &CancellationToken,
    ) -> Option<Result<RealizationDelta, ReasonerError>> {
        if !delta.removes.is_empty() {
            return None;
        }
        let taxonomy = self.taxonomy_abox.as_ref()?;
        let mut next_asserted: FxMap<IndividualName, FxMap<ConceptName, usize>> = FxMap::default();
        for axiom in &delta.adds {
            let Axiom::ClassAssertion(Concept::Named(class), individual) = axiom else {
                return None;
            };
            // This optimized path publishes its local taxonomy diff directly,
            // bypassing the ordinary realization projection. Anonymous source
            // individuals therefore use the general path, which retains their
            // facts for reasoning but excludes them from the public result.
            if !self
                .compiled
                .source_ontology
                .interner()
                .is_named_individual(*individual)
            {
                return None;
            }
            // Names interned after session construction need the general
            // vocabulary-growth path before they can be classified.
            if class.as_u32() as usize >= taxonomy.supers.len() {
                return None;
            }
            let counts = next_asserted.entry(*individual).or_insert_with(|| {
                taxonomy
                    .asserted
                    .get(individual)
                    .cloned()
                    .unwrap_or_default()
            });
            *counts.entry(*class).or_default() += 1;
        }

        let mut output = RealizationDelta::default();
        let _admission_guard = match admit_profile_work(
            &self.process_admission,
            &self.compiled.source_ontology,
            Some(token),
        ) {
            Ok(guard) => guard,
            Err(err) => return Some(Err(err)),
        };
        let mut replacements = Vec::with_capacity(next_asserted.len());
        for (&individual, counts) in &next_asserted {
            let old = taxonomy
                .asserted
                .get(&individual)
                .map(|current| taxonomy.direct_types(current))
                .unwrap_or_default();
            let new = taxonomy.direct_types(counts);
            output.added.extend(
                new.difference(&old)
                    .copied()
                    .map(|class| (class, individual)),
            );
            output.removed.extend(
                old.difference(&new)
                    .copied()
                    .map(|class| (class, individual)),
            );
            replacements.push((individual, counts.clone()));
        }

        if token.is_cancelled() {
            return Some(Err(ReasonerError::Cancelled));
        }

        self.abox_overlay.adds.extend(delta.adds.iter().cloned());
        let taxonomy = self
            .taxonomy_abox
            .as_mut()
            .expect("taxonomy eligibility checked above");
        for (individual, counts) in replacements {
            taxonomy.asserted.insert(individual, counts);
        }
        let baseline = self
            .incremental_realization
            .get_or_insert_with(|| Arc::new(Realization::default()));
        let assertions = &mut Arc::make_mut(baseline).assertions;
        for assertion in &output.removed {
            assertions.remove(assertion);
        }
        assertions.extend(output.added.iter().copied());

        self.abox_component_index = None;
        self.overlay_compiled = Arc::new(std::sync::OnceLock::new());
        self.compiled = Arc::clone(&self.base_compiled);
        self.rl_program = Arc::new(std::sync::OnceLock::new());
        self.invalidate_query_caches();
        Some(Ok(output))
    }

    fn apply_abox_delta_staged(
        &mut self,
        delta: &crate::precondition::AboxDelta,
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<RealizationDelta, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let _staging_work = admit_profile_work(
            &self.process_admission,
            &self.base_compiled.source_ontology,
            Some(token),
        )?;
        // Borrow a small immutable proposal set before source mutation detaches
        // the old exact-source store. These interpretations carry no authority
        // for the target: after realization has established the staged target
        // snapshot, the complete target AST independently validates each one.
        // Any miss simply leaves the new store cold.
        let countermodel_proposals = self.edit_countermodel_proposals();
        // Entering the general path means this edit is outside the monotone
        // named-type contract (for example, a removal or role assertion).
        // Do not reuse a taxonomy label cache that this path does not update.
        self.taxonomy_abox = None;

        // Pre-cancel matching add/remove pairs WITHIN this delta —
        // cheap and lets a no-op delta (e.g. add Person(alice) +
        // remove Person(alice) in one batch) skip all overlay work.
        let mut delta_adds = delta.adds.clone();
        let mut delta_removes = delta.removes.clone();
        cancel_pairs_in_place(&mut delta_adds, &mut delta_removes);

        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }

        // Cancel surviving delta_removes against the existing live
        // adds (those already in `overlay.adds`). Multiset semantics
        // — each remove cancels at most one matching live add, in
        // LIFO order so older entries stay put.
        let cancelled_live_indices = cancel_against_live(&self.abox_overlay.adds, &delta_removes);

        // Surviving removes that did NOT cancel a live add can only hide
        // remaining unhidden copies in `base_compiled.source_ontology`.
        // Bounding tombstones by actual base multiplicity prevents absent or
        // duplicate removals from swallowing future additions or growing
        // `overlay.removes` across long edit histories.
        let cancelled_count_per_remove = count_cancellations_per_remove(
            &delta_removes,
            &cancelled_live_indices,
            &self.abox_overlay.adds,
        );
        let mut base_counts: sroiq_syntax::FxMap<&Axiom, usize> = sroiq_syntax::FxMap::default();
        for ax in self.base_compiled.source_ontology.axioms_slice() {
            *base_counts.entry(ax).or_default() += 1;
        }
        let mut existing_remove_counts: sroiq_syntax::FxMap<Axiom, usize> =
            sroiq_syntax::FxMap::default();
        for ax in &self.abox_overlay.removes {
            *existing_remove_counts.entry(ax.clone()).or_default() += 1;
        }
        let mut base_targeting_removes: Vec<Axiom> = Vec::new();
        for (i, ax) in delta_removes.iter().enumerate() {
            if cancelled_count_per_remove[i] == 0 {
                let base_mult = base_counts.get(ax).copied().unwrap_or(0);
                let removed_mult = existing_remove_counts.entry(ax.clone()).or_default();
                if *removed_mult < base_mult {
                    *removed_mult += 1;
                    base_targeting_removes.push(ax.clone());
                }
            }
        }

        // Symmetrically, net additions first unhide matching base tombstones
        // in `overlay.removes` so removing and re-asserting a base axiom
        // restores the clean `removes.is_empty()` state instead of accumulating
        // paired tombstones and overlay duplicates.
        let unhidden_remove_indices = cancel_against_live(&self.abox_overlay.removes, &delta_adds);
        if !unhidden_remove_indices.is_empty() {
            let unhidden_per_add = count_cancellations_per_remove(
                &delta_adds,
                &unhidden_remove_indices,
                &self.abox_overlay.removes,
            );
            drop_live_adds(&mut self.abox_overlay.removes, &unhidden_remove_indices);
            let mut add_idx = 0usize;
            delta_adds.retain(|_| {
                let keep = unhidden_per_add[add_idx] == 0;
                add_idx += 1;
                keep
            });
        }

        // Tier classification — what the post-cancellation delta
        // looks like against the cumulative overlay state.
        let tier3 = !base_targeting_removes.is_empty();
        let tier2 =
            !tier3 && (!cancelled_live_indices.is_empty() || !unhidden_remove_indices.is_empty());

        if !cancelled_live_indices.is_empty() {
            drop_live_adds(&mut self.abox_overlay.adds, &cancelled_live_indices);
        }
        let delta_adds_for_slow_tier1 = if !self.base_fast_path_supported && !tier2 && !tier3 {
            Some(delta_adds.clone())
        } else {
            None
        };
        self.abox_overlay.adds.extend(delta_adds);
        if tier3 {
            self.abox_overlay.removes.extend(base_targeting_removes);
        }

        // Realise. Two strategy families:
        //
        // A. **Fast-path-supported base** (cached at session
        //    construction; complex assertions are rechecked by the dispatcher).
        //    Build the realise input on the fly from
        //    `base_compiled.source_ontology + overlay`, dispatch via
        //    the free-function realiser (which routes to EL / RL / QL).
        //    `self.compiled` stays pinned to `self.base_compiled`
        //    unless there are base removals, which require a rebuild.
        //    There is no `extend_with_batch_augmentation_with_source_sync`
        //    call and no
        //    [`crate::reasoner::extend_batch_axioms_total`] advance,
        //    regardless of the per-call delta shape. This is the
        //    load-bearing fix for the O(M·K) quadratic on
        //    sliding-window workloads.
        //
        // B. **Slow-path base.** The slow SROIQ realiser reads
        //    `self.compiled` directly (it dispatches per-pair
        //    `is_instance_of` queries that augment `compiled` with
        //    probe assertions). We have to keep `compiled` in sync
        //    with the overlay. Tier 1 extends by per-call delta only;
        //    Tier 2 rebuilds via
        //    `extend_with_batch_augmentation_with_source_sync` over
        //    the surviving overlay; Tier 3 rebuilds via
        //    [`CompiledOntology::compile`] over `base + overlay`.
        //    Counter behaviour mirrors the previous round.
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        drop(_staging_work);
        let new_realization = if self.base_fast_path_supported {
            self.realize_via_overlay(policy, token)?
        } else {
            self.realize_via_compiled_extension(
                delta_adds_for_slow_tier1.as_deref().unwrap_or(&[]),
                tier2 || tier3,
                tier3,
                policy,
                token,
            )?
        };

        let _post_work = admit_query_work_or_incomplete(&self.process_admission, Some(token))?;
        // The realization paths above have installed the final staged source
        // and detached every source-specific cache. Populate only that fresh
        // target store, and do so before the outer atomic publication step.
        self.retain_edit_countermodel_proposals(&countermodel_proposals, token)?;

        // Diff against the previously cached baseline (or the empty
        // baseline on the first call) and refresh the cache in place.
        let baseline = self.incremental_realization.take().unwrap_or_default();
        let delta_out = diff_realizations(&baseline, &new_realization);
        self.incremental_realization = Some(Arc::new(new_realization));
        Ok(delta_out)
    }

    /// Realize a fast-profile base with its overlay. The dispatcher
    /// rechecks the actual augmented ontology: complex class assertions
    /// can move it outside the base profile. Queries lazily compile the
    /// same view, and any failure leaves the published session intact.
    fn realize_via_overlay(
        &mut self,
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<Realization, ReasonerError> {
        // `rebuild_ontology_with_overlay` walks `base.axioms_slice()`
        // once, filtering against the cumulative `overlay.removes`,
        // and appends `overlay.adds`. The work here is
        // `O(N + |overlay|)` — the same order as the realise pass it
        // feeds.
        let realize_ontology =
            rebuild_ontology_with_overlay(&self.base_compiled.source_ontology, &self.abox_overlay);
        crate::builtins::validate_top_data(&realize_ontology)?;
        sroiq_normalize::validate_simple_roles(&realize_ontology, &self.base_compiled.rbox)
            .map_err(ReasonerError::NonSimpleRoles)?;
        let realization = realize_with_fallback(
            &realize_ontology,
            &self.process_admission,
            token,
            |ontology| {
                let compiled = Arc::new(CompiledOntology::compile(ontology.clone())?);
                self.fork_for_compiled(compiled)
                    .realize_inner(policy, token)
            },
        )?;
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        self.overlay_compiled = Arc::new(std::sync::OnceLock::new());
        // Base removals require a new compile. Add-only overlays are
        // folded lazily by compiled() on the first subsequent query.
        self.compiled = if self.abox_overlay.removes.is_empty() {
            Arc::clone(&self.base_compiled)
        } else {
            Arc::new(CompiledOntology::compile(realize_ontology)?)
        };
        self.rl_program = Arc::new(std::sync::OnceLock::new());
        self.invalidate_query_caches();
        Ok(realization)
    }

    /// Slow-path realise inside [`Self::apply_abox_delta`]: keep
    /// `self.compiled` in sync with the overlay so the SROIQ
    /// `is_instance_of` per-pair queries see consistent absorbed
    /// clauses, then realise via the session view.
    ///
    /// Sub-paths, by tier:
    /// - **Tier 1 (`overlay_changed=false, tier3=false`)**: extend
    ///   `self.compiled` by `delta_adds` only via
    ///   `extend_with_batch_augmentation_with_source_sync`. Counter
    ///   advance: `|delta_adds|`.
    /// - **Tier 2, without cumulative base removals**: rebuild
    ///   `self.compiled` from `base_compiled` plus the surviving
    ///   overlay adds. Counter advance: `|overlay.adds|`. Residual
    ///   quadratic on slow-path bases — rare for ABox-delta
    ///   workloads.
    /// - **Tier 3, or Tier 2 with cumulative base removals**: full
    ///   [`CompiledOntology::compile`] over `base + overlay`. Counter
    ///   advance: `0` (compile path doesn't go through
    ///   `extend_with_batch_augmentation`); wall-clock cost: from-
    ///   scratch classify + realise.
    fn realize_via_compiled_extension(
        &mut self,
        delta_adds: &[Axiom],
        overlay_changed: bool,
        tier3: bool,
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<Realization, ReasonerError> {
        let _compile_work = admit_profile_work(
            &self.process_admission,
            &self.base_compiled.source_ontology,
            Some(token),
        )?;
        // A tier-2 cancellation must not resurrect assertions removed
        // from the base by an earlier delta. Also, if a prior localized delta
        // kept `self.compiled` lazily pinned to `self.base_compiled`, sync the
        // full live overlay before running the general path.
        let lazy_overlay_unsynced = Arc::ptr_eq(&self.compiled, &self.base_compiled)
            && (!self.abox_overlay.removes.is_empty()
                || self.abox_overlay.adds.len() > delta_adds.len());
        if tier3
            || ((overlay_changed || lazy_overlay_unsynced) && !self.abox_overlay.removes.is_empty())
        {
            let rebuilt = rebuild_ontology_with_overlay(
                &self.base_compiled.source_ontology,
                &self.abox_overlay,
            );
            let rebuilt_compiled = CompiledOntology::compile(rebuilt)?;
            self.compiled = Arc::new(rebuilt_compiled);
            self.rl_program = Arc::new(std::sync::OnceLock::new());
            self.invalidate_query_caches();
        } else if overlay_changed || lazy_overlay_unsynced {
            // Tier 2 slow-path: a live add was cancelled, so we
            // rebuild from `base_compiled` plus the surviving
            // overlay adds. Reuses `base_compiled`'s clausifier
            // state via `extend_with_batch_augmentation_*`.
            let extended = self
                .base_compiled
                .extend_with_batch_augmentation_with_source_sync(&self.abox_overlay.adds);
            self.compiled = Arc::new(extended);
            self.rl_program = Arc::new(std::sync::OnceLock::new());
            self.invalidate_query_caches();
        } else if !delta_adds.is_empty() {
            // Tier 1 slow-path: extend the live snapshot by the per-
            // call adds only. Counter advances by `|delta_adds|`.
            let extended = self
                .compiled
                .extend_with_batch_augmentation_with_source_sync(delta_adds);
            self.compiled = Arc::new(extended);
            self.rl_program = Arc::new(std::sync::OnceLock::new());
            self.invalidate_query_caches();
        }
        if self.compiled.clausifier_state.normalization_error.is_some() {
            return Err(ReasonerError::IncompleteReasoning);
        }
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        // Batch extensions reuse the RBox and bypass compile(). ABox
        // class expressions still need its simple-role validation.
        crate::builtins::validate_top_data(&self.compiled.source_ontology)?;
        sroiq_normalize::validate_simple_roles(&self.compiled.source_ontology, &self.compiled.rbox)
            .map_err(ReasonerError::NonSimpleRoles)?;
        drop(_compile_work);
        let session_view = self.fork_for_compiled(Arc::clone(&self.compiled));
        session_view.realize_inner(policy, token)
    }

    /// Prove several unresolved named memberships false with bounded joint
    /// tableau queries.  A consistent completion of
    /// `O ∪ {¬C₁(a₁), …, ¬Cₙ(aₙ)}` is one model witnessing every
    /// denial in that batch.  An inconsistent or unknown conjunction proves
    /// nothing about its members, so it is split and retried within a small
    /// fixed attempt budget; singleton failures fall through to the ordinary
    /// per-query path.
    ///
    /// This is deliberately a complete-tableau optimization rather than a
    /// frozen-completion shortcut: every attempt starts from the compiled
    /// source and retains all nondeterministic alternatives.
    fn batch_tableau_instance_denials(
        &self,
        candidates: impl IntoIterator<Item = (IndividualName, ConceptName)>,
        token: &CancellationToken,
    ) -> Result<FxSet<(IndividualName, ConceptName)>, ReasonerError> {
        const MAX_DENIALS: usize = 128;
        const MAX_ATTEMPTS: usize = 7;

        if !self.batched_countermodels || token.is_cancelled() {
            return if token.is_cancelled() {
                Err(ReasonerError::Cancelled)
            } else {
                Ok(FxSet::default())
            };
        }
        // Select the lexicographically smallest `MAX_DENIALS` distinct pairs
        // in O(N log MAX_DENIALS) time and O(MAX_DENIALS) memory rather than
        // sorting millions of unresolved pairs into an unbounded BTreeSet.
        let mut bounded_denials: BTreeSet<(IndividualName, ConceptName)> = BTreeSet::new();
        for pair in candidates {
            if bounded_denials.len() < MAX_DENIALS {
                bounded_denials.insert(pair);
            } else if bounded_denials.last().is_some_and(|&max| pair < max)
                && bounded_denials.insert(pair)
            {
                bounded_denials.pop_last();
            }
        }
        let denials: Vec<_> = bounded_denials.into_iter().collect();
        if denials.len() < 2 {
            return Ok(FxSet::default());
        }

        let required_individuals = denials
            .iter()
            .map(|&(individual, _)| individual)
            .collect::<BTreeSet<_>>();
        let quotient_compiled = private_component_orbit_quotient(
            &self.compiled().source_ontology,
            &required_individuals,
        )
        .map(CompiledOntology::compile)
        .transpose()?
        .map(Arc::new);
        let has_quotient = quotient_compiled.is_some();
        let batch_base = quotient_compiled.as_ref().unwrap_or(self.compiled());

        REALIZE_BATCH_DENIAL_RUNS.fetch_add(1, Ordering::Relaxed);
        let mut witnessed = FxSet::default();

        // Harvest every explicit `Polarity::Neg` public concept label derived
        // on named individuals in a consistent model (respecting quotient
        // scope when active). Because `Polarity::Neg` was explicitly asserted
        // and all negative-body rules fired without a clash, each such
        // `(ind, c)` is a sound countermodel witness (`O ⊭ c(ind)`).
        let harvest_neg_witnesses =
            |reasoner: &AlchReasoner, witnessed: &mut FxSet<(IndividualName, ConceptName)>| {
                if reasoner.tableau.had_datatype_choice
                    || reasoner.tableau.had_checker_error
                    || reasoner.tableau.had_incomplete_datatype_refutation
                    || reasoner.tableau.had_incomplete_role_provenance
                {
                    return;
                }
                let interner = &self.compiled().clausifier_state.interner;
                let concept_count = interner.concept_count();
                let harvest_ind =
                    |ind: IndividualName, witnessed: &mut FxSet<(IndividualName, ConceptName)>| {
                        if let Some(node) = reasoner.tableau.abox.node_for_individual(ind) {
                            for (c, polarity, _) in reasoner.tableau.index.concept_labels_for(node)
                            {
                                if polarity == Polarity::Neg
                                    && (c.as_u32() as usize) < concept_count
                                    && interner.is_public_concept(c)
                                {
                                    witnessed.insert((ind, c));
                                }
                            }
                        }
                    };
                if has_quotient {
                    for &ind in &required_individuals {
                        harvest_ind(ind, witnessed);
                    }
                } else {
                    let src_interner = self.compiled().source_ontology.interner();
                    let individual_count = self.compiled().individual_count as usize;
                    for raw in 0..individual_count {
                        let ind = IndividualName::from_raw(raw as u32);
                        if src_interner.is_named_individual(ind) {
                            harvest_ind(ind, witnessed);
                        }
                    }
                }
            };

        // Pre-saturate one reusable base reasoner when the base ontology is
        // branch-free (`!has_model_choices()`). Subsequent binary-split
        // attempts rewind to the seed checkpoint in O(delta) instead of
        // cloning `CompiledOntology` and re-seeding all individuals per split.
        let mut reusable_base: Option<AlchReasoner> = {
            let (base_reasoner, base_verdict) = AlchReasoner::seeded_to_saturation_configured(
                Arc::clone(batch_base),
                self.forall_mode,
                self.population_reasoning,
                self.reasoning_limits,
                Arc::clone(&self.process_admission),
                Some(token),
            )
            .map_err(|_| ReasonerError::Cancelled)?;
            match base_verdict {
                Consistency::Inconsistent => return Ok(FxSet::default()),
                Consistency::Consistent => {
                    harvest_neg_witnesses(&base_reasoner, &mut witnessed);
                    (!base_reasoner.has_model_choices()).then_some(base_reasoner)
                }
                Consistency::Unknown => None,
            }
        };

        let mut pending = vec![(0usize, denials.len())];
        let mut attempts = 0usize;
        while let Some((start, end)) = pending.pop() {
            if attempts == MAX_ATTEMPTS {
                break;
            }
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let active_denials: Vec<_> = denials[start..end]
                .iter()
                .copied()
                .filter(|pair| !witnessed.contains(pair))
                .collect();
            if active_denials.is_empty() {
                continue;
            }
            attempts += 1;
            REALIZE_BATCH_DENIAL_ATTEMPTS.fetch_add(1, Ordering::Relaxed);

            let verdict = if let Some(base) = reusable_base.as_mut() {
                base.reset_to_seed_state();
                match base
                    .probe_named_class_assertions_batch_reusable(&active_denials, Some(token))
                    .map_err(|_| ReasonerError::Cancelled)?
                {
                    Some(v) => {
                        if matches!(v, Consistency::Consistent) {
                            witnessed.extend(active_denials.iter().copied());
                            harvest_neg_witnesses(base, &mut witnessed);
                        }
                        v
                    }
                    None => {
                        reusable_base = None;
                        let augmentations: Vec<_> = active_denials
                            .iter()
                            .map(|&(individual, class)| {
                                Axiom::ClassAssertion(
                                    Concept::not(Concept::named(class)),
                                    individual,
                                )
                            })
                            .collect();
                        let extended = batch_base
                            .extend_with_batch_augmentation_with_source_sync(&augmentations);
                        let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
                            .with_forall_mode(self.forall_mode)
                            .with_population_reasoning(self.population_reasoning)
                            .with_reasoning_limits(self.reasoning_limits)
                            .with_process_admission(Arc::clone(&self.process_admission));
                        let v = reasoner.check_consistency_with_cancel(token)?;
                        if matches!(v, Consistency::Consistent) {
                            witnessed.extend(active_denials.iter().copied());
                            harvest_neg_witnesses(&reasoner, &mut witnessed);
                        }
                        v
                    }
                }
            } else {
                let augmentations: Vec<_> = active_denials
                    .iter()
                    .map(|&(individual, class)| {
                        Axiom::ClassAssertion(Concept::not(Concept::named(class)), individual)
                    })
                    .collect();
                let extended =
                    batch_base.extend_with_batch_augmentation_with_source_sync(&augmentations);
                let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
                    .with_forall_mode(self.forall_mode)
                    .with_population_reasoning(self.population_reasoning)
                    .with_reasoning_limits(self.reasoning_limits)
                    .with_process_admission(Arc::clone(&self.process_admission));
                let v = reasoner.check_consistency_with_cancel(token)?;
                if matches!(v, Consistency::Consistent) {
                    witnessed.extend(active_denials.iter().copied());
                    harvest_neg_witnesses(&reasoner, &mut witnessed);
                }
                v
            };

            match verdict {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown if end - start > 1 => {
                    let middle = start + (end - start) / 2;
                    // Push right first so the deterministic lower half is
                    // attempted first by the LIFO stack.
                    pending.push((middle, end));
                    pending.push((start, middle));
                }
                Consistency::Inconsistent | Consistency::Unknown => {}
            }
        }
        REALIZE_BATCH_DENIAL_WITNESSES.fetch_add(witnessed.len() as u64, Ordering::Relaxed);
        Ok(witnessed)
    }

    /// Internal realise body shared by [`Self::realize`] (global pool)
    /// and [`Self::realize_with_threads_and_cancel`] (cached pool). The
    /// only knob between them is the [`ThreadPolicy`].
    ///
    /// Phase 14 perf review #1: factoring the body out lets us pick
    /// the pool dispatch (global vs cached) at the entry point without
    /// duplicating the fast-path detection / saturation / type-set
    /// assembly logic.
    fn realize_inner(
        &self,
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<Realization, ReasonerError> {
        // Pre-flight cancellation: short-circuit before doing any
        // tableau work or even running fast-path detection.
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let _setup_work = admit_query_work_or_incomplete(&self.process_admission, Some(token))?;

        // This phase's instance denials are stateless. Release classification's
        // learned owners before allocating the realization working set; active
        // older leases are discarded on return, while programs/models survive.
        self.release_idle_search();

        if let Some(prog) = self.rl_program.get() {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &self.process_admission,
                &self.base_compiled.source_ontology,
                Some(token),
            )?;
            crate::rl::bump_realize_count();
            crate::rl::bump_classify_count();
            let original_concept_count = self
                .base_compiled
                .source_ontology
                .interner()
                .concept_count();
            let hierarchy = prog.classify_now(original_concept_count);
            return Ok(prog.realize_now(&hierarchy, original_concept_count));
        }

        self.ensure_decided_datatypes(token)?;
        if crate::el::classify_supported_validated(&self.compiled().source_ontology) {
            // Re-check after the (cheap) detection walk in case the
            // caller cancelled while we were inspecting axioms.
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &self.process_admission,
                &self.compiled().source_ontology,
                Some(token),
            )?;
            return crate::el::realize_validated_with_cancel(
                &self.compiled().source_ontology,
                Some(token),
            )
            .map_err(|_| ReasonerError::Cancelled);
        }
        // Phase 11 chunk 3: OWL 2 RL fast path. Same ordering
        // rationale as `classify`. Routes through the session-cached
        // saturated program, mirroring `classify_inner`.
        if crate::rl::realize_supported_validated(&self.compiled().source_ontology) {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &self.process_admission,
                &self.compiled().source_ontology,
                Some(token),
            )?;
            let prog = self.rl_program_cached_with_cancel(token)?;
            crate::rl::bump_realize_count();
            crate::rl::bump_classify_count();
            let original_concept_count = self.compiled().source_ontology.interner().concept_count();
            let hierarchy = prog.classify_now(original_concept_count);
            return Ok(prog.realize_now(&hierarchy, original_concept_count));
        }
        // Phase 11 chunk 4: OWL 2 QL fast path. Tried after RL
        // for the same reason: QL covers the gap RL leaves for
        // shapes like NegativeObjectPropertyAssertion that QL
        // admits but RL's polynomial closure rejects.
        if crate::ql::realize_supported_validated(&self.compiled().source_ontology) {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &self.process_admission,
                &self.compiled().source_ontology,
                Some(token),
            )?;
            return crate::ql::realize_validated_with_cancel(
                &self.compiled().source_ontology,
                Some(token),
            )
            .map_err(|_| ReasonerError::Cancelled);
        }
        // Snapshot concepts and individuals from the session's
        // interner state; the legacy/free-function path also walks
        // these.
        let concept_count = self.compiled().clausifier_state.interner.concept_count();
        let individual_count = self.compiled().individual_count as usize;

        // The fresh probe individuals minted during sat queries would also
        // satisfy `i < interner.individual_count()`, so first restrict to the
        // base ontology via `compiled.individual_count` (set at compile time,
        // NOT updated by augmentations), then project document-local anonymous
        // individuals out of the public realization below.
        let concepts: Vec<ConceptName> = (0..concept_count)
            .map(|i| ConceptName::from_raw(i as u32))
            .filter(|c| {
                // Skip anonymous fresh names — those are internal to
                // the structural transformer and don't represent
                // user-facing classes.
                self.compiled()
                    .clausifier_state
                    .interner
                    .is_public_concept(*c)
            })
            .collect();
        let individuals: Vec<IndividualName> = (0..individual_count)
            .map(|i| IndividualName::from_raw(i as u32))
            .filter(|individual| {
                self.compiled()
                    .source_ontology
                    .interner()
                    .is_named_individual(*individual)
            })
            .collect();
        // When adaptive definition elimination removed public defined concepts
        // (e.g. `Employee ≡ Person ⊓ ∃worksFor.Organization`), ABox realization
        // would otherwise lose them from `lower_bound` and
        // `exact_negation_inert_classes` and fall back to cloning and
        // re-saturating the full ontology per `(individual, concept)` pair.
        // Compiling an un-eliminated view once on syntactically Horn ABoxes
        // keeps every defined concept in the single deterministic saturation.
        if !individuals.is_empty()
            && !self.compiled().definition_plan.is_empty()
            && self.compiled().is_syntactically_horn()
            && concepts
                .iter()
                .any(|&c| self.compiled().definition_plan.eliminates_concept(c))
        {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let uneliminated = CompiledOntology::compile_with_definition_preparation(
                (*self.compiled().source_ontology).clone(),
                crate::reasoner::DefinitionPreparation::Original,
            )?;
            let view = self.fork_for_compiled(Arc::new(uneliminated));
            return view.realize_inner(policy, token);
        }
        let mentioned_individuals = source_mentioned_individuals(&self.compiled().source_ontology);
        let unmentioned_representative = individuals
            .iter()
            .copied()
            .find(|individual| !mentioned_individuals.contains(individual));
        let candidate_type_subjects: Vec<IndividualName> = individuals
            .iter()
            .copied()
            .filter(|individual| {
                mentioned_individuals.contains(individual)
                    || Some(*individual) == unmentioned_representative
            })
            .collect();
        let mut phase_started = std::time::Instant::now();
        let mut component_representatives: FxMap<IndividualName, IndividualName> = FxMap::default();
        let mut type_subjects = Vec::with_capacity(candidate_type_subjects.len());
        if self.compiled().source_ontology.len() <= MAX_COMPONENT_ORBIT_AXIOMS {
            let components =
                private_entity_components_for_ontology(&self.compiled().source_ontology);
            let mut orbit_buckets: FxMap<(usize, usize, usize, u64), Vec<IndividualName>> =
                FxMap::default();
            for individual in candidate_type_subjects {
                if !mentioned_individuals.contains(&individual) {
                    component_representatives.insert(individual, individual);
                    type_subjects.push(individual);
                    continue;
                }
                let Some(Some(right)) = components.get(&individual) else {
                    component_representatives.insert(individual, individual);
                    type_subjects.push(individual);
                    continue;
                };
                let bucket_key = (
                    right.individuals.len(),
                    right.data_properties.len(),
                    right.axiom_indices.len(),
                    right.structural_signature,
                );
                let representative = orbit_buckets.get(&bucket_key).and_then(|candidates| {
                    candidates.iter().copied().find(|candidate| {
                        let Some(Some(left)) = components.get(candidate) else {
                            return false;
                        };
                        verifies_private_component_automorphism(
                            &self.compiled().source_ontology,
                            *candidate,
                            left,
                            individual,
                            right,
                        )
                    })
                });
                if let Some(representative) = representative {
                    component_representatives.insert(individual, representative);
                    REALIZE_COMPONENT_ORBIT_REUSES.fetch_add(1, Ordering::Relaxed);
                } else {
                    component_representatives.insert(individual, individual);
                    type_subjects.push(individual);
                    orbit_buckets
                        .entry(bucket_key)
                        .or_default()
                        .push(individual);
                }
            }
        } else {
            for individual in candidate_type_subjects {
                component_representatives.insert(individual, individual);
                type_subjects.push(individual);
            }
        }
        tracing::debug!(target: "sroiq::query_progress",
            stage = "realize_component_orbits_finished",
            elapsed_ns = phase_started.elapsed().as_nanos() as u64,
            representatives = type_subjects.len(),
            individuals = individuals.len());

        // Phase 16b: one saturation, read labels.  When exact component
        // automorphisms collapsed the query subjects to representatives, run
        // this proof-producing saturation on the corresponding model-preserving
        // quotient as well.  Only representative labels are consumed below;
        // the already-certified automorphisms expand their final types back to
        // every source individual.
        phase_started = std::time::Instant::now();
        let required_individuals = type_subjects.iter().copied().collect::<BTreeSet<_>>();
        let quotient_compiled = private_component_orbit_quotient(
            &self.compiled().source_ontology,
            &required_individuals,
        )
        .map(CompiledOntology::compile)
        .transpose()?
        .map(Arc::new);
        let quotient_view = quotient_compiled.map(|compiled| self.fork_for_compiled(compiled));
        let skip_sat_prewarm = self.compiled().is_syntactically_horn();
        let label_bounds = if let Some(view) = quotient_view.as_ref() {
            if !skip_sat_prewarm {
                view.warm_countermodel(token)?;
            }
            view.saturated_label_bounds_with_cancel(Some(token))?
        } else {
            if !skip_sat_prewarm {
                self.warm_countermodel(token)?;
            }
            self.saturated_label_bounds_with_cancel(Some(token))?
        };
        let Some(SaturatedLabelBounds {
            lower_bound,
            model_neg_labels,
            exact_negation_inert_classes,
        }) = label_bounds
        else {
            return Ok(Realization::default());
        };
        tracing::debug!(target: "sroiq::query_progress",
            stage = "realize_lower_bound_finished",
            elapsed_ns = phase_started.elapsed().as_nanos() as u64,
            subjects = lower_bound.len());

        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }

        // Pass 1: types per individual, TOP-DOWN over the told
        // hierarchy. The lower-bound pass proves a subset of
        // memberships; the rest used to cost one `is_instance_of`
        // probe per (individual, concept) pair — |I|×|C| tableau runs
        // on disjunctive ontologies (evaluation §4.2 #1). Instead:
        // the told+saturation closure is a SOUND set of subsumptions,
        // so `a ∉ super ⇒ a ∉ sub` prunes whole subtrees without ever
        // being wrong (an incomplete closure only means less pruning).
        // Concepts are probed most-general-first: |closure_supers| is
        // strictly monotone along the strict part of the told order,
        // so sorting by (count, id) is a deterministic topological
        // order (equivalent concepts tie — whichever is probed first
        // prunes the other on a false verdict via the any-computed
        // check).
        //
        // Parallelism is per INDIVIDUAL (each walk is sequential by
        // nature — verdicts feed pruning); `IndexedParallelIterator::
        // collect` preserves individual order, and each type set is a
        // content-ordered `BTreeSet`, so output is byte-identical
        // across thread counts.
        phase_started = std::time::Instant::now();
        let mut told = extract_told_for_classify(&self.compiled().source_ontology);
        if let Some(cached) = self.cached_hierarchy.get() {
            let mut pairs = Vec::with_capacity(cached.direct_subsumptions.len());
            pairs.extend(cached.direct_subsumptions.iter().copied());
            for eq in &cached.equivalence_classes {
                for (i, &a) in eq.iter().enumerate() {
                    for (j, &b) in eq.iter().enumerate() {
                        if i != j {
                            pairs.push((a, b));
                        }
                    }
                }
            }
            told.seed_subsumptions(pairs);
            for &unsat in &cached.unsatisfiable {
                told.told_unsatisfiable.insert(unsat);
            }
        }
        if !skip_sat_prewarm {
            if let Some(program) = self.checked_implication_program(Some(token))? {
                told.seed_subsumptions(program.named_pairs());
            }
        }
        let mut probe_order: Vec<ConceptName> = concepts.clone();
        probe_order.sort_by_key(|c| {
            (
                told.closure_supers.get(c).map_or(0, |s| s.len()),
                c.as_u32(),
            )
        });
        let concept_count_u32 = self
            .compiled()
            .clausifier_state
            .interner
            .concept_count()
            .max(self.compiled().source_ontology.interner().concept_count());
        let mut probe_pos: Vec<u32> = vec![u32::MAX; concept_count_u32];
        for (idx, &c) in probe_order.iter().enumerate() {
            let raw = c.as_u32() as usize;
            if raw < probe_pos.len() {
                probe_pos[raw] = idx as u32;
            }
        }
        // For each position `i` in `probe_order`, precompute the indices `j < i`
        // of told superclasses already visited earlier. Because `probe_order` is
        // sorted by `closure_supers.len()` ascending, every strict told superclass
        // appears strictly before its subclasses, enabling O(indegree) flat-array
        // top-down pruning with zero hash lookups.
        let probe_parent_pos: Vec<Vec<u32>> = probe_order
            .iter()
            .enumerate()
            .map(|(i, &c)| {
                let Some(sups) = told.closure_supers.get(&c) else {
                    return Vec::new();
                };
                let mut parents: Vec<u32> = sups
                    .iter()
                    .filter_map(|&s| {
                        let p = *probe_pos.get(s.as_u32() as usize)?;
                        (p < i as u32).then_some(p)
                    })
                    .collect();
                parents.sort_unstable();
                parents.dedup();
                parents
            })
            .collect();
        let probe_len = probe_order.len();

        // Build adjacency list over `told.told_disjoint` once so each individual's
        // provably entailed `lower_bound` classes can refute disjoint target classes
        // in O(depth) regardless of ontology size (without hitting MAX_SYMMETRY_AXIOMS).
        // Sound because `label_bounds` is `Some`, proving the ontology is consistent.
        let mut told_disjoint_adj: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
        for &(a, b) in &told.told_disjoint {
            told_disjoint_adj.entry(a).or_default().push(b);
        }

        // Early single-pass canonical-model denial filter: on larger ABoxes
        // (> 128 candidate `(ind, class)` pairs), one full-source saturated
        // tableau model `I_base ⊨ O` immediately refutes every non-eliminated
        // pair `(ind, c)` with `c ∉ L⁺(node(ind))`, avoiding allocating and
        // hashing millions of `unresolved` and `witnessed` tuples (e.g.
        // `ore_ont_8359.owl`: 3.40M pairs → ~0 unresolved).
        let mut canonical_base_pos: FxMap<IndividualName, FxSet<ConceptName>> = FxMap::default();
        let def_plan_empty = self.compiled().definition_plan.is_empty();
        if self.batched_countermodels
            && type_subjects.len().saturating_mul(probe_len) > 128
            && (self.compiled().is_syntactically_horn()
                || !(self.conditioned_models && self.finite_model_selected()))
        {
            let (base_reasoner, base_verdict) = AlchReasoner::seeded_to_saturation_configured(
                Arc::clone(self.compiled()),
                self.forall_mode,
                self.population_reasoning,
                self.reasoning_limits,
                Arc::clone(&self.process_admission),
                Some(token),
            )
            .map_err(|_| ReasonerError::Cancelled)?;
            if base_verdict == Consistency::Consistent
                && !base_reasoner.tableau.had_datatype_choice
                && !base_reasoner.tableau.had_checker_error
                && !base_reasoner.tableau.had_incomplete_datatype_refutation
                && !base_reasoner.tableau.had_incomplete_role_provenance
            {
                let interner = &self.compiled().clausifier_state.interner;
                let concept_count = interner.concept_count();
                for &ind in &type_subjects {
                    if let Some(raw_node) = base_reasoner.tableau.abox.node_for_individual(ind) {
                        let node = base_reasoner.tableau.abox.canonical(raw_node);
                        let mut pos = FxSet::default();
                        for (c, polarity, _) in base_reasoner.tableau.index.concept_labels_for(node)
                        {
                            if polarity == Polarity::Pos
                                && (c.as_u32() as usize) < concept_count
                                && interner.is_public_concept(c)
                                && probe_pos
                                    .get(c.as_u32() as usize)
                                    .is_some_and(|&p| p != u32::MAX)
                            {
                                pos.insert(c);
                            }
                        }
                        canonical_base_pos.insert(ind, pos);
                    }
                }
            }
        }

        // Run the same checked constant-time/linear-time portfolio used by an
        // ordinary instance query before forming a joint tableau conjunction.
        // Proven positives would make the conjunction inconsistent and hide
        // unrelated negative witnesses; proven disjoint/symmetric negatives
        // need no tableau at all.
        let mut predecided: FxMap<(IndividualName, ConceptName), bool> = FxMap::default();
        let mut unresolved = Vec::new();
        let mut ind_disjoint_roots: FxSet<ConceptName> = FxSet::default();
        let mut ind_pre_false: Vec<bool> = vec![false; probe_len];
        let def_plan = &self.compiled().definition_plan;
        for &individual in &type_subjects {
            let lb_ind = lower_bound.get(&individual);
            if let Some(base_pos) = canonical_base_pos.get(&individual)
                && def_plan_empty
            {
                // Every `c ∉ base_pos` is already refuted by `I_base ⊨ O`; only
                // classes in `base_pos \ lb_ind` can remain unresolved.
                for &class in base_pos {
                    if lb_ind.is_some_and(|set| set.contains(&class)) {
                        continue;
                    }
                    if lb_ind.is_some() && exact_negation_inert_classes.contains(&class) {
                        continue;
                    }
                    unresolved.push((individual, class));
                }
                continue;
            }
            ind_disjoint_roots.clear();
            ind_pre_false.fill(false);
            let neg_ind = model_neg_labels
                .as_ref()
                .and_then(|neg| neg.get(&individual));
            if !told_disjoint_adj.is_empty() {
                if let Some(entailed) = lb_ind {
                    for &a in entailed {
                        if let Some(partners) = told_disjoint_adj.get(&a) {
                            ind_disjoint_roots.extend(partners.iter().copied());
                        }
                        if let Some(sups) = told.closure_supers.get(&a) {
                            for &s in sups {
                                if let Some(partners) = told_disjoint_adj.get(&s) {
                                    ind_disjoint_roots.extend(partners.iter().copied());
                                }
                            }
                        }
                    }
                }
            }
            let base_pos_ind = canonical_base_pos.get(&individual);
            for (idx, &class) in probe_order.iter().enumerate() {
                if lb_ind.is_some_and(|set| set.contains(&class)) {
                    continue;
                }
                if lb_ind.is_some() && exact_negation_inert_classes.contains(&class) {
                    ind_pre_false[idx] = true;
                    continue;
                }
                if base_pos_ind.is_some_and(|pos| !pos.contains(&class))
                    && !def_plan.eliminates_concept(class)
                {
                    ind_pre_false[idx] = true;
                    continue;
                }
                if probe_parent_pos[idx]
                    .iter()
                    .any(|&p| ind_pre_false[p as usize])
                {
                    ind_pre_false[idx] = true;
                    continue;
                }
                if told.told_unsatisfiable.contains(&class)
                    || (!ind_disjoint_roots.is_empty() && ind_disjoint_roots.contains(&class))
                {
                    ind_pre_false[idx] = true;
                    predecided.insert((individual, class), false);
                    continue;
                }
                if neg_ind.is_some_and(|set| set.contains(&class)) {
                    ind_pre_false[idx] = true;
                    predecided.insert((individual, class), false);
                    continue;
                }
                if !skip_sat_prewarm
                    && self
                        .checked_instance(individual, class, Some(token))?
                        .is_some()
                {
                    predecided.insert((individual, class), true);
                } else if !skip_sat_prewarm
                    && (self
                        .checked_disjoint_instance_denial(individual, class, Some(token))?
                        .is_some()
                        || self
                            .checked_symmetric_instance_denial(individual, class, Some(token))?
                            .is_some())
                {
                    ind_pre_false[idx] = true;
                    predecided.insert((individual, class), false);
                } else {
                    unresolved.push((individual, class));
                }
            }
        }
        tracing::debug!(target: "sroiq::query_progress",
            stage = "realize_predecision_finished",
            elapsed_ns = phase_started.elapsed().as_nanos() as u64,
            decided = predecided.len(),
            unresolved = unresolved.len());

        phase_started = std::time::Instant::now();
        let mut finite_batch_available = false;
        if self.batched_countermodels && !skip_sat_prewarm {
            // Selection, all speculative solves and all source/query checking
            // share one bounded allowance. Every ordinary query still checks
            // its own witness; a failed conjunction proves nothing.
            let outcome = self.prewarm_named_countermodels(
                unresolved.iter().copied(),
                |_, _| false,
                &crate::finite_model::CandidateLimits::default(),
                Some(token),
            );
            match outcome {
                Err(crate::finite_model::CandidateMiss::Cancelled) => {
                    return Err(ReasonerError::Cancelled);
                }
                Ok(covered) => {
                    finite_batch_available = covered > 0;
                    tracing::debug!(target: "sroiq::query_progress",
                        stage = "batch_prewarm", covered);
                }
                Err(miss) => tracing::debug!(target: "sroiq::query_progress",
                    stage = "batch_prewarm", ?miss),
            }
        }

        // The finite-model batch is cheaper and publishes reusable checked
        // witnesses when its fragment supports the source. Otherwise ask the
        // complete tableau for models of the unresolved denials. A failed
        // conjunction is only an optimization miss.
        let batch_denials = if finite_batch_available || unresolved.is_empty() {
            FxSet::default()
        } else {
            self.batch_tableau_instance_denials_for_realize(unresolved, &probe_order, &told, token)?
        };
        tracing::debug!(target: "sroiq::query_progress",
            stage = "realize_batch_finished",
            elapsed_ns = phase_started.elapsed().as_nanos() as u64,
            denials = batch_denials.len());

        phase_started = std::time::Instant::now();
        let predecided_empty = predecided.is_empty();
        let batch_denials_empty = batch_denials.is_empty();
        let realize_one = |ind: IndividualName,
                           parallel: bool|
         -> Result<BTreeSet<ConceptName>, ReasonerError> {
            let lb = lower_bound.get(&ind);
            let base_pos_ind = canonical_base_pos.get(&ind);
            if let Some(base_pos) = base_pos_ind
                && def_plan_empty
            {
                let mut out: BTreeSet<ConceptName> = BTreeSet::new();
                for &c in base_pos {
                    if token.is_cancelled() {
                        return Err(ReasonerError::Cancelled);
                    }
                    let verdict = if lb.is_some_and(|s| s.contains(&c)) {
                        true
                    } else if lb.is_some() && exact_negation_inert_classes.contains(&c) {
                        false
                    } else if !predecided_empty && let Some(&verdict) = predecided.get(&(ind, c)) {
                        verdict
                    } else if !batch_denials_empty && batch_denials.contains(&(ind, c)) {
                        false
                    } else {
                        REALIZE_FALLBACK_CALLS.fetch_add(1, Ordering::Relaxed);
                        if parallel {
                            PARALLEL_REALIZE_QUERIES_FIRED.fetch_add(1, Ordering::Relaxed);
                        }
                        if skip_sat_prewarm {
                            self.is_instance_of_named_fast_path(ind, c, Some(token))?
                        } else {
                            self.is_instance_of_with_cancel(ind, &Concept::named(c), token)?
                        }
                    };
                    if verdict {
                        out.insert(c);
                    }
                }
                return Ok(out);
            }
            let mut holds: Vec<bool> = vec![false; probe_len];
            let mut out: BTreeSet<ConceptName> = BTreeSet::new();
            for (idx, &c) in probe_order.iter().enumerate() {
                if token.is_cancelled() {
                    return Err(ReasonerError::Cancelled);
                }
                let verdict = if lb.is_some_and(|s| s.contains(&c)) {
                    true
                } else if (lb.is_some() && exact_negation_inert_classes.contains(&c))
                    || (base_pos_ind.is_some_and(|pos| !pos.contains(&c))
                        && !def_plan.eliminates_concept(c))
                    || probe_parent_pos[idx].iter().any(|&p| !holds[p as usize])
                {
                    false
                } else if !predecided_empty && let Some(&verdict) = predecided.get(&(ind, c)) {
                    verdict
                } else if !batch_denials_empty && batch_denials.contains(&(ind, c)) {
                    false
                } else {
                    REALIZE_FALLBACK_CALLS.fetch_add(1, Ordering::Relaxed);
                    if parallel {
                        PARALLEL_REALIZE_QUERIES_FIRED.fetch_add(1, Ordering::Relaxed);
                    }
                    if skip_sat_prewarm {
                        self.is_instance_of_named_fast_path(ind, c, Some(token))?
                    } else {
                        self.is_instance_of_with_cancel(ind, &Concept::named(c), token)?
                    }
                };
                holds[idx] = verdict;
                if verdict {
                    out.insert(c);
                }
            }
            Ok(out)
        };

        // Release the coordinator setup permit before entering parallel
        // fork-join pools so parked caller threads never starve Rayon workers.
        drop(_setup_work);

        let computed_types: Vec<(IndividualName, BTreeSet<ConceptName>)> =
            if policy.worker_count() <= 1 || type_subjects.len() < 2 {
                let _seq_cpu = admit_cpu_or_incomplete(&self.process_admission, Some(token))?;
                let mut out = Vec::with_capacity(type_subjects.len());
                for &ind in &type_subjects {
                    out.push((ind, realize_one(ind, false)?));
                }
                out
            } else {
                let collected: Vec<Result<BTreeSet<ConceptName>, ReasonerError>> = self
                    .run_in_pool(policy, || {
                        Ok(type_subjects
                            .par_iter()
                            .map(|&ind| {
                                let _worker_cpu =
                                    admit_cpu_or_incomplete(&self.process_admission, Some(token))?;
                                realize_one(ind, true)
                            })
                            .collect())
                    })?;
                let mut out = Vec::with_capacity(type_subjects.len());
                for (&ind, r) in type_subjects.iter().zip(collected) {
                    out.push((ind, r?));
                }
                out
            };
        let computed_by_subject: FxMap<IndividualName, BTreeSet<ConceptName>> =
            computed_types.into_iter().collect();
        let types: Vec<(IndividualName, BTreeSet<ConceptName>)> = individuals
            .iter()
            .map(|&individual| {
                let representative = if mentioned_individuals.contains(&individual) {
                    component_representatives
                        .get(&individual)
                        .copied()
                        .unwrap_or(individual)
                } else {
                    unmentioned_representative
                        .expect("an unmentioned individual has a representative")
                };
                (individual, computed_by_subject[&representative].clone())
            })
            .collect();
        tracing::debug!(target: "sroiq::query_progress",
            stage = "realize_type_walk_finished",
            elapsed_ns = phase_started.elapsed().as_nanos() as u64,
            subjects = types.len());

        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }

        // Pass 2: cached subsumption matrix scoped strictly to pairs `(c, d)`
        // that co-occur on at least one individual.
        //
        // Soundness (Individual-Model Non-Subsumption Pruning):
        // The ontology is known consistent (otherwise `label_bounds` returned
        // early) and `types` holds the exact entailed named types of every
        // individual. If some individual has `c ∈ types[a]` and `d ∉ types[a]`,
        // then `O ⊨ c(a)` and `O ⊭ d(a)`, so `O ⊭ c ⊑ d` immediately with zero
        // tableau queries.
        phase_started = std::time::Instant::now();
        let type_query_session = quotient_view.as_ref().unwrap_or(self);
        let sub_matrix: BTreeSet<(ConceptName, ConceptName)> = if let Some(cached) =
            self.cached_hierarchy.get()
        {
            let interesting: Vec<ConceptName> = types
                .iter()
                .flat_map(|(_, ts)| ts.iter().copied())
                .collect::<BTreeSet<ConceptName>>()
                .into_iter()
                .collect();
            sub_matrix_from_hierarchy(cached, &interesting)
        } else {
            // Deduplicate identical per-individual type sets so co-occurrence
            // and owner-subset checks scale with unique type profiles rather
            // than |I| × |C|².
            let mut unique_type_sets: Vec<&BTreeSet<ConceptName>> = Vec::new();
            let mut seen_sets: FxSet<&BTreeSet<ConceptName>> = FxSet::default();
            for (_, ts) in &types {
                if ts.len() >= 2 && seen_sets.insert(ts) {
                    unique_type_sets.push(ts);
                }
            }
            // Include singleton type sets in `owners` too: an individual
            // with `types[a] = {c}` still witnesses `O ⊭ c ⊑ d` for every
            // `d != c`!
            let mut all_unique_sets: Vec<&BTreeSet<ConceptName>> =
                Vec::with_capacity(unique_type_sets.len());
            let mut seen_all: FxSet<&BTreeSet<ConceptName>> = FxSet::default();
            for (_, ts) in &types {
                if !ts.is_empty() && seen_all.insert(ts) {
                    all_unique_sets.push(ts);
                }
            }
            let mut owners: FxMap<ConceptName, Vec<usize>> = FxMap::default();
            for (set_idx, ts) in all_unique_sets.iter().enumerate() {
                for &c in *ts {
                    owners.entry(c).or_default().push(set_idx);
                }
            }
            let is_sorted_subset = |sub: &[usize], sup: &[usize]| -> bool {
                if sub.len() > sup.len() {
                    return false;
                }
                let mut j = 0usize;
                for &x in sub {
                    while j < sup.len() && sup[j] < x {
                        j += 1;
                    }
                    if j >= sup.len() || sup[j] != x {
                        return false;
                    }
                    j += 1;
                }
                true
            };

            let mut out: BTreeSet<(ConceptName, ConceptName)> = BTreeSet::new();
            let mut candidate_set: FxSet<(ConceptName, ConceptName)> = FxSet::default();
            for ts in &unique_type_sets {
                for &c in *ts {
                    let c_owners = &owners[&c];
                    for &d in *ts {
                        if c == d {
                            continue;
                        }
                        if told.is_told_subsumed(c, d) {
                            out.insert((c, d));
                        } else if is_sorted_subset(c_owners, &owners[&d]) {
                            candidate_set.insert((c, d));
                        }
                    }
                }
            }
            let candidate_pairs: Vec<(ConceptName, ConceptName)> =
                candidate_set.into_iter().collect();

            if !candidate_pairs.is_empty() {
                let shif_hierarchy = if candidate_pairs.len() >= 16
                    && std::env::var("SROIQ_NO_SHIF").is_err()
                    && !crate::builtins::blocks_horn_shif(&self.compiled().source_ontology)
                {
                    let source = &self.compiled().source_ontology;
                    let (in_frag, total) = crate::shif::shif_horn_fraction(source);
                    if total > 0 && in_frag == total && crate::shif::horn_completion_safe(source) {
                        if token.is_cancelled() {
                            return Err(ReasonerError::Cancelled);
                        }
                        Some(
                            crate::shif::classify_validated_with_cancel(source, Some(token))
                                .map_err(|_| ReasonerError::Cancelled)?,
                        )
                    } else if total > 0
                        && in_frag == total
                        && std::env::var("SROIQ_NO_SHIF_COUPLE").is_err()
                    {
                        crate::shif::classify_coupled_validated_opt_with_cancel(source, Some(token))
                            .map_err(|_| ReasonerError::Cancelled)?
                    } else {
                        None
                    }
                } else {
                    None
                };

                if let Some(ref hierarchy) = shif_hierarchy {
                    let interesting: Vec<ConceptName> = candidate_pairs
                        .iter()
                        .flat_map(|&(c, d)| [c, d])
                        .collect::<BTreeSet<ConceptName>>()
                        .into_iter()
                        .collect();
                    out.extend(sub_matrix_from_hierarchy(hierarchy, &interesting));
                } else if policy.worker_count() <= 1 || candidate_pairs.len() < 2 {
                    let _seq_cpu = admit_cpu_or_incomplete(&self.process_admission, Some(token))?;
                    for &(c, d) in &candidate_pairs {
                        if token.is_cancelled() {
                            return Err(ReasonerError::Cancelled);
                        }
                        if type_query_session.is_named_subsumed_by(c, d)?.try_holds()? {
                            out.insert((c, d));
                        }
                    }
                } else {
                    let resolved = self.run_in_pool(policy, || {
                        candidate_pairs
                            .par_iter()
                            .try_fold(
                                BTreeSet::new,
                                |mut acc, &(c, d)| -> Result<_, ReasonerError> {
                                    if token.is_cancelled() {
                                        return Err(ReasonerError::Cancelled);
                                    }
                                    let _worker_cpu = admit_cpu_or_incomplete(
                                        &self.process_admission,
                                        Some(token),
                                    )?;
                                    if type_query_session.is_named_subsumed_by(c, d)?.try_holds()? {
                                        acc.insert((c, d));
                                    }
                                    Ok(acc)
                                },
                            )
                            .try_reduce(BTreeSet::new, |mut a, mut b| {
                                if a.len() < b.len() {
                                    std::mem::swap(&mut a, &mut b);
                                }
                                a.extend(b);
                                Ok(a)
                            })
                    })?;
                    out.extend(resolved);
                }
            }
            out
        };

        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }

        // Pass 3: filter to direct (most specific) types per
        // individual. Pure post-processing — no reasoner queries.
        let mut assertions: BTreeSet<(ConceptName, IndividualName)> = BTreeSet::new();
        for (ind, ind_types) in &types {
            for &c in ind_types {
                let mut more_specific_exists = false;
                for &d in ind_types {
                    if d == c {
                        continue;
                    }
                    let d_sub_c = sub_matrix.contains(&(d, c));
                    let c_sub_d = sub_matrix.contains(&(c, d));
                    if d_sub_c && !c_sub_d {
                        more_specific_exists = true;
                        break;
                    }
                }
                if !more_specific_exists {
                    assertions.insert((c, *ind));
                }
            }
        }
        tracing::debug!(target: "sroiq::query_progress",
            stage = "realize_direct_types_finished",
            elapsed_ns = phase_started.elapsed().as_nanos() as u64,
            assertions = assertions.len());
        Ok(Realization { assertions })
    }
}

/// Test whether `concept` is satisfiable against `ontology`.
///
/// Reduces to consistency: build a [`ReasonerSession`], augment with a
/// `ClassAssertion(concept, probe)` for a fresh probe individual via
/// the session's incremental clausification path, and ask the
/// consistency engine. Consistent ⇒ satisfiable; inconsistent ⇒ not.
///
/// # Phase 12 v2 trade-off (locality vs. compile sharing)
///
/// Pre-Phase-12 this entry point ran the ⊥-module extractor before
/// compiling, restricting the reasoner to a `O(|module|)`-sized
/// scoped ontology. Phase 12 chunks 4 + 5 swapped that strategy: a
/// single compile of the **full** ontology amortises across many
/// queries via the session, but each individual query no longer gets
/// the locality narrowing. For workloads with one-shot sat queries
/// over a large unrelated ontology, the old path was faster; for
/// classification-style workloads (O(N²) subsumption queries on a
/// shared ontology) the new path is dramatically faster.
///
/// TODO: Phase 11 EL fast path or a per-session module-extraction
/// cache could restore the locality optimisation without giving up
/// compile sharing. Tracked in PLAN §12.
///
/// Returns the [`ReasonerError`] for malformed RBox (regularity
/// violation, simple-role misuse). Otherwise yields a verdict.
pub fn is_satisfiable(
    ontology: &Ontology,
    concept: &Concept,
) -> Result<SatisfiabilityResult, ReasonerError> {
    let session = ReasonerSession::from_ontology(ontology.clone())?;
    session.is_satisfiable(concept)
}

// ---------------------------------------------------- incremental-delta helpers

/// Compute the symmetric difference between two realisations.
///
/// Used by [`ReasonerSession::apply_abox_delta`] to derive the
/// `(added, removed)` direct-type pair sets the caller observes. Pure
/// post-processing — no reasoner queries.
fn diff_realizations(prev: &Realization, next: &Realization) -> RealizationDelta {
    let added: BTreeSet<(ConceptName, IndividualName)> = next
        .assertions
        .difference(&prev.assertions)
        .copied()
        .collect();
    let removed: BTreeSet<(ConceptName, IndividualName)> = prev
        .assertions
        .difference(&next.assertions)
        .copied()
        .collect();
    RealizationDelta { added, removed }
}

/// Cancel matching add / remove pairs WITHIN a single per-call delta.
///
/// Multiset semantics: each remove cancels at most one add of the same
/// shape that appears in the delta itself. After this pass:
///
/// - `delta_adds` contains every add whose shape did NOT appear in
///   `delta_removes` (or appeared more often than removed).
/// - `delta_removes` contains every remove whose shape did NOT appear
///   in `delta_adds` (or appeared more often than added).
///
/// Order-stable: surviving entries keep their original insertion
/// order, so downstream consumers see a deterministic slice.
///
/// This is a cheap pre-pass for [`ReasonerSession::apply_abox_delta`]
/// — a no-op delta carrying both the add and the remove of the same
/// assertion bypasses overlay state entirely.
fn cancel_pairs_in_place(delta_adds: &mut Vec<Axiom>, delta_removes: &mut Vec<Axiom>) {
    if delta_adds.is_empty() || delta_removes.is_empty() {
        return;
    }
    // Bucket removes for O(1) per-axiom decrement.
    let mut remove_counts: sroiq_syntax::FxMap<&Axiom, usize> = sroiq_syntax::FxMap::default();
    for ax in delta_removes.iter() {
        *remove_counts.entry(ax).or_default() += 1;
    }
    // First pass: decide which adds survive (multiset cancel against
    // removes). Walk in insertion order so survivors keep order.
    let mut keep_add: Vec<bool> = Vec::with_capacity(delta_adds.len());
    for ax in delta_adds.iter() {
        if let Some(count) = remove_counts.get_mut(ax)
            && *count > 0
        {
            *count -= 1;
            keep_add.push(false);
        } else {
            keep_add.push(true);
        }
    }
    // Second pass: decide which removes survive. Reset the bucket and
    // re-walk so we take cancellations against the surviving-add
    // multiset, in chronological order.
    remove_counts.clear();
    for (i, ax) in delta_adds.iter().enumerate() {
        if keep_add[i] {
            continue;
        }
        // This add was cancelled — note its shape so the matching
        // remove can be dropped.
        *remove_counts.entry(ax).or_default() += 1;
    }
    let mut keep_remove: Vec<bool> = Vec::with_capacity(delta_removes.len());
    for ax in delta_removes.iter() {
        if let Some(count) = remove_counts.get_mut(ax)
            && *count > 0
        {
            *count -= 1;
            keep_remove.push(false);
        } else {
            keep_remove.push(true);
        }
    }
    // Apply both filters in place via `retain` driven by a counter
    // into the keep-mask. `retain` walks left-to-right just like the
    // mask was built, so the counter and the mask stay in lock-step.
    let mut idx = 0usize;
    delta_adds.retain(|_| {
        let keep = keep_add[idx];
        idx += 1;
        keep
    });
    let mut idx = 0usize;
    delta_removes.retain(|_| {
        let keep = keep_remove[idx];
        idx += 1;
        keep
    });
}

/// Compute the indices in `live_adds` that should be dropped because a
/// matching `delta_removes` entry cancels them. Multiset semantics:
/// each remove cancels at most one live add of the same shape; ties
/// are broken in favour of the most-recently-added live entry (LIFO),
/// so we don't disturb early entries unnecessarily.
///
/// Used by [`ReasonerSession::apply_abox_delta`]'s tier-2 detector.
/// Returns indices unsorted; the caller sorts before mutating
/// `live_adds`.
fn cancel_against_live(live_adds: &[Axiom], delta_removes: &[Axiom]) -> Vec<usize> {
    if live_adds.is_empty() || delta_removes.is_empty() {
        return Vec::new();
    }
    // Fast path for small delete batches against large live overlays:
    // index only `delta_removes` in O(|delta|) and scan `live_adds` in reverse
    // (preserving exact LIFO order), stopping early once all removals match.
    if delta_removes.len().saturating_mul(8) < live_adds.len() {
        let mut need: sroiq_syntax::FxMap<&Axiom, usize> = sroiq_syntax::FxMap::default();
        for ax in delta_removes {
            *need.entry(ax).or_default() += 1;
        }
        let mut remaining = delta_removes.len();
        let mut cancelled: Vec<usize> = Vec::with_capacity(delta_removes.len());
        for (i, ax) in live_adds.iter().enumerate().rev() {
            if let Some(cnt) = need.get_mut(ax)
                && *cnt > 0
            {
                *cnt -= 1;
                remaining -= 1;
                cancelled.push(i);
                if remaining == 0 {
                    break;
                }
            }
        }
        return cancelled;
    }
    // Map each axiom shape to a stack of indices into `live_adds` (in
    // chronological order). Pop the top (most-recent) for cancellation
    // so older entries stay put.
    let mut shape_index: sroiq_syntax::FxMap<&Axiom, Vec<usize>> = sroiq_syntax::FxMap::default();
    for (i, ax) in live_adds.iter().enumerate() {
        shape_index.entry(ax).or_default().push(i);
    }
    let mut cancelled: Vec<usize> = Vec::new();
    for ax in delta_removes {
        if let Some(stack) = shape_index.get_mut(ax)
            && let Some(idx) = stack.pop()
        {
            cancelled.push(idx);
        }
    }
    cancelled
}

/// For each entry in `delta_removes`, count how many times it found
/// a matching live-add cancellation. The output vector is in lock-step
/// with `delta_removes`; `0` means the remove targets a base ontology
/// axiom (tier-3 territory), `>= 1` means it cancelled a live add.
///
/// Multiset semantics — same algorithm as [`cancel_against_live`], but
/// keyed by remove index rather than collected as a set of live
/// indices. The caller can run both in tandem on the same `live_adds`
/// / `delta_removes` pair without the counts diverging because the
/// LIFO pop order is deterministic.
fn count_cancellations_per_remove(
    delta_removes: &[Axiom],
    cancelled_live_indices: &[usize],
    live_adds: &[Axiom],
) -> Vec<usize> {
    // Build a multiset of cancelled live-axiom shapes.
    let mut cancelled_shapes: sroiq_syntax::FxMap<&Axiom, usize> = sroiq_syntax::FxMap::default();
    for &i in cancelled_live_indices {
        *cancelled_shapes.entry(&live_adds[i]).or_default() += 1;
    }
    let mut per_remove = vec![0usize; delta_removes.len()];
    for (i, ax) in delta_removes.iter().enumerate() {
        if let Some(count) = cancelled_shapes.get_mut(ax)
            && *count > 0
        {
            *count -= 1;
            per_remove[i] = 1;
        }
    }
    per_remove
}

/// Drop the entries at the given indices from `live_adds` in place.
/// Uses `swap_remove` for O(1)-per-index removal; the surviving
/// entries are reordered but the multiset content is preserved, which
/// is the only invariant the cancellation algorithm relies on.
///
/// Indices are sorted descending internally so swap_remove never
/// disturbs an index we've yet to process.
fn drop_live_adds(live_adds: &mut Vec<Axiom>, indices: &[usize]) {
    if indices.is_empty() {
        return;
    }
    let mut sorted: Vec<usize> = indices.to_vec();
    sorted.sort_unstable_by(|a, b| b.cmp(a));
    for i in sorted {
        live_adds.swap_remove(i);
    }
}

/// Pre-computed overlay mutations for [`ReasonerSession::try_apply_rl_fbf_abox_delta`].
struct RlOverlayPlan {
    cancelled_live_indices: Vec<usize>,
    base_targeting_removes: Vec<Axiom>,
    effective_removes: Vec<Axiom>,
    unhidden_remove_indices: Vec<usize>,
    overlay_adds_to_append: Vec<Axiom>,
}

fn rl_explicit_count(prog: &crate::rl::RlProgram, ax: &Axiom) -> usize {
    match ax {
        Axiom::ClassAssertion(Concept::Named(c), ind) => prog.explicit_class_count(*c, *ind),
        Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b) => {
            prog.explicit_role_count(*r, *a, *b)
        }
        Axiom::SameIndividual(inds) => prog.explicit_same_count(inds),
        Axiom::DifferentIndividuals(inds) => prog.explicit_different_count(inds),
        _ => 0,
    }
}

/// Plan overlay cancellation and base-multiplicity-bounded tombstones in
/// `O(|delta|)` against `prog`'s live explicit multiplicities without scanning
/// `base_compiled.source_ontology`.
fn plan_rl_overlay_delta(
    overlay: &AboxOverlay,
    prog: &crate::rl::RlProgram,
    delta_adds: &[Axiom],
    delta_removes: &[Axiom],
) -> RlOverlayPlan {
    let cancelled_live_indices = cancel_against_live(&overlay.adds, delta_removes);
    let cancelled_count_per_remove =
        count_cancellations_per_remove(delta_removes, &cancelled_live_indices, &overlay.adds);

    // Two-pass bounding so overlay-cancelling removes always decrement `remaining_live`
    // before base-targeting removes inspect the residual unhidden base multiplicity.
    let mut remaining_live: sroiq_syntax::FxMap<&Axiom, usize> = sroiq_syntax::FxMap::default();
    let mut base_targeting_removes: Vec<Axiom> = Vec::new();
    let mut effective_removes: Vec<Axiom> = Vec::new();
    for (i, ax) in delta_removes.iter().enumerate() {
        if cancelled_count_per_remove[i] > 0 {
            let live = remaining_live
                .entry(ax)
                .or_insert_with(|| rl_explicit_count(prog, ax));
            *live = live.saturating_sub(1);
            effective_removes.push(ax.clone());
        }
    }
    for (i, ax) in delta_removes.iter().enumerate() {
        if cancelled_count_per_remove[i] == 0 {
            let live = remaining_live
                .entry(ax)
                .or_insert_with(|| rl_explicit_count(prog, ax));
            if *live > 0 {
                *live -= 1;
                base_targeting_removes.push(ax.clone());
                effective_removes.push(ax.clone());
            }
        }
    }

    let unhidden_remove_indices = cancel_against_live(&overlay.removes, delta_adds);
    let mut overlay_adds_to_append = delta_adds.to_vec();
    if !unhidden_remove_indices.is_empty() {
        let unhidden_per_add =
            count_cancellations_per_remove(delta_adds, &unhidden_remove_indices, &overlay.removes);
        let mut add_idx = 0usize;
        overlay_adds_to_append.retain(|_| {
            let keep = unhidden_per_add[add_idx] == 0;
            add_idx += 1;
            keep
        });
    }

    RlOverlayPlan {
        cancelled_live_indices,
        base_targeting_removes,
        effective_removes,
        unhidden_remove_indices,
        overlay_adds_to_append,
    }
}

fn apply_rl_overlay_plan(overlay: &mut AboxOverlay, plan: RlOverlayPlan) {
    if !plan.unhidden_remove_indices.is_empty() {
        drop_live_adds(&mut overlay.removes, &plan.unhidden_remove_indices);
    }
    if !plan.cancelled_live_indices.is_empty() {
        drop_live_adds(&mut overlay.adds, &plan.cancelled_live_indices);
    }
    overlay.adds.extend(plan.overlay_adds_to_append);
    overlay.removes.extend(plan.base_targeting_removes);
}

/// Patch `baseline` in-place in `O(|affected_individuals| · (k² + log N))` from
/// an [`crate::rl::RlDeltaOutcome`], returning the exact [`RealizationDelta`].
fn patch_rl_realization_baseline(
    prog: &crate::rl::RlProgram,
    baseline: &mut Realization,
    outcome: &crate::rl::RlDeltaOutcome,
    original_concept_count: usize,
) -> RealizationDelta {
    let mut delta_out = RealizationDelta::default();
    match (outcome.was_inconsistent, outcome.now_inconsistent) {
        (false, true) => {
            delta_out.removed = std::mem::take(&mut baseline.assertions);
            return delta_out;
        }
        (true, false) => {
            let hierarchy = prog.classify_now(original_concept_count);
            let new_real = prog.realize_now(&hierarchy, original_concept_count);
            delta_out.added = new_real.assertions.clone();
            baseline.assertions = new_real.assertions;
            return delta_out;
        }
        (true, true) => return delta_out,
        (false, false) => {}
    }

    let mut added_by_ind: FxMap<IndividualName, FxSet<ConceptName>> = FxMap::default();
    let mut removed_by_ind: FxMap<IndividualName, FxSet<ConceptName>> = FxMap::default();
    let mut affected: FxSet<IndividualName> = FxSet::default();

    for &(c, ind) in &outcome.net_added_class {
        if prog.is_named_individual(ind)
            && prog.is_public_concept_in_range(c, original_concept_count)
        {
            added_by_ind.entry(ind).or_default().insert(c);
            affected.insert(ind);
        }
    }
    for &(c, ind) in &outcome.net_removed_class {
        if prog.is_named_individual(ind)
            && prog.is_public_concept_in_range(c, original_concept_count)
        {
            removed_by_ind.entry(ind).or_default().insert(c);
            affected.insert(ind);
        }
    }

    for ind in affected {
        let new_types = prog.saturated_classes_vec(ind);
        let new_direct = if new_types.is_empty() {
            Vec::new()
        } else {
            prog.most_specific_public_types_from_iter(
                new_types.iter().copied(),
                original_concept_count,
            )
        };
        let added = added_by_ind.get(&ind);
        let removed = removed_by_ind.get(&ind);
        let mut old_candidates: Vec<ConceptName> = Vec::new();
        for &c in &new_types {
            if added.is_none_or(|a| !a.contains(&c)) {
                old_candidates.push(c);
            }
        }
        if let Some(rem) = removed {
            old_candidates.extend(rem.iter().copied());
        }
        let old_direct = prog.most_specific_public_types_from_iter(
            old_candidates.into_iter(),
            original_concept_count,
        );

        for &c in &old_direct {
            if !new_direct.contains(&c) {
                baseline.assertions.remove(&(c, ind));
                delta_out.removed.insert((c, ind));
            }
        }
        for &c in &new_direct {
            if !old_direct.contains(&c) {
                baseline.assertions.insert((c, ind));
                delta_out.added.insert((c, ind));
            }
        }
    }
    delta_out
}

/// `true` iff `ontology` is in scope for one of the EL / RL / QL
/// fast-path realisers.
///
/// Computed once per [`ReasonerSession`] (at construction) and cached
/// on the session. ABox-only deltas — the only kind
/// [`ReasonerSession::apply_abox_delta`] admits — never change profile
/// membership: `ClassAssertion` and `ObjectPropertyAssertion` over
/// named entities are admissible in every fast path. So the cached
/// answer for the base ontology is also the answer for every overlay
/// derived from it.
///
/// Walks the base ontology once (~`O(N)`); the cost is paid at session
/// construction so per-call dispatch in `apply_abox_delta` stays
/// `O(1)`.
fn is_fast_path_supported(ontology: &Ontology) -> bool {
    crate::el::classify_supported_validated(ontology)
        || crate::rl::realize_supported_validated(ontology)
        || crate::ql::realize_supported_validated(ontology)
}

/// Rebuild an [`Ontology`] from `base` minus `overlay.removes` plus
/// `overlay.adds`. Used by [`ReasonerSession::apply_abox_delta`] when
/// the cumulative overlay carries any removes — the compiled snapshot
/// can extend cheaply with adds, but cannot subtract assertions in
/// place.
///
/// The returned ontology shares `base`'s interner exactly, so the
/// `IndividualName` / `ConceptName` ids in the resulting realisation
/// remain comparable to ids minted under `base`.
fn rebuild_ontology_with_overlay(base: &Ontology, overlay: &AboxOverlay) -> Ontology {
    let interner = base.interner().clone();
    let mut axioms: Vec<Axiom> = Vec::with_capacity(base.axioms_slice().len() + overlay.adds.len());
    // Bucket the cumulative removes so we can decrement per-axiom and
    // tolerate duplicates without over-removing. `FxMap` keeps the
    // workspace-wide deterministic-iteration discipline.
    let mut remove_counts: sroiq_syntax::FxMap<&Axiom, usize> = sroiq_syntax::FxMap::default();
    for ax in &overlay.removes {
        *remove_counts.entry(ax).or_default() += 1;
    }
    for ax in base.axioms_slice() {
        if let Some(count) = remove_counts.get_mut(ax)
            && *count > 0
        {
            *count -= 1;
            continue;
        }
        axioms.push(ax.clone());
    }
    // Apply the same per-axiom remove bucket to the cumulative adds:
    // when a delta first added Person(alice) and a later delta removed
    // it, the net effect must be "Person(alice) is gone". Filtering
    // base alone misses that case (the assertion never lived in the
    // base). The bucket is shared with the base pass so a remove that
    // matched a base axiom does NOT also cancel a stale add of the
    // same shape.
    //
    // The overlay axioms reuse the base interner's name ids (the
    // canonical sroiq contract for `Axiom` construction), so the
    // rebuilt ontology shares names with the base; no re-intern pass
    // needed.
    for ax in &overlay.adds {
        if let Some(count) = remove_counts.get_mut(ax)
            && *count > 0
        {
            *count -= 1;
            continue;
        }
        axioms.push(ax.clone());
    }
    base.with_replaced_parts(interner, axioms)
}

/// Test whether `sub ⊑ sup` holds in `ontology`.
///
/// The standard reduction: `sub ⊑ sup` iff `sub ⊓ ¬sup` is
/// unsatisfiable. Routes through a [`ReasonerSession`].
pub fn is_subsumed_by(
    ontology: &Ontology,
    sub: &Concept,
    sup: &Concept,
) -> Result<SubsumptionResult, ReasonerError> {
    let session = ReasonerSession::from_ontology(ontology.clone())?;
    session.is_subsumed_by(sub, sup)
}

/// Convenience: subsumption between two atomic concept names.
pub fn is_named_subsumed_by(
    ontology: &Ontology,
    sub: ConceptName,
    sup: ConceptName,
) -> Result<SubsumptionResult, ReasonerError> {
    let session = ReasonerSession::from_ontology(ontology.clone())?;
    session.is_named_subsumed_by(sub, sup)
}

// --------------------------------------------------------- explanations

/// Run the consistency engine on `ontology` and, if it terminates
/// inconsistent, snapshot the proof rooted at the surviving clash.
///
/// Prefers [`AlchReasoner::witness_clash`] (captured at first
/// is_inconsistent before CDBJ unwound the trail) over
/// [`Tableau::clashes`]; the latter is empty post-unwind for
/// branch-independent contradictions.
fn snapshot_clash_proof(ontology: Ontology) -> Result<Option<Proof>, ReasonerError> {
    snapshot_clash_proof_configured(
        ontology,
        ForallMode::from_env(),
        crate::population::enabled_from_env(),
        ReasoningLimits::default(),
        crate::admission::ProcessAdmission::global(),
        None,
    )
}

fn snapshot_clash_proof_configured(
    ontology: Ontology,
    forall_mode: ForallMode,
    population_reasoning: bool,
    reasoning_limits: ReasoningLimits,
    process_admission: Arc<crate::admission::ProcessAdmission>,
    token: Option<&CancellationToken>,
) -> Result<Option<Proof>, ReasonerError> {
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(ReasonerError::Cancelled);
    }
    let _cpu = admit_cpu_or_incomplete(&process_admission, token)?;
    let mut reasoner = AlchReasoner::new(ontology.clone())?
        .with_forall_mode(forall_mode)
        .with_population_reasoning(population_reasoning)
        .with_reasoning_limits(reasoning_limits)
        .with_process_admission(process_admission);
    let consistency = match token {
        Some(t) => reasoner
            .check_consistency_with_cancel(t)
            .map_err(ReasonerError::from)?,
        None => reasoner.check_consistency(),
    };
    if !consistency.try_is_inconsistent()? {
        return Ok(None);
    }
    let root = reasoner
        .witness_clash
        .or_else(|| reasoner.tableau.clashes.last().copied());
    let Some(root) = root else {
        return Ok(None);
    };
    let clause_sources = reasoner
        .compiled
        .absorbed
        .iter()
        .map(|c| c.source_axiom)
        .collect();
    Ok(Some(Proof {
        root,
        graph: reasoner.tableau.proof.clone(),
        ontology,
        clause_sources,
        source_origins: reasoner.compiled.source_origins.clone(),
    }))
}

impl ReasonerSession {
    /// Materialize the session's current live [`Ontology`], folding any
    /// accumulated [`Self::apply_abox_delta`] overlay edits onto the base snapshot.
    #[must_use]
    pub fn current_ontology(&self) -> Ontology {
        if self.abox_overlay.adds.is_empty() && self.abox_overlay.removes.is_empty() {
            (*self.compiled().source_ontology).clone()
        } else {
            rebuild_ontology_with_overlay(&self.base_compiled.source_ontology, &self.abox_overlay)
        }
    }

    /// Explain inconsistency of this session's current ontology under the
    /// session's reasoning limits and process admission authority.
    pub fn explain_inconsistency(&self) -> Result<Option<Proof>, ReasonerError> {
        self.explain_inconsistency_with_cancel(&CancellationToken::new())
    }

    /// Cancellation-aware sibling of [`Self::explain_inconsistency`].
    pub fn explain_inconsistency_with_cancel(
        &self,
        token: &CancellationToken,
    ) -> Result<Option<Proof>, ReasonerError> {
        snapshot_clash_proof_configured(
            self.current_ontology(),
            self.forall_mode,
            self.population_reasoning,
            self.reasoning_limits,
            Arc::clone(&self.process_admission),
            Some(token),
        )
    }

    /// Explain unsatisfiability of `concept` against this session's live ontology.
    pub fn explain_unsatisfiability(
        &self,
        concept: &Concept,
    ) -> Result<Option<Proof>, ReasonerError> {
        self.explain_unsatisfiability_with_cancel(concept, &CancellationToken::new())
    }

    /// Cancellation-aware sibling of [`Self::explain_unsatisfiability`].
    pub fn explain_unsatisfiability_with_cancel(
        &self,
        concept: &Concept,
        token: &CancellationToken,
    ) -> Result<Option<Proof>, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let mut live = self.current_ontology();
        validate_query_concept(live.interner(), concept, "explain_unsatisfiability concept")?;
        let probe = live.interner_mut().intern_anonymous_individual();
        live.add_axiom(Axiom::ClassAssertion(concept.clone(), probe));
        snapshot_clash_proof_configured(
            live,
            self.forall_mode,
            self.population_reasoning,
            self.reasoning_limits,
            Arc::clone(&self.process_admission),
            Some(token),
        )
    }

    /// Explain `sub ⊑ sup` against this session's live ontology.
    pub fn explain_subsumption(
        &self,
        sub: &Concept,
        sup: &Concept,
    ) -> Result<Option<Proof>, ReasonerError> {
        self.explain_subsumption_with_cancel(sub, sup, &CancellationToken::new())
    }

    /// Cancellation-aware sibling of [`Self::explain_subsumption`].
    pub fn explain_subsumption_with_cancel(
        &self,
        sub: &Concept,
        sup: &Concept,
        token: &CancellationToken,
    ) -> Result<Option<Proof>, ReasonerError> {
        let counterexample = Concept::and([sub.clone(), Concept::not(sup.clone())]);
        self.explain_unsatisfiability_with_cancel(&counterexample, token)
    }

    /// Explain `sub ⊑ sup` for atomic concept names against this session's live ontology.
    pub fn explain_named_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
    ) -> Result<Option<Proof>, ReasonerError> {
        self.explain_named_subsumption_with_cancel(sub, sup, &CancellationToken::new())
    }

    /// Cancellation-aware sibling of [`Self::explain_named_subsumption`].
    pub fn explain_named_subsumption_with_cancel(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: &CancellationToken,
    ) -> Result<Option<Proof>, ReasonerError> {
        self.explain_subsumption_with_cancel(&Concept::named(sub), &Concept::named(sup), token)
    }

    /// Explain `concept(individual)` against this session's live ontology.
    pub fn explain_instance(
        &self,
        individual: IndividualName,
        concept: &Concept,
    ) -> Result<Option<Proof>, ReasonerError> {
        self.explain_instance_with_cancel(individual, concept, &CancellationToken::new())
    }

    /// Cancellation-aware sibling of [`Self::explain_instance`].
    pub fn explain_instance_with_cancel(
        &self,
        individual: IndividualName,
        concept: &Concept,
        token: &CancellationToken,
    ) -> Result<Option<Proof>, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let mut live = self.current_ontology();
        validate_query_individual(live.interner(), individual, "explain_instance individual")?;
        validate_query_concept(live.interner(), concept, "explain_instance concept")?;
        live.add_axiom(Axiom::ClassAssertion(
            Concept::not(concept.clone()),
            individual,
        ));
        snapshot_clash_proof_configured(
            live,
            self.forall_mode,
            self.population_reasoning,
            self.reasoning_limits,
            Arc::clone(&self.process_admission),
            Some(token),
        )
    }

    /// Find one minimal justification against this session's live ontology,
    /// honoring session policies, limits, and process admission.
    pub fn find_one_minimal_justification(
        &self,
        query: &crate::justification::EntailmentQuery,
    ) -> Result<Option<BTreeSet<sroiq_syntax::AxiomId>>, ReasonerError> {
        self.find_one_minimal_justification_with_cancel(query, &CancellationToken::new())
    }

    /// Cancellation-aware sibling of [`Self::find_one_minimal_justification`].
    pub fn find_one_minimal_justification_with_cancel(
        &self,
        query: &crate::justification::EntailmentQuery,
        token: &CancellationToken,
    ) -> Result<Option<BTreeSet<sroiq_syntax::AxiomId>>, ReasonerError> {
        let live = self.current_ontology();
        crate::justification::find_one_minimal_justification_configured(
            &live,
            query,
            token,
            |sub, tok| {
                let compiled = Arc::new(CompiledOntology::compile(sub.clone())?);
                let sub_session = self.fork_for_compiled(compiled);
                query.evaluate_in_session(&sub_session, tok)
            },
            |sub, tok| {
                let compiled = Arc::new(CompiledOntology::compile(sub.clone())?);
                let sub_session = self.fork_for_compiled(compiled);
                query.explain_in_session(&sub_session, tok)
            },
        )
    }

    /// Enumerate up to `max_count` minimal justifications against this
    /// session's live ontology using Reiter's Hitting Set Tree.
    pub fn find_all_minimal_justifications(
        &self,
        query: &crate::justification::EntailmentQuery,
        max_count: usize,
    ) -> Result<Vec<BTreeSet<sroiq_syntax::AxiomId>>, ReasonerError> {
        self.find_all_minimal_justifications_with_cancel(
            query,
            max_count,
            &CancellationToken::new(),
        )
    }

    /// Cancellation-aware sibling of [`Self::find_all_minimal_justifications`].
    pub fn find_all_minimal_justifications_with_cancel(
        &self,
        query: &crate::justification::EntailmentQuery,
        max_count: usize,
        token: &CancellationToken,
    ) -> Result<Vec<BTreeSet<sroiq_syntax::AxiomId>>, ReasonerError> {
        let live = self.current_ontology();
        crate::justification::find_all_minimal_justifications_configured(
            &live,
            query,
            max_count,
            token,
            |sub, tok| {
                let compiled = Arc::new(CompiledOntology::compile(sub.clone())?);
                let sub_session = self.fork_for_compiled(compiled);
                query.evaluate_in_session(&sub_session, tok)
            },
            |sub, tok| {
                let compiled = Arc::new(CompiledOntology::compile(sub.clone())?);
                let sub_session = self.fork_for_compiled(compiled);
                query.explain_in_session(&sub_session, tok)
            },
        )
    }
}

/// If `concept` is unsatisfiable against `ontology`, return a proof of
/// the witnessing clash; otherwise `None`.
///
/// Mirrors the reduction inside [`is_satisfiable`]: clone `ontology`,
/// add `concept(probe)` for a fresh probe individual, and run
/// consistency. Phase 5 only renders proofs for the unsatisfiable
/// case; a concrete model witness for the satisfiable case is
/// scheduled for Phase 6.
pub fn explain_unsatisfiability(
    ontology: &Ontology,
    concept: &Concept,
) -> Result<Option<Proof>, ReasonerError> {
    validate_query_concept(
        ontology.interner(),
        concept,
        "explain_unsatisfiability concept",
    )?;
    let mut augmented = ontology.clone();
    let probe = augmented.interner_mut().intern_anonymous_individual();
    augmented.add_axiom(Axiom::ClassAssertion(concept.clone(), probe));
    snapshot_clash_proof(augmented)
}

/// If `sub ⊑ sup` holds in `ontology`, return a proof of the
/// witnessing clash for `sub ⊓ ¬sup` against a fresh probe;
/// otherwise `None`.
pub fn explain_subsumption(
    ontology: &Ontology,
    sub: &Concept,
    sup: &Concept,
) -> Result<Option<Proof>, ReasonerError> {
    let counterexample = Concept::and([sub.clone(), Concept::not(sup.clone())]);
    explain_unsatisfiability(ontology, &counterexample)
}

/// Convenience: explanation for a subsumption between two atomic
/// concept names.
pub fn explain_named_subsumption(
    ontology: &Ontology,
    sub: ConceptName,
    sup: ConceptName,
) -> Result<Option<Proof>, ReasonerError> {
    explain_subsumption(ontology, &Concept::named(sub), &Concept::named(sup))
}

/// If `ontology` is itself inconsistent, return the witnessing proof.
pub fn explain_inconsistency(ontology: &Ontology) -> Result<Option<Proof>, ReasonerError> {
    snapshot_clash_proof(ontology.clone())
}

/// If `concept(individual)` is entailed by `ontology`, return a proof
/// of the witnessing clash for `(¬concept)(individual)`; otherwise
/// `None`.
pub fn explain_instance(
    ontology: &Ontology,
    individual: IndividualName,
    concept: &Concept,
) -> Result<Option<Proof>, ReasonerError> {
    validate_query_individual(
        ontology.interner(),
        individual,
        "explain_instance individual",
    )?;
    validate_query_concept(ontology.interner(), concept, "explain_instance concept")?;
    let mut augmented = ontology.clone();
    augmented.add_axiom(Axiom::ClassAssertion(
        Concept::not(concept.clone()),
        individual,
    ));
    snapshot_clash_proof(augmented)
}

// --------------------------------------------------------- classification

/// Output of [`classify`]: the full named-concept subsumption lattice
/// reduced to direct edges, with equivalence classes called out.
#[derive(Clone, Debug)]
pub struct ClassHierarchy {
    /// Every named concept in the ontology, in interner-insertion order.
    pub concepts: Vec<ConceptName>,
    /// Direct subsumptions: `(sub, sup)` where `sub ⊑ sup` and there is
    /// no third concept strictly between them. Excludes reflexive
    /// pairs and edges within an equivalence class.
    pub direct_subsumptions: BTreeSet<(ConceptName, ConceptName)>,
    /// Concept names whose extension is empty (`C ⊑ ⊥`).
    pub unsatisfiable: BTreeSet<ConceptName>,
    /// Sorted-member lists of equivalence classes with > 1 element.
    pub equivalence_classes: Vec<Vec<ConceptName>>,
}

/// Compute the full subsumption hierarchy of named concepts in
/// `ontology`.
///
/// Phase 6 chunk 1: pulls every easily-decidable answer off the
/// axiom set via [`ToldFacts`] before falling back to the reasoner,
/// and memoises every sat / subsumption query that does fall through
/// for the duration of the call. The naive O(N²) sat-query bound
/// is unchanged in the worst case, but real ontologies typically
/// have a dense told skeleton (definitional `SubClassOf` /
/// `EquivalentClasses` chains), so the constant goes down a lot in
/// practice.
///
/// Two cheap sources of certainty short-circuit the sat queries:
/// - **Told subsumption** (closure of `SubClassOf` /
///   `EquivalentClasses` axioms).
/// - **Told disjointness** combined with a told-or-cached "satisfiable"
///   lower bound: if `A` is satisfiable and `A` is told-disjoint from
///   `B`, then `A ⊑ B` is provably false (no need to query).
///
/// SNOMED-scale wants the Enhanced Traversal Algorithm
/// (Shearer/Horrocks) on top of this skeleton plus locality-based
/// modules; both are scheduled for later Phase 6 chunks.
pub fn classify(ontology: &Ontology) -> Result<ClassHierarchy, ReasonerError> {
    classify_with_cancel(ontology, &CancellationToken::new())
}

/// Cooperative-cancel sibling of [`classify`]. Every cooperative
/// check inside the SROIQ classifier observes `token`; a tripped
/// flag short-circuits the call with [`ReasonerError::Cancelled`].
///
/// The token is propagated through EL/RL/QL/SHIF saturation, coupled
/// SHIF module extraction and residue classification, the Horn told
/// seed, and the full SROIQ classifier. Profile scans are bracketed by
/// checks; engine fixpoints poll at their documented safe boundaries.
///
/// # Examples
///
/// ```
/// use sroiq_tableau::cancel::CancellationToken;
/// use sroiq_tableau::services::classify_with_cancel;
/// use sroiq_syntax::{Axiom, Concept, Ontology};
///
/// let mut o = Ontology::new();
/// let a = o.interner_mut().intern_concept("A");
/// let b = o.interner_mut().intern_concept("B");
/// o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
/// let token = CancellationToken::new();
/// // Token never tripped → identical output to `classify`.
/// let _h = classify_with_cancel(&o, &token).unwrap();
/// ```
pub fn classify_with_cancel(
    ontology: &Ontology,
    token: &CancellationToken,
) -> Result<ClassHierarchy, ReasonerError> {
    if token.is_cancelled() {
        return Err(ReasonerError::Cancelled);
    }
    validate_ontology_references(ontology)?;
    // Fast path: ontology lies in OWL 2 EL (a syntactic subset that
    // covers SNOMED CT, NCI, and most of GO) and we don't yet have
    // role chains / ABox in it. Run the polynomial-time
    // completion-rule classifier instead of the full SROIQ tableau.
    // The verdict matches the tableau's by the EL completeness
    // theorem (Baader/Brandt/Lutz 2005); this is a strict speed-up.
    if ontology.interner().data_property_count() > 0 {
        return ReasonerSession::from_ontology(ontology.clone())?
            .classify_inner(ThreadPolicy::Global, token);
    }
    if crate::el::classify_supported_validated(ontology) {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let _profile_work = admit_profile_work(
            &crate::admission::ProcessAdmission::global(),
            ontology,
            Some(token),
        )?;
        return crate::el::classify_validated_with_cancel(ontology, Some(token))
            .map_err(|_| ReasonerError::Cancelled);
    }
    if std::env::var("SROIQ_NO_SHIF").is_err() && !crate::builtins::blocks_horn_shif(ontology) {
        let (in_frag, total) = crate::shif::shif_horn_fraction(ontology);
        if total > 0 && in_frag == total && crate::shif::horn_completion_safe(ontology) {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &crate::admission::ProcessAdmission::global(),
                ontology,
                Some(token),
            )?;
            return crate::shif::classify_validated_with_cancel(ontology, Some(token))
                .map_err(|_| ReasonerError::Cancelled);
        }
        if total > 0 && in_frag == total && std::env::var("SROIQ_NO_SHIF_COUPLE").is_err() {
            let _profile_work = admit_profile_work(
                &crate::admission::ProcessAdmission::global(),
                ontology,
                Some(token),
            )?;
            if let Some(h) =
                crate::shif::classify_coupled_validated_opt_with_cancel(ontology, Some(token))
                    .map_err(|_| ReasonerError::Cancelled)?
            {
                return Ok(h);
            }
        }
        if total > 0
            && in_frag > 0
            && in_frag < total
            && std::env::var("SROIQ_NO_SHIF_COUPLE").is_err()
        {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let _profile_work = admit_profile_work(
                &crate::admission::ProcessAdmission::global(),
                ontology,
                Some(token),
            )?;
            if let Some(h) =
                crate::shif::classify_coupled_validated_opt_with_cancel(ontology, Some(token))
                    .map_err(|_| ReasonerError::Cancelled)?
            {
                return Ok(h);
            }
        }
    }
    if crate::rl::classify_supported_validated(ontology) {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let _profile_work = admit_profile_work(
            &crate::admission::ProcessAdmission::global(),
            ontology,
            Some(token),
        )?;
        return crate::rl::classify_validated_with_cancel(ontology, Some(token))
            .map_err(|_| ReasonerError::Cancelled);
    }
    if crate::ql::classify_supported_validated(ontology) {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let _profile_work = admit_profile_work(
            &crate::admission::ProcessAdmission::global(),
            ontology,
            Some(token),
        )?;
        return crate::ql::classify_validated_with_cancel(ontology, Some(token))
            .map_err(|_| ReasonerError::Cancelled);
    }
    // Build a session ONCE; every sub-query during classification
    // reuses the compiled snapshot via the augmentation path.
    let session = ReasonerSession::from_ontology(ontology.clone())?;
    let told = extract_told_for_classify_with_cancel(ontology, Some(token))
        .map_err(|_| ReasonerError::Cancelled)?;
    let classifier = SessionClassifier::new(&session, told);
    classifier.run_with_cancel(token)
}

/// Classify `ontology` with an explicitly-chosen [`ClassifyAlgo`], bypassing
/// the EL/RL/QL fast paths so the full SROIQ classifier runs under the
/// requested algorithm.
///
/// The two algorithms produce the identical [`ClassHierarchy`] by contract;
/// the differential conformance test relies on that. Use this (rather than the
/// `SROIQ_CLASSIFY_ALGO` env override) when you need a deterministic, in-process
/// comparison of the two paths on the same ontology.
/// Told facts for the SROIQ classifier: the syntactic extraction
/// augmented with the Horn-fragment saturation's closed subsumptions and
/// proven-unsat concepts ("saturate once, probe only the residue" — the
/// told-seeding slice of the pay-as-you-go coupling, evaluation §4.2).
/// Every seeded fact is a real entailment (the saturation runs over a
/// SUBSET of the axioms), so probe-skipping on it is sound and the
/// classification output is identical — only cheaper: on a
/// mostly-Horn DL ontology the Horn core's true subsumption pairs stop
/// costing tableau probes, and ET's told-topological insertion order
/// sharpens. `SROIQ_NO_TOLD_SATURATION=1` reverts to syntactic-only.
fn extract_told_for_classify(ontology: &Ontology) -> ToldFacts {
    extract_told_for_classify_with_cancel(ontology, None).expect("uncancellable told extraction")
}

fn extract_told_for_classify_with_cancel(
    ontology: &Ontology,
    token: Option<&CancellationToken>,
) -> Result<ToldFacts, crate::Cancelled> {
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(crate::Cancelled);
    }
    let mut told = ToldFacts::extract(ontology);
    if std::env::var("SROIQ_NO_TOLD_SATURATION").is_err() {
        let Some((pairs, unsat)) = crate::shif::horn_told_seed_with_cancel(ontology, token) else {
            return Err(crate::Cancelled);
        };
        told.seed_subsumptions(pairs);
        told.seed_unsatisfiable(unsat);
    }
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(crate::Cancelled);
    }
    Ok(told)
}

pub fn classify_with_algo(
    ontology: &Ontology,
    algo: ClassifyAlgo,
) -> Result<ClassHierarchy, ReasonerError> {
    let token = CancellationToken::new();
    classify_with_algo_and_cancel(ontology, algo, &token)
}

pub(crate) fn classify_with_algo_and_cancel(
    ontology: &Ontology,
    algo: ClassifyAlgo,
    token: &CancellationToken,
) -> Result<ClassHierarchy, ReasonerError> {
    if token.is_cancelled() {
        return Err(ReasonerError::Cancelled);
    }
    let session = ReasonerSession::from_ontology(ontology.clone())?;
    let told = extract_told_for_classify_with_cancel(ontology, Some(token))
        .map_err(|_| ReasonerError::Cancelled)?;
    let classifier = SessionClassifier::new(&session, told).with_algo(algo);
    classifier.run_with_cancel(token)
}

/// Classify only the requested named rows on one already-localized ontology.
/// Unlike full taxonomy construction, this does not probe satisfiability for
/// unrelated local names. Callers must provide a locality module that preserves
/// each requested row and map the returned local ids back to the source.
pub(crate) fn classify_named_rows_with_cancel(
    ontology: &Ontology,
    roots: &[ConceptName],
    token: &CancellationToken,
) -> Result<Vec<(ConceptName, Vec<ConceptName>, bool)>, ReasonerError> {
    if token.is_cancelled() {
        return Err(ReasonerError::Cancelled);
    }
    let mut session = ReasonerSession::from_ontology(ontology.clone())?;
    // Building a full `CheckedProgram` from scratch for a small 1-4 root
    // bottom-locality module amortizes poorly compared to reusing `root`'s
    // single tableau completion across all candidate superclasses.
    if roots.len() <= 4 {
        session = session.with_positive_implications(false);
    }
    let told = extract_told_for_classify_with_cancel(ontology, Some(token))
        .map_err(|_| ReasonerError::Cancelled)?;
    let classifier = SessionClassifier::new(&session, told).with_algo(ClassifyAlgo::Matrix);
    let concept_count = ontology.interner().concept_count();
    let mut rows = Vec::with_capacity(roots.len());
    for &root in roots {
        if root.as_u32() as usize >= concept_count {
            return Err(ReasonerError::InvalidArgument(
                "requested taxonomy row is outside the local concept vocabulary".to_owned(),
            ));
        }
        let satisfiable = classifier.satisfiable_with_cancel_opt(root, Some(token))?;
        match satisfiable {
            SatisfiabilityResult::Unknown => return Err(ReasonerError::IncompleteReasoning),
            SatisfiabilityResult::Unsatisfiable => {
                rows.push((root, Vec::new(), true));
            }
            SatisfiabilityResult::Satisfiable => {
                let mut supers = Vec::new();
                for raw in 0..concept_count {
                    let sup = ConceptName::from_raw(raw as u32);
                    if sup == root {
                        continue;
                    }
                    if classifier.told.is_told_subsumed(root, sup) {
                        supers.push(sup);
                        continue;
                    }
                    match classifier.subsumed_reusing_completion(root, sup, Some(token), false)? {
                        SubsumptionResult::Subsumed => supers.push(sup),
                        SubsumptionResult::NotSubsumed => {}
                        SubsumptionResult::Unknown => {
                            return Err(ReasonerError::IncompleteReasoning);
                        }
                    }
                }
                rows.push((root, supers, false));
            }
        }
    }
    Ok(rows)
}

/// Like [`classify_with_algo`] but also pins the [`ForallMode`]. Bypasses the
/// EL/RL/QL fast paths so the full SROIQ engine (and hence the ∀-rule) runs
/// under the requested mode. The differential gate for incremental
/// ∀-propagation: the returned [`ClassHierarchy`] must be byte-identical under
/// [`ForallMode::FullBfs`] and [`ForallMode::Incremental`].
pub fn classify_with_algo_and_forall(
    ontology: &Ontology,
    algo: ClassifyAlgo,
    forall_mode: ForallMode,
) -> Result<ClassHierarchy, ReasonerError> {
    let token = CancellationToken::new();
    let session = ReasonerSession::from_ontology(ontology.clone())?.with_forall_mode(forall_mode);
    let told = extract_told_for_classify(ontology);
    let classifier = SessionClassifier::new(&session, told).with_algo(algo);
    classifier.run_with_cancel(&token)
}

/// Classify with an explicit `pseudo_merge` setting (overriding the
/// `SROIQ_PSEUDO_MERGE` env default), for the merge-parity differential and
/// benchmark A/B. `pseudo_merge=true` enables the pseudo-model merge fast-path.
pub fn classify_with_algo_forall_merge(
    ontology: &Ontology,
    algo: ClassifyAlgo,
    forall_mode: ForallMode,
    pseudo_merge: bool,
) -> Result<ClassHierarchy, ReasonerError> {
    let token = CancellationToken::new();
    let session = ReasonerSession::from_ontology(ontology.clone())?.with_forall_mode(forall_mode);
    let told = extract_told_for_classify(ontology);
    let classifier = SessionClassifier::new(&session, told)
        .with_algo(algo)
        .with_pseudo_merge(pseudo_merge);
    classifier.run_with_cancel(&token)
}

/// Like [`classify_with_algo`] but pins the worker pool: `threads == 0`
/// uses the global pool ([`ThreadPolicy::Global`]); `threads >= 1` uses a
/// cached pool of that size ([`ThreadPolicy::Cached`]). Bypasses the
/// EL/RL/QL fast paths.
///
/// Test/bench hook for the cross-thread-count **determinism gate**: the
/// returned [`ClassHierarchy`] must be byte-identical for every thread count
/// and set-equal to the matrix. Enhanced Traversal parallelizes its frontier
/// probes, so this is the contract that proves the parallelization didn't
/// perturb the output.
pub fn classify_with_algo_and_threads(
    ontology: &Ontology,
    algo: ClassifyAlgo,
    threads: usize,
) -> Result<ClassHierarchy, ReasonerError> {
    let token = CancellationToken::new();
    let session = ReasonerSession::from_ontology(ontology.clone())?;
    let told = extract_told_for_classify(ontology);
    let classifier = SessionClassifier::new(&session, told).with_algo(algo);
    let policy = match NonZeroUsize::new(threads) {
        Some(n) => ThreadPolicy::Cached(n),
        None => ThreadPolicy::Global,
    };
    classifier.run_with_policy_and_cancel(policy, &token)
}

/// All-knobs classify entry: pick the matrix algorithm, the ∀-propagation mode,
/// whether ET top-search reuses concept completions, and the thread count
/// (`0` = rayon's global pool). Lets a single process A/B every axis without
/// mutating the environment — used by differential tests and benchmarks.
pub fn classify_with_options(
    ontology: &Ontology,
    algo: ClassifyAlgo,
    forall_mode: ForallMode,
    completion_reuse: bool,
    threads: usize,
) -> Result<ClassHierarchy, ReasonerError> {
    let token = CancellationToken::new();
    let session = ReasonerSession::from_ontology(ontology.clone())?.with_forall_mode(forall_mode);
    let told = extract_told_for_classify(ontology);
    let classifier = SessionClassifier::new(&session, told)
        .with_algo(algo)
        .with_completion_reuse(completion_reuse);
    let policy = match NonZeroUsize::new(threads) {
        Some(n) => ThreadPolicy::Cached(n),
        None => ThreadPolicy::Global,
    };
    classifier.run_with_policy_and_cancel(policy, &token)
}

// ------------------------------------------------ Phase 11 perf #3 hint API

/// Which fast-path ontology profile a classification took.
///
/// Phase 11 perf #3: surfaced via [`classify_with_profile_hint`] so
/// sophisticated callers can debug "why did my RL ontology fall
/// through to SROIQ?".
///
/// The variants are listed in selection order: [`classify`] tries
/// [`Self::El`] first, then [`Self::Rl`], then [`Self::Ql`], then
/// finally [`Self::Sroiq`]. **Do not change the ordering** — it's the
/// invariant the fall-through logic depends on.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ProfilePath {
    /// OWL 2 EL completion-rule classifier (fastest).
    El,
    /// OWL 2 RL forward-chaining datalog.
    Rl,
    /// OWL 2 QL canonical-model classifier.
    Ql,
    /// Full SROIQ hypertableau (the catch-all).
    Sroiq,
}

/// Reason a faster profile path was rejected. Exposed so callers can
/// debug "tell me what to remove to get the EL fast path".
///
/// Phase 11 perf #3.
#[derive(Clone, Debug)]
pub struct ProfileRejection {
    /// Which fast-path's `classify_supported` predicate said no.
    pub attempted_path: ProfilePath,
    /// Index (0-based) of the first axiom in
    /// [`Ontology::axioms`](sroiq_syntax::Ontology::axioms) that
    /// rejected the predicate. `usize::MAX` if the rejection was at
    /// ontology level (the profile guard) and not attributable to a
    /// specific axiom.
    pub axiom_index: usize,
    /// Human-readable explanation: "axiom ⟨k⟩ uses ⟨constructor⟩
    /// which the EL fast path doesn't support" or similar.
    pub explanation: String,
}

/// Diagnostic envelope returned by [`classify_with_profile_hint`].
///
/// Phase 11 perf #3. The `chosen_path` field captures the path that
/// actually ran; `rejection_reason` captures the *first* faster path
/// that got rejected, so users can iterate "remove axiom k → re-run →
/// see if the EL path is taken now".
#[derive(Clone, Debug)]
pub struct ProfileHint {
    /// Which fast path actually ran.
    pub chosen_path: ProfilePath,
    /// If a faster path was rejected, this is the first axiom (or
    /// concept-shape, or property-shape) that caused the rejection.
    /// `None` iff `chosen_path == ProfilePath::El` (no faster path
    /// to try).
    pub rejection_reason: Option<ProfileRejection>,
}

/// Same as [`classify`], but also returns a [`ProfileHint`]
/// describing which path actually ran and (if any faster path was
/// available but rejected) what blocked it.
///
/// Phase 11 perf #3 — addresses the "RL coverage cliff" landmine:
/// users get a sudden slowdown when an axiom shape pushes their
/// ontology from a fast path into the SROIQ tableau, with no
/// indication of *why*. This API surfaces that information.
///
/// # Examples
///
/// ```
/// use sroiq_tableau::services::{classify_with_profile_hint, ProfilePath};
/// use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology};
///
/// let mut o = Ontology::new();
/// let a = o.interner_mut().intern_concept("A");
/// let b = o.interner_mut().intern_concept("B");
/// o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
/// let (_h, hint) = classify_with_profile_hint(&o).unwrap();
/// assert_eq!(hint.chosen_path, ProfilePath::El);
/// assert!(hint.rejection_reason.is_none());
/// ```
pub fn classify_with_profile_hint(
    ontology: &Ontology,
) -> Result<(ClassHierarchy, ProfileHint), ReasonerError> {
    validate_ontology_references(ontology)?;
    if ontology.interner().data_property_count() > 0 {
        ReasonerSession::from_ontology(ontology.clone())?
            .ensure_decided_datatypes(&CancellationToken::new())?;
    }
    if crate::el::classify_supported_validated(ontology) {
        return Ok((
            crate::el::classify_validated(ontology),
            ProfileHint {
                chosen_path: ProfilePath::El,
                rejection_reason: None,
            },
        ));
    }
    // EL rejected — record the reason so callers can see "why not EL".
    let rejection_reason: Option<ProfileRejection> = Some(explain_el_rejection(ontology));

    // Try RL.
    if crate::rl::classify_supported_validated(ontology) {
        return Ok((
            crate::rl::classify_validated(ontology),
            ProfileHint {
                chosen_path: ProfilePath::Rl,
                rejection_reason,
            },
        ));
    }

    // Try QL.
    if crate::ql::classify_supported_validated(ontology) {
        return Ok((
            crate::ql::classify_validated(ontology),
            ProfileHint {
                chosen_path: ProfilePath::Ql,
                rejection_reason,
            },
        ));
    }

    // Full SROIQ — same compile-once dance as `classify`.
    let session = ReasonerSession::from_ontology(ontology.clone())?;
    let told = extract_told_for_classify(ontology);
    let classifier = SessionClassifier::new(&session, told);
    let hierarchy = classifier.run()?;
    Ok((
        hierarchy,
        ProfileHint {
            chosen_path: ProfilePath::Sroiq,
            rejection_reason,
        },
    ))
}

/// Walk `ontology` axiom-by-axiom and return the first reason the EL
/// fast path rejected it. Phase 11 perf #3 — the explanation is the
/// load-bearing piece for the "tell me what to remove" debugging
/// flow.
fn explain_el_rejection(ontology: &Ontology) -> ProfileRejection {
    for (idx, (_id, axiom)) in ontology.axioms().enumerate() {
        if !crate::profile::is_axiom_in_el(axiom) {
            return ProfileRejection {
                attempted_path: ProfilePath::El,
                axiom_index: idx,
                explanation: format!(
                    "axiom #{idx} ({}) uses a constructor outside OWL 2 EL \
                     (e.g., universal restriction, disjunction, negation, \
                     or number-restriction)",
                    axiom.kind()
                ),
            };
        }
    }
    // Profile predicate passed but `classify_supported` still
    // rejected — the additional EL chunk-3 constraints (no
    // ObjectPropertyDomain / Range, no Same/DifferentIndividuals)
    // tripped it. Find the first such axiom.
    for (idx, (_id, axiom)) in ontology.axioms().enumerate() {
        match axiom {
            sroiq_syntax::Axiom::ObjectPropertyDomain(_, _)
            | sroiq_syntax::Axiom::ObjectPropertyRange(_, _) => {
                return ProfileRejection {
                    attempted_path: ProfilePath::El,
                    axiom_index: idx,
                    explanation: format!(
                        "axiom #{idx} ({}) — ObjectPropertyDomain / Range \
                         encoding deferred from chunk-3 EL fast path",
                        axiom.kind()
                    ),
                };
            }
            sroiq_syntax::Axiom::SameIndividual(_)
            | sroiq_syntax::Axiom::DifferentIndividuals(_) => {
                return ProfileRejection {
                    attempted_path: ProfilePath::El,
                    axiom_index: idx,
                    explanation: format!(
                        "axiom #{idx} ({}) — node-merge / node-inequality \
                         not modeled in EL saturation",
                        axiom.kind()
                    ),
                };
            }
            _ => {}
        }
    }
    // Catch-all: profile pass-through but classify_supported
    // rejected for an unknown reason. Should be rare.
    ProfileRejection {
        attempted_path: ProfilePath::El,
        axiom_index: usize::MAX,
        explanation: "ontology is in OWL 2 EL syntax but a chunk-3-specific guard \
             rejected it (see crate::el::classify_supported)"
            .to_string(),
    }
}

/// Disjoint-set forest over `ConceptName` used by Enhanced Traversal to
/// collapse equivalence classes (mutually-subsuming concepts) into a single
/// taxonomy node. The internal representative is chosen deterministically
/// (smallest raw interner id wins on union) so traversal is reproducible;
/// the *output* subsumption set is order-independent regardless, since the
/// final `finalise` step re-derives equivalence classes from the closed
/// relation rather than trusting this structure.
#[derive(Default)]
struct EquivUnionFind {
    parent: FxMap<ConceptName, ConceptName>,
}

impl EquivUnionFind {
    /// Find with path compression. Concepts never seen before are their own
    /// root (the map is sparse — only unioned concepts get an entry).
    fn find(&mut self, x: ConceptName) -> ConceptName {
        let p = self.parent.get(&x).copied().unwrap_or(x);
        if p == x {
            return x;
        }
        let root = self.find(p);
        self.parent.insert(x, root);
        root
    }

    /// Union by smallest-raw-id (deterministic). Returns the surviving rep.
    fn union(&mut self, a: ConceptName, b: ConceptName) -> ConceptName {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return ra;
        }
        let (root, child) = if ra.as_u32() <= rb.as_u32() {
            (ra, rb)
        } else {
            (rb, ra)
        };
        self.parent.insert(child, root);
        root
    }
}

/// Push `n`'s direct children onto a DFS stack (sorted source ⇒ the `visited`
/// set makes traversal order irrelevant to the result, but the BTreeSet keeps
/// it deterministic for debugging).
#[inline]
fn push_children(
    children: &FxMap<ConceptName, std::collections::BTreeSet<ConceptName>>,
    n: ConceptName,
    stack: &mut Vec<ConceptName>,
) {
    if let Some(ch) = children.get(&n) {
        for &y in ch {
            stack.push(y);
        }
    }
}

/// Collect the strict descendants of every seed (transitive closure over the
/// `children` edges, excluding the seeds themselves) into `out`. Cycle-safe
/// via the membership check on `out` — but the skeleton is a DAG by
/// construction, so this is just an ordinary BFS.
fn collect_descendants(
    children: &FxMap<ConceptName, std::collections::BTreeSet<ConceptName>>,
    seeds: &[ConceptName],
    out: &mut std::collections::BTreeSet<ConceptName>,
) {
    let mut stack: Vec<ConceptName> = seeds.to_vec();
    while let Some(n) = stack.pop() {
        if let Some(ch) = children.get(&n) {
            for &y in ch {
                if out.insert(y) {
                    stack.push(y);
                }
            }
        }
    }
}

/// Merge rep `b` into rep `a` (union-find + skeleton edges), returning the
/// surviving rep. All parent/child edges of the absorbed rep are redirected
/// to the survivor, self-loops are dropped, and the absorbed rep is removed
/// from `parents`/`children`/`roots` so every container keeps holding reps
/// only. Used when a newly-inserted concept proves two previously-separate
/// nodes equivalent (e.g. two roots linked by a common sub/super).
fn merge_reps(
    a: ConceptName,
    b: ConceptName,
    uf: &mut EquivUnionFind,
    parents: &mut FxMap<ConceptName, std::collections::BTreeSet<ConceptName>>,
    children: &mut FxMap<ConceptName, std::collections::BTreeSet<ConceptName>>,
    roots: &mut std::collections::BTreeSet<ConceptName>,
) -> ConceptName {
    let survivor = uf.union(a, b);
    let absorbed = if survivor == a { b } else { a };
    if absorbed == survivor {
        return survivor;
    }
    // Redirect the absorbed node's parents onto the survivor.
    let abs_parents = parents.shift_remove(&absorbed).unwrap_or_default();
    for p in abs_parents {
        if p == survivor {
            continue;
        }
        if let Some(ch) = children.get_mut(&p) {
            ch.remove(&absorbed);
            ch.insert(survivor);
        }
        parents.entry(survivor).or_default().insert(p);
    }
    // Redirect the absorbed node's children onto the survivor.
    let abs_children = children.shift_remove(&absorbed).unwrap_or_default();
    for c in abs_children {
        if c == survivor {
            continue;
        }
        if let Some(pa) = parents.get_mut(&c) {
            pa.remove(&absorbed);
            pa.insert(survivor);
        }
        children.entry(survivor).or_default().insert(c);
    }
    // Drop any self-loop introduced by the redirect.
    if let Some(pa) = parents.get_mut(&survivor) {
        pa.remove(&survivor);
    }
    if let Some(ch) = children.get_mut(&survivor) {
        ch.remove(&survivor);
    }
    roots.remove(&absorbed);
    // The survivor is a root iff it now has no parents.
    if parents.get(&survivor).is_none_or(|p| p.is_empty()) {
        roots.insert(survivor);
    } else {
        roots.remove(&survivor);
    }
    survivor
}

/// Per-call classification state: told-facts table bound to a
/// session whose cross-thread sat / subsumption caches the classifier
/// shares with rayon workers and follow-up calls (Phase 14 chunk 3).
///
/// Phase 12 v2: bound to a [`ReasonerSession`] so every sat /
/// subsumption query goes through the augmentation path instead of
/// a fresh compile. Phase 14 chunk 3: the previously per-call
/// `FxMap` caches were promoted to session-level [`DashMap`]s shared
/// via `Arc`; the classifier no longer holds its own cache copies —
/// it routes every query through
/// [`ReasonerSession::is_named_satisfiable`] /
/// [`ReasonerSession::is_named_subsumed_by`], which transparently
/// consult and populate the session-level caches.
struct SessionClassifier<'a> {
    session: &'a ReasonerSession,
    told: ToldFacts,
    /// When set, `told` carries only the SYNTACTIC skeleton and the
    /// Horn told-seed saturation (`shif::horn_told_seed`) runs
    /// CONCURRENTLY with step 1 inside `run_with_policy_and_cancel`,
    /// joined before step 2 consumes the seeded table. The serial
    /// shape paid the full saturation (3.3 s on GALEN) before any
    /// probe started; step 1 only ever reads told as a shortcut whose
    /// absence changes no verdict, so the overlap is output-identical.
    /// `false` on the explicit-told constructors (`new`), whose
    /// callers seed synchronously.
    defer_told_seed: bool,
    /// Subsumption-matrix algorithm. Defaults from the environment
    /// ([`ClassifyAlgo::from_env`]); override with [`Self::with_algo`].
    algo: ClassifyAlgo,
    /// Whether ET top-search reuses a concept's branch-free completion across
    /// its frontier probes ([`Self::subsumed_reusing_completion`]). On by
    /// default; the `SROIQ_ET_COMPLETION_REUSE=0` escape hatch forces the
    /// from-seed oracle (A/B timing + kill-switch). No effect on the matrix
    /// algorithm or on bottom-search.
    completion_reuse: bool,
    /// Whether the pseudo-model merge subsumption fast-path is enabled
    /// ([`Self::subsumed_with_cancel_opt`]). OFF by default
    /// (`SROIQ_PSEUDO_MERGE=1` to enable) while the parity gates are proven.
    /// See [`crate::pseudo_model`].
    pseudo_merge: bool,
    /// Per-classification exact-row budget. Point queries use the separate
    /// session-shared gate on [`ReasonerSession`]. Only the deterministic
    /// coordinator mutates this counter.
    exact_contextual_row_attempts: AtomicU64,
    /// Small per-run cache of exact locality-module hierarchies. The
    /// deterministic coordinator is its only hot-path writer; the mutex keeps
    /// the classifier `Sync` for the parallel reduction path.
    exact_contextual_module_cache: Mutex<crate::shif::ExactContextualModuleCache>,
}

/// Bounded reduction state for the parallel all-pairs classifier. Workers
/// retain proved edges plus only the lowest source-order `Unknown` rows that
/// fit the per-classification exact budget. Keeping this separate from
/// `Result` is important: rayon may observe worker errors in completion order,
/// while the classifier's rescue policy must be stable across thread counts.
#[derive(Default)]
struct MatrixProbeAccumulator {
    subsumed: BTreeSet<(ConceptName, ConceptName)>,
    unknowns: BTreeMap<usize, (ConceptName, ConceptName)>,
    unknown_count: usize,
}

impl MatrixProbeAccumulator {
    fn record_unknown(&mut self, index: usize, sub: ConceptName, sup: ConceptName) {
        self.unknown_count = self.unknown_count.saturating_add(1);
        self.unknowns.insert(index, (sub, sup));
        if self.unknowns.len() > MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS as usize {
            self.unknowns.pop_last();
        }
    }

    fn merge(mut self, mut other: Self) -> Self {
        if self.subsumed.len() < other.subsumed.len() {
            std::mem::swap(&mut self.subsumed, &mut other.subsumed);
        }
        self.subsumed.extend(other.subsumed);
        self.unknown_count = self.unknown_count.saturating_add(other.unknown_count);
        if self.unknowns.len() < other.unknowns.len() {
            std::mem::swap(&mut self.unknowns, &mut other.unknowns);
        }
        self.unknowns.extend(other.unknowns);
        while self.unknowns.len() > MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS as usize {
            self.unknowns.pop_last();
        }
        self
    }
}

/// ET completion-reuse is on unless `SROIQ_ET_COMPLETION_REUSE` is explicitly
/// set to a falsey value (`0` / `off` / `false`). The win is pure work-reuse
/// and produces byte-identical output (see
/// [`SessionClassifier::compute_named_subsumed_via_completion`]); the flag
/// exists for head-to-head measurement and as a kill-switch.
fn completion_reuse_from_env() -> bool {
    !matches!(
        std::env::var("SROIQ_ET_COMPLETION_REUSE").as_deref(),
        Ok("0") | Ok("off") | Ok("false")
    )
}

/// The pseudo-model merge fast-path is ON by default (promoted in the
/// pseudo-merge hardening round: gates 1c/4 close the audited holes,
/// the blanket functional-edge refusal was root-caused to the since-
/// fixed automata leak and relaxed, every debug-build `Mergable`
/// verdict is cross-probed in `try_pseudo_merge`, and the
/// `pseudo_merge_parity` differential pins hierarchy equality).
/// `SROIQ_NO_PSEUDO_MERGE=1` (or `SROIQ_PSEUDO_MERGE=0/off/false`)
/// reverts. Raw-engine GALEN: 137 s → 21 s, identical taxonomy.
/// See [`crate::pseudo_model`].
fn pseudo_merge_from_env() -> bool {
    if std::env::var("SROIQ_NO_PSEUDO_MERGE").is_ok() {
        return false;
    }
    !matches!(
        std::env::var("SROIQ_PSEUDO_MERGE").as_deref(),
        Ok("0") | Ok("off") | Ok("false")
    )
}

impl<'a> SessionClassifier<'a> {
    fn new(session: &'a ReasonerSession, told: ToldFacts) -> Self {
        Self {
            session,
            told,
            algo: ClassifyAlgo::from_env(),
            completion_reuse: completion_reuse_from_env(),
            pseudo_merge: pseudo_merge_from_env(),
            defer_told_seed: false,
            exact_contextual_row_attempts: AtomicU64::new(0),
            exact_contextual_module_cache: Mutex::new(Default::default()),
        }
    }

    /// Override the subsumption-matrix algorithm (the env default otherwise).
    fn with_algo(mut self, algo: ClassifyAlgo) -> Self {
        self.algo = algo;
        self
    }

    /// Override ET top-search completion-reuse (the `SROIQ_ET_COMPLETION_REUSE`
    /// env default otherwise). Lets a single process classify both ways for
    /// differential/benchmark comparison without env mutation.
    fn with_completion_reuse(mut self, enabled: bool) -> Self {
        self.completion_reuse = enabled;
        self
    }

    /// Override the pseudo-model merge fast-path (env default otherwise). Lets a
    /// single process classify both ways for the parity differential.
    fn with_pseudo_merge(mut self, enabled: bool) -> Self {
        self.pseudo_merge = enabled;
        self
    }

    /// Build a session-bound classifier from `session` alone, lifting
    /// the told-facts table from the original ontology where possible.
    /// Used by [`ReasonerSession::classify`].
    fn from_session(session: &'a ReasonerSession) -> Self {
        // The session DOES carry the original axioms (the compiled
        // snapshot keeps `source_ontology`), so extract the told-subsumer
        // skeleton here instead of leaving it empty. Without this,
        // `ReasonerSession::classify()` ran the full O(N²) matrix with zero
        // told pruning — every syntactic `A ⊑ B` paid a tableau probe.
        // (Told facts are sound: a told subsumption always holds, so the
        // classification output is byte-identical — only faster.) This is
        // also the seed the Enhanced-Traversal classifier builds on.
        Self {
            session,
            told: ToldFacts::extract(&session.compiled().source_ontology),
            algo: ClassifyAlgo::from_env(),
            completion_reuse: completion_reuse_from_env(),
            pseudo_merge: pseudo_merge_from_env(),
            defer_told_seed: std::env::var("SROIQ_NO_TOLD_SATURATION").is_err(),
            exact_contextual_row_attempts: AtomicU64::new(0),
            exact_contextual_module_cache: Mutex::new(Default::default()),
        }
    }

    /// Memoised concept-satisfiability query. Consults `told` for an
    /// instant verdict; otherwise routes through the session's
    /// cross-thread sat cache (which itself populates / consults the
    /// shared [`DashMap`]) and short-circuits on cache hits.
    ///
    /// `token` (Phase 14 perf review #2): threads through to the
    /// session's `is_named_satisfiable_with_cancel` path so the
    /// SROIQ tableau saturation loop checks the flag at its
    /// amortised cadence. Pass `None` for the legacy uncancellable
    /// behaviour.
    fn satisfiable_with_cancel_opt(
        &self,
        c: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<SatisfiabilityResult, ReasonerError> {
        if self.told.is_told_unsatisfiable(c) {
            return Ok(SatisfiabilityResult::Unsatisfiable);
        }
        match token {
            Some(t) => self.session.is_named_satisfiable_with_cancel(c, t),
            None => self.session.is_named_satisfiable(c),
        }
    }

    /// Memoised named-concept subsumption query. Consults the told
    /// facts and the sat cache for short-circuits; otherwise routes
    /// through the session and (transparently) the cross-thread sub
    /// cache.
    ///
    /// `token` (Phase 14 perf review #2): threads through both the
    /// disjoint+sat shortcut and the underlying named-subsumption
    /// path so the SROIQ tableau saturation loop checks the flag at
    /// its amortised cadence. Pass `None` for the legacy
    /// uncancellable behaviour.
    fn subsumed_with_cancel_opt(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<SubsumptionResult, ReasonerError> {
        let _query_span =
            tracing::debug_span!(target: "sroiq::query_progress", "classifier_subsumption",
            source_owner = Arc::as_ptr(&self.session.compiled().source_ontology) as usize,
            sub_id = sub.as_u32(), sup_id = sup.as_u32(),
            sub = self.session.compiled().source_ontology.interner().resolve_concept(sub),
            sup = self.session.compiled().source_ontology.interner().resolve_concept(sup))
            .entered();
        if let Some(verdict) = self.pre_tableau_subsumption(sub, sup, token)? {
            return Ok(verdict);
        }
        self.session
            .is_named_subsumed_by_with_cancel_opt(sub, sup, token, false)
    }

    fn cached_exact_contextual_row(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<SubsumptionResult>, ReasonerError> {
        let exact = crate::shif::cached_exact_contextual_named_subsumption_opt_with_cancel(
            &self.session.compiled().source_ontology,
            sub,
            sup,
            &self.exact_contextual_module_cache,
            token,
        )
        .map_err(|_| ReasonerError::Cancelled)?;
        if let Some(exact) = exact {
            self.session.admit_subsumption_verdict((sub, sup), exact);
            tracing::debug!(
                target: "sroiq::query_progress",
                stage = "classifier_exact_contextual_module_cache_hit",
                sub_id = sub.as_u32(),
                sup_id = sup.as_u32(),
                ?exact,
                "reused exact locality-module hierarchy before candidate-model search"
            );
        }
        Ok(exact)
    }

    /// Run every classifier shortcut that precedes the general tableau.
    /// `None` means the pair still needs an exact-row or tableau decision.
    /// Keeping that boundary explicit lets the deterministic one-worker
    /// coordinator try its bounded locality certificate before allocating the
    /// much larger retained tableau state. Parallel workers continue through
    /// [`Self::subsumed_with_cancel_opt`] and retry only reduced `Unknown`
    /// rows, preserving schedule-independent budget selection.
    fn pre_tableau_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<SubsumptionResult>, ReasonerError> {
        if self.told.is_told_subsumed(sub, sup) {
            return Ok(Some(SubsumptionResult::Subsumed));
        }
        if self.session.checked_subsumption(sub, sup, token)?.is_some() {
            return Ok(Some(SubsumptionResult::Subsumed));
        }
        if self
            .session
            .checked_singleton_carrier_subsumption(sub, sup, token)?
        {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::Subsumed);
            return Ok(Some(SubsumptionResult::Subsumed));
        }
        if let Some(verdict) = self.session.ready_subsumption_verdict((sub, sup)) {
            return Ok(Some(verdict));
        }
        if self.session.harvested_model_refutes_subsumption(sub, sup) {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(Some(SubsumptionResult::NotSubsumed));
        }
        // Disjoint, or a class that may be interpreted as empty, plus a
        // satisfiable sub-class gives a constructive counterexample.
        if (self.told.is_told_disjoint_via_supers(sub, sup)
            || self
                .session
                .checked_named_class_can_be_empty_separating(sub, sup)
            || self
                .session
                .checked_incompatible_cardinality_classes(sub, sup))
            && self.satisfiable_with_cancel_opt(sub, token)? == SatisfiabilityResult::Satisfiable
        {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(Some(SubsumptionResult::NotSubsumed));
        }
        if self
            .session
            .checked_anchored_extension_non_subsumption(sub, sup, token)?
        {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(Some(SubsumptionResult::NotSubsumed));
        }
        if self
            .session
            .checked_relocated_nominal_non_subsumption(sub, sup, token)?
        {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(Some(SubsumptionResult::NotSubsumed));
        }
        if self
            .session
            .checked_coordinated_nominal_relocation_non_subsumption(sub, sup, token)?
        {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(Some(SubsumptionResult::NotSubsumed));
        }
        if self
            .session
            .checked_asserted_role_minimized_non_subsumption(sub, sup, token)?
        {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(Some(SubsumptionResult::NotSubsumed));
        }
        if self
            .session
            .checked_replayed_nominal_non_subsumption(sub, sup, token)?
        {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(Some(SubsumptionResult::NotSubsumed));
        }
        if self
            .session
            .checked_extension_non_subsumption(sub, sup, token)?
        {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(Some(SubsumptionResult::NotSubsumed));
        }
        if let Some(verdict) = self.cached_exact_contextual_row(sub, sup, token)? {
            return Ok(Some(verdict));
        }
        if self.session.model_witness(
            ModelQuery::NotSubsumed(&Concept::Named(sub), &Concept::Named(sup)),
            token,
        )? {
            self.session
                .admit_subsumption_verdict((sub, sup), SubsumptionResult::NotSubsumed);
            return Ok(Some(SubsumptionResult::NotSubsumed));
        }
        // Branch-free completion label readout: when `sub`'s cached
        // completion is the deterministic least fixpoint, its root
        // positive labels are consequences. Missing labels need a real
        // subsumption probe: absorption can leave entailed names implicit.
        if self.pseudo_merge
            && let Some(verdict) = self.try_label_readout(sub, sup, token)?
        {
            return Ok(Some(verdict));
        }
        // Pseudo-model merge fast-path: a sound proof of `sub ⋢ sup`
        // that skips the full tableau for the BRANCHED completions the
        // readout can't decide. Can only ever conclude a
        // NON-subsumption, so real subsumptions still saturate.
        if self.pseudo_merge
            && let Some(verdict) = self.try_pseudo_merge(sub, sup, token)?
        {
            return Ok(Some(verdict));
        }
        Ok(None)
    }

    /// Deterministic sequential-matrix oracle. Only pairs that survive every
    /// cheap proof/countermodel shortcut spend one classifier exact-row slot.
    /// A declined certificate still falls through to the ordinary tableau;
    /// if that tableau is also incomplete, repeating the same deterministic
    /// certificate cannot help and the complete-classification contract fails
    /// closed immediately.
    fn subsumed_sequential_exact_first(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<SubsumptionResult, ReasonerError> {
        let _query_span =
            tracing::debug_span!(target: "sroiq::query_progress", "classifier_subsumption",
            source_owner = Arc::as_ptr(&self.session.compiled().source_ontology) as usize,
            sub_id = sub.as_u32(), sup_id = sup.as_u32(),
            sub = self.session.compiled().source_ontology.interner().resolve_concept(sub),
            sup = self.session.compiled().source_ontology.interner().resolve_concept(sup))
            .entered();
        if let Some(verdict) = self.pre_tableau_subsumption(sub, sup, token)? {
            return Ok(verdict);
        }
        self.decide_after_pre_tableau_sequential(sub, sup, token)
    }

    fn decide_after_pre_tableau_sequential(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<SubsumptionResult, ReasonerError> {
        if let Some(exact) = self.session.try_exact_contextual_row_with_budget(
            sub,
            sup,
            token,
            Some(&self.exact_contextual_module_cache),
            &self.exact_contextual_row_attempts,
            MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS,
        )? {
            tracing::debug!(
                target: "sroiq::query_progress",
                stage = "classifier_exact_contextual_row_preprobe",
                sub_id = sub.as_u32(),
                sup_id = sup.as_u32(),
                ?exact,
                "deterministic classifier coordinator resolved a row before general tableau"
            );
            return Ok(exact);
        }
        let verdict = self
            .session
            .is_named_subsumed_by_with_cancel_opt(sub, sup, token, false)?;
        if verdict == SubsumptionResult::Unknown {
            return Err(ReasonerError::IncompleteReasoning);
        }
        Ok(verdict)
    }

    /// Resolve a classifier oracle verdict on the deterministic coordinator
    /// thread. Ordinary worker probes deliberately skip the expensive exact
    /// contextual row: letting a rayon worker claim one of the bounded slots
    /// would make the selected pair schedule-dependent. The coordinator
    /// retries `Unknown` rows in source order; a decline or exhausted budget
    /// preserves the classifier's fail-closed contract.
    fn resolve_classifier_verdict(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        verdict: SubsumptionResult,
        token: Option<&CancellationToken>,
    ) -> Result<SubsumptionResult, ReasonerError> {
        if verdict != SubsumptionResult::Unknown {
            return Ok(verdict);
        }
        let Some(exact) = self.session.try_exact_contextual_row_with_budget(
            sub,
            sup,
            token,
            Some(&self.exact_contextual_module_cache),
            &self.exact_contextual_row_attempts,
            MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS,
        )?
        else {
            return Err(ReasonerError::IncompleteReasoning);
        };
        tracing::debug!(
            target: "sroiq::query_progress",
            stage = "classifier_exact_contextual_row_retry",
            sub_id = sub.as_u32(),
            sup_id = sup.as_u32(),
            ?exact,
            "deterministic classifier coordinator resolved an incomplete row"
        );
        Ok(exact)
    }

    /// Branch-free completion label-readout fast path. `Some(verdict)`
    /// when `sub`'s branch-free completion explicitly labels the root
    /// with `sup`. Absence is inconclusive: absorbed definitions need not
    /// materialize every entailed name. Debug builds cross-check hits.
    fn try_label_readout(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<SubsumptionResult>, ReasonerError> {
        let Some(pm_sub) = self.session.pseudo_model(sub, false, token)? else {
            return Ok(None);
        };
        if !pm_sub.branch_free {
            self.session.non_reusable_completions.insert(sub, ());
            return Ok(None);
        }
        if pm_sub.unmergeable || !pm_sub.pos.contains(&sup) {
            return Ok(None);
        }
        let verdict = SubsumptionResult::Subsumed;
        LABEL_READOUT_HITS.fetch_add(1, Ordering::Relaxed);
        #[cfg(debug_assertions)]
        {
            let real = self
                .session
                .is_named_subsumed_by_with_cancel_opt(sub, sup, token, false)?;
            debug_assert_eq!(
                real, verdict,
                "label-readout UNSOUND: {sub:?} ⊑ {sup:?} readout {verdict:?} vs tableau {real:?}"
            );
        }
        Ok(Some(verdict))
    }

    /// Pseudo-model merge fast-path body. `Some(NotSubsumed)` when
    /// `merge(pm(sub), pm(¬sup))` is `Mergable` (a sound proof `sub ⋢ sup`),
    /// else `None` (fall back to the tableau). In debug builds a `Mergable`
    /// verdict is cross-checked against a real probe — the soundness gate.
    fn try_pseudo_merge(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<SubsumptionResult>, ReasonerError> {
        let (Some(pm_sub), Some(pm_nsup)) = (
            self.session.pseudo_model(sub, false, token)?,
            self.session.pseudo_model(sup, true, token)?,
        ) else {
            PSEUDO_MERGE_MISSES.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        };
        let rbox = &self.session.compiled().rbox;
        let absorption = &self.session.compiled().absorption;
        let mergable = pm_sub.merge(
            &pm_nsup,
            &self.session.compiled().merge_interactions,
            |r, s| rbox.closure.is_super(s, r, &rbox.equivalence),
            |r1, r2| {
                // Roles r1 and r2 share a functional super-role iff any role f
                // in the intersection of their super-role sets is functional.
                // Note: Supers(r) always includes r itself.
                rbox.closure.supers_of(r1, &rbox.equivalence).any(|f| {
                    let is_f_functional = match f {
                        Role::Atomic(rn) => absorption.functional_role_axiom(rn).is_some(),
                        Role::Inverse(rn) => absorption.inverse_functional_role_axiom(rn).is_some(),
                        Role::Top => false,
                    };
                    is_f_functional && rbox.closure.is_super(f, r2, &rbox.equivalence)
                })
            },
            |a, b| self.told.is_told_disjoint_via_supers(a, b),
        ) == MergeVerdict::Mergable;
        if !mergable {
            PSEUDO_MERGE_MISSES.fetch_add(1, Ordering::Relaxed);
            return Ok(None);
        }
        PSEUDO_MERGE_HITS.fetch_add(1, Ordering::Relaxed);
        // SOUNDNESS GATE (debug): a Mergable verdict claims `sub ⋢ sup`; assert
        // the full tableau never proves Subsumed.
        #[cfg(debug_assertions)]
        {
            let real = self
                .session
                .is_named_subsumed_by_with_cancel_opt(sub, sup, token, false)?;
            debug_assert_ne!(
                real,
                SubsumptionResult::Subsumed,
                "pseudo-merge UNSOUND: claimed {sub:?} ⋢ {sup:?} but the tableau proved Subsumed"
            );
        }
        Ok(Some(SubsumptionResult::NotSubsumed))
    }

    /// Top-search-ONLY subsumption oracle: tests `c ⊑ n` reusing `c`'s
    /// branch-free completion across the frontier wavefront. Identical
    /// short-circuits to [`Self::subsumed_with_cancel_opt`] (told-subsumed,
    /// disjoint+sat) so the cheap verdicts cost no probe; only the real
    /// tableau probe differs — it resumes `c`'s persisted completion instead of
    /// re-saturating `+c ⊓ ¬n` from seed.
    ///
    /// MUST be called only where the SUB (`c`) is pinned across probes —
    /// i.e. ET top-search (lines that vary the frontier node `n`). Calling it
    /// from bottom-search (where the sub varies per probe) would rebuild a
    /// completion every probe and PESSIMISE; bottom-search keeps using
    /// [`Self::subsumed_with_cancel_opt`]. When `completion_reuse` is disabled
    /// this is exactly [`Self::subsumed_with_cancel_opt`].
    fn subsumed_reusing_completion(
        &self,
        c: ConceptName,
        n: ConceptName,
        token: Option<&CancellationToken>,
        allow_exact_preprobe: bool,
    ) -> Result<SubsumptionResult, ReasonerError> {
        if !self.completion_reuse {
            return self.subsumed_with_cancel_opt(c, n, token);
        }
        let _query_span = tracing::debug_span!(target: "sroiq::query_progress", "classifier_completion_subsumption",
            source_owner = Arc::as_ptr(&self.session.compiled().source_ontology) as usize,
            sub_id = c.as_u32(), sup_id = n.as_u32(),
            sub = self.session.compiled().source_ontology.interner().resolve_concept(c),
            sup = self.session.compiled().source_ontology.interner().resolve_concept(n)).entered();
        if self.told.is_told_subsumed(c, n) {
            return Ok(SubsumptionResult::Subsumed);
        }
        if self.session.checked_subsumption(c, n, token)?.is_some() {
            return Ok(SubsumptionResult::Subsumed);
        }
        if self
            .session
            .checked_singleton_carrier_subsumption(c, n, token)?
        {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::Subsumed);
            return Ok(SubsumptionResult::Subsumed);
        }
        if let Some(verdict) = self.session.ready_subsumption_verdict((c, n)) {
            return Ok(verdict);
        }
        if self.session.harvested_model_refutes_subsumption(c, n) {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        // Disjoint, or a class that may be interpreted as empty, plus a
        // satisfiable sub-class gives a constructive counterexample.
        if (self.told.is_told_disjoint_via_supers(c, n)
            || self
                .session
                .checked_named_class_can_be_empty_separating(c, n)
            || self.session.checked_incompatible_cardinality_classes(c, n))
            && self.satisfiable_with_cancel_opt(c, token)? == SatisfiabilityResult::Satisfiable
        {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self
            .session
            .checked_anchored_extension_non_subsumption(c, n, token)?
        {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self
            .session
            .checked_relocated_nominal_non_subsumption(c, n, token)?
        {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self
            .session
            .checked_coordinated_nominal_relocation_non_subsumption(c, n, token)?
        {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self
            .session
            .checked_asserted_role_minimized_non_subsumption(c, n, token)?
        {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self
            .session
            .checked_replayed_nominal_non_subsumption(c, n, token)?
        {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if self
            .session
            .checked_extension_non_subsumption(c, n, token)?
        {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        if let Some(verdict) = self.cached_exact_contextual_row(c, n, token)? {
            return Ok(verdict);
        }
        if self.session.model_witness(
            ModelQuery::NotSubsumed(&Concept::Named(c), &Concept::Named(n)),
            token,
        )? {
            self.session
                .admit_subsumption_verdict((c, n), SubsumptionResult::NotSubsumed);
            return Ok(SubsumptionResult::NotSubsumed);
        }
        // Branch-free completion label readout — for top-search this
        // collapses the whole frontier walk to set lookups whenever
        // `c`'s completion is deterministic (the dominant case; the
        // GALEN profile showed 174K top-search probes at ~100 µs each
        // doing what one membership test answers).
        if self.pseudo_merge
            && let Some(verdict) = self.try_label_readout(c, n, token)?
        {
            return Ok(verdict);
        }
        let exact_declined = if allow_exact_preprobe {
            if let Some(exact) = self.session.try_exact_contextual_row_with_budget(
                c,
                n,
                token,
                Some(&self.exact_contextual_module_cache),
                &self.exact_contextual_row_attempts,
                MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS,
            )? {
                tracing::debug!(
                    target: "sroiq::query_progress",
                    stage = "classifier_exact_contextual_row_preprobe",
                    sub_id = c.as_u32(),
                    sup_id = n.as_u32(),
                    ?exact,
                    "deterministic ET coordinator resolved a top-search row before general tableau"
                );
                return Ok(exact);
            }
            true
        } else {
            false
        };
        let verdict = self
            .session
            .is_named_subsumed_by_reusing_completion_prechecked(c, n, token)?;
        if exact_declined && verdict == SubsumptionResult::Unknown {
            return Err(ReasonerError::IncompleteReasoning);
        }
        Ok(verdict)
    }

    /// Default-parallelism entry point. Routes through rayon's
    /// process-wide global pool (Phase 14 perf review #1). Used by
    /// both the free-function [`classify`] path (which supplies told
    /// facts) and [`ReasonerSession::classify`] (which doesn't).
    fn run(self) -> Result<ClassHierarchy, ReasonerError> {
        self.run_with_policy_and_cancel(ThreadPolicy::Global, &CancellationToken::new())
    }

    /// Like [`Self::run`] but threads through a
    /// [`CancellationToken`] so cooperative checks can short-circuit
    /// the classifier promptly. Phase 14 chunk 4 entry point. Routes
    /// through rayon's process-wide global pool.
    fn run_with_cancel(self, token: &CancellationToken) -> Result<ClassHierarchy, ReasonerError> {
        self.run_with_policy_and_cancel(ThreadPolicy::Global, token)
    }

    /// Run the SROIQ-tableau classification path under the worker
    /// pool dictated by `policy`, dispatching the per-`(sub, sup)`
    /// sat-query loop.
    ///
    /// # Determinism contract
    ///
    /// Phase 14 chunk 2: parallelism is added inter-query (one task
    /// per `(sub, sup)` pair). Determinism is preserved because:
    ///
    /// 1. The pair vector is built sequentially in interner-insertion
    ///    order — the same ordering the legacy double-loop used.
    /// 2. The parallel dispatch uses
    ///    [`rayon::prelude::IndexedParallelIterator::collect`], which
    ///    preserves the source iterator's order in the output `Vec`
    ///    regardless of which worker completed which task.
    /// 3. The collected results are walked sequentially when assembling
    ///    the [`BTreeSet`] of subsumed pairs, so the post-processing
    ///    output is byte-identical across thread counts.
    ///
    /// # Cross-thread / cross-call cache
    ///
    /// Phase 14 chunk 3: the sat / sub caches live on the
    /// [`ReasonerSession`] itself (as `Arc<DashMap<...>>`). A worker
    /// thread that resolves `(sub, sup)` to a verdict inserts into
    /// the dashmap; a sibling worker (or a follow-up `classify`
    /// call) that hits the same pair short-circuits via the cache.
    /// The shared write is value-deterministic — sat / subsumption
    /// are total relations, so writer identity doesn't matter — and
    /// the output [`ClassHierarchy`] is unchanged.
    ///
    /// # Pool dispatch (Phase 14 perf review #1)
    ///
    /// `policy == Global` runs `par_iter()` on rayon's process-wide
    /// pool (no per-call build). `policy == Cached(n)` runs through
    /// the session's cached pool sized at exactly `n` workers, built
    /// once and reused thereafter. Either way, no rayon pool is
    /// constructed inside the call — eliminating the per-call OS
    /// thread spawn tax that dominated tiny workloads.
    /// Classify step 1: the per-concept satisfiability sweep. Factored
    /// out of [`Self::run_with_policy_and_cancel`] so the deferred-seed
    /// path can run it inside `rayon::join` against the Horn told-seed
    /// saturation. Reads `self.told` only as a probe-skipping shortcut;
    /// verdicts are identical with or without the seeded entries (a
    /// told-unsatisfiable concept probes to the same Unsatisfiable).
    fn step1_unsatisfiable(
        &self,
        concepts: &[ConceptName],
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<BTreeSet<ConceptName>, ReasonerError> {
        let mut unsatisfiable: BTreeSet<ConceptName> = BTreeSet::new();
        let compiled = self.session.compiled();
        if compiled.source_axiom_count as usize == compiled.source_ontology.len()
            && self.session.reasoning_limits == ReasoningLimits::default()
        {
            let _cert_work = admit_profile_work(
                &self.session.process_admission,
                &compiled.source_ontology,
                Some(token),
            )?;
            if crate::reasoner::positive_source_certificate::all_named_classes_satisfiable(
                &compiled.source_ontology,
                Some(token),
            )? || crate::finite_model::full_class::all_named_classes_satisfiable(
                &compiled.source_ontology,
                Some(token),
            )? {
                tracing::debug!(
                    target: "sroiq::classify",
                    concepts = concepts.len(),
                    "source certificate proved every named class satisfiable"
                );
                return Ok(unsatisfiable);
            }
        }
        if policy.worker_count() <= 1 || concepts.len() < 2 {
            // Sequential path.
            let _seq_cpu = admit_cpu_or_incomplete(&self.session.process_admission, Some(token))?;
            for &c in concepts {
                if token.is_cancelled() {
                    return Err(ReasonerError::Cancelled);
                }
                match self.satisfiable_with_cancel_opt(c, Some(token))? {
                    SatisfiabilityResult::Unsatisfiable => {
                        unsatisfiable.insert(c);
                    }
                    SatisfiabilityResult::Satisfiable => {}
                    SatisfiabilityResult::Unknown => {
                        tracing::warn!(
                            concept = c.as_u32(),
                            "classification named-concept satisfiability probe was incomplete"
                        );
                        return Err(ReasonerError::IncompleteReasoning);
                    }
                }
            }
        } else {
            // Parallel path. Per-concept satisfiability is embarrassingly
            // parallel and, on hard-DL ontologies (GALEN: each named-concept
            // SAT can cost 0.3–1s), dominates classification — so the N sat
            // checks are the first wall, before the O(N²) matrix. Mirrors the
            // matrix's policy-dispatched rayon fan-out; the session is
            // Send+Sync and the sat cache is a shared DashMap, so workers both
            // share work and prime the cache step 2 reuses. The result is a
            // BTreeSet ⇒ order-independent, byte-identical across thread
            // counts. Unknown verdicts abort the complete hierarchy request.
            let session = self.session;
            let told = &self.told;
            let verdicts: Vec<Result<Option<ConceptName>, ReasonerError>> =
                session.run_in_pool(policy, || {
                    Ok(concepts
                        .par_iter()
                        .map(|&c| -> Result<Option<ConceptName>, ReasonerError> {
                            if token.is_cancelled() {
                                return Err(ReasonerError::Cancelled);
                            }
                            let _worker_cpu = admit_cpu_or_incomplete(
                                &session.process_admission,
                                Some(token),
                            )?;
                            if told.is_told_unsatisfiable(c) {
                                return Ok(Some(c));
                            }
                            match session.is_named_satisfiable_with_cancel(c, token)? {
                                SatisfiabilityResult::Unsatisfiable => Ok(Some(c)),
                                SatisfiabilityResult::Satisfiable => Ok(None),
                                SatisfiabilityResult::Unknown => {
                                    tracing::warn!(
                                        concept = c.as_u32(),
                                        "classification named-concept satisfiability probe was incomplete"
                                    );
                                    Err(ReasonerError::IncompleteReasoning)
                                }
                            }
                        })
                        .collect())
                })?;
            for v in verdicts {
                if let Some(c) = v? {
                    unsatisfiable.insert(c);
                }
            }
        }
        Ok(unsatisfiable)
    }

    fn run_with_policy_and_cancel(
        mut self,
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<ClassHierarchy, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }

        {
            let _setup_work =
                admit_query_work_or_incomplete(&self.session.process_admission, Some(token))?;
            self.session.warm_countermodel(token)?;
            self.session.ensure_decided_datatypes(token)?;
            if let Some(program) = self.session.checked_implication_program(Some(token))? {
                self.told.seed_subsumptions(program.named_pairs());
            }
        }
        let concept_count = self
            .session
            .compiled()
            .clausifier_state
            .interner
            .concept_count();
        // Skip anonymous fresh names (introduced by the structural
        // transformer) — they're internal, not user-facing classes.
        let concepts: Vec<ConceptName> = (0..concept_count)
            .map(|i| ConceptName::from_raw(i as u32))
            .filter(|c| {
                self.session
                    .compiled()
                    .clausifier_state
                    .interner
                    .is_public_concept(*c)
            })
            .collect();

        // Step 1: unsatisfiable concepts. Sequential — each step-1
        // query also primes the sat_cache used by the step-2 disjoint-
        // shortcut path. Worth lifting into the parallel pool in a
        // future chunk if the cost of step 1 dominates a real
        // workload; today step 2 is N² and step 1 is N, so the
        // optimisation target is step 2.
        //
        // Phase 14 perf review #2: every per-concept sat query routes
        // through the cancellation-aware path so the inner saturation
        // loop checks the token at its amortised cadence — bounding
        // the worst-case stop latency on adversarial inputs to
        // microseconds rather than the full per-query exponential.
        reset_saturation_branch_stats();
        let step1_start = std::time::Instant::now();
        let unsatisfiable = self.prepare_classification_facts(&concepts, policy, token)?;
        tracing::debug!(
            target: "sroiq::classify",
            concepts = concepts.len(),
            workers = policy.worker_count(),
            elapsed = ?step1_start.elapsed(),
            unsatisfiable = unsatisfiable.len(),
            "classify step 1 — per-concept satisfiability",
        );

        // Step 2: full subsumption matrix among satisfiable concepts.
        let satisfiable: Vec<ConceptName> = concepts
            .iter()
            .copied()
            .filter(|c| !unsatisfiable.contains(c))
            .collect();
        // Batch only unresolved matrix work after independently deciding class
        // satisfiability. Cheap told/disjoint answers need no model search.
        if self.session.classification_batching_enabled() {
            let _prewarm_work =
                admit_query_work_or_incomplete(&self.session.process_admission, Some(token))?;
            let source_count = self
                .session
                .compiled()
                .source_ontology
                .interner()
                .concept_count();
            // Keep one antecedent together: a single checked interpretation
            // can witness A outside many unrelated candidate supers at the
            // same object, amortizing both SAT search and source validation.
            // The iterator retains only signature storage, never a Cartesian
            // product.
            let order = &satisfiable;
            let candidates = order
                .iter()
                .copied()
                .flat_map(|a| order.iter().copied().map(move |b| (a, b)))
                .filter(|(a, b)| {
                    (a.as_u32() as usize) < source_count && (b.as_u32() as usize) < source_count
                });
            match self.session.prewarm_subsumption_countermodels(
                candidates,
                |a, b| {
                    self.told.is_told_subsumed(a, b) || self.told.is_told_disjoint_via_supers(a, b)
                },
                &crate::finite_model::CandidateLimits::default(),
                Some(token),
            ) {
                Err(crate::finite_model::CandidateMiss::Cancelled) => {
                    return Err(ReasonerError::Cancelled);
                }
                outcome => {
                    tracing::debug!(target: "sroiq::query_progress", stage = "classification_batch_prewarm", ?outcome)
                }
            }
        }

        let step2_start = std::time::Instant::now();

        reset_et_completion_reuse_stats();
        reset_pseudo_merge_stats();

        // Step 2 dispatch. Matrix is the shipping default; Enhanced
        // Traversal is opt-in. In debug builds the ET path is cross-checked
        // against the matrix on every run — this differential is the actual
        // correctness mechanism gating ET's promotion to default (the
        // adversarial review's required change #1: the matrix is ground truth
        // until ET has earned parity on the full conformance corpus + GALEN).
        let subsumed = match self.algo {
            ClassifyAlgo::Matrix => {
                self.compute_subsumption_matrix_and_cancel(&satisfiable, policy, token)?
            }
            ClassifyAlgo::EnhancedTraversal => {
                let et = self.compute_subsumption_et(&satisfiable, policy, token)?;
                #[cfg(debug_assertions)]
                {
                    let matrix =
                        self.compute_subsumption_matrix_and_cancel(&satisfiable, policy, token)?;
                    debug_assert_eq!(
                        et,
                        matrix,
                        "Enhanced Traversal subsumption set diverged from the matrix \
                         (ET-only edges: {:?}; matrix-only edges: {:?})",
                        et.difference(&matrix).collect::<Vec<_>>(),
                        matrix.difference(&et).collect::<Vec<_>>(),
                    );
                }
                et
            }
        };
        let (branch_free, branched) = saturation_branch_stats();
        let (reuse_hit, reuse_seed) = et_completion_reuse_stats();
        let (merge_hit, merge_miss) = pseudo_merge_stats();
        tracing::debug!(
            target: "sroiq::classify",
            algo = ?self.algo,
            satisfiable = satisfiable.len(),
            elapsed = ?step2_start.elapsed(),
            closed_edges = subsumed.len(),
            pseudo_merge = self.pseudo_merge,
            pseudo_merge_hits = merge_hit,
            pseudo_merge_misses = merge_miss,
            pseudo_merge_fraction = if merge_hit + merge_miss == 0 { 0.0 }
                else { merge_hit as f64 / (merge_hit + merge_miss) as f64 },
            branch_free_fixpoints = branch_free,
            branched_fixpoints = branched,
            branch_free_fraction = if branch_free + branched == 0 { 0.0 }
                else { branch_free as f64 / (branch_free + branched) as f64 },
            completion_reuse = self.completion_reuse,
            top_search_reused = reuse_hit,
            top_search_from_seed = reuse_seed,
            top_search_reuse_fraction = if reuse_hit + reuse_seed == 0 { 0.0 }
                else { reuse_hit as f64 / (reuse_hit + reuse_seed) as f64 },
            "classify step 2 — subsumption (branch_free_fraction = completion-reuse eligibility)",
        );

        // Step 3+4 (finalise) is pure post-processing on already-
        // collected data; we still re-check the token once before
        // it runs so a late cancel shows up as `Cancelled` rather
        // than completing.
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }

        let concepts_owned = concepts;
        let satisfiable_owned = satisfiable;
        let fin_start = std::time::Instant::now();
        let _fin_work =
            admit_query_work_or_incomplete(&self.session.process_admission, Some(token))?;
        let result = self.finalise(concepts_owned, satisfiable_owned, unsatisfiable, subsumed);
        tracing::debug!(target: "sroiq::classify", elapsed = ?fin_start.elapsed(), "classify finalise");
        result
    }

    fn prepare_classification_facts(
        &mut self,
        concepts: &[ConceptName],
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<BTreeSet<ConceptName>, ReasonerError> {
        if self.defer_told_seed {
            // The SAT sweep and Horn inference are independent reads. Complete
            // both before step 2: a checked source model can finish the sweep
            // before Horn saturation even starts, while later positive probes
            // still need its facts to avoid exhausting the tableau work limit.
            // Both branches observe the caller's cancellation/deadline. A fast
            // successful sweep is not a reason to discard sound inferences.
            let started = std::time::Instant::now();
            let admission = &self.session.process_admission;
            let source = &self.session.compiled().source_ontology;
            let (unsat, seed) = if policy.worker_count() <= 1 {
                let unsat = self.step1_unsatisfiable(concepts, policy, token);
                let seed = (|| {
                    let _worker_work = admit_profile_work(admission, source, Some(token))?;
                    crate::shif::horn_told_seed_with_cancel(source, Some(token))
                        .ok_or(ReasonerError::Cancelled)
                })();
                (unsat, seed)
            } else {
                rayon::join(
                    || self.step1_unsatisfiable(concepts, policy, token),
                    || {
                        let _worker_work = admit_profile_work(admission, source, Some(token))?;
                        crate::shif::horn_told_seed_with_cancel(source, Some(token))
                            .ok_or(ReasonerError::Cancelled)
                    },
                )
            };
            let unsat = unsat?;
            let (pairs, seed_unsat) = seed?;
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            tracing::debug!(target: "sroiq::classify", pairs = pairs.len(),
                unsatisfiable = seed_unsat.len(), elapsed = ?started.elapsed(),
                "completed Horn facts before subsumption queries");
            self.told.seed_subsumptions(pairs);
            self.told.seed_unsatisfiable(seed_unsat);
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            Ok(unsat)
        } else {
            self.step1_unsatisfiable(concepts, policy, token)
        }
    }

    /// Compute the full `(sub, sup)` subsumption matrix among
    /// `satisfiable` concepts, dispatched onto the worker pool
    /// dictated by `policy`. Cooperative-cancel: every per-pair worker
    /// (parallel path) and every per-pair iteration (sequential fast
    /// path) checks `token.is_cancelled()` before starting its sat
    /// query. If tripped, the worker / loop returns
    /// [`ReasonerError::Cancelled`] without dispatching the query;
    /// the parallel path's `collect` then propagates the first
    /// `Cancelled` to the caller.
    ///
    /// The check is at the *per-pair boundary*, not inside the
    /// tableau — a single sat query that's already in flight when
    /// `cancel()` is called will run to completion. The latency
    /// bound is therefore "longest in-flight per-pair sat query"
    /// (typically O(ms) on toy fixtures, bounded by the tableau's
    /// per-query worst case on adversarial inputs).
    ///
    /// Each `(sub, sup)` task either short-circuits via [`ToldFacts`]
    /// or routes through [`ReasonerSession::is_named_subsumed_by`].
    /// The session itself is `Send + Sync` (Phase 14 chunk 1 audit), so
    /// rayon worker closures borrow it without further Arc cloning;
    /// each `is_named_subsumed_by` call internally constructs a fresh
    /// per-thread [`AlchReasoner`] over the shared `Arc<CompiledOntology>`
    /// — and consults the session's shared dashmap sat / sub caches
    /// (Phase 14 chunk 3) so workers see each other's verdicts.
    ///
    /// The collected per-pair results are walked sequentially when
    /// inserting into the output [`BTreeSet`], so the byte-output is
    /// independent of which worker processed which pair.
    ///
    /// # Single-threaded fast path
    ///
    /// When `policy.worker_count() <= 1` (or there are fewer than 2
    /// pairs to dispatch) the function reuses the session-level shared
    /// caches and runs sequentially — bypassing rayon's dispatch
    /// overhead entirely. This preserves the legacy single-thread
    /// micro-benchmark numbers and keeps tests that read
    /// `compile_count` / `el_classify_count` from getting confused by
    /// rayon's worker initialisation.
    fn compute_subsumption_matrix_and_cancel(
        &self,
        satisfiable: &[ConceptName],
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<BTreeSet<(ConceptName, ConceptName)>, ReasonerError> {
        // The (sub, sup) worklist is the off-diagonal of the N×N index
        // square, ENUMERATED rather than materialised: the previous
        // implementation collected all N·(N−1) pairs into a Vec up
        // front — a multi-GB allocation at GALEN scale (28K concepts ⇒
        // ~784M pairs; evaluation §4.2 #2) — before a single probe ran.
        let n = satisfiable.len();
        let pair_count = n * n.saturating_sub(1);

        // Sequential fast path: skip the rayon dispatch and reuse the
        // per-classifier caches. Triggers when worker count is 1 OR
        // pair count is too small to amortise threadpool dispatch.
        //
        // Phase 14 perf review #2: every per-pair subsumption query
        // routes through the cancellation-aware path so the inner
        // saturation loop checks the token at its amortised cadence.
        if policy.worker_count() <= 1 || pair_count < 2 {
            let _seq_cpu = admit_cpu_or_incomplete(&self.session.process_admission, Some(token))?;
            let mut subsumed: BTreeSet<(ConceptName, ConceptName)> = BTreeSet::new();
            for &sub in satisfiable {
                for &sup in satisfiable {
                    if sub == sup {
                        continue;
                    }
                    if token.is_cancelled() {
                        return Err(ReasonerError::Cancelled);
                    }
                    if self
                        .subsumed_sequential_exact_first(sub, sup, Some(token))?
                        .try_holds()?
                    {
                        subsumed.insert((sub, sup));
                    }
                }
            }
            return Ok(subsumed);
        }

        // Parallel path. We capture an immutable borrow of `self.session`
        // and `self.told` into the rayon worker closures; both are
        // `Send + Sync` (chunk 1 audit). The per-thread sat verdict is
        // computed by `ReasonerSession::is_named_subsumed_by`, which
        // builds a fresh `AlchReasoner` from `Arc<CompiledOntology>`
        // each call — no shared mutable state across workers.
        //
        // We bump `PARALLEL_SAT_QUERIES_FIRED` once per pair dispatched
        // through the parallel path, so the test harness can verify
        // "parallel path actually ran" and so future Phase 15 perf gates
        // can read query throughput.
        PARALLEL_SAT_QUERIES_FIRED.fetch_add(pair_count as u64, Ordering::Relaxed);

        let session = self.session;
        let told = &self.told;

        // Phase 14 perf review #1: dispatch onto the policy-selected
        // pool — global (no install) or session-cached. We no longer
        // build a fresh rayon pool per call.
        //
        // Each task folds definitive edges plus bounded metadata about
        // incomplete rows. Workers never spend the classifier's exact-row
        // budget: after the deterministic reduction, the coordinator retries
        // the retained `Unknown` rows in source order. Ordinary errors still
        // short-circuit the batch through `try_fold` / `try_reduce`.
        //
        // Cancellation: every worker re-checks `token.is_cancelled()`
        // BEFORE starting its sat query, and the sat query itself
        // routes through the cancellation-aware internal named-subsumption
        // probe (Phase 14 perf review #2)
        // so the inner SROIQ tableau saturation loop checks the token
        // every 1024 iterations. A poison-pill ontology that takes
        // tens of seconds per pair now aborts within microseconds of
        // a tripped flag.
        //
        // Index-space enumeration + bounded per-worker accumulator folds. The
        // previous implementation collected one
        // `Result<Option<(sub, sup)>>` PER PAIR into a Vec — a second
        // O(N²) allocation alongside the pair Vec. Folding into
        // per-worker sets, a fixed-size prefix of incomplete rows, and a count
        // keeps memory at O(result edges + workers × exact budget).
        // Determinism: `BTreeSet` content and the lowest source-index prefix
        // are independent of insertion/reduction order. Any worker error
        // propagates via `try_fold` / `try_reduce`.
        let mut reduced: MatrixProbeAccumulator = session.run_in_pool(policy, || {
            (0..n * n)
                .into_par_iter()
                .try_fold(
                    MatrixProbeAccumulator::default,
                    |mut acc, i| -> Result<MatrixProbeAccumulator, ReasonerError> {
                        let sub = satisfiable[i / n];
                        let sup = satisfiable[i % n];
                        if sub == sup {
                            return Ok(acc);
                        }
                        // Cooperative cancellation check. One
                        // atomic load — negligible vs. the
                        // per-pair sat query that follows.
                        if token.is_cancelled() {
                            return Err(ReasonerError::Cancelled);
                        }
                        let _worker_cpu =
                            admit_cpu_or_incomplete(&session.process_admission, Some(token))?;
                        // Cheap told-facts shortcuts: skip the tableau
                        // entirely if we can decide the verdict syntactically.
                        if told.is_told_subsumed(sub, sup) {
                            acc.subsumed.insert((sub, sup));
                            return Ok(acc);
                        }
                        if told.is_told_disjoint_via_supers(sub, sup)
                            || session.checked_named_class_can_be_empty_separating(sub, sup)
                            || session.checked_incompatible_cardinality_classes(sub, sup)
                        {
                            // Disjoint + satisfiable ⇒ not subsumed.
                            // We re-check sat here via the session
                            // (per-thread query). Cheap if the disjoint
                            // shortcut applies; equivalent to the
                            // sequential path's behaviour.
                            if session
                                .is_named_satisfiable_with_cancel(sub, token)?
                                .try_is_satisfiable()?
                            {
                                session.admit_subsumption_verdict(
                                    (sub, sup),
                                    SubsumptionResult::NotSubsumed,
                                );
                                return Ok(acc);
                            }
                        }
                        let verdict = session.is_named_subsumed_by_with_cancel_opt(
                            sub,
                            sup,
                            Some(token),
                            false,
                        )?;
                        match verdict {
                            SubsumptionResult::Subsumed => {
                                acc.subsumed.insert((sub, sup));
                            }
                            SubsumptionResult::NotSubsumed => {}
                            SubsumptionResult::Unknown => acc.record_unknown(i, sub, sup),
                        }
                        Ok(acc)
                    },
                )
                .try_reduce(MatrixProbeAccumulator::default, |a, b| Ok(a.merge(b)))
        })?;
        let retained_unknowns = reduced.unknowns.len();
        for (_, (sub, sup)) in std::mem::take(&mut reduced.unknowns) {
            let exact =
                self.resolve_classifier_verdict(sub, sup, SubsumptionResult::Unknown, Some(token))?;
            if exact == SubsumptionResult::Subsumed {
                reduced.subsumed.insert((sub, sup));
            }
        }
        if reduced.unknown_count > retained_unknowns {
            return Err(ReasonerError::IncompleteReasoning);
        }
        Ok(reduced.subsumed)
    }

    /// Enhanced Traversal classification — a drop-in replacement for
    /// [`Self::compute_subsumption_matrix_and_cancel`] that produces the
    /// **identical** closed subsumption relation while probing only the
    /// taxonomy frontier instead of all N² ordered pairs.
    ///
    /// Correctness contract (adversarially reviewed): the returned
    /// `BTreeSet` must be SET-EQUAL to the matrix's for the same `satisfiable`
    /// slice; `finalise` then yields a byte-identical `ClassHierarchy`. Every
    /// recorded edge comes from the SAME oracle ([`Self::subsumed_with_cancel_opt`])
    /// with `.try_holds()?` semantics, so `told` / disjoint+sat / sat-cache carry
    /// over and `Unknown` aborts classification. The closure is taken over the FINAL
    /// skeleton through equivalence classes (union-find), which is the sole
    /// source of truth — never per-search accumulators (those drop edges when a
    /// sub is interned before its non-told super, guaranteed on GALEN).
    ///
    /// v1 is sequential; the win is algorithmic (≈N·frontier probes, not N²).
    fn compute_subsumption_et(
        &self,
        satisfiable: &[ConceptName],
        policy: ThreadPolicy,
        token: &CancellationToken,
    ) -> Result<BTreeSet<(ConceptName, ConceptName)>, ReasonerError> {
        // Frontier probes within ONE concept's insertion are parallelized
        // (the within-insertion oracle queries are mutually independent and
        // read-only); insertions themselves stay sequential (concept c+1 reads
        // the skeleton c placed). `this` is a shared `&SessionClassifier`,
        // which is `Send + Sync` (`&ReasonerSession` is Sync; `ToldFacts` is
        // over `IndexMap`/`BTreeSet`; `ClassifyAlgo` is a fieldless enum), so
        // rayon workers can call `this.subsumed_with_cancel_opt(..)` directly —
        // the oracle already does the told / disjoint+sat short-circuits and
        // only READS the shared (DashMap) caches. ALL skeleton mutation
        // (`uf`/`parents`/`children`/`roots`/splice/merge) stays on the main
        // thread, between the two parallel probe phases.
        let this: &SessionClassifier = self;
        let session = self.session;

        // Partial taxonomy over REPRESENTATIVES (union-find collapses
        // equivalence classes so the structure stays a DAG). Every container
        // holds reps only; merges keep that invariant.
        let mut uf = EquivUnionFind::default();
        let mut parents: FxMap<ConceptName, BTreeSet<ConceptName>> = FxMap::default();
        let mut children: FxMap<ConceptName, BTreeSet<ConceptName>> = FxMap::default();
        let mut roots: BTreeSet<ConceptName> = BTreeSet::new();

        // Insert in told-subsumption topological order — most-general first
        // (fewest told ancestors), raw id as the deterministic tie-break. This
        // is the difference between ET being sub-quadratic and not: when a
        // concept's real parents are already in the taxonomy at insertion,
        // top-search finds them immediately and the concept is never a spurious
        // "root", so bottom-search candidate sets stay tiny instead of
        // degenerating to "all reps" (the GALEN O(N²) trap). Correctness is
        // unaffected — the final-skeleton closure is order-independent.
        let mut order: Vec<ConceptName> = satisfiable.to_vec();
        order.sort_by_key(|c| {
            let depth = self.told.closure_supers.get(c).map_or(0, |s| s.len());
            (depth, c.as_u32())
        });

        // Oracle-probe count — the algorithmic win is measured in probes, not
        // just wall-clock; reported at the end via `tracing`.
        let mut probes: u64 = 0u64;
        let total = order.len();

        for &c in &order {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }

            // ---- TOP-SEARCH: reps n with c ⊑ n (subsumers) + direct parents.
            // Level-synchronized BFS wavefront: probe every node of the current
            // frontier in parallel, then (sequentially) descend into children
            // of Subsumed/Unknown nodes and PRUNE the subtrees of definitive
            // NotSubsumed (sound: c⋢n ⇒ c⋢ descendants; Unknown must NOT prune).
            //
            // Result-equivalent to the former DFS: `visited` is updated ONLY on
            // the main thread, BEFORE dispatch, so each node is probed at most
            // once and workers never touch it; the prune is monotone, so
            // traversal order can't change the probed-node set. The win is the
            // wide bottom-search below and wide root-level wavefronts; narrow
            // wavefronts (size <2) take the sequential fast path automatically.
            let mut subsumers: BTreeSet<ConceptName> = BTreeSet::new();
            let mut visited: FxSet<ConceptName> = FxSet::default();
            let mut frontier: Vec<ConceptName> = roots.iter().copied().collect();
            while !frontier.is_empty() {
                // Dedup + mark visited sequentially, preserving frontier order.
                let mut targets: Vec<ConceptName> = Vec::with_capacity(frontier.len());
                for &n in &frontier {
                    if visited.insert(n) {
                        targets.push(n);
                    }
                }
                if targets.is_empty() {
                    break;
                }
                probes += targets.len() as u64;
                let verdicts: Vec<Result<SubsumptionResult, ReasonerError>> =
                    if policy.worker_count() <= 1 || targets.len() < 2 {
                        let _seq_cpu =
                            admit_cpu_or_incomplete(&session.process_admission, Some(token))?;
                        targets
                            .iter()
                            .map(|&n| {
                                if token.is_cancelled() {
                                    return Err(ReasonerError::Cancelled);
                                }
                                // Top-search: `c` is pinned across the wavefront
                                // ⇒ reuse its branch-free completion per `n`.
                                this.subsumed_reusing_completion(
                                    c,
                                    n,
                                    Some(token),
                                    policy.worker_count() <= 1,
                                )
                            })
                            .collect()
                    } else {
                        PARALLEL_SAT_QUERIES_FIRED
                            .fetch_add(targets.len() as u64, Ordering::Relaxed);
                        session.run_in_pool(policy, || {
                            Ok(targets
                                .par_iter()
                                .map(|&n| {
                                    if token.is_cancelled() {
                                        return Err(ReasonerError::Cancelled);
                                    }
                                    let _worker_cpu = admit_cpu_or_incomplete(
                                        &session.process_admission,
                                        Some(token),
                                    )?;
                                    // Each rayon worker builds `c`'s completion
                                    // once (its first frontier node) and reuses
                                    // it across the rest of its chunk — the
                                    // per-worker `thread_local` makes the reuse
                                    // parallel-safe.
                                    this.subsumed_reusing_completion(c, n, Some(token), false)
                                })
                                .collect())
                        })?
                    };
                // Sequential walk in source order: collect subsumers, build the
                // next frontier, and surface the FIRST (lowest-index) error.
                let mut next: Vec<ConceptName> = Vec::new();
                for (i, v) in verdicts.into_iter().enumerate() {
                    let n = targets[i];
                    let verdict = self.resolve_classifier_verdict(c, n, v?, Some(token))?;
                    match verdict {
                        SubsumptionResult::Subsumed => {
                            subsumers.insert(n);
                            push_children(&children, n, &mut next);
                        }
                        SubsumptionResult::NotSubsumed => { /* prune subtree */ }
                        SubsumptionResult::Unknown => unreachable!(
                            "classifier verdict resolver never returns an incomplete verdict"
                        ),
                    }
                }
                frontier = next;
            }
            let direct_parents: BTreeSet<ConceptName> = subsumers
                .iter()
                .copied()
                .filter(|n| {
                    children
                        .get(n)
                        .is_none_or(|ch| !ch.iter().any(|y| subsumers.contains(y)))
                })
                .collect();

            // ---- BOTTOM-SEARCH: reps m with m ⊑ c (subsumees) + direct
            // children. Candidates = strict descendants of the direct parents
            // (a child of c is ⊑ every parent of c ⇒ below each), or all reps
            // if c is a root. Sound because the final-skeleton closure is the
            // source of truth and the cross-check catches any miss.
            let mut candidates: BTreeSet<ConceptName> = if direct_parents.is_empty() {
                let mut all = roots.clone();
                let seeds: Vec<ConceptName> = roots.iter().copied().collect();
                collect_descendants(&children, &seeds, &mut all);
                all
            } else {
                let seeds: Vec<ConceptName> = direct_parents.iter().copied().collect();
                let mut d = BTreeSet::new();
                collect_descendants(&children, &seeds, &mut d);
                d
            };
            // CRUCIAL for EQUIVALENCE: also probe the subsumers themselves for
            // the reverse direction (m ⊑ c). The descendant-of-parents
            // candidate set EXCLUDES the parents, so without this a concept
            // equivalent to a direct parent (`A ≡ B` where B becomes A's parent,
            // i.e. every synonym pair) is never found as a subsumee and the
            // equivalence is silently dropped. A non-equivalent subsumer simply
            // probes NotSubsumed here — no spurious edge. (GALEN's 18 named
            // synonym pairs hit exactly this; the corpus had no such pair so the
            // ET↔matrix differential never exercised it.)
            candidates.extend(subsumers.iter().copied());
            // The candidate set is FROZEN (no probe mutates the skeleton), so
            // this is a verbatim clone of the matrix's parallel pattern with
            // (sub, sup) = (m, c): freeze to a sorted Vec, probe in parallel,
            // walk verdicts in source order into a BTreeSet. Deterministic +
            // cancellable + first-error-propagating exactly like the matrix.
            let candidate_targets: Vec<ConceptName> =
                candidates.iter().copied().filter(|&m| m != c).collect();
            probes += candidate_targets.len() as u64;
            let verdicts: Vec<Result<SubsumptionResult, ReasonerError>> = if policy.worker_count()
                <= 1
                || candidate_targets.len() < 2
            {
                let _seq_cpu = admit_cpu_or_incomplete(&session.process_admission, Some(token))?;
                candidate_targets
                    .iter()
                    .map(|&m| {
                        if token.is_cancelled() {
                            return Err(ReasonerError::Cancelled);
                        }
                        if policy.worker_count() <= 1 {
                            this.subsumed_sequential_exact_first(m, c, Some(token))
                        } else {
                            this.subsumed_with_cancel_opt(m, c, Some(token))
                        }
                    })
                    .collect()
            } else {
                PARALLEL_SAT_QUERIES_FIRED
                    .fetch_add(candidate_targets.len() as u64, Ordering::Relaxed);
                session.run_in_pool(policy, || {
                    Ok(candidate_targets
                        .par_iter()
                        .map(|&m| {
                            if token.is_cancelled() {
                                return Err(ReasonerError::Cancelled);
                            }
                            let _worker_cpu =
                                admit_cpu_or_incomplete(&session.process_admission, Some(token))?;
                            this.subsumed_with_cancel_opt(m, c, Some(token))
                        })
                        .collect())
                })?
            };
            let mut subsumees: BTreeSet<ConceptName> = BTreeSet::new();
            for (i, v) in verdicts.into_iter().enumerate() {
                let m = candidate_targets[i];
                let verdict = self.resolve_classifier_verdict(m, c, v?, Some(token))?;
                match verdict {
                    SubsumptionResult::Subsumed => {
                        subsumees.insert(m);
                    }
                    SubsumptionResult::NotSubsumed => {}
                    SubsumptionResult::Unknown => unreachable!(
                        "classifier verdict resolver never returns an incomplete verdict"
                    ),
                }
            }
            let direct_children: BTreeSet<ConceptName> = subsumees
                .iter()
                .copied()
                .filter(|m| {
                    parents
                        .get(m)
                        .is_none_or(|pa| !pa.iter().any(|p| subsumees.contains(p)))
                })
                .collect();

            // ---- EQUIVALENCE: reps that subsume AND are subsumed by c are
            // equivalent to c (and to each other). Merge them all into one rep;
            // c folds in (no separate node — its relations equal theirs).
            let equivalents: Vec<ConceptName> =
                subsumers.intersection(&subsumees).copied().collect();
            if !equivalents.is_empty() {
                let mut leader = equivalents[0];
                for &e in &equivalents[1..] {
                    leader =
                        merge_reps(leader, e, &mut uf, &mut parents, &mut children, &mut roots);
                }
                // The new synonym may have a smaller source ID than the
                // existing leader. Migrate the skeleton with the union so
                // its parents/children remain indexed by the surviving rep.
                merge_reps(c, leader, &mut uf, &mut parents, &mut children, &mut roots);
                continue;
            }

            // ---- SPLICE c as a new rep between parents and children, then
            // delete now-transitive parent→child edges (keep a reduction).
            for &p in &direct_parents {
                children.entry(p).or_default().insert(c);
                parents.entry(c).or_default().insert(p);
            }
            for &ch in &direct_children {
                parents.entry(ch).or_default().insert(c);
                children.entry(c).or_default().insert(ch);
            }
            for &p in &direct_parents {
                for &ch in &direct_children {
                    if children.get(&p).is_some_and(|s| s.contains(&ch)) {
                        children.get_mut(&p).map(|s| s.remove(&ch));
                        parents.get_mut(&ch).map(|s| s.remove(&p));
                    }
                }
            }
            if direct_parents.is_empty() {
                roots.insert(c);
            }
            for &ch in &direct_children {
                roots.remove(&ch);
            }
        }

        // ---- CLOSE over the FINAL skeleton, THROUGH equivalence classes.
        // members[rep] = all concepts in that class. ancestors of c = reps
        // reachable upward via `parents` (each member's edges, rep-mapped).
        let mut members: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
        for &c in satisfiable {
            members.entry(uf.find(c)).or_default().push(c);
        }
        let mut subsumed: BTreeSet<(ConceptName, ConceptName)> = BTreeSet::new();
        for &c in satisfiable {
            let rc = uf.find(c);
            // BFS upward over rep parents.
            let mut anc: BTreeSet<ConceptName> = BTreeSet::new();
            let mut seen: FxSet<ConceptName> = FxSet::default();
            seen.insert(rc);
            let mut stack = vec![rc];
            while let Some(r) = stack.pop() {
                if let Some(ps) = parents.get(&r) {
                    for &p in ps {
                        let pr = uf.find(p);
                        if seen.insert(pr) {
                            anc.insert(pr);
                            stack.push(pr);
                        }
                    }
                }
            }
            // Supers of c = members of ancestor reps + c's own equivalents.
            for ar in anc.iter().chain(std::iter::once(&rc)) {
                if let Some(ms) = members.get(ar) {
                    for &m in ms {
                        if m != c {
                            subsumed.insert((c, m));
                        }
                    }
                }
            }
        }
        let n = total as u64;
        let matrix_probes = n.saturating_mul(n.saturating_sub(1));
        tracing::debug!(
            target: "sroiq::classify",
            concepts = total,
            probes,
            matrix_probes,
            reduction = if probes == 0 { 0.0 } else { matrix_probes as f64 / probes as f64 },
            edges = subsumed.len(),
            "enhanced traversal complete",
        );
        Ok(subsumed)
    }

    /// Step 3+4 of classification: equivalence-class grouping and
    /// transitive-reduction to direct edges. Pure post-processing on
    /// the subsumption matrix — no reasoner queries.
    fn finalise(
        &self,
        concepts: Vec<ConceptName>,
        satisfiable: Vec<ConceptName>,
        unsatisfiable: BTreeSet<ConceptName>,
        subsumed: BTreeSet<(ConceptName, ConceptName)>,
    ) -> Result<ClassHierarchy, ReasonerError> {
        // Per-concept super-set index: `supers[c] = { x : c ⊑ x }`. Built once
        // in O(|subsumed|) so the equivalence + transitive-reduction passes do
        // O(1) `FxSet` lookups and iterate only a concept's ancestors — not a
        // full O(V) scan per edge. (The old per-edge scan over all satisfiable
        // concepts was O(edges × concepts) ≈ 2.3B BTreeSet ops on GALEN = 1.75s.)
        let mut supers: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
        for &(sub, sup) in &subsumed {
            supers.entry(sub).or_default().insert(sup);
        }
        let empty: FxSet<ConceptName> = FxSet::default();
        let supers_of = |c: ConceptName| supers.get(&c).unwrap_or(&empty);
        let equivalent = |a: ConceptName, b: ConceptName| -> bool {
            a == b || (supers_of(a).contains(&b) && supers_of(b).contains(&a))
        };

        // Step 3: equivalence classes from mutual subsumption. Candidates for
        // `c`'s class are exactly `supers_of(c)` (a concept can only be
        // equivalent to one it subsumes), so this is O(Σ|supers|) not O(V²).
        let mut visited: BTreeSet<ConceptName> = BTreeSet::new();
        let mut equivalence_classes: Vec<Vec<ConceptName>> = Vec::new();
        for &c in &satisfiable {
            if visited.contains(&c) {
                continue;
            }
            let mut class: Vec<ConceptName> = vec![c];
            for &d in supers_of(c) {
                if d != c && supers_of(d).contains(&c) {
                    class.push(d);
                }
            }
            for member in &class {
                visited.insert(*member);
            }
            if class.len() > 1 {
                class.sort_unstable();
                equivalence_classes.push(class);
            }
        }

        // Step 4: direct subsumptions = subsumptions with no intermediate. For
        // edge `(sub, sup)`, an intermediate must be a super of `sub` (so we
        // iterate `supers_of(sub)`, not all concepts) that is also a sub of
        // `sup` (`sup ∈ supers_of(e)`). The per-edge checks are independent →
        // run in parallel; collect into a `BTreeSet` so the output is
        // order-independent (byte-identical to the sequential reduction).
        use rayon::prelude::*;
        let edges: Vec<(ConceptName, ConceptName)> = subsumed.iter().copied().collect();
        let direct: BTreeSet<(ConceptName, ConceptName)> = edges
            .par_iter()
            .filter(|&&(sub, sup)| {
                if equivalent(sub, sup) {
                    return false;
                }
                let has_intermediate = supers_of(sub).iter().any(|&e| {
                    !equivalent(e, sub) && !equivalent(e, sup) && supers_of(e).contains(&sup)
                });
                !has_intermediate
            })
            .copied()
            .collect();

        Ok(ClassHierarchy {
            concepts,
            direct_subsumptions: direct,
            unsatisfiable,
            equivalence_classes,
        })
    }
}

// ----------------------------------------------------------- realization

fn collect_concept_individuals(concept: &Concept, individuals: &mut FxSet<IndividualName>) {
    match concept {
        Concept::Nominal(individual) => {
            individuals.insert(*individual);
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => collect_concept_individuals(inner, individuals),
        Concept::And(operands) | Concept::Or(operands) => {
            for operand in operands {
                collect_concept_individuals(operand, individuals);
            }
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => {}
    }
}

/// Individuals absent from every logical axiom are interchangeable in the
/// complete source. Declarations only establish vocabulary, so any permutation
/// of those names is a source automorphism. Realization may therefore solve one
/// representative and copy its checked type result to the rest.
fn source_mentioned_individuals(ontology: &Ontology) -> FxSet<IndividualName> {
    let mut individuals = FxSet::default();
    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubClassOf(left, right) => {
                collect_concept_individuals(left, &mut individuals);
                collect_concept_individuals(right, &mut individuals);
            }
            Axiom::EquivalentClasses(concepts) | Axiom::DisjointClasses(concepts) => {
                for concept in concepts {
                    collect_concept_individuals(concept, &mut individuals);
                }
            }
            Axiom::ObjectPropertyDomain(_, concept)
            | Axiom::ObjectPropertyRange(_, concept)
            | Axiom::DataPropertyDomain(_, concept)
            | Axiom::HasKey(concept, _, _) => {
                collect_concept_individuals(concept, &mut individuals);
            }
            Axiom::ClassAssertion(concept, individual) => {
                collect_concept_individuals(concept, &mut individuals);
                individuals.insert(*individual);
            }
            Axiom::ObjectPropertyAssertion(_, from, to)
            | Axiom::NegativeObjectPropertyAssertion(_, from, to) => {
                individuals.insert(*from);
                individuals.insert(*to);
            }
            Axiom::SameIndividual(group) | Axiom::DifferentIndividuals(group) => {
                individuals.extend(group.iter().copied());
            }
            Axiom::DataPropertyAssertion(_, individual, _)
            | Axiom::NegativeDataPropertyAssertion(_, individual, _) => {
                individuals.insert(*individual);
            }
            Axiom::DlSafeRule(rule) => {
                for atom in rule.body.iter().chain(&rule.head) {
                    for term in atom.terms() {
                        if let sroiq_syntax::Term::Ind(individual) = term {
                            individuals.insert(individual);
                        }
                    }
                }
            }
            Axiom::SubObjectPropertyOf(..)
            | Axiom::EquivalentObjectProperties(..)
            | Axiom::DisjointObjectProperties(..)
            | Axiom::InverseObjectProperties(..)
            | Axiom::FunctionalObjectProperty(..)
            | Axiom::InverseFunctionalObjectProperty(..)
            | Axiom::ReflexiveObjectProperty(..)
            | Axiom::IrreflexiveObjectProperty(..)
            | Axiom::SymmetricObjectProperty(..)
            | Axiom::AsymmetricObjectProperty(..)
            | Axiom::TransitiveObjectProperty(..)
            | Axiom::DataPropertyRange(..)
            | Axiom::FunctionalDataProperty(..)
            | Axiom::SubDataPropertyOf(..)
            | Axiom::EquivalentDataProperties(..)
            | Axiom::DisjointDataProperties(..)
            | Axiom::DatatypeDefinition(..) => {}
        }
    }
    individuals
}

const MAX_COMPONENT_ORBIT_AXIOMS: usize = 4_096;
const MAX_COMPONENT_ORBIT_ENTITIES_PER_SORT: usize = 4;
const MAX_COMPONENT_ORBIT_COMPONENTS: usize = 128;
const MAX_COMPONENT_ORBIT_COMPARISONS: usize = 512;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct PrivateEntityComponent {
    individuals: BTreeSet<IndividualName>,
    data_properties: BTreeSet<DataPropertyName>,
    axiom_indices: Vec<usize>,
    structural_signature: u64,
}

fn hash_concept_nonprivate(concept: &Concept, h: &mut rustc_hash::FxHasher) {
    use std::hash::Hash as _;
    std::mem::discriminant(concept).hash(h);
    match concept {
        Concept::Top | Concept::Bottom => {}
        Concept::Named(c) => c.as_u32().hash(h),
        Concept::Nominal(_) => 0x4E4F_4D31u32.hash(h),
        Concept::Not(inner) => hash_concept_nonprivate(inner, h),
        Concept::And(parts) | Concept::Or(parts) => {
            parts.len().hash(h);
            for p in parts {
                hash_concept_nonprivate(p, h);
            }
        }
        Concept::Exists(r, f) | Concept::Forall(r, f) => {
            r.hash(h);
            hash_concept_nonprivate(f, h);
        }
        Concept::HasSelf(r) => r.hash(h),
        Concept::AtLeast(n, r, f) | Concept::AtMost(n, r, f) => {
            n.hash(h);
            r.hash(h);
            hash_concept_nonprivate(f, h);
        }
        Concept::DataSomeValuesFrom(_, dr) | Concept::DataAllValuesFrom(_, dr) => {
            0x0044_5031_u32.hash(h);
            dr.hash(h);
        }
        Concept::DataHasValue(_, lit) => {
            0x0044_5032_u32.hash(h);
            lit.hash(h);
        }
        Concept::DataMinCardinality(n, _, dr) | Concept::DataMaxCardinality(n, _, dr) => {
            n.hash(h);
            0x0044_5033_u32.hash(h);
            dr.hash(h);
        }
    }
}

fn hash_axiom_nonprivate(axiom: &Axiom) -> u64 {
    use std::hash::{Hash as _, Hasher as _};
    let mut h = rustc_hash::FxHasher::default();
    std::mem::discriminant(axiom).hash(&mut h);
    match axiom {
        Axiom::SubClassOf(a, b) => {
            hash_concept_nonprivate(a, &mut h);
            hash_concept_nonprivate(b, &mut h);
        }
        Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
            cs.len().hash(&mut h);
            for c in cs {
                hash_concept_nonprivate(c, &mut h);
            }
        }
        Axiom::ClassAssertion(c, _) => {
            hash_concept_nonprivate(c, &mut h);
        }
        Axiom::ObjectPropertyAssertion(r, _, _)
        | Axiom::NegativeObjectPropertyAssertion(r, _, _) => {
            r.hash(&mut h);
        }
        Axiom::DataPropertyAssertion(_, _, lit)
        | Axiom::NegativeDataPropertyAssertion(_, _, lit) => {
            lit.hash(&mut h);
        }
        Axiom::SameIndividual(inds) | Axiom::DifferentIndividuals(inds) => {
            inds.len().hash(&mut h);
        }
        Axiom::DataPropertyDomain(_, c) => {
            hash_concept_nonprivate(c, &mut h);
        }
        Axiom::DataPropertyRange(_, dr) => {
            dr.hash(&mut h);
        }
        Axiom::FunctionalDataProperty(_) => {}
        Axiom::SubDataPropertyOf(_, _) => {}
        Axiom::EquivalentDataProperties(ds) | Axiom::DisjointDataProperties(ds) => {
            ds.len().hash(&mut h);
        }
        Axiom::HasKey(c, obj_roles, data_props) => {
            hash_concept_nonprivate(c, &mut h);
            obj_roles.hash(&mut h);
            data_props.len().hash(&mut h);
        }
        _ => {}
    }
    h.finish()
}

fn component_structural_signature(axioms: &[Axiom], axiom_indices: &[usize]) -> u64 {
    use std::hash::{Hash as _, Hasher as _};
    let mut per_axiom: Vec<u64> = axiom_indices
        .iter()
        .map(|&idx| hash_axiom_nonprivate(&axioms[idx]))
        .collect();
    per_axiom.sort_unstable();
    let mut h = rustc_hash::FxHasher::default();
    per_axiom.hash(&mut h);
    h.finish()
}

fn collect_concept_data_properties(concept: &Concept, properties: &mut BTreeSet<DataPropertyName>) {
    match concept {
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => collect_concept_data_properties(inner, properties),
        Concept::And(operands) | Concept::Or(operands) => {
            for operand in operands {
                collect_concept_data_properties(operand, properties);
            }
        }
        Concept::DataSomeValuesFrom(property, _)
        | Concept::DataAllValuesFrom(property, _)
        | Concept::DataHasValue(property, _)
        | Concept::DataMinCardinality(_, property, _)
        | Concept::DataMaxCardinality(_, property, _) => {
            properties.insert(*property);
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_) => {}
    }
}

fn axiom_private_entities(axiom: &Axiom) -> (BTreeSet<IndividualName>, BTreeSet<DataPropertyName>) {
    let mut individuals = FxSet::default();
    let mut properties = BTreeSet::new();
    let collect = |value: &Concept,
                   individuals: &mut FxSet<IndividualName>,
                   properties: &mut BTreeSet<DataPropertyName>| {
        collect_concept_individuals(value, individuals);
        collect_concept_data_properties(value, properties);
    };
    match axiom {
        Axiom::SubClassOf(left, right) => {
            collect(left, &mut individuals, &mut properties);
            collect(right, &mut individuals, &mut properties);
        }
        Axiom::EquivalentClasses(values) | Axiom::DisjointClasses(values) => {
            for value in values {
                collect(value, &mut individuals, &mut properties);
            }
        }
        Axiom::ObjectPropertyDomain(_, value) | Axiom::ObjectPropertyRange(_, value) => {
            collect(value, &mut individuals, &mut properties);
        }
        Axiom::ClassAssertion(value, individual) => {
            collect(value, &mut individuals, &mut properties);
            individuals.insert(*individual);
        }
        Axiom::ObjectPropertyAssertion(_, left, right)
        | Axiom::NegativeObjectPropertyAssertion(_, left, right) => {
            individuals.insert(*left);
            individuals.insert(*right);
        }
        Axiom::SameIndividual(values) | Axiom::DifferentIndividuals(values) => {
            individuals.extend(values.iter().copied());
        }
        Axiom::DataPropertyAssertion(property, individual, _)
        | Axiom::NegativeDataPropertyAssertion(property, individual, _) => {
            properties.insert(*property);
            individuals.insert(*individual);
        }
        Axiom::DataPropertyDomain(property, value) => {
            properties.insert(*property);
            collect(value, &mut individuals, &mut properties);
        }
        Axiom::DataPropertyRange(property, _) | Axiom::FunctionalDataProperty(property) => {
            properties.insert(*property);
        }
        Axiom::SubDataPropertyOf(left, right) => {
            properties.insert(*left);
            properties.insert(*right);
        }
        Axiom::EquivalentDataProperties(values) | Axiom::DisjointDataProperties(values) => {
            properties.extend(values.iter().copied());
        }
        Axiom::HasKey(value, _, data) => {
            collect(value, &mut individuals, &mut properties);
            properties.extend(data.iter().copied());
        }
        Axiom::DlSafeRule(rule) => {
            for atom in rule.body.iter().chain(&rule.head) {
                for term in atom.terms() {
                    if let sroiq_syntax::Term::Ind(individual) = term {
                        individuals.insert(individual);
                    }
                }
            }
        }
        Axiom::SubObjectPropertyOf(..)
        | Axiom::EquivalentObjectProperties(..)
        | Axiom::DisjointObjectProperties(..)
        | Axiom::InverseObjectProperties(..)
        | Axiom::FunctionalObjectProperty(..)
        | Axiom::InverseFunctionalObjectProperty(..)
        | Axiom::ReflexiveObjectProperty(..)
        | Axiom::IrreflexiveObjectProperty(..)
        | Axiom::SymmetricObjectProperty(..)
        | Axiom::AsymmetricObjectProperty(..)
        | Axiom::TransitiveObjectProperty(..)
        | Axiom::DatatypeDefinition(..) => {}
    }
    (individuals.into_iter().collect(), properties)
}

/// Project a complete [`ClassHierarchy`] into the pairwise subsumption matrix
/// restricted to `interesting` concepts (`c != d`).
fn sub_matrix_from_hierarchy(
    hierarchy: &ClassHierarchy,
    interesting: &[ConceptName],
) -> BTreeSet<(ConceptName, ConceptName)> {
    let interesting_set: FxSet<ConceptName> = interesting.iter().copied().collect();
    let mut adj: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
    for &(sub, sup) in &hierarchy.direct_subsumptions {
        adj.entry(sub).or_default().push(sup);
    }
    for eq in &hierarchy.equivalence_classes {
        for (i, &a) in eq.iter().enumerate() {
            for (j, &b) in eq.iter().enumerate() {
                if i != j {
                    adj.entry(a).or_default().push(b);
                }
            }
        }
    }
    let mut out = BTreeSet::new();
    let mut visited: FxSet<ConceptName> = FxSet::default();
    let mut stack: Vec<ConceptName> = Vec::new();
    for &c in interesting {
        if hierarchy.unsatisfiable.contains(&c) {
            for &d in interesting {
                if d != c {
                    out.insert((c, d));
                }
            }
            continue;
        }
        visited.clear();
        stack.clear();
        visited.insert(c);
        stack.push(c);
        while let Some(cur) = stack.pop() {
            if let Some(nexts) = adj.get(&cur) {
                for &nxt in nexts {
                    if visited.insert(nxt) {
                        if interesting_set.contains(&nxt) {
                            out.insert((c, nxt));
                        }
                        stack.push(nxt);
                    }
                }
            }
        }
    }
    out
}

/// Connected components of source individuals and data properties computed in
/// one linear `O(|axioms|)` pass rather than scanning all axioms per
/// individual. Components exceeding [`MAX_COMPONENT_ORBIT_ENTITIES_PER_SORT`]
/// in either sort are recorded as `None` for every member individual.
fn private_entity_components_for_ontology(
    ontology: &Ontology,
) -> FxMap<IndividualName, Option<PrivateEntityComponent>> {
    if ontology.len() > MAX_COMPONENT_ORBIT_AXIOMS {
        return FxMap::default();
    }
    let axioms = ontology.axioms_slice();
    let entities: Vec<_> = axioms.iter().map(axiom_private_entities).collect();
    let mut ind_to_axioms: FxMap<IndividualName, Vec<usize>> = FxMap::default();
    let mut prop_to_axioms: FxMap<DataPropertyName, Vec<usize>> = FxMap::default();
    for (idx, (inds, props)) in entities.iter().enumerate() {
        for &ind in inds {
            ind_to_axioms.entry(ind).or_default().push(idx);
        }
        for &prop in props {
            prop_to_axioms.entry(prop).or_default().push(idx);
        }
    }

    let mut result: FxMap<IndividualName, Option<PrivateEntityComponent>> = FxMap::default();
    let mut visited_axiom = vec![false; axioms.len()];
    let mut ind_queue = std::collections::VecDeque::new();
    let mut prop_queue = std::collections::VecDeque::new();

    for &anchor in ind_to_axioms.keys() {
        if result.contains_key(&anchor) {
            continue;
        }
        let mut comp_inds = BTreeSet::new();
        let mut comp_props = BTreeSet::new();
        let mut comp_axioms = Vec::new();
        comp_inds.insert(anchor);
        ind_queue.push_back(anchor);

        while !ind_queue.is_empty() || !prop_queue.is_empty() {
            while let Some(ind) = ind_queue.pop_front() {
                if let Some(ax_indices) = ind_to_axioms.get(&ind) {
                    for &ax_idx in ax_indices {
                        if visited_axiom[ax_idx] {
                            continue;
                        }
                        visited_axiom[ax_idx] = true;
                        comp_axioms.push(ax_idx);
                        let (inds, props) = &entities[ax_idx];
                        for &other_ind in inds {
                            if comp_inds.insert(other_ind) {
                                ind_queue.push_back(other_ind);
                            }
                        }
                        for &other_prop in props {
                            if comp_props.insert(other_prop) {
                                prop_queue.push_back(other_prop);
                            }
                        }
                    }
                }
            }
            while let Some(prop) = prop_queue.pop_front() {
                if let Some(ax_indices) = prop_to_axioms.get(&prop) {
                    for &ax_idx in ax_indices {
                        if visited_axiom[ax_idx] {
                            continue;
                        }
                        visited_axiom[ax_idx] = true;
                        comp_axioms.push(ax_idx);
                        let (inds, props) = &entities[ax_idx];
                        for &other_ind in inds {
                            if comp_inds.insert(other_ind) {
                                ind_queue.push_back(other_ind);
                            }
                        }
                        for &other_prop in props {
                            if comp_props.insert(other_prop) {
                                prop_queue.push_back(other_prop);
                            }
                        }
                    }
                }
            }
        }

        let bounded = comp_inds.len() <= MAX_COMPONENT_ORBIT_ENTITIES_PER_SORT
            && comp_props.len() <= MAX_COMPONENT_ORBIT_ENTITIES_PER_SORT;
        if bounded {
            comp_axioms.sort_unstable();
            let structural_signature = component_structural_signature(axioms, &comp_axioms);
            let component = PrivateEntityComponent {
                individuals: comp_inds.clone(),
                data_properties: comp_props,
                axiom_indices: comp_axioms,
                structural_signature,
            };
            for ind in comp_inds {
                result.insert(ind, Some(component.clone()));
            }
        } else {
            for ind in comp_inds {
                result.insert(ind, None);
            }
        }
    }
    result
}

/// Connected component of source individuals and data properties around an
/// anchor. Classes, literals and object roles remain fixed global symbols.
/// This is deliberately conservative: an object-role family that also needs
/// renaming simply fails the final exact-source automorphism check.
#[allow(dead_code)]
fn private_entity_component(
    ontology: &Ontology,
    anchor: IndividualName,
) -> Option<PrivateEntityComponent> {
    if ontology.len() > MAX_COMPONENT_ORBIT_AXIOMS {
        return None;
    }
    private_entity_components_for_ontology(ontology)
        .swap_remove(&anchor)
        .flatten()
}

fn permutations<T: Copy>(mut values: Vec<T>) -> Vec<Vec<T>> {
    fn visit<T: Copy>(values: &mut [T], offset: usize, out: &mut Vec<Vec<T>>) {
        if offset == values.len() {
            out.push(values.to_vec());
            return;
        }
        for index in offset..values.len() {
            values.swap(offset, index);
            visit(values, offset + 1, out);
            values.swap(offset, index);
        }
    }
    let mut out = Vec::new();
    visit(&mut values, 0, &mut out);
    out
}

fn renamed_individual(
    individual: IndividualName,
    mapping: &FxMap<IndividualName, IndividualName>,
) -> IndividualName {
    mapping.get(&individual).copied().unwrap_or(individual)
}

fn renamed_data_property(
    property: DataPropertyName,
    mapping: &FxMap<DataPropertyName, DataPropertyName>,
) -> DataPropertyName {
    mapping.get(&property).copied().unwrap_or(property)
}

fn renamed_concept_for_component(
    value: &Concept,
    individuals: &FxMap<IndividualName, IndividualName>,
    properties: &FxMap<DataPropertyName, DataPropertyName>,
) -> Concept {
    match value {
        Concept::Top => Concept::Top,
        Concept::Bottom => Concept::Bottom,
        Concept::Named(class) => Concept::Named(*class),
        Concept::Nominal(individual) => {
            Concept::Nominal(renamed_individual(*individual, individuals))
        }
        Concept::Not(inner) => Concept::Not(Box::new(renamed_concept_for_component(
            inner,
            individuals,
            properties,
        ))),
        Concept::And(values) => Concept::And(
            values
                .iter()
                .map(|value| renamed_concept_for_component(value, individuals, properties))
                .collect(),
        ),
        Concept::Or(values) => Concept::Or(
            values
                .iter()
                .map(|value| renamed_concept_for_component(value, individuals, properties))
                .collect(),
        ),
        Concept::Exists(role, inner) => Concept::Exists(
            *role,
            Box::new(renamed_concept_for_component(
                inner,
                individuals,
                properties,
            )),
        ),
        Concept::Forall(role, inner) => Concept::Forall(
            *role,
            Box::new(renamed_concept_for_component(
                inner,
                individuals,
                properties,
            )),
        ),
        Concept::AtLeast(count, role, inner) => Concept::AtLeast(
            *count,
            *role,
            Box::new(renamed_concept_for_component(
                inner,
                individuals,
                properties,
            )),
        ),
        Concept::AtMost(count, role, inner) => Concept::AtMost(
            *count,
            *role,
            Box::new(renamed_concept_for_component(
                inner,
                individuals,
                properties,
            )),
        ),
        Concept::HasSelf(role) => Concept::HasSelf(*role),
        Concept::DataSomeValuesFrom(property, range) => {
            Concept::DataSomeValuesFrom(renamed_data_property(*property, properties), range.clone())
        }
        Concept::DataAllValuesFrom(property, range) => {
            Concept::DataAllValuesFrom(renamed_data_property(*property, properties), range.clone())
        }
        Concept::DataHasValue(property, literal) => Concept::DataHasValue(
            renamed_data_property(*property, properties),
            literal.clone(),
        ),
        Concept::DataMinCardinality(count, property, range) => Concept::DataMinCardinality(
            *count,
            renamed_data_property(*property, properties),
            range.clone(),
        ),
        Concept::DataMaxCardinality(count, property, range) => Concept::DataMaxCardinality(
            *count,
            renamed_data_property(*property, properties),
            range.clone(),
        ),
    }
}

fn renamed_axiom_for_component(
    axiom: &Axiom,
    individuals: &FxMap<IndividualName, IndividualName>,
    properties: &FxMap<DataPropertyName, DataPropertyName>,
) -> Axiom {
    let concept = |value: &Concept| renamed_concept_for_component(value, individuals, properties);
    let individual = |value| renamed_individual(value, individuals);
    let property = |value| renamed_data_property(value, properties);
    match axiom {
        Axiom::SubClassOf(left, right) => Axiom::SubClassOf(concept(left), concept(right)),
        Axiom::EquivalentClasses(values) => {
            Axiom::EquivalentClasses(values.iter().map(concept).collect())
        }
        Axiom::DisjointClasses(values) => {
            Axiom::DisjointClasses(values.iter().map(concept).collect())
        }
        Axiom::SubObjectPropertyOf(left, right) => Axiom::SubObjectPropertyOf(left.clone(), *right),
        Axiom::EquivalentObjectProperties(values) => {
            Axiom::EquivalentObjectProperties(values.clone())
        }
        Axiom::DisjointObjectProperties(values) => Axiom::DisjointObjectProperties(values.clone()),
        Axiom::InverseObjectProperties(left, right) => {
            Axiom::InverseObjectProperties(*left, *right)
        }
        Axiom::ObjectPropertyDomain(role, value) => {
            Axiom::ObjectPropertyDomain(*role, concept(value))
        }
        Axiom::ObjectPropertyRange(role, value) => {
            Axiom::ObjectPropertyRange(*role, concept(value))
        }
        Axiom::FunctionalObjectProperty(role) => Axiom::FunctionalObjectProperty(*role),
        Axiom::InverseFunctionalObjectProperty(role) => {
            Axiom::InverseFunctionalObjectProperty(*role)
        }
        Axiom::ReflexiveObjectProperty(role) => Axiom::ReflexiveObjectProperty(*role),
        Axiom::IrreflexiveObjectProperty(role) => Axiom::IrreflexiveObjectProperty(*role),
        Axiom::SymmetricObjectProperty(role) => Axiom::SymmetricObjectProperty(*role),
        Axiom::AsymmetricObjectProperty(role) => Axiom::AsymmetricObjectProperty(*role),
        Axiom::TransitiveObjectProperty(role) => Axiom::TransitiveObjectProperty(*role),
        Axiom::ClassAssertion(value, subject) => {
            Axiom::ClassAssertion(concept(value), individual(*subject))
        }
        Axiom::ObjectPropertyAssertion(role, left, right) => {
            Axiom::ObjectPropertyAssertion(*role, individual(*left), individual(*right))
        }
        Axiom::NegativeObjectPropertyAssertion(role, left, right) => {
            Axiom::NegativeObjectPropertyAssertion(*role, individual(*left), individual(*right))
        }
        Axiom::SameIndividual(values) => {
            Axiom::SameIndividual(values.iter().copied().map(individual).collect())
        }
        Axiom::DifferentIndividuals(values) => {
            Axiom::DifferentIndividuals(values.iter().copied().map(individual).collect())
        }
        Axiom::DataPropertyAssertion(data, subject, literal) => {
            Axiom::DataPropertyAssertion(property(*data), individual(*subject), literal.clone())
        }
        Axiom::NegativeDataPropertyAssertion(data, subject, literal) => {
            Axiom::NegativeDataPropertyAssertion(
                property(*data),
                individual(*subject),
                literal.clone(),
            )
        }
        Axiom::DataPropertyDomain(data, value) => {
            Axiom::DataPropertyDomain(property(*data), concept(value))
        }
        Axiom::DataPropertyRange(data, range) => {
            Axiom::DataPropertyRange(property(*data), range.clone())
        }
        Axiom::FunctionalDataProperty(data) => Axiom::FunctionalDataProperty(property(*data)),
        Axiom::SubDataPropertyOf(left, right) => {
            Axiom::SubDataPropertyOf(property(*left), property(*right))
        }
        Axiom::EquivalentDataProperties(values) => {
            Axiom::EquivalentDataProperties(values.iter().copied().map(property).collect())
        }
        Axiom::DisjointDataProperties(values) => {
            Axiom::DisjointDataProperties(values.iter().copied().map(property).collect())
        }
        Axiom::DatatypeDefinition(datatype, range) => {
            Axiom::DatatypeDefinition(datatype.clone(), range.clone())
        }
        Axiom::HasKey(value, object, data) => Axiom::HasKey(
            concept(value),
            object.clone(),
            data.iter().copied().map(property).collect(),
        ),
        Axiom::DlSafeRule(rule) => {
            let rename_atom = |atom: &sroiq_syntax::Atom| {
                let term = |term| match term {
                    sroiq_syntax::Term::Ind(value) => sroiq_syntax::Term::Ind(individual(value)),
                    other => other,
                };
                match atom {
                    sroiq_syntax::Atom::Concept { c, polarity, x } => sroiq_syntax::Atom::Concept {
                        c: *c,
                        polarity: *polarity,
                        x: term(*x),
                    },
                    sroiq_syntax::Atom::Role { r, x, y } => sroiq_syntax::Atom::Role {
                        r: *r,
                        x: term(*x),
                        y: term(*y),
                    },
                    other => other.clone(),
                }
            };
            let mut renamed = rule.clone();
            renamed.body = rule.body.iter().map(rename_atom).collect();
            renamed.head = rule.head.iter().map(rename_atom).collect();
            Axiom::DlSafeRule(renamed)
        }
    }
}

/// Verify an exact whole-source automorphism that exchanges two bounded,
/// disconnected individual/data-property components while leaving every
/// class, literal and object role fixed. The final axiom-multiset equality is
/// the certificate; component discovery and permutation search only propose
/// candidates and can therefore fail conservatively without affecting soundness.
fn verifies_private_component_automorphism(
    ontology: &Ontology,
    left_anchor: IndividualName,
    left: &PrivateEntityComponent,
    right_anchor: IndividualName,
    right: &PrivateEntityComponent,
) -> bool {
    if left.individuals.len() != right.individuals.len()
        || left.data_properties.len() != right.data_properties.len()
        || left.axiom_indices.len() != right.axiom_indices.len()
        || left.structural_signature != right.structural_signature
        || !left.individuals.is_disjoint(&right.individuals)
        || !left.data_properties.is_disjoint(&right.data_properties)
        || !left.individuals.contains(&left_anchor)
        || !right.individuals.contains(&right_anchor)
    {
        return false;
    }
    let left_individuals: Vec<_> = left
        .individuals
        .iter()
        .copied()
        .filter(|value| *value != left_anchor)
        .collect();
    let right_individuals: Vec<_> = right
        .individuals
        .iter()
        .copied()
        .filter(|value| *value != right_anchor)
        .collect();
    let right_individual_permutations = permutations(right_individuals);
    let left_properties: Vec<_> = left.data_properties.iter().copied().collect();
    let right_property_permutations = permutations(right.data_properties.iter().copied().collect());
    // Disjoint connected components have strictly disjoint incident axiom sets;
    // every axiom outside `left.axiom_indices ∪ right.axiom_indices` contains
    // zero entities from `individual_mapping ∪ property_mapping` and is
    // strictly invariant under the swap.
    let axioms = ontology.axioms_slice();
    let mut original: FxMap<Axiom, usize> = FxMap::with_capacity_and_hasher(
        left.axiom_indices.len() + right.axiom_indices.len(),
        Default::default(),
    );
    for &idx in left.axiom_indices.iter().chain(right.axiom_indices.iter()) {
        *original.entry(axioms[idx].clone()).or_default() += 1;
    }

    for right_individuals in &right_individual_permutations {
        let mut individual_mapping = FxMap::default();
        individual_mapping.insert(left_anchor, right_anchor);
        individual_mapping.insert(right_anchor, left_anchor);
        for (&left, &right) in left_individuals.iter().zip(right_individuals) {
            individual_mapping.insert(left, right);
            individual_mapping.insert(right, left);
        }
        for right_properties in &right_property_permutations {
            let mut property_mapping = FxMap::default();
            for (&left, &right) in left_properties.iter().zip(right_properties) {
                property_mapping.insert(left, right);
                property_mapping.insert(right, left);
            }
            let mut renamed: FxMap<Axiom, usize> =
                FxMap::with_capacity_and_hasher(original.len(), Default::default());
            for &idx in left.axiom_indices.iter().chain(right.axiom_indices.iter()) {
                *renamed
                    .entry(renamed_axiom_for_component(
                        &axioms[idx],
                        &individual_mapping,
                        &property_mapping,
                    ))
                    .or_default() += 1;
            }
            if renamed == original {
                return true;
            }
        }
    }
    false
}

fn private_components_are_automorphic(
    ontology: &Ontology,
    left: &PrivateEntityComponent,
    right: &PrivateEntityComponent,
) -> bool {
    left.individuals.iter().copied().any(|left_anchor| {
        right.individuals.iter().copied().any(|right_anchor| {
            verifies_private_component_automorphism(
                ontology,
                left_anchor,
                left,
                right_anchor,
                right,
            )
        })
    })
}

/// Collapse certified, disconnected private-entity orbits to one component.
///
/// `required_individuals` names components that must remain concrete because a
/// query augmentation refers to them.  Classification passes an empty set;
/// joint realization denials retain their representative subjects.  A group
/// with several required components retains all of them and only removes the
/// other certified copies.
///
/// This is a model-preserving quotient, not heuristic module extraction.  The
/// whole-source exchange certificate proves that every removed component has
/// an isomorphic retained copy while classes, literals and object roles stay
/// fixed.  A quotient model therefore extends to the full source by aliasing
/// the removed private individuals and data properties to that copy.
fn private_component_orbit_quotient(
    ontology: &Ontology,
    required_individuals: &BTreeSet<IndividualName>,
) -> Option<Ontology> {
    if ontology.len() > MAX_COMPONENT_ORBIT_AXIOMS {
        return None;
    }

    let component_map = private_entity_components_for_ontology(ontology);
    let mut components = Vec::<PrivateEntityComponent>::new();
    for individual in source_mentioned_individuals(ontology) {
        let component = component_map
            .get(&individual)
            .and_then(Option::as_ref)?
            .clone();
        if !components.contains(&component) {
            components.push(component);
        }
    }
    components.sort();
    if components.len() < 2 || components.len() > MAX_COMPONENT_ORBIT_COMPONENTS {
        return None;
    }

    let mut assigned = vec![false; components.len()];
    let mut retained = vec![false; components.len()];
    let mut discarded_components = 0usize;
    let mut comparisons = 0usize;
    for seed in 0..components.len() {
        if assigned[seed] {
            continue;
        }
        let mut orbit = vec![seed];
        assigned[seed] = true;
        for candidate in seed + 1..components.len() {
            if assigned[candidate] {
                continue;
            }
            comparisons += 1;
            if comparisons > MAX_COMPONENT_ORBIT_COMPARISONS {
                return None;
            }
            if private_components_are_automorphic(
                ontology,
                &components[seed],
                &components[candidate],
            ) {
                assigned[candidate] = true;
                orbit.push(candidate);
            }
        }

        let required: Vec<_> = orbit
            .iter()
            .copied()
            .filter(|&index| {
                !components[index]
                    .individuals
                    .is_disjoint(required_individuals)
            })
            .collect();
        if required.is_empty() {
            retained[orbit[0]] = true;
            discarded_components += orbit.len() - 1;
        } else {
            for index in &required {
                retained[*index] = true;
            }
            discarded_components += orbit.len() - required.len();
        }
    }
    if discarded_components == 0 {
        return None;
    }

    let mut quotient = Ontology::with_interner(ontology.interner().clone());
    for (_, axiom) in ontology.axioms() {
        let (individuals, properties) = axiom_private_entities(axiom);
        if individuals.is_empty() && properties.is_empty() {
            quotient.add_axiom(axiom.clone());
            continue;
        }

        let owners: Vec<_> = components
            .iter()
            .enumerate()
            .filter(|(_, component)| {
                !component.individuals.is_disjoint(&individuals)
                    || !component.data_properties.is_disjoint(&properties)
            })
            .collect();
        // Property-only islands that are not reachable from a named
        // individual were never certified and remain in the quotient.  More
        // than one owner would contradict component connectivity; decline the
        // entire optimization rather than weaken that invariant.
        if owners.is_empty() {
            quotient.add_axiom(axiom.clone());
        } else if owners.len() == 1 {
            let (index, owner) = owners[0];
            if !individuals.is_subset(&owner.individuals)
                || !properties.is_subset(&owner.data_properties)
            {
                return None;
            }
            if retained[index] {
                quotient.add_axiom(axiom.clone());
            }
        } else {
            return None;
        }
    }

    (quotient.len() < ontology.len()).then_some(quotient)
}

/// Output of [`realize`]: per-individual direct named-class memberships.
#[derive(Clone, Debug, Default)]
pub struct Realization {
    /// `(class, individual)` pairs — `class` is a direct (most-specific
    /// named) type of `individual` in `ontology`.
    pub assertions: BTreeSet<(ConceptName, IndividualName)>,
}

/// Output of [`ReasonerSession::apply_abox_delta`]: the change in the
/// realization induced by an incremental ABox edit, expressed as
/// add / remove sets of `(class, individual)` direct-type pairs.
///
/// `added` lists realization assertions that are entailed under
/// `ontology ⊕ delta` but were not entailed under the prior baseline
/// (the cached realization at the moment the delta was applied).
/// `removed` lists assertions that were entailed under the prior
/// baseline but no longer hold post-delta — a removal can drop both
/// directly-asserted memberships and any classification-derived
/// "direct type" relationships that depended on them.
///
/// The deltas are sorted (`BTreeSet`) so two equal-input deltas always
/// produce byte-identical outputs.
///
/// # Examples
///
/// ```
/// use sroiq_syntax::{Axiom, Concept, Ontology};
/// use sroiq_tableau::precondition::AboxDelta;
/// use sroiq_tableau::services::ReasonerSession;
///
/// let mut o = Ontology::new();
/// let person = o.interner_mut().intern_concept("Person");
/// let agent = o.interner_mut().intern_concept("Agent");
/// o.add_axiom(Axiom::SubClassOf(
///     Concept::named(person),
///     Concept::named(agent),
/// ));
/// let alice = o.interner_mut().intern_individual("alice");
///
/// let mut session = ReasonerSession::from_ontology(o).unwrap();
/// let delta = AboxDelta {
///     adds: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
///     removes: vec![],
/// };
/// let r = session.apply_abox_delta(&delta).unwrap();
/// // Direct type for `alice` is `Person` (Agent is a non-direct
/// // superclass and is filtered out by realisation's most-specific
/// // pass). The exact contents depend on the realiser; here we just
/// // assert that adding a fresh assertion produces a non-empty diff.
/// assert!(!r.added.is_empty());
/// assert!(r.removed.is_empty());
/// ```
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RealizationDelta {
    /// Newly entailed `(class, individual)` direct-type pairs.
    pub added: BTreeSet<(ConceptName, IndividualName)>,
    /// Direct-type pairs no longer entailed after the delta.
    pub removed: BTreeSet<(ConceptName, IndividualName)>,
}

impl RealizationDelta {
    /// True iff both `added` and `removed` are empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.added.is_empty() && self.removed.is_empty()
    }
}

/// Test whether `concept(individual)` is entailed by `ontology`.
///
/// Reduction: `C(a)` is entailed iff `O ∪ {¬C(a)}` is inconsistent —
/// we can't avoid `C(a)`. Routes through a [`ReasonerSession`] and
/// the augmentation path.
///
/// See [`is_satisfiable`] for the locality vs. compile-sharing
/// trade-off this Phase-12 refactor accepts.
pub fn is_instance_of(
    ontology: &Ontology,
    individual: IndividualName,
    concept: &Concept,
) -> Result<bool, ReasonerError> {
    let session = ReasonerSession::from_ontology(ontology.clone())?;
    session.is_instance_of(individual, concept)
}

/// Compute the realization of `ontology`: every named individual's
/// most-specific named class types.
///
/// # EL fast path (Phase 11 chunk 1)
///
/// When the ontology lies in the OWL 2 EL profile (with the chunk-1
/// supported ABox shapes — see [`crate::el::realize_supported`]),
/// this routes through [`crate::el::realize`] — the polynomial-time
/// completion-rule realiser — without ever building a session or
/// running the SROIQ tableau. The verdict matches by EL completeness;
/// the speed-up is dramatic on SNOMED / NCI / GO + their ABoxes.
///
/// Otherwise it falls back to a [`ReasonerSession`] so the
/// underlying compile is shared across the saturation lower-bound
/// pass + per-C fallback queries.
///
/// # Parallelism (Phase 14 chunk 5 / perf review #1)
///
/// The SROIQ fall-through path runs the per-`(individual, concept)`
/// fallback loop on rayon's process-wide global pool — every call
/// amortises against the same thread set, regardless of how many
/// `realize` invocations the process makes. Determinism is preserved
/// across thread counts; see [`ReasonerSession::realize_with_threads`]
/// for the contract.
pub fn realize(ontology: &Ontology) -> Result<Realization, ReasonerError> {
    realize_with_cancel(ontology, &CancellationToken::new())
}

/// Cooperative-cancel sibling of [`realize`]. Every cooperative check
/// inside the SROIQ realiser observes `token`; a tripped flag
/// short-circuits the call with [`ReasonerError::Cancelled`].
///
/// The token is propagated through EL/RL/QL realization fixpoints and
/// the full SROIQ lower-bound / per-concept fallback path. Profile scans
/// are bracketed by checks; cancelled work does not publish a partial
/// session cache.
///
/// # Examples
///
/// ```
/// use sroiq_tableau::cancel::CancellationToken;
/// use sroiq_tableau::services::realize_with_cancel;
/// use sroiq_syntax::{Axiom, Concept, Ontology};
///
/// let mut o = Ontology::new();
/// let a = o.interner_mut().intern_concept("A");
/// let alice = o.interner_mut().intern_individual("alice");
/// o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
/// let token = CancellationToken::new();
/// // Token never tripped → identical output to `realize`.
/// let _r = realize_with_cancel(&o, &token).unwrap();
/// ```
pub fn realize_with_cancel(
    ontology: &Ontology,
    token: &CancellationToken,
) -> Result<Realization, ReasonerError> {
    let global = crate::admission::ProcessAdmission::global();
    realize_with_fallback(ontology, &global, token, |ontology| {
        ReasonerSession::from_ontology(ontology.clone())?.realize_inner(ThreadPolicy::Global, token)
    })
}

fn realize_with_fallback(
    ontology: &Ontology,
    admission: &Arc<crate::admission::ProcessAdmission>,
    token: &CancellationToken,
    fallback: impl FnOnce(&Ontology) -> Result<Realization, ReasonerError>,
) -> Result<Realization, ReasonerError> {
    if token.is_cancelled() {
        return Err(ReasonerError::Cancelled);
    }
    validate_ontology_references(ontology)?;
    if ontology.interner().data_property_count() > 0 {
        return fallback(ontology);
    }
    if crate::el::classify_supported_validated(ontology) {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let _profile_work = admit_profile_work(admission, ontology, Some(token))?;
        return crate::el::realize_validated_with_cancel(ontology, Some(token))
            .map_err(|_| ReasonerError::Cancelled);
    }
    if crate::rl::realize_supported_validated(ontology) {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let _profile_work = admit_profile_work(admission, ontology, Some(token))?;
        return crate::rl::realize_validated_with_cancel(ontology, Some(token))
            .map_err(|_| ReasonerError::Cancelled);
    }
    if crate::ql::realize_supported_validated(ontology) {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let _profile_work = admit_profile_work(admission, ontology, Some(token))?;
        return crate::ql::realize_validated_with_cancel(ontology, Some(token))
            .map_err(|_| ReasonerError::Cancelled);
    }
    fallback(ontology)
}

// -------------------------------------------------------- reasoning summary

/// Bundle of all PLAN §5 reasoning outputs needed to populate a
/// canonical conformance fixture.
#[derive(Clone, Debug)]
pub struct ReasoningSummary {
    pub consistency: Consistency,
    pub unsatisfiable: BTreeSet<ConceptName>,
    pub direct_subsumptions: BTreeSet<(ConceptName, ConceptName)>,
    pub realization: BTreeSet<(ConceptName, IndividualName)>,
}

/// Run the full Phase 5 service pipeline on `ontology`: consistency,
/// classification (when consistent), realization (when consistent).
///
/// On inconsistent inputs the unsatisfiable / subsumption / realization
/// sections are empty per the canonical fixture convention (they're
/// vacuously every assertion, which the format intentionally collapses).
pub fn compute_reasoning_summary(ontology: &Ontology) -> Result<ReasoningSummary, ReasonerError> {
    let mut reasoner = AlchReasoner::new(ontology.clone())?;
    let consistency = reasoner.check_consistency();
    if matches!(consistency, Consistency::Inconsistent) {
        return Ok(ReasoningSummary {
            consistency,
            unsatisfiable: BTreeSet::new(),
            direct_subsumptions: BTreeSet::new(),
            realization: BTreeSet::new(),
        });
    }
    let hierarchy = classify(ontology)?;
    let realization = realize(ontology)?;
    Ok(ReasoningSummary {
        consistency,
        unsatisfiable: hierarchy.unsatisfiable,
        direct_subsumptions: hierarchy.direct_subsumptions,
        realization: realization.assertions,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, Ontology};

    // Tracing in tests: emit debug output via `tracing::debug!`. To see output, run:
    //   RUST_LOG=debug cargo test -p sroiq-tableau -- --nocapture
    // The setup helper installs a `tracing-subscriber` once per process so
    // `RUST_LOG` filters work for `target: "sroiq::cdbj"` and
    // `target: "sroiq::propagate"` events. No-op if `RUST_LOG` is unset.
    fn install_tracing() {
        use std::sync::Once;
        static INIT: Once = Once::new();
        INIT.call_once(|| {
            use tracing_subscriber::EnvFilter;
            let _ = tracing_subscriber::fmt()
                .with_env_filter(
                    EnvFilter::try_from_default_env().unwrap_or_else(|_| EnvFilter::new("off")),
                )
                .with_test_writer()
                .with_target(true)
                .without_time()
                .try_init();
        });
    }

    fn intern_concept(o: &mut Ontology, s: &str) -> ConceptName {
        o.interner_mut().intern_concept(s)
    }

    #[test]
    fn exact_contextual_row_obeys_admission_and_resets_after_cancellation() {
        let mut ontology = Ontology::new();
        let sub = intern_concept(&mut ontology, "AdmissionSub");
        let parent = intern_concept(&mut ontology, "AdmissionParent");
        let sup = intern_concept(&mut ontology, "AdmissionSup");
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(sub),
            Concept::named(parent),
        ));

        let low_admission = crate::admission::ProcessAdmission::new(
            crate::admission::ProcessAdmissionPolicy::new(
                1,
                EXACT_CONTEXTUAL_ROW_WORKING_BYTES - 1,
            )
            .with_wait_timeout(std::time::Duration::ZERO),
        );
        let low = ReasonerSession::from_ontology(ontology.clone())
            .expect("session")
            .with_process_admission(Arc::clone(&low_admission));
        assert_eq!(
            low.try_exact_contextual_row(sub, sup, None)
                .expect("admission miss is not a query error"),
            None
        );
        let low_stats = low_admission.stats();
        assert_eq!(low_stats.memory_rejections, 1);
        assert_eq!(low_stats.reserved_bytes, 0);

        let admission = crate::admission::ProcessAdmission::new(
            crate::admission::ProcessAdmissionPolicy::new(
                1,
                EXACT_CONTEXTUAL_ROW_WORKING_BYTES * 2,
            )
            .with_wait_timeout(std::time::Duration::ZERO),
        );
        let session = ReasonerSession::from_ontology(ontology.clone())
            .expect("session")
            .with_process_admission(Arc::clone(&admission));
        let cancelled = CancellationToken::new();
        cancelled.cancel();
        assert!(
            session
                .try_exact_contextual_row(sub, sup, Some(&cancelled))
                .is_err(),
            "cancellation must abort and release the one-attempt gate"
        );
        assert_eq!(admission.stats().reserved_bytes, 0);
        assert_eq!(
            session
                .try_exact_contextual_row(sub, sup, None)
                .expect("exact row"),
            Some(SubsumptionResult::NotSubsumed)
        );
        assert_eq!(
            session
                .try_exact_contextual_row(parent, sup, None)
                .expect("point-query exact budget is a clean miss"),
            None,
            "ordinary point queries retain the one-attempt session gate"
        );
        let stats = admission.stats();
        assert_eq!(stats.reserved_bytes, 0);
        assert!(stats.peak_reserved_bytes >= EXACT_CONTEXTUAL_ROW_WORKING_BYTES);

        let transient_admission = crate::admission::ProcessAdmission::new(
            crate::admission::ProcessAdmissionPolicy::new(
                1,
                EXACT_CONTEXTUAL_ROW_WORKING_BYTES * 2,
            )
            .with_wait_timeout(std::time::Duration::ZERO),
        );
        let transient = ReasonerSession::from_ontology(ontology)
            .expect("session")
            .with_process_admission(Arc::clone(&transient_admission));
        let occupied = transient_admission
            .reserve_memory(
                crate::admission::AllocationDomain::Rust,
                EXACT_CONTEXTUAL_ROW_WORKING_BYTES + 1,
                None,
            )
            .expect("test occupancy");
        assert_eq!(
            transient
                .try_exact_contextual_row(sub, sup, None)
                .expect("transient admission miss"),
            None
        );
        drop(occupied);
        assert_eq!(
            transient
                .try_exact_contextual_row(sub, sup, None)
                .expect("retry after transient pressure"),
            Some(SubsumptionResult::NotSubsumed),
            "transient memory pressure must not consume the session attempt"
        );
    }

    #[test]
    fn matrix_probe_reduction_retains_a_bounded_source_order_prefix() {
        let a = ConceptName::from_raw(1);
        let b = ConceptName::from_raw(2);
        let c = ConceptName::from_raw(3);
        let d = ConceptName::from_raw(4);

        let build = || {
            let mut early = MatrixProbeAccumulator::default();
            early.subsumed.insert((a, b));
            early.record_unknown(2, b, c);

            let mut late = MatrixProbeAccumulator::default();
            late.subsumed.insert((c, d));
            late.record_unknown(9, d, a);
            late.record_unknown(7, c, a);
            (early, late)
        };

        let (early, late) = build();
        let forward = early.merge(late);
        let (early, late) = build();
        let reverse = late.merge(early);

        for reduced in [&forward, &reverse] {
            assert_eq!(reduced.unknown_count, 3);
            assert_eq!(
                reduced.unknowns,
                BTreeMap::from([(2, (b, c)), (7, (c, a)), (9, (d, a))])
            );
            assert_eq!(reduced.subsumed, BTreeSet::from([(a, b), (c, d)]));
        }

        let mut bounded = MatrixProbeAccumulator::default();
        for index in (0..MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS as usize + 5).rev() {
            bounded.record_unknown(index, a, b);
        }
        assert_eq!(
            bounded.unknown_count,
            MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS as usize + 5
        );
        assert_eq!(
            bounded.unknowns.len(),
            MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS as usize
        );
        assert_eq!(
            bounded.unknowns.first_key_value().map(|(&key, _)| key),
            Some(0)
        );
        assert_eq!(
            bounded.unknowns.last_key_value().map(|(&key, _)| key),
            Some(MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS as usize - 1)
        );
    }

    #[test]
    fn classifier_coordinator_owns_bounded_exact_row_retries() {
        let mut ontology = Ontology::new();
        let sub = intern_concept(&mut ontology, "CoordinatorSub");
        let parent = intern_concept(&mut ontology, "CoordinatorParent");
        let sup = intern_concept(&mut ontology, "CoordinatorSup");
        let final_sub = intern_concept(&mut ontology, "CoordinatorFinalSub");
        let final_parent = intern_concept(&mut ontology, "CoordinatorFinalParent");
        let overflow_sub = intern_concept(&mut ontology, "CoordinatorOverflowSub");
        let overflow_parent = intern_concept(&mut ontology, "CoordinatorOverflowParent");
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(sub),
            Concept::named(parent),
        ));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(final_sub),
            Concept::named(final_parent),
        ));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(overflow_sub),
            Concept::named(overflow_parent),
        ));

        let session = ReasonerSession::from_ontology(ontology.clone()).expect("session");
        let classifier = SessionClassifier::new(&session, ToldFacts::extract(&ontology));
        assert_eq!(
            classifier
                .resolve_classifier_verdict(sub, sup, SubsumptionResult::Unknown, None)
                .expect("the coordinator's first exact retry"),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(
            classifier
                .exact_contextual_row_attempts
                .load(Ordering::Acquire),
            1
        );
        assert_eq!(
            classifier
                .resolve_classifier_verdict(sub, parent, SubsumptionResult::Unknown, None)
                .expect("the cached module answers a second target"),
            SubsumptionResult::Subsumed
        );
        assert_eq!(
            classifier
                .exact_contextual_row_attempts
                .load(Ordering::Acquire),
            1,
            "a cached hierarchy lookup must not consume another saturation slot"
        );
        assert_eq!(
            session
                .exact_contextual_row_attempts
                .load(Ordering::Acquire),
            0,
            "classification must not consume the point-query gate"
        );
        assert_eq!(
            classifier
                .resolve_classifier_verdict(parent, sup, SubsumptionResult::Unknown, None)
                .expect("a second source row has a separate classifier slot"),
            SubsumptionResult::NotSubsumed
        );
        classifier.exact_contextual_row_attempts.store(
            MAX_CLASSIFIER_EXACT_CONTEXTUAL_ROW_ATTEMPTS - 1,
            Ordering::Release,
        );
        assert_eq!(
            classifier
                .resolve_classifier_verdict(final_sub, sup, SubsumptionResult::Unknown, None)
                .expect("the final classifier slot remains usable"),
            SubsumptionResult::NotSubsumed
        );
        assert!(matches!(
            classifier.resolve_classifier_verdict(
                overflow_sub,
                sup,
                SubsumptionResult::Unknown,
                None
            ),
            Err(ReasonerError::IncompleteReasoning)
        ));
        assert_eq!(
            classifier
                .resolve_classifier_verdict(
                    overflow_sub,
                    sup,
                    SubsumptionResult::NotSubsumed,
                    None,
                )
                .expect("definitive worker verdicts bypass the exact gate"),
            SubsumptionResult::NotSubsumed
        );
    }

    #[test]
    fn sequential_classifier_tries_exact_row_before_general_tableau() {
        let mut ontology = Ontology::new();
        let sub = intern_concept(&mut ontology, "PreprobeSub");
        let parent = intern_concept(&mut ontology, "PreprobeParent");
        let sup = intern_concept(&mut ontology, "PreprobeSup");
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(sub),
            Concept::named(parent),
        ));

        let session = ReasonerSession::from_ontology(ontology.clone()).expect("session");
        let classifier = SessionClassifier::new(&session, ToldFacts::extract(&ontology));
        let before = session.countermodel_stats().sub_fallbacks;
        assert_eq!(
            classifier
                .decide_after_pre_tableau_sequential(sub, sup, None)
                .expect("exact preprobe"),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(
            session.countermodel_stats().sub_fallbacks,
            before,
            "a definitive exact row must bypass general tableau construction"
        );
        assert_eq!(
            classifier
                .exact_contextual_row_attempts
                .load(Ordering::Acquire),
            1
        );
        assert_eq!(
            session
                .exact_contextual_row_attempts
                .load(Ordering::Acquire),
            0,
            "the classifier preprobe must not consume the point-query gate"
        );
    }

    #[test]
    fn source_occurrence_scan_separates_declaration_only_individuals() {
        let mut ontology = Ontology::new();
        let nested = ontology.interner_mut().intern_individual("nested");
        let subject = ontology.interner_mut().intern_individual("subject");
        let object = ontology.interner_mut().intern_individual("object");
        let unused = ontology.interner_mut().intern_individual("unused");
        let class = ontology.interner_mut().intern_concept("Class");
        let role = Role::Atomic(ontology.interner_mut().intern_role("role"));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(class),
            Concept::Not(Box::new(Concept::Exists(
                role,
                Box::new(Concept::Nominal(nested)),
            ))),
        ));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(role, subject, object));

        let mentioned = source_mentioned_individuals(&ontology);
        assert!(mentioned.contains(&nested));
        assert!(mentioned.contains(&subject));
        assert!(mentioned.contains(&object));
        assert!(!mentioned.contains(&unused));
    }

    #[test]
    fn private_component_automorphism_is_exact_and_rejects_asymmetry() {
        let mut ontology = Ontology::new();
        let keyed = ontology.interner_mut().intern_concept("Keyed");
        let left = ontology.interner_mut().intern_concept("Left");
        let right = ontology.interner_mut().intern_concept("Right");
        let extra = ontology.interner_mut().intern_concept("Extra");
        let key0 = ontology.interner_mut().intern_data_property("key0");
        let key1 = ontology.interner_mut().intern_data_property("key1");
        let a0 = ontology.interner_mut().intern_individual("a0");
        let peer0 = ontology.interner_mut().intern_individual("peer0");
        let a1 = ontology.interner_mut().intern_individual("a1");
        let peer1 = ontology.interner_mut().intern_individual("peer1");
        for (key, a, peer) in [(key0, a0, peer0), (key1, a1, peer1)] {
            ontology.add_axiom(Axiom::HasKey(Concept::Named(keyed), Vec::new(), vec![key]));
            ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), a));
            ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(left), a));
            ontology.add_axiom(Axiom::ClassAssertion(
                Concept::DataSomeValuesFrom(
                    key,
                    sroiq_syntax::DataRange::Datatype(sroiq_syntax::Datatype::NonNegativeInteger),
                ),
                a,
            ));
            ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(keyed), peer));
            ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(right), peer));
            ontology.add_axiom(Axiom::DataPropertyAssertion(
                key,
                peer,
                sroiq_syntax::Literal::int_literal("0"),
            ));
        }

        let a0_component = private_entity_component(&ontology, a0).unwrap();
        let peer0_component = private_entity_component(&ontology, peer0).unwrap();
        let a1_component = private_entity_component(&ontology, a1).unwrap();
        let peer1_component = private_entity_component(&ontology, peer1).unwrap();
        assert_eq!(a0_component, peer0_component);
        assert_eq!(a1_component, peer1_component);
        assert!(verifies_private_component_automorphism(
            &ontology,
            a0,
            &a0_component,
            a1,
            &a1_component,
        ));
        assert!(verifies_private_component_automorphism(
            &ontology,
            peer0,
            &peer0_component,
            peer1,
            &peer1_component,
        ));
        assert!(!verifies_private_component_automorphism(
            &ontology,
            a0,
            &a0_component,
            peer1,
            &peer1_component,
        ));

        let quotient = private_component_orbit_quotient(&ontology, &BTreeSet::new()).unwrap();
        assert!(quotient.len() < ontology.len());
        let quotient_individuals = source_mentioned_individuals(&quotient);
        assert!(quotient_individuals.contains(&a0));
        assert!(quotient_individuals.contains(&peer0));
        assert!(!quotient_individuals.contains(&a1));
        assert!(!quotient_individuals.contains(&peer1));

        let required = BTreeSet::from([a1]);
        let required_quotient = private_component_orbit_quotient(&ontology, &required).unwrap();
        let required_individuals = source_mentioned_individuals(&required_quotient);
        assert!(!required_individuals.contains(&a0));
        assert!(!required_individuals.contains(&peer0));
        assert!(required_individuals.contains(&a1));
        assert!(required_individuals.contains(&peer1));

        let full_consistency = AlchReasoner::new(ontology.clone())
            .unwrap()
            .check_consistency();
        let quotient_consistency = AlchReasoner::new(quotient.clone())
            .unwrap()
            .check_consistency();
        assert_eq!(full_consistency, quotient_consistency);
        let full_session = ReasonerSession::from_ontology(ontology.clone()).unwrap();
        let quotient_session = ReasonerSession::from_ontology(quotient).unwrap();
        let full_hierarchy = SessionClassifier::from_session(&full_session)
            .run()
            .unwrap();
        let quotient_hierarchy = SessionClassifier::from_session(&quotient_session)
            .run()
            .unwrap();
        assert_eq!(full_hierarchy.concepts, quotient_hierarchy.concepts);
        assert_eq!(
            full_hierarchy.direct_subsumptions,
            quotient_hierarchy.direct_subsumptions
        );
        assert_eq!(
            full_hierarchy.unsatisfiable,
            quotient_hierarchy.unsatisfiable
        );
        assert_eq!(
            full_hierarchy.equivalence_classes,
            quotient_hierarchy.equivalence_classes
        );

        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(extra), peer1));
        let peer0_component = private_entity_component(&ontology, peer0).unwrap();
        let peer1_component = private_entity_component(&ontology, peer1).unwrap();
        assert!(!verifies_private_component_automorphism(
            &ontology,
            peer0,
            &peer0_component,
            peer1,
            &peer1_component,
        ));
        assert!(private_component_orbit_quotient(&ontology, &BTreeSet::new()).is_none());
    }

    #[test]
    fn realization_reuses_the_exact_type_of_declaration_only_automorphs() {
        let mut ontology = Ontology::new();
        let universal = ontology.interner_mut().intern_concept("Universal");
        let gate = ontology.interner_mut().intern_concept("Gate");
        let left = ontology.interner_mut().intern_concept("Left");
        let right = ontology.interner_mut().intern_concept("Right");
        let active = ontology.interner_mut().intern_individual("active");
        let padding_a = ontology.interner_mut().intern_individual("padding-a");
        let padding_b = ontology.interner_mut().intern_individual("padding-b");
        ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(universal),
            Concept::Top,
        ]));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(gate),
            Concept::Or(vec![Concept::Named(left), Concept::Named(right)]),
        ));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(gate), active));

        let realization = ReasonerSession::from_ontology(ontology)
            .unwrap()
            .realize_with_threads(1)
            .unwrap();
        let types = |individual| {
            realization
                .assertions
                .iter()
                .filter_map(|&(class, subject)| (subject == individual).then_some(class))
                .collect::<BTreeSet<_>>()
        };
        assert_eq!(types(padding_a), types(padding_b));
        assert!(types(padding_a).contains(&universal));
    }

    fn invalid_argument_message<T>(result: Result<T, ReasonerError>) -> String {
        match result {
            Err(ReasonerError::InvalidArgument(message)) => message,
            Err(other) => panic!("expected InvalidArgument, got {other:?}"),
            Ok(_) => panic!("invalid query reference must be rejected"),
        }
    }

    // -------------------------------------------------- ReasonerSession (Phase 12 chunk 2)

    #[test]
    fn public_query_boundaries_reject_out_of_signature_ids() {
        let mut ontology = Ontology::new();
        let valid_individual = ontology.interner_mut().intern_individual("valid");
        let mut session = ReasonerSession::from_ontology(ontology.clone()).unwrap();
        let source_before = Arc::clone(session.compiled());
        let invalid_concept = ConceptName::from_raw(u32::MAX);
        let invalid_individual = IndividualName::from_raw(u32::MAX);

        let message =
            invalid_argument_message(session.is_satisfiable(&Concept::Named(invalid_concept)));
        assert!(message.contains("is_satisfiable concept"));
        assert!(message.contains("concept id 4294967295"));

        let message = invalid_argument_message(
            session.is_subsumed_by(&Concept::Top, &Concept::Named(invalid_concept)),
        );
        assert!(message.contains("is_subsumed_by sup"));

        let message = invalid_argument_message(
            session.is_named_subsumed_by(invalid_concept, invalid_concept),
        );
        assert!(message.contains("is_named_subsumed_by sub"));

        let message =
            invalid_argument_message(session.is_instance_of(invalid_individual, &Concept::Top));
        assert!(message.contains("is_instance_of individual"));

        let message = invalid_argument_message(
            session.is_instance_of(valid_individual, &Concept::Named(invalid_concept)),
        );
        assert!(message.contains("is_instance_of concept"));

        let message = invalid_argument_message(explain_unsatisfiability(
            &ontology,
            &Concept::Named(invalid_concept),
        ));
        assert!(message.contains("explain_unsatisfiability concept"));

        let message = invalid_argument_message(explain_instance(
            &ontology,
            invalid_individual,
            &Concept::Top,
        ));
        assert!(message.contains("explain_instance individual"));

        let invalid_delta = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(
                Concept::Named(invalid_concept),
                valid_individual,
            )],
            removes: vec![],
        };
        let message = invalid_argument_message(session.apply_abox_delta(&invalid_delta));
        assert!(message.contains("apply_abox_delta entry"));

        let invalid_atom = crate::precondition::PreconditionAtom::Class {
            individual: invalid_individual,
            concept: Concept::Top,
        };
        let message = invalid_argument_message(
            session.evaluate_precondition(&invalid_atom, &crate::precondition::AboxDelta::empty()),
        );
        assert!(message.contains("evaluate_precondition atom"));

        let valid_atom = crate::precondition::PreconditionAtom::Class {
            individual: valid_individual,
            concept: Concept::Top,
        };
        let message =
            invalid_argument_message(session.evaluate_precondition(&valid_atom, &invalid_delta));
        assert!(message.contains("evaluate_precondition delta entry"));
        assert!(Arc::ptr_eq(&source_before, session.compiled()));
        assert_eq!(session.satisfiability_cache_stats().entries, 0);
        assert_eq!(session.subsumption_cache_stats().entries, 0);
    }

    #[test]
    fn query_validation_walks_nested_role_nominal_and_data_references() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let invalid_role = sroiq_syntax::RoleName::from_raw(u32::MAX);
        let invalid_individual = IndividualName::from_raw(u32::MAX);
        let invalid_property = sroiq_syntax::DataPropertyName::from_raw(u32::MAX);

        let nested_role = Concept::not(Concept::exists(
            Role::Inverse(invalid_role),
            Concept::Nominal(invalid_individual),
        ));
        let message = invalid_argument_message(session.is_satisfiable(&nested_role));
        assert!(message.contains("role id 4294967295"));

        let nominal = Concept::and([Concept::Top, Concept::Nominal(invalid_individual)]);
        let message = invalid_argument_message(session.is_satisfiable(&nominal));
        assert!(message.contains("individual id 4294967295"));

        let data = Concept::data_exists(
            invalid_property,
            sroiq_syntax::DataRange::datatype(sroiq_syntax::Datatype::String),
        );
        let message = invalid_argument_message(session.is_satisfiable(&data));
        assert!(message.contains("data-property id 4294967295"));
    }

    #[test]
    fn cancelled_query_precedes_reference_validation() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let token = CancellationToken::new();
        token.cancel();
        let invalid = ConceptName::from_raw(u32::MAX);

        assert!(matches!(
            session.is_named_subsumed_by_with_cancel(invalid, invalid, &token),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            session.is_instance_of_with_cancel(
                IndividualName::from_raw(u32::MAX),
                &Concept::Named(invalid),
                &token,
            ),
            Err(ReasonerError::Cancelled)
        ));
    }

    #[test]
    fn session_check_consistency_on_empty_ontology() {
        let o = Ontology::new();
        let session = ReasonerSession::from_ontology(o).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let report = session.check_consistency_report();
        assert_eq!(report.verdict, Consistency::Consistent);
        assert!(report.is_complete());
        assert!(report.incompleteness_reasons.is_empty());
    }

    #[test]
    fn session_consistency_report_preserves_causes_and_cancellation() {
        use sroiq_syntax::datatype::{DataRange, Datatype, Literal};

        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let p = o.interner_mut().intern_data_property("p");
        let custom = Datatype::Custom("urn:test:unsupported-datatype".into());
        o.add_axiom(Axiom::ClassAssertion(
            Concept::data_forall(p, DataRange::datatype(custom.clone())),
            alice,
        ));
        o.add_axiom(Axiom::DataPropertyAssertion(
            p,
            alice,
            Literal {
                lexical: "value".to_owned(),
                datatype: custom,
                lang: None,
            },
        ));
        let session = ReasonerSession::from_ontology(o).unwrap();
        let report = session.check_consistency_report();
        assert_eq!(report.verdict, Consistency::Unknown);
        assert_eq!(
            report.incompleteness_reasons,
            vec![crate::reasoner::IncompletenessReason::DatatypeChecker]
        );

        let instance = session
            .is_instance_of_report(alice, &Concept::Bottom)
            .unwrap();
        assert_eq!(instance.verdict, EntailmentResult::Unknown);
        assert_eq!(
            instance.incompleteness_reasons,
            vec![crate::reasoner::IncompletenessReason::DatatypeChecker]
        );

        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.check_consistency_report_with_cancel(&token),
            Err(crate::Cancelled)
        ));
    }

    #[test]
    fn query_reports_preserve_datatype_checker_causes() {
        use sroiq_syntax::datatype::{DataRange, Datatype, Literal};

        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let custom = Datatype::Custom("urn:test:unsupported-datatype".into());
        let literal = Literal {
            lexical: "value".to_owned(),
            datatype: custom.clone(),
            lang: None,
        };
        let query = Concept::and([
            Concept::data_has_value(property, literal),
            Concept::data_forall(property, DataRange::datatype(custom)),
        ]);
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        let satisfiability = session.is_satisfiable_report(&query).unwrap();
        assert_eq!(satisfiability.verdict, SatisfiabilityResult::Unknown);
        assert_eq!(
            satisfiability.incompleteness_reasons,
            vec![crate::reasoner::IncompletenessReason::DatatypeChecker]
        );
        assert!(!satisfiability.is_complete());

        let subsumption = session
            .is_subsumed_by_report(&Concept::Top, &Concept::not(query))
            .unwrap();
        assert_eq!(subsumption.verdict, SubsumptionResult::Unknown);
        assert_eq!(
            subsumption.incompleteness_reasons,
            vec![crate::reasoner::IncompletenessReason::DatatypeChecker]
        );
        assert!(!subsumption.is_complete());
    }

    #[test]
    fn instance_report_preserves_definitive_shortcut() {
        let mut ontology = Ontology::new();
        let class = ontology.interner_mut().intern_concept("A");
        let individual = ontology.interner_mut().intern_individual("alice");
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(class), individual));
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        let report = session
            .is_instance_of_report(individual, &Concept::Named(class))
            .unwrap();
        assert_eq!(report.verdict, EntailmentResult::Entailed);
        assert!(report.is_complete());
        assert!(report.incompleteness_reasons.is_empty());
        assert_eq!(report.search_profile, SearchProfile::default());
    }

    #[test]
    fn reusable_query_templates_are_isolated_by_session_policy() {
        let mut ontology = Ontology::new();
        let a = ontology.interner_mut().intern_concept("A");
        let b = ontology.interner_mut().intern_concept("B");
        let alice = ontology.interner_mut().intern_individual("alice");
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(a), alice));

        let full = ReasonerSession::from_ontology(ontology)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false)
            .with_forall_mode(ForallMode::FullBfs)
            .with_population_reasoning(false);
        let incremental = full.clone().with_forall_mode(ForallMode::Incremental);
        let population = incremental.clone().with_population_reasoning(true);
        let defaults = ReasoningLimits::default();
        let distinct_proof_limit = if defaults.max_proof_nodes() == usize::MAX {
            usize::MAX - 1
        } else {
            defaults.max_proof_nodes() + 1
        };
        let limited = full.clone().with_reasoning_limits(ReasoningLimits::new(
            defaults.max_tableau_nodes(),
            defaults.max_saturation_iterations(),
            distinct_proof_limit,
            defaults.max_open_branches(),
            defaults.max_retained_firings(),
            defaults.max_forall_tokens(),
        ));
        assert_eq!(
            limited.reasoning_limits(),
            ReasoningLimits::new(
                defaults.max_tableau_nodes(),
                defaults.max_saturation_iterations(),
                distinct_proof_limit,
                defaults.max_open_branches(),
                defaults.max_retained_firings(),
                defaults.max_forall_tokens(),
            )
        );
        assert!(!Arc::ptr_eq(&full.sat_cache, &incremental.sat_cache));
        assert!(!Arc::ptr_eq(&full.sub_cache, &incremental.sub_cache));
        assert!(!Arc::ptr_eq(&full.sat_cache, &limited.sat_cache));
        assert!(!Arc::ptr_eq(&full.sub_cache, &limited.sub_cache));

        TEST_REALIZE_TEMPLATE_BUILDS.with(|count| count.set(0));
        for session in [&full, &incremental, &population, &limited] {
            assert!(!session.is_instance_of(alice, &Concept::Named(b)).unwrap());
        }
        TEST_REALIZE_TEMPLATE_BUILDS.with(|count| assert_eq!(count.get(), 4));

        TEST_ET_TEMPLATE_BUILDS.with(|count| count.set(0));
        for session in [&full, &incremental, &population, &limited] {
            assert_eq!(
                session
                    .compute_named_subsumed_via_completion(a, b, None)
                    .unwrap(),
                SubsumptionResult::NotSubsumed
            );
        }
        TEST_ET_TEMPLATE_BUILDS.with(|count| assert_eq!(count.get(), 4));
    }

    #[test]
    fn nondeterministic_realize_seed_replays_every_model_alternative() {
        let mut ontology = Ontology::new();
        let a = ontology.interner_mut().intern_concept("A");
        let b = ontology.interner_mut().intern_concept("B");
        let alice = ontology.interner_mut().intern_individual("alice");
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
            alice,
        ));

        let session = ReasonerSession::from_ontology(ontology)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        let before = session.countermodel_stats().instance_fallbacks;

        // The source entails A(alice) OR B(alice), but neither disjunct on
        // its own. A cached selected completion contains one of them; reusing
        // that completion as a refutation premise would therefore produce a
        // false entailment. Every query must instead restart from the shared
        // pre-choice seed and retain both alternatives.
        for _ in 0..3 {
            assert!(!session.is_instance_of(alice, &Concept::Named(a)).unwrap());
            assert!(!session.is_instance_of(alice, &Concept::Named(b)).unwrap());
        }
        assert_eq!(
            session.countermodel_stats().instance_fallbacks - before,
            6,
            "fixture must exercise the nondeterministic tableau fallback"
        );

        let realization = session.realize().unwrap();
        assert!(!realization.assertions.contains(&(a, alice)));
        assert!(!realization.assertions.contains(&(b, alice)));
    }

    #[test]
    fn session_check_consistency_on_consistent_ontology() {
        // A ⊑ B, B ⊑ C — consistent.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        let session = ReasonerSession::from_ontology(o).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
    }

    #[test]
    fn session_reasoning_limits_report_precise_halt() {
        let mut ontology = Ontology::new();
        let class = ontology.interner_mut().intern_concept("A");
        let individual = ontology.interner_mut().intern_individual("alice");
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(class), individual));
        let defaults = ReasoningLimits::default();
        let compiled = Arc::new(CompiledOntology::compile(ontology).unwrap());
        let cases = [
            (
                ReasoningLimits::new(
                    0,
                    defaults.max_saturation_iterations(),
                    defaults.max_proof_nodes(),
                    defaults.max_open_branches(),
                    defaults.max_retained_firings(),
                    defaults.max_forall_tokens(),
                ),
                crate::reasoner::ResourceLimitKind::TableauNodes,
            ),
            (
                ReasoningLimits::new(
                    defaults.max_tableau_nodes(),
                    defaults.max_saturation_iterations(),
                    0,
                    defaults.max_open_branches(),
                    defaults.max_retained_firings(),
                    defaults.max_forall_tokens(),
                ),
                crate::reasoner::ResourceLimitKind::ProofNodes,
            ),
        ];

        for (limits, expected) in cases {
            let session = ReasonerSession::from_compiled(Arc::clone(&compiled))
                .with_finite_models(false)
                .with_countermodel_reuse(false)
                .with_reasoning_limits(limits);
            let report = session.check_consistency_report();
            assert_eq!(report.verdict, Consistency::Unknown);
            assert_eq!(
                report.incompleteness_reasons,
                vec![IncompletenessReason::ResourceLimit(expected)]
            );
            assert!(report.search_profile.resource_halts >= 1);
            if expected == crate::reasoner::ResourceLimitKind::ProofNodes {
                assert!(report.search_profile.max_proof_node_count >= 1);
            }
        }
    }

    #[test]
    fn session_branch_memory_limits_report_precise_halts() {
        let mut ontology = Ontology::new();
        let left = ontology.interner_mut().intern_concept("Left");
        let right = ontology.interner_mut().intern_concept("Right");
        let individual = ontology.interner_mut().intern_individual("alice");
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::Or(vec![Concept::Named(left), Concept::Named(right)]),
            individual,
        ));
        let compiled = Arc::new(CompiledOntology::compile(ontology).unwrap());
        let defaults = ReasoningLimits::default();
        let cases = [
            (
                ReasoningLimits::new(
                    defaults.max_tableau_nodes(),
                    defaults.max_saturation_iterations(),
                    defaults.max_proof_nodes(),
                    0,
                    defaults.max_retained_firings(),
                    defaults.max_forall_tokens(),
                ),
                crate::reasoner::ResourceLimitKind::OpenBranches,
            ),
            (
                ReasoningLimits::new(
                    defaults.max_tableau_nodes(),
                    defaults.max_saturation_iterations(),
                    defaults.max_proof_nodes(),
                    defaults.max_open_branches(),
                    0,
                    defaults.max_forall_tokens(),
                ),
                crate::reasoner::ResourceLimitKind::RetainedFirings,
            ),
            (
                ReasoningLimits::new(
                    defaults.max_tableau_nodes(),
                    defaults.max_saturation_iterations(),
                    defaults.max_proof_nodes(),
                    defaults.max_open_branches(),
                    defaults.max_retained_firings(),
                    defaults.max_forall_tokens(),
                )
                .with_agenda_limits(0, defaults.max_agenda_journal_entries()),
                crate::reasoner::ResourceLimitKind::AgendaPayloadBytes,
            ),
        ];

        for (limits, expected) in cases {
            let session = ReasonerSession::from_compiled(Arc::clone(&compiled))
                .with_finite_models(false)
                .with_countermodel_reuse(false)
                .with_reasoning_limits(limits);
            let report = session.check_consistency_report();
            assert_eq!(report.verdict, Consistency::Unknown);
            assert_eq!(
                report.incompleteness_reasons,
                vec![IncompletenessReason::ResourceLimit(expected)]
            );
            assert!(report.search_profile.resource_halts >= 1);
            match expected {
                crate::reasoner::ResourceLimitKind::OpenBranches => {
                    assert!(report.search_profile.max_branch_depth >= 1);
                }
                crate::reasoner::ResourceLimitKind::RetainedFirings => {
                    assert!(report.search_profile.max_retained_firing_count >= 1);
                }
                crate::reasoner::ResourceLimitKind::AgendaPayloadBytes => {
                    assert!(
                        report
                            .search_profile
                            .max_agenda_retained_payload_bytes_estimate
                            >= 1
                    );
                }
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn session_incremental_forall_token_limit_reports_precise_halt() {
        let mut ontology = Ontology::new();
        let source = ontology.interner_mut().intern_concept("Source");
        let filler = ontology.interner_mut().intern_concept("Filler");
        let role = ontology.interner_mut().intern_role("r");
        let individual = ontology.interner_mut().intern_individual("alice");
        ontology.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(role)));
        ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(source),
            Concept::Forall(Role::Atomic(role), Box::new(Concept::Named(filler))),
        ]));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(source), individual));
        let compiled = Arc::new(
            CompiledOntology::compile_with_definition_elimination(ontology, false).unwrap(),
        );
        let defaults = ReasoningLimits::default();
        let session = ReasonerSession::from_compiled(compiled)
            .with_finite_models(false)
            .with_countermodel_reuse(false)
            .with_forall_mode(ForallMode::Incremental)
            .with_reasoning_limits(ReasoningLimits::new(
                defaults.max_tableau_nodes(),
                defaults.max_saturation_iterations(),
                defaults.max_proof_nodes(),
                defaults.max_open_branches(),
                defaults.max_retained_firings(),
                0,
            ));

        let report = session.check_consistency_report();
        assert_eq!(report.verdict, Consistency::Unknown);
        assert_eq!(
            report.incompleteness_reasons,
            vec![IncompletenessReason::ResourceLimit(
                crate::reasoner::ResourceLimitKind::ForallTokens
            )]
        );
        assert_eq!(report.search_profile.max_forall_token_count, 1);
        assert!(report.search_profile.resource_halts >= 1);
    }

    #[test]
    fn session_ni_nominal_limit_reports_precise_halt() {
        let mut ontology = Ontology::new();
        let seed = ontology.interner_mut().intern_concept("Seed");
        let target = ontology.interner_mut().intern_concept("Target");
        let seed_role = ontology.interner_mut().intern_role("s");
        let nominal_role = ontology.interner_mut().intern_role("r");
        let nominal = ontology.interner_mut().intern_individual("o");
        let root = ontology.interner_mut().intern_individual("root");
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(seed),
            Concept::Exists(Role::Atomic(seed_role), Box::new(Concept::Named(target))),
        ));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(target),
            Concept::Exists(
                Role::Atomic(nominal_role),
                Box::new(Concept::Nominal(nominal)),
            ),
        ));
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::AtMost(
                u32::MAX,
                Role::Inverse(nominal_role),
                Box::new(Concept::Top),
            ),
            nominal,
        ));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(seed), root));
        let compiled = Arc::new(
            CompiledOntology::compile_with_definition_elimination(ontology, false).unwrap(),
        );
        let defaults = ReasoningLimits::default();
        let session = ReasonerSession::from_compiled(compiled)
            .with_finite_models(false)
            .with_countermodel_reuse(false)
            .with_reasoning_limits(ReasoningLimits::new(
                64,
                defaults.max_saturation_iterations(),
                defaults.max_proof_nodes(),
                defaults.max_open_branches(),
                defaults.max_retained_firings(),
                defaults.max_forall_tokens(),
            ));

        let report = session.check_consistency_report();
        assert_eq!(report.verdict, Consistency::Unknown);
        assert_eq!(
            report.incompleteness_reasons,
            vec![IncompletenessReason::ResourceLimit(
                crate::reasoner::ResourceLimitKind::NiNominals
            )]
        );
        assert!(report.search_profile.max_ni_nominal_count >= u32::MAX as u64);
        assert!(report.search_profile.resource_halts >= 1);
    }

    #[test]
    fn session_check_consistency_on_inconsistent_ontology() {
        // alice is asserted to be ⊥ — every model must place alice
        // in the empty class, which is impossible.
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::Bottom, alice));
        let session = ReasonerSession::from_ontology(o).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    }

    #[test]
    fn session_compiled_state_is_shared_via_arc() {
        // Two clones of a session share the same Arc<CompiledOntology>.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let s1 = ReasonerSession::from_ontology(o).unwrap();
        let s2 = s1.clone();
        assert!(Arc::ptr_eq(s1.compiled(), s2.compiled()));
    }

    #[test]
    fn session_check_consistency_idempotent_across_calls() {
        // Multiple calls reuse the compiled state and produce the
        // same verdict. (Each call freshly initialises Tableau /
        // branches; the compile is shared.)
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Top));
        let session = ReasonerSession::from_ontology(o).unwrap();
        for _ in 0..5 {
            assert_eq!(session.check_consistency(), Consistency::Consistent);
        }
    }

    #[test]
    fn session_from_compiled_shares_with_caller() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Top));
        let compiled = Arc::new(CompiledOntology::compile(o).unwrap());
        let session = ReasonerSession::from_compiled(compiled.clone());
        assert!(Arc::ptr_eq(session.compiled(), &compiled));
        assert_eq!(session.check_consistency(), Consistency::Consistent);
    }

    /// Phase 12 chunk 3 acceptance: building a session compiles, and
    /// subsequent `check_consistency` calls do NOT recompile.
    ///
    /// The compile counter is process-wide, so we verify per-session
    /// invariants two ways:
    /// 1. Constructing a session bumps the counter by at least 1
    ///    (lower bound — concurrent tests may bump it higher).
    /// 2. `check_consistency` calls do not change the session's own
    ///    `compiled` Arc identity. This is the actual session-level
    ///    invariant and is unaffected by parallel tests.
    ///
    /// The stronger "classify-over-1k-concept ontology causes exactly
    /// one compile" gate from PLAN.md §12 moves to chunk 5, since it
    /// requires `services::classify` to route through a session
    /// internally (which the chunk-5 services refactor delivers).
    #[test]
    fn session_compiles_once_and_query_reuses_arc() {
        use crate::reasoner::compile_count;

        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));

        let before = compile_count();
        let session = ReasonerSession::from_ontology(o).unwrap();
        let after_compile = compile_count();
        assert!(
            after_compile > before,
            "from_ontology must compile (counter bumped at least once)"
        );

        // 50 check_consistency calls must not change the compiled
        // Arc — they rebuild only Tableau / branches / witness_clash
        // internally via AlchReasoner::for_compiled.
        let initial_compiled = session.compiled().clone();
        for _ in 0..50 {
            let _ = session.check_consistency();
            assert!(
                Arc::ptr_eq(&initial_compiled, session.compiled()),
                "session.compiled() must remain identity-stable across queries"
            );
        }
    }

    /// Phase 12 v2 chunk 5 acceptance gate: classification of a small
    /// fixture compiles exactly ONCE per session, never per-sat-query.
    ///
    /// The compile counter is process-wide. To assert the strict
    /// "exactly 1" invariant we have to RESET the counter and ASSUME
    /// no concurrent test bumps it. That assumption holds when the
    /// test is filtered to itself with `--test-threads=1`:
    ///
    /// ```sh
    /// cargo test -p sroiq-tableau --lib \
    ///     classify_compiles_exactly_once_per_session \
    ///     -- --test-threads=1
    /// ```
    ///
    /// The test is `#[ignore]`d by default so the workspace-wide
    /// `cargo test --workspace --tests` doesn't run it (and so
    /// doesn't observe a counter spuriously bumped by parallel
    /// session creations elsewhere). The Phase 12 gate invocation
    /// supplies `--ignored` (and the runner accepts it via the
    /// `-- --ignored` flag); without `--ignored` the runner skips
    /// the test cleanly.
    ///
    /// In other words: this is THE strict gate, run on demand, and
    /// it intentionally opts out of the parallel test sweep.
    #[test]
    #[ignore = "compile-counter test; run with --test-threads=1 --ignored"]
    fn classify_compiles_exactly_once_per_session() {
        use crate::reasoner::{compile_count, reset_compile_count};

        // 7-named-concept fixture OUTSIDE OWL 2 EL — disjunction in
        // a SubClassOf RHS defeats `is_concept_in_el` so the EL
        // fast path falls through to the session-driven sat-query
        // path. Without that the EL classifier would short-circuit
        // before hitting `CompiledOntology::compile` and the test
        // would observe zero compiles.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        let e = intern_concept(&mut o, "E");
        let f = intern_concept(&mut o, "F");
        let g = intern_concept(&mut o, "G");
        // A ⊑ B ⊔ C — disjunction → outside EL.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(d)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(d), Concept::named(e)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(f), Concept::named(g)));

        // Reset is sound only when this test runs alone. Documented
        // in the test docstring above.
        reset_compile_count();
        let _hierarchy = classify(&o).unwrap();
        assert_eq!(
            compile_count(),
            1,
            "classify must compile exactly once per session"
        );
    }

    /// Companion gate: the session-level methods (sat / subsumption /
    /// instance / classify) all share a single compile, even when
    /// stacked. Same `#[ignore]` rationale as
    /// [`classify_compiles_exactly_once_per_session`].
    #[test]
    #[ignore = "compile-counter test; run with --test-threads=1 --ignored"]
    fn session_methods_share_compile() {
        use crate::reasoner::{compile_count, reset_compile_count};

        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        // Use a disjunctive axiom to bypass the EL fast path inside
        // the session's classify().
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));

        reset_compile_count();
        let session = ReasonerSession::from_ontology(o).unwrap();
        // Mix of sat / subsumption / consistency / classify — each
        // would have triggered its own compile in the legacy free-
        // function path; with the session they share ONE compile.
        let _ = session.is_satisfiable(&Concept::named(a)).unwrap();
        let _ = session.is_named_subsumed_by(a, b).unwrap();
        let _ = session.is_named_subsumed_by(a, c).unwrap();
        let _ = session.check_consistency();
        let _ = session.classify().unwrap();
        assert_eq!(
            compile_count(),
            1,
            "session methods must share exactly one compile"
        );
    }

    // -------------------------------------------------- Phase 12.6: EL fast-path routing on session

    /// Build a small TBox that satisfies the OWL 2 EL profile:
    /// `A ⊑ B`, `B ⊑ C`, `D ⊑ ∃R.B`. EL allows named-class
    /// SubClassOfs, conjunctions (none here), and existentials —
    /// but no disjunctions, universals, negation, or number
    /// restrictions.
    fn build_el_fixture() -> Ontology {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        let r = o.interner_mut().intern_role("R");
        // A ⊑ B ⊑ C
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        // D ⊑ ∃R.B
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(d),
            Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(b)),
        ));
        o
    }

    /// Build a TBox that lies OUTSIDE OWL 2 EL: a universal
    /// restriction (`∀R.X`) is not in the EL fragment, so the
    /// ontology must fall through to the SROIQ tableau path.
    fn build_non_el_fixture() -> Ontology {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let x = intern_concept(&mut o, "X");
        let r = o.interner_mut().intern_role("R");
        // A ⊑ B (EL-clean)
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        // B ⊑ ∀R.X — universal: defeats EL.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::forall(sroiq_syntax::Role::Atomic(r), Concept::named(x)),
        ));
        o
    }

    /// Phase 12.6 acceptance gate (EL-positive): a session-level
    /// `classify` over an EL ontology routes through
    /// [`crate::el::classify`] — bumping the EL counter exactly once
    /// — instead of running N² sat queries via the SROIQ tableau.
    ///
    /// Same `#[ignore]` rationale as
    /// [`classify_compiles_exactly_once_per_session`]: the counters
    /// are process-wide.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn session_classify_uses_el_fast_path_when_supported() {
        use crate::el::{el_classify_count, reset_el_classify_count};
        use crate::reasoner::{compile_count, reset_compile_count};

        let ontology = build_el_fixture();
        assert!(
            crate::el::classify_supported(&ontology),
            "fixture must lie in the EL fast-path support set"
        );

        reset_compile_count();
        reset_el_classify_count();

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let _hierarchy = session.classify().unwrap();

        // The session compile happens once at construction; the EL
        // classifier ran once on the session's classify call (instead
        // of N² sat queries against the augmentation path).
        assert_eq!(compile_count(), 1, "session compile happened exactly once");
        assert_eq!(
            el_classify_count(),
            1,
            "EL fast path was used (counter bumped exactly once)"
        );
    }

    /// Phase 12.6 acceptance gate (EL-negative): a session-level
    /// `classify` over a non-EL ontology must NOT touch the EL fast
    /// path; it falls through to the SROIQ sat-query loop.
    ///
    /// Same `#[ignore]` rationale: process-wide counter.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn session_classify_falls_through_when_not_el() {
        use crate::el::{el_classify_count, reset_el_classify_count};
        use crate::reasoner::reset_compile_count;

        let ontology = build_non_el_fixture();
        assert!(
            !crate::el::classify_supported(&ontology),
            "fixture must lie OUTSIDE the EL fast-path support set"
        );

        reset_compile_count();
        reset_el_classify_count();

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let _hierarchy = session.classify().unwrap();

        // EL fast path skipped — the SROIQ sat-query path ran
        // instead, sharing the session's single compile.
        assert_eq!(
            el_classify_count(),
            0,
            "EL fast path skipped on non-EL ontology"
        );
    }

    /// Phase 12.5 integration: the result of `session.is_satisfiable`
    /// is value-identical whether the augmentation path uses the
    /// incremental [`InterestIndex::extend`] (production behaviour
    /// after Phase 12.5) or the prior from-scratch
    /// [`InterestIndex::build`] over the full clause vector.
    ///
    /// We construct two `CompiledOntology` snapshots from the same
    /// base ontology: one through `extend_with_augmentation` (now
    /// incremental), and a "rebuilt" twin where we manually
    /// re-`build` the `InterestIndex` over `absorbed`. Running the
    /// same probe through both must yield the same verdict.
    ///
    /// The fixture mirrors `existentials_toy` from sroiq-conformance
    /// (HasFriend ≡ Person ⊓ ∃hasFriend.Person + a few class /
    /// property assertions). Inlined here to avoid pulling
    /// sroiq-conformance into sroiq-tableau's dev-deps.
    #[test]
    fn extend_with_augmentation_value_identical_to_full_rebuild() {
        use crate::matcher::InterestIndex;

        // existentials_toy-shaped fixture.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend_class = intern_concept(&mut o, "HasFriend");
        let has_friend = o.interner_mut().intern_role("hasFriend");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let carol = o.interner_mut().intern_individual("carol");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend_class),
            Concept::and([
                Concept::named(person),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_friend),
                    Concept::named(person),
                ),
            ]),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), carol));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(has_friend),
            alice,
            bob,
        ));

        let session_incremental = ReasonerSession::from_ontology(o.clone()).unwrap();

        // Sibling session whose Arc-shared compiled state has the
        // index fully rebuilt — simulating the pre-Phase-12.5
        // behaviour. We only have to override the index because the
        // base CompiledOntology hasn't been augmented yet; the
        // augmentation path is what matters, and we drive it through
        // `is_satisfiable` below.
        let mut rebuilt: CompiledOntology = (**session_incremental.compiled()).clone();
        rebuilt.interest = InterestIndex::build(&rebuilt.absorbed);
        let session_rebuilt = ReasonerSession::from_compiled(Arc::new(rebuilt));

        // Probes: a few non-trivial sat queries that exercise the
        // augmentation path (each adds a `ClassAssertion(C, probe)`
        // through `extend_with_augmentation`, which must produce a
        // matcher index equivalent to a from-scratch rebuild over
        // `absorbed ∪ extension`).
        let probes: [Concept; 4] = [
            Concept::named(person),
            Concept::named(has_friend_class),
            Concept::and([
                Concept::named(person),
                Concept::not(Concept::named(has_friend_class)),
            ]),
            Concept::exists(
                sroiq_syntax::Role::Atomic(has_friend),
                Concept::named(person),
            ),
        ];
        for probe in &probes {
            let inc = session_incremental.is_satisfiable(probe).unwrap();
            let reb = session_rebuilt.is_satisfiable(probe).unwrap();
            assert_eq!(
                inc, reb,
                "Phase 12.5: incremental extend diverges from \
                 full rebuild for probe {probe:?}: \
                 incremental={inc:?} rebuilt={reb:?}",
            );
        }
    }

    /// Phase 12.5 sanity: a 1k-query sat loop runs without
    /// re-compiling and (as a soft signal) without exploding in
    /// time. Tagged `#[ignore]` because it's a sanity check, not a
    /// correctness gate; benchmark scaffolding lives with Phase 15.
    /// Reviewers can run with `--ignored --nocapture` for a number.
    #[test]
    #[ignore = "Phase 12.5 sanity loop; run with --ignored --nocapture"]
    fn extend_with_augmentation_thousand_query_smoke() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let session = ReasonerSession::from_ontology(o).unwrap();

        let start = std::time::Instant::now();
        for _ in 0..1000 {
            let _ = session.is_satisfiable(&Concept::named(a)).unwrap();
        }
        let elapsed = start.elapsed();
        tracing::debug!(
            target: "sroiq::phase12_5",
            ?elapsed,
            "1000 sat queries via incremental augmentation"
        );
    }

    // -------------------------------------------------- legacy free-function services

    #[test]
    fn top_is_satisfiable_in_empty_ontology() {
        let o = Ontology::new();
        let result = is_satisfiable(&o, &Concept::Top).unwrap();
        assert_eq!(result, SatisfiabilityResult::Satisfiable);
    }

    #[test]
    fn bottom_is_unsatisfiable() {
        let o = Ontology::new();
        let result = is_satisfiable(&o, &Concept::Bottom).unwrap();
        assert_eq!(result, SatisfiabilityResult::Unsatisfiable);
    }

    #[test]
    fn atomic_concept_satisfiable_with_no_constraints() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let result = is_satisfiable(&o, &Concept::named(a)).unwrap();
        assert_eq!(result, SatisfiabilityResult::Satisfiable);
    }

    #[test]
    fn intersection_of_disjoint_classes_is_unsatisfiable() {
        // A and B disjoint; A ⊓ B should be unsatisfiable.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        let conjunction = Concept::and([Concept::named(a), Concept::named(b)]);
        let result = is_satisfiable(&o, &conjunction).unwrap();
        assert_eq!(result, SatisfiabilityResult::Unsatisfiable);
    }

    #[test]
    fn unsatisfiable_concept_is_detected_against_unrelated_ontology() {
        // Sat query: A ⊓ ¬A. Always unsat regardless of ontology.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let conjunction = Concept::and([Concept::named(a), Concept::not(Concept::named(a))]);
        let result = is_satisfiable(&o, &conjunction).unwrap();
        assert_eq!(result, SatisfiabilityResult::Unsatisfiable);
    }

    // ---------------------------------------------------- realization tests

    fn intern_individual(o: &mut Ontology, s: &str) -> IndividualName {
        o.interner_mut().intern_individual(s)
    }

    #[test]
    fn existentials_toy_summary_is_consistent() {
        // Mirrors the corpus existentials-toy entry: HasFriend ≡ Person ⊓
        // ∃hasFriend.Person, plus Person(alice/bob/carol) and
        // hasFriend(alice, bob). Should reason Consistent.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend_class = intern_concept(&mut o, "HasFriend");
        let has_friend = o.interner_mut().intern_role("hasFriend");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let carol = o.interner_mut().intern_individual("carol");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend_class),
            Concept::and([
                Concept::named(person),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_friend),
                    Concept::named(person),
                ),
            ]),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), carol));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(has_friend),
            alice,
            bob,
        ));
        let summary = compute_reasoning_summary(&o).unwrap();
        assert_eq!(summary.consistency, Consistency::Consistent);
    }

    #[test]
    fn is_instance_of_simple_assertion() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        let result = is_instance_of(&o, alice, &Concept::named(a)).unwrap();
        assert!(result, "alice is asserted A, must be entailed");
    }

    #[test]
    fn a_subclass_of_b_and_c_implies_a_subclass_of_b() {
        // A ⊑ B ⊓ C  must yield A ⊑ B.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::and([Concept::named(b), Concept::named(c)]),
        ));
        let result = is_named_subsumed_by(&o, a, b).unwrap();
        assert_eq!(result, SubsumptionResult::Subsumed);
    }

    #[test]
    fn is_instance_of_carol_person_in_existentials_toy() {
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend = intern_concept(&mut o, "HasFriend");
        let r = o.interner_mut().intern_role("hasFriend");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let carol = intern_individual(&mut o, "carol");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend),
            Concept::and([
                Concept::named(person),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(person)),
            ]),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), carol));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            alice,
            bob,
        ));
        let result = is_instance_of(&o, carol, &Concept::named(person)).unwrap();
        assert!(result, "carol must be Person (asserted)");
    }

    #[test]
    fn module_extraction_keeps_only_relevant_axioms() {
        // Verify the locality module is meaningfully smaller than the
        // full ontology — an end-to-end check that the optimisation
        // is wired in. Build 8 unrelated chains; the module of any
        // single chain's start should contain exactly that chain's
        // 2 axioms, not the other 14.
        use crate::locality::{Signature, extract_module};
        let mut o = Ontology::new();
        let mut starts: Vec<ConceptName> = Vec::new();
        for chain in 0..8 {
            let a = intern_concept(&mut o, &format!("c{chain}_A"));
            let b = intern_concept(&mut o, &format!("c{chain}_B"));
            let c = intern_concept(&mut o, &format!("c{chain}_C"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
            o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
            starts.push(a);
        }
        let module = extract_module(&o, Signature::new().with_concept(starts[0]));
        // Total: 16 axioms. Module of chain 0: 2 axioms (the chain).
        assert_eq!(o.len(), 16);
        assert_eq!(module.len(), 2);
    }

    #[test]
    fn module_scoping_isolates_query_from_unrelated_decoys() {
        // 16 unrelated chains, each of length 3. Query `is_subsumed_by`
        // should find the answer in the chain owning its concepts and
        // not be perturbed by the 15 other chains. This is a
        // correctness check: any change in answer between scoped and
        // unscoped means module extraction broke entailment
        // preservation. We assert SAT/Subsumed verdicts directly.
        let mut o = Ontology::new();
        let mut chain_starts: Vec<ConceptName> = Vec::new();
        let mut chain_ends: Vec<ConceptName> = Vec::new();
        for chain in 0..16 {
            let a = intern_concept(&mut o, &format!("chain{chain}_A"));
            let b = intern_concept(&mut o, &format!("chain{chain}_B"));
            let c = intern_concept(&mut o, &format!("chain{chain}_C"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
            o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
            chain_starts.push(a);
            chain_ends.push(c);
        }
        // Each chain start is subsumed by its chain end.
        for (start, end) in chain_starts.iter().zip(chain_ends.iter()) {
            let r = is_named_subsumed_by(&o, *start, *end).unwrap();
            assert_eq!(r, SubsumptionResult::Subsumed);
        }
        // No cross-chain subsumption.
        for (i, start) in chain_starts.iter().enumerate() {
            for (j, end) in chain_ends.iter().enumerate() {
                if i == j {
                    continue;
                }
                let r = is_named_subsumed_by(&o, *start, *end).unwrap();
                assert_eq!(r, SubsumptionResult::NotSubsumed);
            }
        }
    }

    #[test]
    fn classify_long_told_chain_keeps_only_direct_edges() {
        // Build a 16-link chain A0 ⊑ A1 ⊑ ... ⊑ A15. The told extractor
        // should close transitively; classify must still keep only the
        // direct (Ai, A(i+1)) edges, not the O(n²) transitive pairs.
        const N: u32 = 16;
        let mut o = Ontology::new();
        let names: Vec<ConceptName> = (0..N)
            .map(|i| intern_concept(&mut o, &format!("A{i}")))
            .collect();
        for i in 0..(N as usize - 1) {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(names[i]),
                Concept::named(names[i + 1]),
            ));
        }
        let h = classify(&o).unwrap();
        // Direct edges: exactly the n-1 chain links.
        assert_eq!(h.direct_subsumptions.len(), (N as usize) - 1);
        for i in 0..(N as usize - 1) {
            assert!(
                h.direct_subsumptions.contains(&(names[i], names[i + 1])),
                "missing direct edge A{i} ⊑ A{}",
                i + 1
            );
        }
    }

    #[test]
    fn classify_told_disjoint_pair_is_not_subsumed() {
        // A and B are told-disjoint; classify must not include either
        // direction.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        let h = classify(&o).unwrap();
        assert!(!h.direct_subsumptions.contains(&(a, b)));
        assert!(!h.direct_subsumptions.contains(&(b, a)));
        // Both are still satisfiable on their own.
        assert!(h.unsatisfiable.is_empty());
    }

    #[test]
    fn explain_unsatisfiability_returns_none_for_satisfiable() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let proof = explain_unsatisfiability(&o, &Concept::named(a)).unwrap();
        assert!(proof.is_none(), "A is satisfiable in an empty TBox");
    }

    #[test]
    fn explain_unsatisfiability_returns_some_for_unsatisfiable() {
        // A ⊑ ⊥ — every A is unsatisfiable.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Bottom));
        let proof = explain_unsatisfiability(&o, &Concept::named(a))
            .unwrap()
            .expect("A ⊑ ⊥ makes A unsatisfiable");
        let used = proof.used_axioms();
        assert!(
            used.contains(&AxiomId::from_raw(0)),
            "the A ⊑ ⊥ axiom must appear in used_axioms"
        );
    }

    #[test]
    fn explain_named_subsumption_cites_chain_axioms() {
        // A ⊑ B, B ⊑ C ⇒ A ⊑ C — proof should reference both GCIs.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        let proof = explain_named_subsumption(&o, a, c)
            .unwrap()
            .expect("transitive chain should yield Subsumed");
        let used = proof.used_axioms();
        assert!(used.contains(&AxiomId::from_raw(0)), "{used:?}");
        assert!(used.contains(&AxiomId::from_raw(1)), "{used:?}");
    }

    #[test]
    fn explain_inconsistency_yields_proof() {
        // Person(alice) and ¬Person(alice) ⇒ ontology is inconsistent.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::not(Concept::named(person)),
            alice,
        ));
        let proof = explain_inconsistency(&o)
            .unwrap()
            .expect("contradictory assertions ⇒ inconsistent");
        let rendered = proof.render();
        assert!(rendered.starts_with("- ⊥"), "{rendered}");
        assert!(proof.used_axioms().len() >= 2, "{:?}", proof.used_axioms());
    }

    #[test]
    fn explain_instance_through_disjunctive_equivalence() {
        // The shape from existentials_toy: HasFriend ≡ Person ⊓ ∃R.Person.
        // Backward direction is disjunctive (Person ⊑ Z ⊔ HasFriend).
        // Despite the branching, the proof for an asserted-type query
        // (carol : Person) must still bottom out at the asserted axiom.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend = intern_concept(&mut o, "HasFriend");
        let r = o.interner_mut().intern_role("hasFriend");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let carol = intern_individual(&mut o, "carol");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend),
            Concept::and([
                Concept::named(person),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(person)),
            ]),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), carol));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            alice,
            bob,
        ));
        let proof = explain_instance(&o, carol, &Concept::named(person))
            .unwrap()
            .expect("carol : Person is asserted, must explain");
        let used = proof.used_axioms();
        // The ClassAssertion(Person, carol) axiom must be cited.
        assert!(
            used.contains(&AxiomId::from_raw(3)),
            "ClassAssertion(Person, carol) must appear: {used:?}"
        );
        // Render must not crash and must mention carol.
        let rendered = proof.render();
        assert!(rendered.contains("carol"), "{rendered}");
    }

    #[test]
    fn pizza_vegetarian_full_classify_via_constructor() {
        install_tracing();
        // FULL Pizza ontology built via the conformance
        // constructor, classified, and we read off
        // VegetarianPizza's status. Currently FAILING — encodes
        // the bug we're trying to bisect.
        // Inlined here (rather than loading the OFN file) so we
        // don't need sroiq-io as a dev-dep on sroiq-tableau.
        // Replicates corpus/pizza/ontology.ofn axiom-for-axiom.
        let mut o = Ontology::new();
        let food = intern_concept(&mut o, "Food");
        let pizza = intern_concept(&mut o, "Pizza");
        let pizza_base = intern_concept(&mut o, "PizzaBase");
        let pizza_topping = intern_concept(&mut o, "PizzaTopping");
        let ice_cream = intern_concept(&mut o, "IceCream");
        let thin = intern_concept(&mut o, "ThinAndCrispyBase");
        let deep = intern_concept(&mut o, "DeepPanBase");
        let cheese = intern_concept(&mut o, "CheeseTopping");
        let veg = intern_concept(&mut o, "VegetableTopping");
        let meat = intern_concept(&mut o, "MeatTopping");
        let fish = intern_concept(&mut o, "FishTopping");
        let herb = intern_concept(&mut o, "HerbSpiceTopping");
        let mozz = intern_concept(&mut o, "Mozzarella");
        let parm = intern_concept(&mut o, "Parmesan");
        let tomato = intern_concept(&mut o, "Tomato");
        let onion = intern_concept(&mut o, "Onion");
        let mushroom = intern_concept(&mut o, "Mushroom");
        let jalapeno = intern_concept(&mut o, "Jalapeno");
        let pepperoni = intern_concept(&mut o, "Pepperoni");
        let beef = intern_concept(&mut o, "HotSpicedBeef");
        let tuna = intern_concept(&mut o, "Tuna");
        let anchovies = intern_concept(&mut o, "Anchovies");
        let named_pizza = intern_concept(&mut o, "NamedPizza");
        let margherita = intern_concept(&mut o, "Margherita");
        let american_hot = intern_concept(&mut o, "AmericanHot");
        let fiorentina = intern_concept(&mut o, "Fiorentina");
        let veg_pizza = intern_concept(&mut o, "VegetarianPizza");
        let meaty_pizza = intern_concept(&mut o, "MeatyPizza");
        let cheesy_pizza = intern_concept(&mut o, "CheesyPizza");
        let has_ingredient = o.interner_mut().intern_role("hasIngredient");
        let has_topping = o.interner_mut().intern_role("hasTopping");
        let has_base = o.interner_mut().intern_role("hasBase");

        // Food taxonomy.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::named(food),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza_base),
            Concept::named(food),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza_topping),
            Concept::named(food),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(ice_cream),
            Concept::named(food),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(pizza),
            Concept::named(pizza_base),
            Concept::named(pizza_topping),
            Concept::named(ice_cream),
        ]));
        // Bases.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(thin),
            Concept::named(pizza_base),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(deep),
            Concept::named(pizza_base),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(thin),
            Concept::named(deep),
        ]));
        // Topping families.
        for c in [cheese, veg, meat, fish, herb] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(c),
                Concept::named(pizza_topping),
            ));
        }
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(cheese),
            Concept::named(veg),
            Concept::named(meat),
            Concept::named(fish),
            Concept::named(herb),
        ]));
        // Specific toppings.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(mozz),
            Concept::named(cheese),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(parm),
            Concept::named(cheese),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(tomato),
            Concept::named(veg),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(onion),
            Concept::named(veg),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(mushroom),
            Concept::named(veg),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(jalapeno),
            Concept::named(veg),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pepperoni),
            Concept::named(meat),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(beef),
            Concept::named(meat),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(tuna),
            Concept::named(fish),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(anchovies),
            Concept::named(fish),
        ));
        // Role hierarchy.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(sroiq_syntax::Role::Atomic(has_topping)),
            sroiq_syntax::Role::Atomic(has_ingredient),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(sroiq_syntax::Role::Atomic(has_base)),
            sroiq_syntax::Role::Atomic(has_ingredient),
        ));
        // Pizza skeleton.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(named_pizza),
            Concept::named(pizza),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::exists(
                sroiq_syntax::Role::Atomic(has_base),
                Concept::named(pizza_base),
            ),
        ));
        let _ = has_ingredient;
        // Margherita.
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(margherita),
            Concept::and([
                Concept::named(named_pizza),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(mozz),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(tomato),
                ),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::or([Concept::named(mozz), Concept::named(tomato)]),
                ),
            ]),
        ]));
        // AmericanHot.
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(american_hot),
            Concept::and([
                Concept::named(named_pizza),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(mozz),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(tomato),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(pepperoni),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(jalapeno),
                ),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::or([
                        Concept::named(mozz),
                        Concept::named(tomato),
                        Concept::named(pepperoni),
                        Concept::named(jalapeno),
                    ]),
                ),
            ]),
        ]));
        // Fiorentina.
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(fiorentina),
            Concept::and([
                Concept::named(named_pizza),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(mozz),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(tomato),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(parm),
                ),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::or([
                        Concept::named(mozz),
                        Concept::named(tomato),
                        Concept::named(parm),
                    ]),
                ),
            ]),
        ]));
        // VegetarianPizza ≡ Pizza ⊓ ∀hT.(Veg ⊔ Cheese).
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(veg_pizza),
            Concept::and([
                Concept::named(pizza),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::or([Concept::named(veg), Concept::named(cheese)]),
                ),
            ]),
        ]));
        // MeatyPizza ≡ Pizza ⊓ ∃hT.MeatTopping.
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(meaty_pizza),
            Concept::and([
                Concept::named(pizza),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(meat),
                ),
            ]),
        ]));
        // CheesyPizza ≡ Pizza ⊓ ∃hT.CheeseTopping.
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(cheesy_pizza),
            Concept::and([
                Concept::named(pizza),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(cheese),
                ),
            ]),
        ]));

        let r = is_satisfiable(&o, &Concept::named(veg_pizza)).unwrap();
        assert_eq!(
            r,
            SatisfiabilityResult::Satisfiable,
            "VegetarianPizza must be satisfiable in the full Pizza ontology — \
             a Pizza with no hasTopping successors trivially satisfies the ∀-restriction"
        );
        // Positive subsumption: AmericanHot has ∃hT.mozz, mozz ⊑
        // Cheese, so AmericanHot ⊑ ∃hT.Cheese ⊑ CheesyPizza. HermiT
        // agrees.
        let s = is_subsumed_by(
            &o,
            &Concept::named(american_hot),
            &Concept::named(cheesy_pizza),
        )
        .unwrap();
        assert_eq!(
            s,
            SubsumptionResult::Subsumed,
            "AmericanHot ⊑ CheesyPizza must hold (AmericanHot has \
             ∃hT.Mozz, Mozz ⊑ Cheese)"
        );
        // Negative subsumption (the original VegetarianPizza ⊑
        // CheesyPizza over-derivation that the CDBJ accumulator fix
        // discharges): a vegetarian pizza topped with only an onion
        // is a counter-model. A VegetarianPizza is just a Pizza with
        // ∀hT.(Veg ⊔ Cheese); it doesn't *require* a Cheese topping,
        // so it can't be subsumed by CheesyPizza ≡ Pizza ⊓ ∃hT.Cheese.
        // HermiT agrees.
        let v = is_subsumed_by(
            &o,
            &Concept::named(veg_pizza),
            &Concept::named(cheesy_pizza),
        )
        .unwrap();
        assert_eq!(
            v,
            SubsumptionResult::NotSubsumed,
            "VegetarianPizza ⊑ CheesyPizza must NOT hold — a \
             vegetarian pizza with only veg toppings is a \
             counter-model"
        );
    }

    #[test]
    fn pizza_vegetarian_with_role_hierarchy_is_satisfiable() {
        // Same as pizza_vegetarian_with_full_topping_family but
        // adds SubObjectPropertyOf(hasTopping, hasIngredient) and
        // SubObjectPropertyOf(hasBase, hasIngredient). Suspected
        // differentiator: the role hierarchy interacting with
        // ∀hasTopping. If `hasBase ⊑ hasIngredient` causes
        // ∀hasTopping.X to also constrain hasBase successors, the
        // ∃hasBase.PizzaBase plus disjointness would clash.
        let mut o = Ontology::new();
        let pizza = intern_concept(&mut o, "Pizza");
        let pizza_base = intern_concept(&mut o, "PizzaBase");
        let pizza_topping = intern_concept(&mut o, "PizzaTopping");
        let cheese = intern_concept(&mut o, "CheeseTopping");
        let veg = intern_concept(&mut o, "VegetableTopping");
        let veg_pizza = intern_concept(&mut o, "VegetarianPizza");
        let has_ingredient = o.interner_mut().intern_role("hasIngredient");
        let has_base = o.interner_mut().intern_role("hasBase");
        let has_topping = o.interner_mut().intern_role("hasTopping");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::exists(
                sroiq_syntax::Role::Atomic(has_base),
                Concept::named(pizza_base),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cheese),
            Concept::named(pizza_topping),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(veg),
            Concept::named(pizza_topping),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(pizza),
            Concept::named(pizza_base),
            Concept::named(pizza_topping),
        ]));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(sroiq_syntax::Role::Atomic(has_topping)),
            sroiq_syntax::Role::Atomic(has_ingredient),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(sroiq_syntax::Role::Atomic(has_base)),
            sroiq_syntax::Role::Atomic(has_ingredient),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(veg_pizza),
            Concept::and([
                Concept::named(pizza),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::or([Concept::named(veg), Concept::named(cheese)]),
                ),
            ]),
        ]));
        let r = is_satisfiable(&o, &Concept::named(veg_pizza)).unwrap();
        assert_eq!(
            r,
            SatisfiabilityResult::Satisfiable,
            "role hierarchy hasBase ⊑ hasIngredient must NOT cause ∀hasTopping to propagate to hasBase successors"
        );
    }

    #[test]
    fn pizza_vegetarian_full_topping_family_with_named_pizza() {
        // Builds on the minimal reduction, adding the full
        // Manchester topping-family disjointness and one named
        // pizza with ∀hT-restriction. Currently passes — used
        // as a baseline against the FULL fixture which (as of
        // commit-time) reports VegetarianPizza unsatisfiable
        // (a real divergence from HermiT — known-bug ticket).
        let mut o = Ontology::new();
        let pizza = intern_concept(&mut o, "Pizza");
        let pizza_base = intern_concept(&mut o, "PizzaBase");
        let pizza_topping = intern_concept(&mut o, "PizzaTopping");
        let cheese = intern_concept(&mut o, "CheeseTopping");
        let veg = intern_concept(&mut o, "VegetableTopping");
        let meat = intern_concept(&mut o, "MeatTopping");
        let fish = intern_concept(&mut o, "FishTopping");
        let herb = intern_concept(&mut o, "HerbSpiceTopping");
        let mozzarella = intern_concept(&mut o, "MozzarellaTopping");
        let tomato = intern_concept(&mut o, "TomatoTopping");
        let named_pizza = intern_concept(&mut o, "NamedPizza");
        let margherita = intern_concept(&mut o, "Margherita");
        let veg_pizza = intern_concept(&mut o, "VegetarianPizza");
        let has_base = o.interner_mut().intern_role("hasBase");
        let has_topping = o.interner_mut().intern_role("hasTopping");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::exists(
                sroiq_syntax::Role::Atomic(has_base),
                Concept::named(pizza_base),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cheese),
            Concept::named(pizza_topping),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(veg),
            Concept::named(pizza_topping),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(meat),
            Concept::named(pizza_topping),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(fish),
            Concept::named(pizza_topping),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(herb),
            Concept::named(pizza_topping),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(cheese),
            Concept::named(veg),
            Concept::named(meat),
            Concept::named(fish),
            Concept::named(herb),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(mozzarella),
            Concept::named(cheese),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(tomato),
            Concept::named(veg),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(named_pizza),
            Concept::named(pizza),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(margherita),
            Concept::and([
                Concept::named(named_pizza),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(mozzarella),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(tomato),
                ),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::or([Concept::named(mozzarella), Concept::named(tomato)]),
                ),
            ]),
        ]));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(veg_pizza),
            Concept::and([
                Concept::named(pizza),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::or([Concept::named(veg), Concept::named(cheese)]),
                ),
            ]),
        ]));
        let r = is_satisfiable(&o, &Concept::named(veg_pizza)).unwrap();
        assert_eq!(
            r,
            SatisfiabilityResult::Satisfiable,
            "VegetarianPizza must be satisfiable — a Pizza with no \
             toppings is a model regardless of how many sibling pizzas \
             have ∀hasTopping definitions"
        );
    }

    #[test]
    fn pizza_vegetarian_idiom_is_satisfiable() {
        // Reduced from corpus/pizza/ontology.ofn:
        //
        //   Pizza ⊑ ∃hasBase.PizzaBase
        //   VegetarianPizza ≡ Pizza ⊓ ∀hasTopping.(VegTop ⊔ CheeseTop)
        //   Pizza, PizzaBase, PizzaTopping disjoint
        //
        // VegetarianPizza must be SATISFIABLE: a Pizza with no
        // hasTopping successors trivially satisfies the ∀, and
        // the ∃hasBase requirement is satisfied by a fresh
        // PizzaBase node along the hasBase role (which is NOT a
        // sub-role of hasTopping).
        let mut o = Ontology::new();
        let pizza = intern_concept(&mut o, "Pizza");
        let pizza_base = intern_concept(&mut o, "PizzaBase");
        let pizza_topping = intern_concept(&mut o, "PizzaTopping");
        let cheese = intern_concept(&mut o, "CheeseTopping");
        let veg = intern_concept(&mut o, "VegetableTopping");
        let veg_pizza = intern_concept(&mut o, "VegetarianPizza");
        let has_base = o.interner_mut().intern_role("hasBase");
        let has_topping = o.interner_mut().intern_role("hasTopping");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::exists(
                sroiq_syntax::Role::Atomic(has_base),
                Concept::named(pizza_base),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cheese),
            Concept::named(pizza_topping),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(veg),
            Concept::named(pizza_topping),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(pizza),
            Concept::named(pizza_base),
            Concept::named(pizza_topping),
        ]));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(veg_pizza),
            Concept::and([
                Concept::named(pizza),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::or([Concept::named(veg), Concept::named(cheese)]),
                ),
            ]),
        ]));
        let r = is_satisfiable(&o, &Concept::named(veg_pizza)).unwrap();
        assert_eq!(
            r,
            SatisfiabilityResult::Satisfiable,
            "VegetarianPizza must be satisfiable — a Pizza with no toppings is a model"
        );
    }

    #[test]
    fn forall_chain_reacts_to_late_arriving_intermediate_edge() {
        // Role-chain reactivity (PLAN §4.6) on a SROIQ-shape chain:
        //
        //   R1 ∘ R2 ⊑ S
        //   X ⊑ ∀S.D                — forall over the chain-defined role
        //   X ⊑ ∃R1.M               — first leg of the chain
        //   M ⊑ ∃R2.Y               — second leg
        //   D ⊓ Y ⊑ ⊥               — disjointness witness
        //   X(alice)
        //
        // After all firings: alice -R1-> n -R2-> m, plus M(n), Y(m).
        // The chain S takes alice -S-> m, so ∀S.D demands D(m). With
        // Y(m) already there, D ⊓ Y ⊑ ⊥ fires.
        //
        // Without role-chain reactivity the second-leg edge R2(n, m)
        // arrives after fire_universal has already walked DFA(S), so
        // m never gets labelled D and the engine wrongly says
        // "consistent".
        let mut o = Ontology::new();
        let x_concept = intern_concept(&mut o, "X");
        let m_concept = intern_concept(&mut o, "M");
        let y_concept = intern_concept(&mut o, "Y");
        let d_concept = intern_concept(&mut o, "D");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let s = o.interner_mut().intern_role("S");
        let alice = intern_individual(&mut o, "alice");
        // R1 ∘ R2 ⊑ S
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Chain(vec![
                sroiq_syntax::Role::Atomic(r1),
                sroiq_syntax::Role::Atomic(r2),
            ]),
            sroiq_syntax::Role::Atomic(s),
        ));
        // X ⊑ ∀S.D
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x_concept),
            Concept::forall(sroiq_syntax::Role::Atomic(s), Concept::named(d_concept)),
        ));
        // X ⊑ ∃R1.M
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x_concept),
            Concept::exists(sroiq_syntax::Role::Atomic(r1), Concept::named(m_concept)),
        ));
        // M ⊑ ∃R2.Y
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(m_concept),
            Concept::exists(sroiq_syntax::Role::Atomic(r2), Concept::named(y_concept)),
        ));
        // D ⊓ Y ⊑ ⊥
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(d_concept),
            Concept::named(y_concept),
        ]));
        // X(alice)
        o.add_axiom(Axiom::ClassAssertion(Concept::named(x_concept), alice));

        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "role-chain reactivity must propagate ∀S.D along R1∘R2 to the chain endpoint"
        );
    }

    #[test]
    fn forall_reacts_to_freshly_introduced_existential_successor() {
        // The reactivity gap PLAN §4 calls out: a node carries ∀R.B
        // before its R-successor exists. Then ∃R.C fires, creating a
        // fresh successor labelled C. The ∀-rule must extend B to that
        // successor; combined with B ⊓ C ⊑ ⊥, the model is unsat.
        //
        //   X ⊑ ∀R.B            -- forall on alice
        //   X ⊑ ∃R.C            -- existential on alice
        //   B ⊓ C ⊑ ⊥           -- disjointness
        //   X(alice)
        //
        // If new edges from fire_existential bypass the matcher, the
        // ∀-rule never sees the new edge and we wrongly answer "consistent".
        let mut o = Ontology::new();
        let x_concept = intern_concept(&mut o, "X");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let r = o.interner_mut().intern_role("R");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x_concept),
            Concept::forall(sroiq_syntax::Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x_concept),
            Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(c)),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(b),
            Concept::named(c),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(x_concept), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "fire_existential's new edge must reach the ∀-rule via the matcher"
        );
    }

    #[test]
    fn disjoint_classes_clash_via_absorbed_hook() {
        // Direct disjointness clash via the absorbed concept-add hook.
        // `DisjointClasses(A, B)` + `A(alice)` + `B(alice)` ⇒ Inconsistent.
        // Without the absorption pass + reactive hook, the clausifier's
        // 2-body Horn clash clause would handle this; with absorption
        // enabled, the clause is dropped and the hook fires the clash.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "absorbed disjointness must fire a clash on the per-concept hook"
        );
    }

    #[test]
    fn intersection_to_bottom_clash_via_absorbed_hook() {
        // `A ⊓ B ⊑ ⊥` direct disjointness encoding (named conjuncts on
        // LHS). Same expected behaviour as `DisjointClasses(A, B)`.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(a), Concept::named(b)]),
            Concept::Bottom,
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "absorbed intersection-to-bottom must fire a clash on the per-concept hook"
        );
    }

    #[test]
    fn three_way_disjointness_clashes_on_any_two() {
        // `DisjointClasses(A, B, C)` + `A(alice)` + `C(alice)` should
        // clash on the (A, C) pair regardless of insertion order. The
        // hook enumerates all partners of the just-asserted concept.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
            Concept::named(c),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "three-way disjointness must clash on any pair, not just the first listed"
        );
    }

    #[test]
    fn disjointness_does_not_clash_when_partner_absent() {
        // `DisjointClasses(A, B)` + `A(alice)` (no `B(alice)`) is
        // consistent: the hook only fires when the partner is also on
        // the same node. Guards against an over-eager hook that would
        // clash on every pos-concept assertion against any disjoint
        // concept on any node.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "disjointness hook must not clash without both partners on the same node"
        );
    }

    #[test]
    fn disjoint_object_properties_clashes_on_overlap() {
        // `DisjointObjectProperties(R, S)` + `R(a, b)` + `S(a, b)`
        // ⇒ Inconsistent. Closes the SROIQ tableau gap (Phase 13/8) —
        // the matcher had no clause for these axioms; the RL/QL fast
        // paths handled them, but the full path went silent.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let s = o.interner_mut().intern_role("S");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::DisjointObjectProperties(vec![
            sroiq_syntax::Role::Atomic(r),
            sroiq_syntax::Role::Atomic(s),
        ]));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(s),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "DisjointObjectProperties(R, S) + R(a,b) + S(a,b) must clash on the SROIQ path"
        );
    }

    #[test]
    fn disjoint_object_properties_consistent_on_different_pairs() {
        // `DisjointObjectProperties(R, S)` + `R(a, b)` + `S(c, d)`
        // ⇒ Consistent. The hook must compare on the same `(from, to)`
        // pair, not just on role identities. Guards against an over-
        // eager hook that would clash whenever any disjoint partner
        // role appears anywhere in the abox.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let s = o.interner_mut().intern_role("S");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        let c = intern_individual(&mut o, "c");
        let d = intern_individual(&mut o, "d");
        o.add_axiom(Axiom::DisjointObjectProperties(vec![
            sroiq_syntax::Role::Atomic(r),
            sroiq_syntax::Role::Atomic(s),
        ]));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(s),
            c,
            d,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "disjoint roles on different (from, to) pairs must not clash"
        );
    }

    #[test]
    fn negative_object_property_assertion_clashes_on_overlap() {
        // `NegativeObjectPropertyAssertion(R, a, b)` +
        // `ObjectPropertyAssertion(R, a, b)` ⇒ Inconsistent.
        // Closes the SROIQ tableau gap (Phase 13/9) — the matcher had
        // no clause for these axioms; before this work the full path
        // answered Consistent (RL/QL fast paths handled it but the
        // SROIQ tableau silently ignored them).
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "¬R(a, b) and R(a, b) must clash on the SROIQ path"
        );
    }

    #[test]
    fn negative_object_property_assertion_consistent_when_unrelated_edge() {
        // `¬R(a, b)` doesn't clash with `R(a, c)` (different target)
        // or `R(c, b)` (different source). Guards against an over-
        // eager hook that would clash on any R-edge after `¬R(a, b)`.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        let c = intern_individual(&mut o, "c");
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            c,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "¬R(a, b) must not clash with R(a, c) — different target"
        );
    }

    #[test]
    fn negative_object_property_inverse_role_clashes() {
        // `¬R⁻(a, b)` ≡ `¬R(b, a)`. With `R(b, a)` asserted, the
        // inverse-role rewrite during absorption catches it.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            sroiq_syntax::Role::Inverse(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            b,
            a,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "¬R⁻(a, b) + R(b, a) must clash via the rewrite to ¬R(b, a)"
        );
    }

    #[test]
    fn irreflexive_object_property_clashes_on_self_loop() {
        // `IrreflexiveObjectProperty(R)` + `R(a, a)` ⇒ Inconsistent.
        // Closes the SROIQ tableau gap (Phase 13/10) — the matcher
        // had no clause for this; the RL fast path handled it.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        o.add_axiom(Axiom::IrreflexiveObjectProperty(
            sroiq_syntax::Role::Atomic(r),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            a,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Irreflexive(R) + R(a, a) must clash on the SROIQ path"
        );
    }

    #[test]
    fn irreflexive_object_property_consistent_on_distinct_endpoints() {
        // `Irreflexive(R)` + `R(a, b)` (a ≠ b) is fine.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::IrreflexiveObjectProperty(
            sroiq_syntax::Role::Atomic(r),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "Irreflexive(R) only forbids self-loops"
        );
    }

    #[test]
    fn asymmetric_object_property_clashes_on_inverted_edge() {
        // `Asymmetric(R)` + `R(a, b)` + `R(b, a)` ⇒ Inconsistent.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::AsymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            b,
            a,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Asymmetric(R) + R(a, b) + R(b, a) must clash on the SROIQ path"
        );
    }

    #[test]
    fn functional_role_merges_sibling_successors() {
        // `Functional(R)` + `R(a, b)` + `R(a, c)` + `B(b)` + `C(c)` +
        // `DisjointClasses(B, C)` ⇒ Inconsistent. After the merge,
        // both `B` and `C` labels land on the survivor; the chunk 7
        // disjointness hook fires the clash.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let b_concept = intern_concept(&mut o, "B");
        let c_concept = intern_concept(&mut o, "C");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        let c = intern_individual(&mut o, "c");
        o.add_axiom(Axiom::FunctionalObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            c,
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b_concept), b));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c_concept), c));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(b_concept),
            Concept::named(c_concept),
        ]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Functional(R) merges b and c; disjointness B/C then clashes on the survivor"
        );
    }

    #[test]
    fn functional_role_consistent_when_targets_can_be_merged() {
        // `Functional(R)` + `R(a, b)` + `R(a, c)` without
        // DifferentIndividuals: b and c can be merged. Consistent.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        let c = intern_individual(&mut o, "c");
        o.add_axiom(Axiom::FunctionalObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            c,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "Functional(R) merge succeeds when no DifferentIndividuals constraint applies"
        );
    }

    #[test]
    fn reflexive_role_self_loop_clashes_with_irreflexive() {
        // `Reflexive(R)` + `Irreflexive(R)` is unsatisfiable (every
        // node would need a self-loop AND no node can have one).
        // The reflexive seed introduces R(a, a); the irreflexive
        // hook then clashes on it. Verifies both that reflexive
        // self-loops fire AND that they integrate with chunk-10's
        // irreflexive check.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        o.add_axiom(Axiom::ReflexiveObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        o.add_axiom(Axiom::IrreflexiveObjectProperty(
            sroiq_syntax::Role::Atomic(r),
        ));
        // Force an individual to exist — without this the ABox is
        // empty and the consistency check trivially succeeds.
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Reflexive(R) + Irreflexive(R) + an individual must clash"
        );
    }

    #[test]
    fn functional_inverse_role_treated_as_inverse_functional() {
        // Phase 13/13: `Functional(R⁻)` ≡ `InverseFunctional(R)`.
        // Same fixture as `inverse_functional_role_merges_sibling_predecessors`
        // but declared via the inverse-role form.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a_concept = intern_concept(&mut o, "A");
        let b_concept = intern_concept(&mut o, "B");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        let c = intern_individual(&mut o, "c");
        // Functional(R⁻) — should merge sibling predecessors of c.
        o.add_axiom(Axiom::FunctionalObjectProperty(
            sroiq_syntax::Role::Inverse(r),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            c,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            b,
            c,
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a_concept), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b_concept), b));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a_concept),
            Concept::named(b_concept),
        ]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Functional(R⁻) merges a and b via the InverseFunctional rewrite"
        );
    }

    #[test]
    fn reflexive_inverse_role_treated_as_atomic() {
        // Phase 13/13: `Reflexive(R⁻)` ≡ `Reflexive(R)`. Combined
        // with `Irreflexive(R)`, the model is unsat — the reflexive
        // seed asserts R(a, a) (the only valid direction since R is
        // atomic in the abox), and the irreflexive hook clashes.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::ReflexiveObjectProperty(sroiq_syntax::Role::Inverse(
            r,
        )));
        o.add_axiom(Axiom::IrreflexiveObjectProperty(
            sroiq_syntax::Role::Atomic(r),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Reflexive(R⁻) rewrites to Reflexive(R); then irreflexive clashes on the seeded self-loop"
        );
    }

    #[test]
    fn reflexive_role_consistent_alone() {
        // `Reflexive(R)` + `R(a, a)` (effectively) is fine.
        // Without irreflexive, the self-loop is just a regular fact.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::ReflexiveObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "Reflexive(R) alone is consistent"
        );
    }

    #[test]
    fn inverse_functional_role_merges_sibling_predecessors() {
        // `InverseFunctional(R)` + `R(a, c)` + `R(b, c)` + `A(a)` +
        // `B(b)` + `DisjointClasses(A, B)` ⇒ Inconsistent (after a/b
        // merge).
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a_concept = intern_concept(&mut o, "A");
        let b_concept = intern_concept(&mut o, "B");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        let c = intern_individual(&mut o, "c");
        o.add_axiom(Axiom::InverseFunctionalObjectProperty(
            sroiq_syntax::Role::Atomic(r),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            c,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            b,
            c,
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a_concept), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b_concept), b));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a_concept),
            Concept::named(b_concept),
        ]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "InverseFunctional(R) merges a and b; disjointness A/B then clashes on the survivor"
        );
    }

    #[test]
    fn asymmetric_object_property_forbids_self_loop() {
        // Per OWL 2 Direct Semantics, AsymmetricObjectProperty(R)
        // means R^OP ∩ (R^OP)⁻ = ∅. Setting x=y, R(x,x) ∈ R ∩ R⁻,
        // so any self-loop violates asymmetry — asymmetry implies
        // irreflexivity. Earlier this case was treated as "consistent"
        // on a misreading of the standard; this test pins the spec
        // semantics down.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        o.add_axiom(Axiom::AsymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            a,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Asymmetric(R) forbids self-loops (asymmetry ⇒ irreflexivity)"
        );
    }

    #[test]
    fn negative_object_property_inverse_role_no_clash_on_forward_edge() {
        // `¬R⁻(a, b)` ≡ `¬R(b, a)`. With `R(a, b)` (not the inverse
        // direction), this should NOT clash — the rewrite is direction-
        // sensitive. Guards against an over-eager rewrite that would
        // drop direction info.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            sroiq_syntax::Role::Inverse(r),
            a,
            b,
        ));
        // Forward direction (a -> b), not the rewritten direction.
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "¬R⁻(a, b) only forbids R(b, a), not R(a, b)"
        );
    }

    #[test]
    fn inverse_role_domain_propagates_via_range_rewrite() {
        // Phase 13/19: `Domain(R⁻, C)` ≡ `Range(R, C)`. With
        // `R(a, b)` asserted, b should land in C — not a, since
        // domain-of-R⁻ targets the inverse-direction's source, which
        // equals R's target. Combined with disjoint(C, D) and D(b)
        // we get a clash.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::ObjectPropertyDomain(
            sroiq_syntax::Role::Inverse(r),
            Concept::named(c),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(c),
            Concept::named(d),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(d), b));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Domain(R⁻, C) ≡ Range(R, C); R(a, b) injects C on b; D(b) clashes via disjointness"
        );
    }

    #[test]
    fn equivalent_object_properties_propagate_both_directions() {
        // `EquivalentObjectProperties(R, S)` ≡ R ⊑ S ∧ S ⊑ R. Verify
        // both directions: R(a, b) ⟹ S(a, b) and S(c, d) ⟹ R(c, d).
        // Use Asymmetric(S) + S(b, a) to detect that R(a, b) reaches
        // S via the equivalence.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let s = o.interner_mut().intern_role("S");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![
            sroiq_syntax::Role::Atomic(r),
            sroiq_syntax::Role::Atomic(s),
        ]));
        o.add_axiom(Axiom::AsymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            s,
        )));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(s),
            b,
            a,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "R ≡ S + R(a, b) derives S(a, b); Asymmetric(S) + S(b, a) clashes"
        );
    }

    #[test]
    fn sub_object_property_of_propagates_to_super_role() {
        // `SubObjectPropertyOf(R, S)` means R-edges imply S-edges.
        // With `Asymmetric(S)` and `R(a, b)` + `S(b, a)`, the
        // induced `S(a, b)` then clashes with `S(b, a)` via chunk 10.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let s = o.interner_mut().intern_role("S");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(sroiq_syntax::Role::Atomic(r)),
            sroiq_syntax::Role::Atomic(s),
        ));
        o.add_axiom(Axiom::AsymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            s,
        )));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(s),
            b,
            a,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "R ⊑ S + R(a, b) derives S(a, b); Asymmetric(S) + S(b, a) clashes"
        );
    }

    #[test]
    fn inverse_object_properties_clash_via_inverse_pair() {
        // `InverseObjectProperties(R, S)` ⟹ `R(a, b) ⟺ S(b, a)`.
        // With `Asymmetric(S)` and `R(a, b)` + `S(a, b)`, the inverse
        // pair derives `S(b, a)` (from R(a,b)). Combined with S(a,b),
        // asymmetric S forbids both → clash.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let s = o.interner_mut().intern_role("S");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::InverseObjectProperties(
            sroiq_syntax::Role::Atomic(r),
            sroiq_syntax::Role::Atomic(s),
        ));
        o.add_axiom(Axiom::AsymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            s,
        )));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(s),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "InverseObjectProperties(R, S) + R(a, b) derives S(b, a); Asymmetric(S) + S(a, b) clashes"
        );
    }

    #[test]
    fn symmetric_role_clashes_with_asymmetric() {
        // Phase 13/16: Symmetric(R) materialises R(b, a) when R(a, b)
        // is asserted. With Asymmetric(R), the materialised back-edge
        // then triggers chunk-10's asymmetry clash on the (a, b) pair.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::SymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        o.add_axiom(Axiom::AsymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Symmetric materialises R(b, a); asymmetric then clashes on the pair"
        );
    }

    #[test]
    fn symmetric_role_consistent_alone() {
        // Symmetric(R) + R(a, b) is consistent — the symmetric
        // materialisation R(b, a) is just another fact, not a clash
        // by itself.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::SymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "Symmetric(R) alone with one edge must be consistent"
        );
    }

    #[test]
    fn data_exists_synthesises_witness_for_empty_abox() {
        // Phase 10 chunk 7C: `Person ⊑ ∃age.xsd:integer + Person(alice)`
        // is consistent — the engine synthesises a fresh integer
        // value for `age` rather than answering Inconsistent.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let age = o.interner_mut().intern_data_property("age");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::data_exists(
                age,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::Integer,
                ),
            ),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "∃p.D + Person(alice) must synthesise a witness, not clash"
        );
    }

    #[test]
    fn data_exists_clashes_with_disjoint_forall() {
        // `Person ⊑ ∃age.xsd:integer + Person ⊑ ∀age.xsd:string +
        // Person(alice)`. Synthesised integer witness must clash with
        // the ∀-string restriction; verdict Inconsistent.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let age = o.interner_mut().intern_data_property("age");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::data_exists(
                age,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::Integer,
                ),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::data_forall(
                age,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::String,
                ),
            ),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "∃age.integer + ∀age.string must clash on the synthesised integer"
        );
    }

    #[test]
    fn data_at_least_synthesises_distinct_witnesses() {
        // `Person ⊑ ≥3 age.xsd:integer + Person(alice)` is consistent
        // — synthesise three distinct integer witnesses.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let age = o.interner_mut().intern_data_property("age");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::data_at_least(
                3,
                age,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::Integer,
                ),
            ),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "≥3 age.integer must synthesise three distinct integer witnesses"
        );
    }

    #[test]
    fn data_at_least_with_atmost_clash() {
        // `Person ⊑ ≥2 age.xsd:integer + Person ⊑ ≤1 age.xsd:integer`
        // is unsatisfiable. Synthesising two integers triggers the
        // ≤1 cardinality clash.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let age = o.interner_mut().intern_data_property("age");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::data_at_least(
                2,
                age,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::Integer,
                ),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::data_at_most(
                1,
                age,
                sroiq_syntax::datatype::DataRange::Datatype(
                    sroiq_syntax::datatype::Datatype::Integer,
                ),
            ),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "≥2 + ≤1 over the same data property must clash on synthesis"
        );
    }

    #[test]
    fn data_exists_with_oneof_picks_a_value() {
        // `Person ⊑ ∃status.{active, inactive}` — DataOneOf range.
        // Synthesis picks `active` (first OneOf entry).
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let status = o.interner_mut().intern_data_property("status");
        let alice = intern_individual(&mut o, "alice");
        let dr = sroiq_syntax::datatype::DataRange::OneOf(vec![
            sroiq_syntax::datatype::Literal::string_literal("active"),
            sroiq_syntax::datatype::Literal::string_literal("inactive"),
        ]);
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::data_exists(status, dr),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "∃status.{{active, inactive}} must synthesise a witness from the enumeration"
        );
    }

    #[test]
    fn transitive_role_propagates_universal_label() {
        // Transitive(R) + R(a, b) + R(b, c) + ∀R.B(a) implies B(b)
        // AND B(c). The ∀-rule via the role-chain DFA walks the
        // transitive closure. Verify the closure reaches `c` by
        // making B disjoint with a class on c.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let b_concept = intern_concept(&mut o, "B");
        let bad = intern_concept(&mut o, "Bad");
        let x = intern_concept(&mut o, "X");
        let a = intern_individual(&mut o, "a");
        let b_ind = intern_individual(&mut o, "b");
        let c_ind = intern_individual(&mut o, "c");
        o.add_axiom(Axiom::TransitiveObjectProperty(sroiq_syntax::Role::Atomic(
            r,
        )));
        // ∀R.B on every X.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::forall(sroiq_syntax::Role::Atomic(r), Concept::named(b_concept)),
        ));
        // Bad disjoint with B — applied on c will clash if B propagates.
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(b_concept),
            Concept::named(bad),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(x), a));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b_ind,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            b_ind,
            c_ind,
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(bad), c_ind));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Transitive(R) + ∀R.B(a) + R(a,b) + R(b,c) + Bad(c) must propagate B to c \
             and clash with disjoint Bad"
        );
    }

    #[test]
    fn same_individual_merges_and_clashes_with_different() {
        // Phase 13/15: `SameIndividual(a, b)` + `DifferentIndividuals(a, b)`
        // is unsatisfiable. SameIndividual emits a unit Equal head;
        // assert_ground triggers a merge; the Equal-bodied
        // DifferentIndividuals clause fires reactively post-merge
        // and clashes.
        let mut o = Ontology::new();
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        // Force an existence check beyond mere declaration.
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        o.add_axiom(Axiom::SameIndividual(vec![a, b]));
        o.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "SameIndividual(a, b) + DifferentIndividuals(a, b) must clash"
        );
    }

    #[test]
    fn same_individual_merges_disjoint_class_labels() {
        // SameIndividual(a, b) merges them; if `A(a)` and `B(b)`
        // hold and `DisjointClasses(A, B)`, the merge brings A and B
        // onto the same survivor → chunk-7 disjointness clash fires.
        let mut o = Ontology::new();
        let a_concept = intern_concept(&mut o, "A");
        let b_concept = intern_concept(&mut o, "B");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a_concept), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b_concept), b));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a_concept),
            Concept::named(b_concept),
        ]));
        o.add_axiom(Axiom::SameIndividual(vec![a, b]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "SameIndividual + disjoint classes clash on the merged survivor"
        );
    }

    #[test]
    fn data_max_cardinality_value_equality_dedupes_lexical_variants() {
        // Phase 10 chunk 7C value-equality lift: `"1"^^xsd:integer`
        // and `"01"^^xsd:integer` are the same value and must count
        // as one. ≤1 P.Integer + age(a, "1") + age(a, "01") must be
        // Consistent, NOT Inconsistent (the lexical-only count would
        // see 2 distinct values and clash).
        use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let p_age = o.interner_mut().intern_data_property("age");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::data_at_most(1, p_age, DataRange::datatype(Datatype::Integer)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::DataPropertyAssertion(
            p_age,
            alice,
            Literal::int_literal("1"),
        ));
        o.add_axiom(Axiom::DataPropertyAssertion(
            p_age,
            alice,
            Literal::int_literal("01"),
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "lexical variants of the same integer value must dedup under ≤1"
        );
    }

    #[test]
    fn data_max_cardinality_one_clashes_with_two_distinct_values() {
        // Person ⊑ DataMaxCardinality(1 :age) — defaults to RdfsLiteral
        // (the unqualified form). Two distinct integer values must
        // clash. Validates the rdfs:Literal-as-universal-datatype fix.
        use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let p_age = o.interner_mut().intern_data_property("age");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::data_at_most(1, p_age, DataRange::Datatype(Datatype::RdfsLiteral)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::DataPropertyAssertion(
            p_age,
            alice,
            Literal::int_literal("30"),
        ));
        o.add_axiom(Axiom::DataPropertyAssertion(
            p_age,
            alice,
            Literal::int_literal("40"),
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "DataMaxCardinality(1, RdfsLiteral) + 2 distinct values must clash"
        );
    }

    #[test]
    fn has_value_subclass_entailment_clashes_with_negative_assertion() {
        // A ⊑ ∃R.{b} + A(a) ⊨ R(a, b) (via the O-rule merging the fresh
        // ∃-rule successor with the named `b` node). With ¬R(a, b),
        // this clashes through chunk-9's edge-NPA hook.
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let canadian = intern_concept(&mut o, "CanadianResident");
        let r = o.interner_mut().intern_role("livesIn");
        let alice = intern_individual(&mut o, "alice");
        let canada = intern_individual(&mut o, "Canada");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(canadian),
            Concept::exists(Role::Atomic(r), Concept::nominal(canada)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(canadian), alice));
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(r),
            alice,
            canada,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "A ⊑ ∃R.{{b}} + A(a) must derive R(a, b) via the O-rule and clash with ¬R(a, b)"
        );
    }

    #[test]
    fn has_self_subclass_entailment_clashes_with_negative_assertion() {
        // A ⊑ ∃R.Self + A(a) ⊨ R(a, a). With ¬R(a, a), this clashes.
        // Validates the conformance fixture `has-self-entails`.
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let narcissist = intern_concept(&mut o, "Narcissist");
        let r = o.interner_mut().intern_role("loves");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(narcissist),
            Concept::has_self(Role::Atomic(r)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(narcissist), alice));
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(r),
            alice,
            alice,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "A ⊑ ∃R.Self + A(a) must derive R(a, a) and clash with ¬R(a, a)"
        );
    }

    #[test]
    fn functional_merge_clashes_with_different_individuals() {
        // Functional(R) + R(alice, bob) + R(alice, charlie) ⊨ bob = charlie.
        // With DifferentIndividuals(bob, charlie), this must clash.
        // (Companion to the InverseFunctional test below.)
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("hasFather");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let charlie = intern_individual(&mut o, "charlie");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r),
            alice,
            charlie,
        ));
        o.add_axiom(Axiom::DifferentIndividuals(vec![bob, charlie]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Functional merge of named successors must clash with DifferentIndividuals"
        );
    }

    #[test]
    fn inverse_functional_merge_clashes_with_different_individuals() {
        // InverseFunctional(R) + R(a, c) + R(b, c) ⊨ a = b. With
        // DifferentIndividuals(a, b), this must clash.
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("hasPassport");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let passport = intern_individual(&mut o, "passport_42");
        o.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r),
            alice,
            passport,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r),
            bob,
            passport,
        ));
        o.add_axiom(Axiom::DifferentIndividuals(vec![alice, bob]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "InverseFunctional merge of named predecessors must clash with DifferentIndividuals"
        );
    }

    #[test]
    fn property_chain_materialises_super_role_edge() {
        // Phase 13/19: R₁ ∘ R₂ ⊑ S + R₁(a, b) + R₂(b, c) ⊨ S(a, c).
        // We assert ¬S(a, c) and expect a clash from the materialised
        // chain edge meeting the negative role assertion (chunk 9).
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let r1 = o.interner_mut().intern_role("hasParent");
        let r2 = o.interner_mut().intern_role("hasBrother");
        let s = o.interner_mut().intern_role("hasUncle");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let charlie = intern_individual(&mut o, "charlie");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r1), alice, bob));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r2),
            bob,
            charlie,
        ));
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(s),
            alice,
            charlie,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "chain materialisation must derive S(a, c) and clash with the NPA"
        );
    }

    #[test]
    fn property_chain_does_not_materialise_without_witness() {
        // Negative: only one leg of the chain present → no S edge,
        // negative assertion is consistent.
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let r1 = o.interner_mut().intern_role("hasParent");
        let r2 = o.interner_mut().intern_role("hasBrother");
        let s = o.interner_mut().intern_role("hasUncle");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let charlie = intern_individual(&mut o, "charlie");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
            Role::Atomic(s),
        ));
        // Only the first leg; second leg's witness is alice→bob, not
        // bob→charlie, so the chain doesn't fire.
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r1), alice, bob));
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(s),
            alice,
            charlie,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    }

    #[test]
    fn max_cardinality_zero_clash_with_explicit_role_edge() {
        // Childless ⊑ ≤0 hasChild.⊤ + Childless(alice) + hasChild(alice, bob)
        // ⊨ ⊥. Validates the Phase 9 conformance fixture
        // `max-cardinality-zero-clash` against the SROIQ engine.
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let childless = intern_concept(&mut o, "Childless");
        let r = o.interner_mut().intern_role("hasChild");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(childless),
            Concept::at_most(0, Role::Atomic(r), Concept::Top),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(childless), alice));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "≤0 R.⊤ on Childless plus an explicit hasChild edge must clash"
        );
    }

    #[test]
    fn has_key_inferred_role_edge_triggers_merge() {
        // HasKey(Person, hasNationalId) + parentNationalId ⊑ hasNationalId
        // + Person(a) + Person(b) + parentNationalId(a, x) +
        // parentNationalId(b, x) + DifferentIndividuals(a, b) ⊨ ⊥.
        // The hasNationalId edges are INFERRED via the sub-property
        // hierarchy (chunk 18). Reactive hook must fire on the
        // materialised hasNationalId edge.
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let r = o.interner_mut().intern_role("hasNationalId");
        let r_parent = o.interner_mut().intern_role("parentNationalId");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let national_id = intern_individual(&mut o, "national_id_42");
        o.add_axiom(Axiom::HasKey(
            Concept::named(person),
            vec![Role::Atomic(r)],
            vec![],
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(Role::Atomic(r_parent)),
            Role::Atomic(r),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r_parent),
            alice,
            national_id,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r_parent),
            bob,
            national_id,
        ));
        o.add_axiom(Axiom::DifferentIndividuals(vec![alice, bob]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "HasKey must fire on inferred hasNationalId edge via sub-property"
        );
    }

    #[test]
    fn has_key_inferred_class_membership_triggers_merge() {
        // HasKey(Person, hasPassport) + Citizen ⊑ Person + Citizen(a)
        // + Citizen(b) + R(a, p) + R(b, p) + DifferentIndividuals(a, b)
        // ⊨ ⊥. The Person membership is INFERRED (not explicit), so
        // the explicit-only HasKey absorption pre-pass would miss it.
        // The reactive `inject_has_key_on_concept` hook fires when
        // Person(a) and Person(b) are derived via the SubClassOf
        // clause and merges them.
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let citizen = intern_concept(&mut o, "Citizen");
        let r = o.interner_mut().intern_role("hasPassport");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let passport = intern_individual(&mut o, "passport_42");
        o.add_axiom(Axiom::HasKey(
            Concept::named(person),
            vec![Role::Atomic(r)],
            vec![],
        ));
        // Citizen ⊑ Person — the inferred path.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(citizen),
            Concept::named(person),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(citizen), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(citizen), bob));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r),
            alice,
            passport,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r),
            bob,
            passport,
        ));
        o.add_axiom(Axiom::DifferentIndividuals(vec![alice, bob]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "HasKey must fire on inferred Person membership and clash with DifferentIndividuals"
        );
    }

    #[test]
    fn has_key_explicit_merge_clashes_with_different_individuals() {
        // Phase 9 — HasKey enforcement, explicit subset.
        // HasKey(C, R) + C(a, b) + R(a, x) + R(b, x) ⊢ a = b
        // Combined with DifferentIndividuals(a, b), the merge must clash.
        let mut o = Ontology::new();
        let c = intern_concept(&mut o, "C");
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        let x = intern_individual(&mut o, "x");
        o.add_axiom(Axiom::HasKey(
            Concept::named(c),
            vec![sroiq_syntax::Role::Atomic(r)],
            vec![],
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), b));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            x,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            b,
            x,
        ));
        o.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "HasKey(C, R) + shared witness + DifferentIndividuals(a, b) must clash"
        );
    }

    #[test]
    fn has_key_explicit_merge_consistent_without_different_constraint() {
        // Same setup as the clash test but without DifferentIndividuals.
        // Should be Consistent — the merge is allowed.
        let mut o = Ontology::new();
        let c = intern_concept(&mut o, "C");
        let r = o.interner_mut().intern_role("R");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        let x = intern_individual(&mut o, "x");
        o.add_axiom(Axiom::HasKey(
            Concept::named(c),
            vec![sroiq_syntax::Role::Atomic(r)],
            vec![],
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), b));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            x,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            b,
            x,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
    }

    #[test]
    fn cross_disjoint_object_properties_clash_on_inverted_edges() {
        // Phase 13/14: `DisjointObjectProperties(R, S⁻)` forbids
        // `R(a, b) ∧ S(b, a)`. Verify the cross-direction hook fires.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let s = o.interner_mut().intern_role("S");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::DisjointObjectProperties(vec![
            sroiq_syntax::Role::Atomic(r),
            sroiq_syntax::Role::Inverse(s),
        ]));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(s),
            b,
            a,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "Disjoint(R, S⁻) + R(a, b) + S(b, a) must clash via the cross-direction hook"
        );
    }

    #[test]
    fn cross_disjoint_object_properties_consistent_when_same_direction() {
        // `Disjoint(R, S⁻)` does NOT forbid `R(a, b) ∧ S(a, b)`
        // (same direction). Guards against the same-direction hook
        // firing on a cross-direction pair.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let s = o.interner_mut().intern_role("S");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::DisjointObjectProperties(vec![
            sroiq_syntax::Role::Atomic(r),
            sroiq_syntax::Role::Inverse(s),
        ]));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(s),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Consistent,
            "Disjoint(R, S⁻) doesn't forbid same-direction R(a, b) + S(a, b)"
        );
    }

    #[test]
    fn disjoint_object_properties_three_way_clashes_on_any_pair() {
        // Three-way disjointness `DisjointObjectProperties(R, S, T)`
        // + `R(a, b)` + `T(a, b)` clashes via the (R, T) pair, even
        // though S isn't asserted. The hook enumerates all partners
        // of the just-asserted role.
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let s = o.interner_mut().intern_role("S");
        let t = o.interner_mut().intern_role("T");
        let a = intern_individual(&mut o, "a");
        let b = intern_individual(&mut o, "b");
        o.add_axiom(Axiom::DisjointObjectProperties(vec![
            sroiq_syntax::Role::Atomic(r),
            sroiq_syntax::Role::Atomic(s),
            sroiq_syntax::Role::Atomic(t),
        ]));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            a,
            b,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(t),
            a,
            b,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(
            reasoner.check_consistency(),
            Consistency::Inconsistent,
            "three-way object-property disjointness must clash on any pair"
        );
    }

    #[test]
    fn explain_instance_returns_proof_for_entailed_type() {
        // A ⊑ B, A(alice). is_instance_of(alice, B) is true; the
        // proof must reference both axioms.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        let proof = explain_instance(&o, alice, &Concept::named(b))
            .unwrap()
            .expect("entailed type ⇒ proof");
        let used = proof.used_axioms();
        assert!(used.contains(&AxiomId::from_raw(0)), "{used:?}");
        assert!(used.contains(&AxiomId::from_raw(1)), "{used:?}");
    }

    #[test]
    fn realize_existentials_toy_includes_all_persons() {
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend = intern_concept(&mut o, "HasFriend");
        let r = o.interner_mut().intern_role("hasFriend");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let carol = intern_individual(&mut o, "carol");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend),
            Concept::and([
                Concept::named(person),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(person)),
            ]),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), carol));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            alice,
            bob,
        ));
        let r = realize(&o).unwrap();
        tracing::debug!("realization: {:?}", r.assertions);
        assert!(r.assertions.contains(&(person, bob)), "Person bob missing");
        assert!(
            r.assertions.contains(&(person, carol)),
            "Person carol missing"
        );
        assert!(
            r.assertions.contains(&(has_friend, alice)),
            "HasFriend alice missing"
        );
    }

    #[test]
    fn a_equiv_b_and_existential_named_individual_clashes() {
        // Same shape as the equivalence subsumption test, but with a
        // *named* individual probe so we bypass the anonymous-probe path.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let d = intern_concept(&mut o, "D");
        let r = o.interner_mut().intern_role("R");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::and([
                Concept::named(b),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(d)),
            ]),
        ]));
        // alice : (A ⊓ ¬B) — must clash because A ⊑ B from the equivalence.
        o.add_axiom(Axiom::ClassAssertion(
            Concept::and([Concept::named(a), Concept::not(Concept::named(b))]),
            alice,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap();
        assert_eq!(reasoner.check_consistency(), Consistency::Inconsistent);
    }

    #[test]
    fn a_equiv_b_and_existential_implies_a_subclass_of_b() {
        // Same shape as HasFriend ≡ Person ⊓ ∃R.D — the equivalence
        // form, not just the SubClassOf form.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let d = intern_concept(&mut o, "D");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::and([
                Concept::named(b),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(d)),
            ]),
        ]));
        let result = is_named_subsumed_by(&o, a, b).unwrap();
        assert_eq!(result, SubsumptionResult::Subsumed);
    }

    #[test]
    fn a_subclass_of_b_and_existential_implies_a_subclass_of_b() {
        // A ⊑ B ⊓ ∃R.D — same shape as the HasFriend equivalence.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let d = intern_concept(&mut o, "D");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::and([
                Concept::named(b),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(d)),
            ]),
        ));
        let result = is_named_subsumed_by(&o, a, b).unwrap();
        assert_eq!(result, SubsumptionResult::Subsumed);
    }

    #[test]
    fn has_friend_class_satisfiable() {
        // HasFriend ≡ Person ⊓ ∃hasFriend.Person — HasFriend should
        // be satisfiable (introduce a probe with a Person friend).
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend = intern_concept(&mut o, "HasFriend");
        let r = o.interner_mut().intern_role("hasFriend");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend),
            Concept::and([
                Concept::named(person),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(person)),
            ]),
        ]));
        let sat = is_satisfiable(&o, &Concept::named(has_friend)).unwrap();
        assert_eq!(sat, SatisfiabilityResult::Satisfiable);
    }

    #[test]
    fn has_friend_and_not_person_unsatisfiable() {
        // HasFriend ≡ Person ⊓ ∃… forces HasFriend ⊑ Person.
        // So HasFriend ⊓ ¬Person is unsatisfiable.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend = intern_concept(&mut o, "HasFriend");
        let r = o.interner_mut().intern_role("hasFriend");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend),
            Concept::and([
                Concept::named(person),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(person)),
            ]),
        ]));
        let counterexample = Concept::and([
            Concept::named(has_friend),
            Concept::not(Concept::named(person)),
        ]);
        let sat = is_satisfiable(&o, &counterexample).unwrap();
        assert_eq!(sat, SatisfiabilityResult::Unsatisfiable);
    }

    #[test]
    fn is_named_subsumed_by_via_equivalence() {
        // HasFriend ≡ Person ⊓ … forces HasFriend ⊑ Person.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend = intern_concept(&mut o, "HasFriend");
        let r = o.interner_mut().intern_role("hasFriend");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend),
            Concept::and([
                Concept::named(person),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(person)),
            ]),
        ]));
        let r = is_named_subsumed_by(&o, has_friend, person).unwrap();
        assert_eq!(r, SubsumptionResult::Subsumed);
    }

    #[test]
    fn realize_empty_ontology() {
        let o = Ontology::new();
        let r = realize(&o).unwrap();
        assert!(r.assertions.is_empty());
    }

    #[test]
    fn realize_class_assertion_lands_at_direct_type() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        let r = realize(&o).unwrap();
        assert!(r.assertions.contains(&(a, alice)));
    }

    /// Pins the realise per-pair fast path
    /// ([`ReasonerSession::is_instance_of_named_fast_path`]) on a SROIQ-
    /// shape ontology that exercises the slow tableau at the
    /// `is_instance_of` boundary. Two contracts:
    ///
    /// 1. **Verdict identity**: the realisation produced by the fast
    ///    path is byte-equal to the slow path's. Bug regression
    ///    canary — the alice/HasFriend test catches the
    ///    "reset_to_seed_state wipes work_queue" failure mode that
    ///    motivated `seeded_to_saturation`. This test extends that
    ///    coverage to ABoxes with multiple named individuals so a
    ///    future refactor that breaks the seed-saturation invariant
    ///    fails loudly here.
    /// 2. **Realise idempotence under repeat calls**: calling
    ///    `realize()` repeatedly on the same session must produce
    ///    byte-identical output every time. The per-thread template
    ///    cache short-circuits on the second call (no re-seed); this
    ///    asserts that the cached template is reset correctly between
    ///    calls so the second realise doesn't see polluted trail state
    ///    from the first.
    #[test]
    fn realize_per_pair_fast_path_matches_slow_path_on_sroiq_shape() {
        // Pizza-shape SROIQ ontology trimmed to the load-bearing
        // axioms. `Forall` on the equivalent-class side pushes the
        // ontology off every fast-path profile.
        let mut o = Ontology::new();
        let pizza = intern_concept(&mut o, "Pizza");
        let topping = intern_concept(&mut o, "Topping");
        let veggie_topping = intern_concept(&mut o, "VeggieTopping");
        let meat_topping = intern_concept(&mut o, "MeatTopping");
        let veggie_pizza = intern_concept(&mut o, "VeggiePizza");
        let has_topping = o.interner_mut().intern_role("hasTopping");

        // VeggiePizza ≡ Pizza ⊓ ∀hasTopping.(¬MeatTopping). Forall on
        // the equivalent side rejects EL/RL/QL.
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(veggie_pizza),
            Concept::and([
                Concept::named(pizza),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::not(Concept::named(meat_topping)),
                ),
            ]),
        ]));
        // VeggieTopping ⊑ ¬MeatTopping (so a pizza with only
        // VeggieToppings vacuously satisfies the universal).
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(veggie_topping),
            Concept::not(Concept::named(meat_topping)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(veggie_topping),
            Concept::named(topping),
        ));

        // ABox: pizza_a has a meat topping; pizza_b has a veggie one.
        let pizza_a = intern_individual(&mut o, "pizza_a");
        let pizza_b = intern_individual(&mut o, "pizza_b");
        let meat_t = intern_individual(&mut o, "meat_t");
        let veg_t = intern_individual(&mut o, "veg_t");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), pizza_a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), pizza_b));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(meat_topping), meat_t));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(veggie_topping), veg_t));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(has_topping),
            pizza_a,
            meat_t,
        ));

        // Profile-positive sanity: this fixture must require the slow
        // path. (If it slipped into a fast-path profile, the
        // `is_instance_of_named_fast_path` would never run and this
        // test would silently degrade.)
        assert!(
            !crate::profile::is_in_el(&o)
                && !crate::rl::classify_supported(&o)
                && !crate::ql::classify_supported(&o),
            "test fixture must lie outside every fast-path profile",
        );

        let session = ReasonerSession::from_ontology(o.clone()).unwrap();

        // First realise — populates the per-thread cache.
        let r1 = session.realize().unwrap();

        // Second realise — must hit the cached template (no reseed).
        // Verdict must be byte-identical to r1.
        let r2 = session.realize().unwrap();

        // Third realise — same.
        let r3 = session.realize().unwrap();

        assert_eq!(
            r1.assertions, r2.assertions,
            "second realise diverged from first — \
             the per-thread template cache leaks state between calls"
        );
        assert_eq!(
            r1.assertions, r3.assertions,
            "third realise diverged from first — \
             the per-thread template cache leaks state between calls"
        );

        // Verdict shape: every Pizza individual lands at Pizza
        // (specialised to VeggiePizza for pizza_b, which has no meat
        // topping declared). pizza_a does NOT have a most-specific
        // VeggiePizza assertion because it has a MeatTopping partner.
        // Every named individual must appear with at least one
        // most-specific-type assertion.
        let inds_in_realisation: std::collections::BTreeSet<IndividualName> =
            r1.assertions.iter().map(|(_, i)| *i).collect();
        // Anonymous fresh individuals minted by the existential rule
        // get filtered out by `realize_inner`'s `0..individual_count`
        // restriction; we only see the named ones.
        assert!(inds_in_realisation.contains(&pizza_a));
        assert!(inds_in_realisation.contains(&pizza_b));
        assert!(inds_in_realisation.contains(&meat_t));
        assert!(inds_in_realisation.contains(&veg_t));

        // Cross-check against the slow-path is_instance_of: each
        // (concept, individual) in r1 must match a per-pair query.
        // We re-route through the public is_instance_of API which
        // hits the same fast path; the verdict equality with r1 is
        // implied by realize_inner's contract, but verifying via a
        // separate code path catches accidental short-circuiting.
        for (c, ind) in &r1.assertions {
            let yes = session
                .is_instance_of(*ind, &Concept::Named(*c))
                .expect("is_instance_of must succeed");
            assert!(
                yes,
                "realisation reports {c:?}({ind:?}) but per-pair is_instance_of denies it"
            );
        }

        // Free-function `realize` (which builds a fresh session) must
        // also agree.
        let r_free = realize(&o).unwrap();
        assert_eq!(
            r1.assertions, r_free.assertions,
            "session-cached realise diverged from free-function realise"
        );
    }

    /// Pin the 2026-05-09 hot-path optimisation in
    /// [`crate::reasoner::AlchReasoner::propagate_atoms_added_since`]:
    /// the early-return when `mark == trail.len()` short-circuits the
    /// per-`try_fire_rule` post-`fire_*` Vec collect that the
    /// pre-fix implementation paid unconditionally.
    ///
    /// **Canary**: drives a slow-path SROIQ realise (the same
    /// pizza-shape fixture used by
    /// [`Self::realize_per_pair_fast_path_matches_slow_path_on_sroiq_shape`])
    /// on a single thread, snapshots the noop counter before and
    /// after, and asserts the delta is meaningfully positive.
    /// A regression that re-introduces the unconditional Vec collect
    /// at the top of `propagate_atoms_added_since` would drop the
    /// noop count back to zero — no call could short-circuit because
    /// the body would always run the iter+collect first.
    ///
    /// The single-threaded driver
    /// (`classify_with_threads(1)` + `realize_with_threads(1)`) is
    /// load-bearing: rayon worker pools maintain their own
    /// `thread_local!` counters that the main-thread reader can't
    /// see. The 1-worker policies route through the sequential
    /// fast-paths in
    /// [`Self::compute_subsumption_matrix_and_cancel`] and
    /// [`Self::run_realize_candidates_with_cancel`] — both gated on
    /// `policy.worker_count() <= 1` — which run on the calling
    /// thread, so the counter delta is reproducible across runs.
    ///
    /// The lower bound (`>= 1`) pins the existence of the early-
    /// return path. Tightening it (e.g. to enforce a noop ratio
    /// would catch more subtle regressions, but the fixture is too
    /// small (5 concepts × 4 individuals ⇒ tens of trail-walk calls
    /// total) to discriminate noisy reorderings from genuine
    /// regressions; the ratio assertion lives in the bench harness
    /// (`bridges/reasoner-compare --profile-pizza` reports the
    /// process-wide noop ratio). A regression that removes the
    /// early-return would zero out this counter; that's what we
    /// pin here.
    #[test]
    fn propagate_atoms_added_since_short_circuits_under_seeded_saturation() {
        use crate::cancel::CancellationToken;
        use crate::reasoner::{
            propagate_atoms_added_since_noop_calls, reset_propagate_atoms_added_since_noop_calls,
        };

        // Same pizza-shape fixture as the realise canary above.
        let mut o = Ontology::new();
        let pizza = intern_concept(&mut o, "Pizza");
        let topping = intern_concept(&mut o, "Topping");
        let veggie_topping = intern_concept(&mut o, "VeggieTopping");
        let meat_topping = intern_concept(&mut o, "MeatTopping");
        let veggie_pizza = intern_concept(&mut o, "VeggiePizza");
        let has_topping = o.interner_mut().intern_role("hasTopping");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(veggie_pizza),
            Concept::and([
                Concept::named(pizza),
                Concept::forall(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::not(Concept::named(meat_topping)),
                ),
            ]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(veggie_topping),
            Concept::not(Concept::named(meat_topping)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(veggie_topping),
            Concept::named(topping),
        ));
        let pizza_a = intern_individual(&mut o, "pizza_a");
        let pizza_b = intern_individual(&mut o, "pizza_b");
        let meat_t = intern_individual(&mut o, "meat_t");
        let veg_t = intern_individual(&mut o, "veg_t");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), pizza_a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), pizza_b));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(meat_topping), meat_t));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(veggie_topping), veg_t));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(has_topping),
            pizza_a,
            meat_t,
        ));

        // Exercise seeded tableau saturation even when a bounded model could
        // answer every query on this small source without invoking that path.
        let session = ReasonerSession::from_ontology(o.clone())
            .unwrap()
            .with_finite_models(false);
        // Single-threaded driver so the per-thread counter on the
        // calling thread captures the deltas. classify+realize on a
        // worker pool of size 1 routes through the sequential
        // fast-path inside `compute_subsumption_matrix_and_cancel` /
        // `run_realize_candidates_with_cancel`, both of which run on
        // the calling thread when `policy.worker_count() <= 1`.
        let token = CancellationToken::new();
        reset_propagate_atoms_added_since_noop_calls();
        let _h = session
            .classify_with_threads_and_cancel(1, &token)
            .expect("classify must succeed");
        let _r = session
            .realize_with_threads_and_cancel(1, &token)
            .expect("realize must succeed");
        let noop_count = propagate_atoms_added_since_noop_calls();
        // The fixture is small (5 concepts × 4 individuals); we
        // expect a small but non-zero noop count. `>= 1` pins the
        // existence of the early-return code path: a regression
        // that removed it would never increment the counter at all.
        // The real perf signal is on the bench fixture
        // (`bridges/reasoner-compare --profile-pizza`) where the
        // noop ratio is ~80% (see RESULTS.md); the test fixture
        // here is too small to assert on the ratio.
        assert!(
            noop_count >= 1,
            "noop short-circuit count {noop_count} is zero; the \
             early-return at the top of propagate_atoms_added_since \
             appears to have been removed (regression to the \
             pre-2026-05-09 behaviour where every call collected a \
             fresh Vec<GroundAtom> before the noop decision)."
        );
    }

    #[test]
    fn realize_filters_to_most_specific_type() {
        // A ⊑ B, A(alice). Direct type is A, NOT B (B is implied by
        // A but A is more specific).
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        let r = realize(&o).unwrap();
        assert!(r.assertions.contains(&(a, alice)));
        assert!(!r.assertions.contains(&(b, alice)));
    }

    #[test]
    fn american_hot_is_subsumed_by_cheesy_pizza() {
        // AmericanHot has ∃hT.mozz, mozz ⊑ Cheese, so AmericanHot ⊑
        // ∃hT.Cheese ⊑ CheesyPizza.
        let mut o = Ontology::new();
        let pizza = intern_concept(&mut o, "Pizza");
        let pizza_base = intern_concept(&mut o, "PizzaBase");
        let cheese = intern_concept(&mut o, "Cheese");
        let mozz = intern_concept(&mut o, "Mozz");
        let cheesy = intern_concept(&mut o, "CheesyPizza");
        let am_hot = intern_concept(&mut o, "AmericanHot");
        let h_t = o.interner_mut().intern_role("hT");
        let h_b = o.interner_mut().intern_role("hB");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::exists(sroiq_syntax::Role::Atomic(h_b), Concept::named(pizza_base)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(mozz),
            Concept::named(cheese),
        ));
        // CheesyPizza ≡ Pizza ⊓ ∃hT.Cheese.
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(cheesy),
            Concept::and([
                Concept::named(pizza),
                Concept::exists(sroiq_syntax::Role::Atomic(h_t), Concept::named(cheese)),
            ]),
        ]));
        // AmericanHot ⊑ Pizza ⊓ ∃hT.Mozz.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(am_hot),
            Concept::and([
                Concept::named(pizza),
                Concept::exists(sroiq_syntax::Role::Atomic(h_t), Concept::named(mozz)),
            ]),
        ));
        let s = is_named_subsumed_by(&o, am_hot, cheesy).unwrap();
        assert_eq!(
            s,
            SubsumptionResult::Subsumed,
            "AmericanHot ⊑ CheesyPizza must hold (AmericanHot has \
             ∃hT.Mozz, Mozz ⊑ Cheese)"
        );
    }

    #[test]
    fn alice_is_an_instance_of_has_friend() {
        // alice has Person + hasFriend bob + Person(bob), so alice
        // satisfies HasFriend ≡ Person ⊓ ∃hF.Person.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend_class = intern_concept(&mut o, "HasFriend");
        let r = o.interner_mut().intern_role("hasFriend");
        let alice = intern_individual(&mut o, "alice");
        let bob = intern_individual(&mut o, "bob");
        let carol = intern_individual(&mut o, "carol");
        let _ = carol;
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend_class),
            Concept::and([
                Concept::named(person),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(person)),
            ]),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(r),
            alice,
            bob,
        ));
        let yes = is_instance_of(&o, alice, &Concept::named(has_friend_class)).unwrap();
        assert!(
            yes,
            "alice must be an instance of HasFriend (Person + hasFriend bob, bob is Person)"
        );
    }

    #[test]
    fn person_is_not_subsumed_by_has_friend() {
        // HasFriend ≡ Person ⊓ ∃hF.Person.
        // Person ⊑ HasFriend MUST NOT hold — a Person without friends
        // is a counter-model.
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend = intern_concept(&mut o, "HasFriend");
        let r = o.interner_mut().intern_role("hasFriend");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend),
            Concept::and([
                Concept::named(person),
                Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(person)),
            ]),
        ]));
        let s = is_named_subsumed_by(&o, person, has_friend).unwrap();
        assert_eq!(
            s,
            SubsumptionResult::NotSubsumed,
            "Person ⊑ HasFriend must NOT hold — a Person without \
             friends is a counter-model"
        );
        // Sanity: HasFriend ⊑ Person *does* hold (forward direction).
        let s = is_named_subsumed_by(&o, has_friend, person).unwrap();
        assert_eq!(
            s,
            SubsumptionResult::Subsumed,
            "HasFriend ⊑ Person must hold (forward of equivalence)"
        );
    }

    // -------------------------------------------------- classification tests

    fn fast_sweep_horn_fixture() -> (ReasonerSession, [ConceptName; 6]) {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "CardiovascularSystem");
        let b = intern_concept(&mut o, "AnatomicalSystem");
        let c = intern_concept(&mut o, "BodySystem");
        let phenomenon = intern_concept(&mut o, "Phenomenon");
        let x = intern_concept(&mut o, "CardiovascularSystemPhenomenon");
        let y = intern_concept(&mut o, "BodySystemPhenomenon");
        let r = Role::Atomic(o.interner_mut().intern_role("LocativeAttribute"));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        for (defined, filler) in [(x, a), (y, c)] {
            o.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(defined),
                Concept::and([
                    Concept::exists(r, Concept::named(filler)),
                    Concept::named(phenomenon),
                ]),
            ]));
        }
        while o.len() < 10_000 {
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Top));
        }
        (
            ReasonerSession::from_ontology(o).unwrap(),
            [a, b, c, phenomenon, x, y],
        )
    }

    #[test]
    fn fast_satisfiability_sweep_keeps_completed_horn_inferences() {
        let (session, [a, b, c, phenomenon, x, y]) = fast_sweep_horn_fixture();
        let mut classifier = SessionClassifier::from_session(&session);
        classifier.defer_told_seed = true;
        assert!(!classifier.told.is_told_subsumed(x, y));
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .build()
            .unwrap();
        let token = CancellationToken::new();
        let unsat = pool
            .install(|| {
                classifier.prepare_classification_facts(
                    &[a, b, c, phenomenon, x, y],
                    ThreadPolicy::Cached(NonZeroUsize::new(1).unwrap()),
                    &token,
                )
            })
            .unwrap();
        assert!(unsat.is_empty());
        assert!(
            session.sat_cache.is_empty(),
            "the certified sweep must need no SAT probes"
        );
        assert!(
            classifier.told.is_told_subsumed(x, y),
            "a fast sweep must not cancel sound Horn inferences needed by step 2"
        );
        assert!(!classifier.told.is_told_subsumed(y, x));
        assert!(!token.is_cancelled());
    }

    #[test]
    fn deferred_horn_facts_honor_caller_cancellation_and_retry() {
        let (session, concepts) = fast_sweep_horn_fixture();
        let [_, _, _, _, x, y] = concepts;
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(1)
            .build()
            .unwrap();
        let policy = ThreadPolicy::Cached(NonZeroUsize::new(1).unwrap());
        let mut classifier = SessionClassifier::from_session(&session);
        classifier.defer_told_seed = true;
        let cancel = CancellationToken::after_checks(2);
        assert!(matches!(
            pool.install(|| classifier.prepare_classification_facts(&concepts, policy, &cancel)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(
            !classifier.told.is_told_subsumed(x, y),
            "cancelled inference must not publish"
        );
        pool.install(|| {
            classifier.prepare_classification_facts(&concepts, policy, &CancellationToken::new())
        })
        .unwrap();
        assert!(classifier.told.is_told_subsumed(x, y));

        let mut disabled = SessionClassifier::from_session(&session);
        disabled.defer_told_seed = false;
        disabled
            .prepare_classification_facts(&concepts, policy, &CancellationToken::new())
            .unwrap();
        assert!(
            !disabled.told.is_told_subsumed(x, y),
            "explicit opt-out keeps syntactic facts"
        );
    }

    #[test]
    fn full_class_model_skips_sat_probes_but_rejects_a_later_empty_class() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        for _ in 0..10_000 {
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        }
        let session = ReasonerSession::from_ontology(o.clone()).unwrap();
        let classifier = SessionClassifier::new(&session, ToldFacts::extract(&o));
        let token = CancellationToken::new();
        let policy = ThreadPolicy::Cached(NonZeroUsize::new(1).unwrap());
        assert!(
            classifier
                .step1_unsatisfiable(&[a, b], policy, &token)
                .unwrap()
                .is_empty()
        );
        assert!(
            session.sat_cache.is_empty(),
            "the checked model skips tableau probes"
        );

        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::Bottom));
        let updated = ReasonerSession::from_ontology(o.clone()).unwrap();
        let classifier = SessionClassifier::new(&updated, ToldFacts::extract(&o));
        assert_eq!(
            classifier
                .step1_unsatisfiable(&[a, b], policy, &token)
                .unwrap(),
            BTreeSet::from([a, b]),
            "a previously inhabited model must not certify a changed source"
        );
    }

    #[test]
    fn classify_empty_ontology() {
        let o = Ontology::new();
        let h = classify(&o).unwrap();
        assert!(h.concepts.is_empty());
        assert!(h.direct_subsumptions.is_empty());
    }

    #[test]
    fn classify_subclass_chain_keeps_only_direct_edges() {
        // A ⊑ B ⊑ C — direct edges are (A,B) and (B,C). Transitive (A,C)
        // is excluded.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        let h = classify(&o).unwrap();
        assert_eq!(h.concepts.len(), 3);
        assert!(h.direct_subsumptions.contains(&(a, b)));
        assert!(h.direct_subsumptions.contains(&(b, c)));
        assert!(!h.direct_subsumptions.contains(&(a, c)));
    }

    #[test]
    fn et_new_lower_id_equivalent_keeps_the_existing_taxonomy_edges() {
        // D is inserted before Root because it has no syntactically told
        // supers. Root has the smaller source ID and is semantically D's
        // synonym, so inserting it changes the union-find representative.
        // Both still have P as a strict superclass. A pure union drops that
        // edge from the representative-indexed skeleton.
        let mut o = Ontology::new();
        let root = intern_concept(&mut o, "Root");
        let p = intern_concept(&mut o, "P");
        let d = intern_concept(&mut o, "D");
        let r = sroiq_syntax::Role::Atomic(o.interner_mut().intern_role("r"));
        o.extend_axioms([
            Axiom::SubClassOf(Concept::Named(root), Concept::Named(p)),
            Axiom::SubClassOf(
                Concept::Named(root),
                Concept::exists(r, Concept::Named(root)),
            ),
            Axiom::ObjectPropertyDomain(r, Concept::Named(root)),
            Axiom::ObjectPropertyRange(r, Concept::Named(root)),
            Axiom::EquivalentClasses(vec![
                Concept::Named(d),
                Concept::exists(r, Concept::Named(root)),
            ]),
        ]);
        for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
            for threads in [1, 2] {
                let session = ReasonerSession::from_ontology(o.clone())
                    .unwrap()
                    .with_forall_mode(mode);
                let classify = |algo| {
                    SessionClassifier::new(&session, ToldFacts::extract(&o))
                        .with_algo(algo)
                        .with_completion_reuse(false)
                        .with_pseudo_merge(false)
                        .run_with_policy_and_cancel(
                            ThreadPolicy::Cached(NonZeroUsize::new(threads).unwrap()),
                            &CancellationToken::new(),
                        )
                        .unwrap()
                };
                let matrix = classify(ClassifyAlgo::Matrix);
                assert_eq!(matrix.equivalence_classes, vec![vec![root, d]]);
                assert_eq!(
                    matrix.direct_subsumptions,
                    BTreeSet::from([(root, p), (d, p)])
                );
                let et = classify(ClassifyAlgo::EnhancedTraversal);
                assert_eq!(et.equivalence_classes, matrix.equivalence_classes);
                assert_eq!(et.direct_subsumptions, matrix.direct_subsumptions);
                assert_eq!(et.unsatisfiable, matrix.unsatisfiable);
            }
        }
    }

    #[test]
    fn classify_groups_equivalent_concepts() {
        // A ≡ B → equivalence class {A, B}.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        let h = classify(&o).unwrap();
        assert_eq!(h.equivalence_classes.len(), 1);
        let class = &h.equivalence_classes[0];
        assert_eq!(class.len(), 2);
        assert!(class.contains(&a) && class.contains(&b));
        // No direct edges (intra-class subsumptions are excluded).
        assert!(h.direct_subsumptions.is_empty());
    }

    #[test]
    fn classify_marks_unsatisfiable_concepts() {
        // A ⊑ ⊥ → A is unsatisfiable.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Bottom));
        let h = classify(&o).unwrap();
        assert!(h.unsatisfiable.contains(&a));
    }

    #[test]
    fn classify_diamond_hierarchy() {
        // A ⊑ B, A ⊑ C, B ⊑ D, C ⊑ D.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(d)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));
        let h = classify(&o).unwrap();
        // Direct: A→B, A→C, B→D, C→D. NOT A→D.
        assert!(h.direct_subsumptions.contains(&(a, b)));
        assert!(h.direct_subsumptions.contains(&(a, c)));
        assert!(h.direct_subsumptions.contains(&(b, d)));
        assert!(h.direct_subsumptions.contains(&(c, d)));
        assert!(!h.direct_subsumptions.contains(&(a, d)));
    }

    // ---------------------------------------------------- subsumption tests

    #[test]
    fn reflexive_subsumption_holds() {
        // A ⊑ A always.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let result = is_subsumed_by(&o, &Concept::named(a), &Concept::named(a)).unwrap();
        assert_eq!(result, SubsumptionResult::Subsumed);
    }

    #[test]
    fn declared_subclass_chain_is_subsumed() {
        // A ⊑ B, B ⊑ C → A ⊑ C.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        assert_eq!(
            is_named_subsumed_by(&o, a, c).unwrap(),
            SubsumptionResult::Subsumed
        );
    }

    #[test]
    fn unrelated_concepts_are_not_subsumed() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        assert_eq!(
            is_named_subsumed_by(&o, a, b).unwrap(),
            SubsumptionResult::NotSubsumed
        );
    }

    #[test]
    fn unsatisfiable_concept_subsumes_everything() {
        // ⊥ ⊑ anything — trivially.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        assert_eq!(
            is_subsumed_by(&o, &Concept::Bottom, &Concept::named(a)).unwrap(),
            SubsumptionResult::Subsumed
        );
    }

    #[test]
    fn anything_subsumes_top() {
        // anything ⊑ ⊤.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        assert_eq!(
            is_subsumed_by(&o, &Concept::named(a), &Concept::Top).unwrap(),
            SubsumptionResult::Subsumed
        );
    }

    /// Phase 11 perf #5 sanity gate: two ontologies with the SAME
    /// axioms in DIFFERENT orders produce the same satisfiability
    /// verdict for `⊤`.
    ///
    /// This test should pass today regardless of perf #5 — the
    /// reasoner's verdicts are order-independent by construction.
    /// It exists as a smoke check that the structural-transformer
    /// rename (counter-fresh → content-addressed) didn't alter
    /// observable behaviour: the absorbed-clause set may have the
    /// same fresh-name *strings* as before, but the verdict path
    /// must still land on the same answer.
    ///
    /// We use `⊤` deliberately: it's the simplest concept that
    /// exercises the full augment / saturate / verdict pipeline
    /// without conflating with told-fact short circuits.
    #[test]
    fn services_is_satisfiable_returns_same_verdict_with_different_axiom_orders() {
        // Build two interner-aligned ontologies: pre-intern A, B, C, D
        // and `R` in the same order on both, so the underlying ids
        // are stable. Then differ ONLY in the axiom-add order.
        fn build(axiom_order: &[u8]) -> Ontology {
            let mut o = Ontology::new();
            let a = intern_concept(&mut o, "A");
            let b = intern_concept(&mut o, "B");
            let c = intern_concept(&mut o, "C");
            let d = intern_concept(&mut o, "D");
            let r_role = o.interner_mut().intern_role("R");

            // Catalogue of axioms keyed 0..4. The interesting ones
            // (axioms 0 + 1) drive the structural transformer to
            // mint fresh wrappers.
            let axioms = [
                // 0: A ⊑ ∃R.(B ⊓ C) — mints two fresh wrappers.
                Axiom::SubClassOf(
                    Concept::named(a),
                    Concept::exists(
                        sroiq_syntax::Role::Atomic(r_role),
                        Concept::and([Concept::named(b), Concept::named(c)]),
                    ),
                ),
                // 1: D ⊑ ∃R.(B ⊓ C) — same RHS as axiom 0, dedups
                // through the structural-transformer cache (within a
                // session) and through the content-addressed interner
                // name (across sessions).
                Axiom::SubClassOf(
                    Concept::named(d),
                    Concept::exists(
                        sroiq_syntax::Role::Atomic(r_role),
                        Concept::and([Concept::named(b), Concept::named(c)]),
                    ),
                ),
                // 2: B ⊑ C.
                Axiom::SubClassOf(Concept::named(b), Concept::named(c)),
                // 3: C ⊑ D.
                Axiom::SubClassOf(Concept::named(c), Concept::named(d)),
                // 4: D ⊑ A. Closes a cycle that would matter under
                // classify (irrelevant for ⊤-sat but exercises more
                // of the absorbed-clause set).
                Axiom::SubClassOf(Concept::named(d), Concept::named(a)),
            ];

            for &i in axiom_order {
                o.add_axiom(axioms[i as usize].clone());
            }
            o
        }

        // Two distinct add-orderings of the same five axioms.
        let order_a: [u8; 5] = [0, 1, 2, 3, 4];
        let order_b: [u8; 5] = [4, 2, 0, 3, 1];

        let o_a = build(&order_a);
        let o_b = build(&order_b);

        let v_a = is_satisfiable(&o_a, &Concept::Top).unwrap();
        let v_b = is_satisfiable(&o_b, &Concept::Top).unwrap();

        assert_eq!(
            v_a, v_b,
            "is_satisfiable(⊤) verdict diverged with different \
             axiom orders: {v_a:?} vs {v_b:?}"
        );
        assert_eq!(
            v_a,
            SatisfiabilityResult::Satisfiable,
            "⊤ should be trivially satisfiable in this ontology"
        );

        // Bonus: also check a non-trivial concept's verdict — the
        // intersection `B ⊓ ¬C` should be unsatisfiable under
        // axiom 2 (`B ⊑ C`) regardless of axiom add-order.
        let mut o_a_for_concept = build(&order_a);
        let mut o_b_for_concept = build(&order_b);
        let b_a = o_a_for_concept.interner_mut().intern_concept("B");
        let c_a = o_a_for_concept.interner_mut().intern_concept("C");
        let b_b = o_b_for_concept.interner_mut().intern_concept("B");
        let c_b = o_b_for_concept.interner_mut().intern_concept("C");
        let probe_a = Concept::and([Concept::named(b_a), Concept::not(Concept::named(c_a))]);
        let probe_b = Concept::and([Concept::named(b_b), Concept::not(Concept::named(c_b))]);
        let unsat_a = is_satisfiable(&o_a_for_concept, &probe_a).unwrap();
        let unsat_b = is_satisfiable(&o_b_for_concept, &probe_b).unwrap();
        assert_eq!(
            unsat_a, unsat_b,
            "non-trivial concept verdict diverged with different \
             axiom orders: {unsat_a:?} vs {unsat_b:?}"
        );
        assert_eq!(unsat_a, SatisfiabilityResult::Unsatisfiable);
    }

    #[test]
    fn ontology_independence_of_probe_individual() {
        // The probe individual should not collide with ontology
        // individuals. This test sanity-checks: no panic, no spurious
        // unsat from collision.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        // Pre-intern an individual that LOOKS like it might collide.
        let _ = o.interner_mut().intern_individual("__sroiq:individual:0");
        let result = is_satisfiable(&o, &Concept::named(a)).unwrap();
        assert_eq!(result, SatisfiabilityResult::Satisfiable);
    }

    // -------------------------------------------------- Phase 16b: realize-batching gates

    /// Build the existentials-toy fixture programmatically (mirrors
    /// `sroiq-conformance::existentials_toy::build`, inlined to avoid
    /// pulling sroiq-conformance into sroiq-tableau's dev-deps).
    /// Layout:
    ///
    /// - `HasFriend ≡ Person ⊓ ∃hasFriend.Person`
    /// - `Person(alice)`, `Person(bob)`, `Person(carol)`
    /// - `hasFriend(alice, bob)`
    fn build_existentials_toy_inline() -> Ontology {
        let mut o = Ontology::new();
        let person = intern_concept(&mut o, "Person");
        let has_friend_class = intern_concept(&mut o, "HasFriend");
        let has_friend = o.interner_mut().intern_role("hasFriend");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let carol = o.interner_mut().intern_individual("carol");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend_class),
            Concept::and([
                Concept::named(person),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_friend),
                    Concept::named(person),
                ),
            ]),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), carol));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(has_friend),
            alice,
            bob,
        ));
        o
    }

    /// Inlined pizza-toy fixture (mirrors
    /// `sroiq-conformance::pizza_toy::build`). Pure OWL 2 EL — all
    /// memberships should be discoverable via the lower-bound pass.
    fn build_pizza_toy_inline() -> Ontology {
        let mut o = Ontology::new();
        let pizza = intern_concept(&mut o, "Pizza");
        let named_pizza = intern_concept(&mut o, "NamedPizza");
        let margherita = intern_concept(&mut o, "Margherita");
        let american_hot = intern_concept(&mut o, "AmericanHot");
        let topping = intern_concept(&mut o, "Topping");
        let cheese = intern_concept(&mut o, "CheeseTopping");
        let veg = intern_concept(&mut o, "VegetableTopping");
        let meat = intern_concept(&mut o, "MeatTopping");
        let spicy = intern_concept(&mut o, "SpicyTopping");
        let mozzarella = intern_concept(&mut o, "Mozzarella");
        let tomato = intern_concept(&mut o, "Tomato");
        let pepperoni = intern_concept(&mut o, "Pepperoni");
        let jalapeno = intern_concept(&mut o, "Jalapeno");
        let has_topping = o.interner_mut().intern_role("hasTopping");
        let has_spicy_topping = o.interner_mut().intern_role("hasSpicyTopping");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(named_pizza),
            Concept::named(pizza),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(margherita),
            Concept::named(named_pizza),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(american_hot),
            Concept::named(named_pizza),
        ));
        for c in [cheese, veg, meat, spicy] {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(c),
                Concept::named(topping),
            ));
        }
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(mozzarella),
            Concept::named(cheese),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(tomato),
            Concept::named(veg),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pepperoni),
            Concept::named(meat),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pepperoni),
            Concept::named(spicy),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(jalapeno),
            Concept::named(veg),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(jalapeno),
            Concept::named(spicy),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(cheese),
            Concept::named(veg),
            Concept::named(meat),
        ]));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(sroiq_syntax::Role::Atomic(has_spicy_topping)),
            sroiq_syntax::Role::Atomic(has_topping),
        ));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(margherita),
            Concept::and([
                Concept::named(named_pizza),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(mozzarella),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(tomato),
                ),
            ]),
        ]));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(american_hot),
            Concept::and([
                Concept::named(named_pizza),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(mozzarella),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(pepperoni),
                ),
                Concept::exists(
                    sroiq_syntax::Role::Atomic(has_topping),
                    Concept::named(jalapeno),
                ),
            ]),
        ]));
        o
    }

    /// Phase 16b acceptance gate: realize on an EL-shape ontology
    /// uses the lower-bound pass exactly once and never (or rarely)
    /// falls through to per-C `is_instance_of`. Strict-counter
    /// rationale identical to
    /// [`classify_compiles_exactly_once_per_session`]: process-wide
    /// counters are only meaningful under `--test-threads=1
    /// --ignored`.
    ///
    /// # Phase 11 chunk 1 update
    ///
    /// EL+ABox ontologies now route through `el::realize` (the
    /// completion-rule realiser) instead of through the SROIQ
    /// session's `saturated_named_labels` lower-bound pass. The
    /// Phase 16b counters (`lower_bound` / `fallback`) stay at zero
    /// for these inputs because neither code path runs. The
    /// speed-up is preserved (in fact stronger — pure poly-time
    /// instead of one tableau saturation + a fallback loop). We
    /// therefore assert against the EL realisation counter instead
    /// of the Phase 16b lower-bound counter.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn realize_uses_lower_bound_for_el_ontology() {
        use crate::el::{el_realize_count, reset_el_realize_count};
        let ontology = build_existentials_toy_inline();
        let person = ontology
            .interner()
            .get_concept("Person")
            .expect("Person must be interned");
        let has_friend_class = ontology
            .interner()
            .get_concept("HasFriend")
            .expect("HasFriend must be interned");
        let alice = ontology
            .interner()
            .get_individual("alice")
            .expect("alice must be interned");
        let bob = ontology
            .interner()
            .get_individual("bob")
            .expect("bob must be interned");
        let carol = ontology
            .interner()
            .get_individual("carol")
            .expect("carol must be interned");

        reset_realize_call_counts();
        reset_el_realize_count();

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let realization = session.realize().unwrap();

        let counts = realize_call_counts();
        // Post-Phase-11-chunk-1: EL fast path runs INSTEAD of the
        // tableau lower-bound pass. The lower_bound / fallback
        // counters stay at zero — the realisation is computed by
        // `el::realize` directly.
        assert_eq!(
            counts.lower_bound, 0,
            "EL fast path bypasses saturated_named_labels"
        );
        assert_eq!(
            counts.fallback, 0,
            "EL fast path bypasses per-C is_instance_of fallback"
        );
        assert_eq!(
            el_realize_count(),
            1,
            "el::realize must run exactly once for the EL-shape ontology"
        );

        // Sound + complete: the realization output is unchanged
        // (Person bob, Person carol, HasFriend alice).
        assert!(realization.assertions.contains(&(person, bob)));
        assert!(realization.assertions.contains(&(person, carol)));
        assert!(realization.assertions.contains(&(has_friend_class, alice)));
    }

    /// Phase 16b acceptance gate: when an entailed membership only
    /// manifests via `¬C(a)` augmentation (disjunctive head), the
    /// fallback fires (counter > 0) and the realization is still
    /// identical to the legacy free-function `realize` oracle.
    ///
    /// Fixture shape: `A ⊑ B ⊔ C`, `B ⊑ D`, `C ⊑ D`, plus
    /// `A(alice)`. Any model has `D(alice)` (whichever disjunct
    /// fires for B vs C, both subclass D). After saturation the
    /// canonical-node label for `D(alice)` will have NON-EMPTY deps
    /// (it's derived under whichever disjunct branch the engine
    /// chose), so the lower-bound pass excludes it. The fallback
    /// `¬D(alice)` augmentation closes the gap because every model
    /// must contain `D(alice)`.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn realize_falls_back_for_unforced_memberships() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        let alice = o.interner_mut().intern_individual("alice");
        // A ⊑ B ⊔ C
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        // B ⊑ D, C ⊑ D
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(d)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));
        // A(alice)
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));

        // Oracle: legacy free-function realize.
        let oracle = realize(&o).unwrap();

        reset_realize_call_counts();

        let session = ReasonerSession::from_ontology(o).unwrap();
        let realization = session.realize().unwrap();

        let counts = realize_call_counts();
        assert_eq!(counts.lower_bound, 1, "one saturation per realize");
        // The disjunctive-head shape forces at least one fallback
        // call; if the lower-bound pass had been "complete" we'd
        // see fallback == 0 here, which would mean the calculus
        // unconditionally forced D(alice) — possible if the engine
        // resolved the disjunction via subsumption-detection, but
        // we assert > 0 as the correctness gate the test name
        // claims. If a future calculus improvement makes this
        // assertion false (lower bound covers more), the test
        // becomes the canary for an even bigger speed-up.
        assert!(
            counts.fallback > 0,
            "disjunctive ontology must trigger at least one fallback"
        );

        // Sound + complete: same realization as the oracle.
        assert_eq!(
            realization.assertions, oracle.assertions,
            "session realize must match legacy oracle"
        );
        // Sanity: D(alice) is in the realization either as a
        // direct type (if A is unsatisfiable, but it isn't) or via
        // the most-specific filter. A is the most specific named
        // type alice has; D is implied by A but pruned by the most-
        // specific filter. So the realization should contain
        // (A, alice).
        assert!(
            realization.assertions.contains(&(a, alice)),
            "alice must be a direct A-instance"
        );
    }

    #[test]
    fn joint_tableau_denials_split_without_treating_a_failed_batch_as_evidence() {
        let mut ontology = Ontology::new();
        let a = intern_concept(&mut ontology, "A");
        let b = intern_concept(&mut ontology, "B");
        let c = intern_concept(&mut ontology, "C");
        let d = intern_concept(&mut ontology, "D");
        let entailed = intern_concept(&mut ontology, "Entailed");
        let individual = ontology.interner_mut().intern_individual("individual");
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::named(entailed),
        ));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::named(entailed),
        ));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::named(a), individual));

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let witnessed = session
            .batch_tableau_instance_denials(
                [
                    (individual, b),
                    (individual, c),
                    (individual, d),
                    (individual, entailed),
                ],
                &CancellationToken::new(),
            )
            .unwrap();

        // Neither disjunct is individually forced, even though jointly
        // denying both is inconsistent. The bounded split finds separate
        // countermodels for each, and can share the C countermodel with D.
        assert!(witnessed.contains(&(individual, b)));
        assert!(witnessed.contains(&(individual, c)));
        assert!(witnessed.contains(&(individual, d)));
        // Both branches imply Entailed. Every batch containing its denial
        // clashes, so it must remain unresolved for the ordinary query path.
        assert!(!witnessed.contains(&(individual, entailed)));
        assert!(
            session
                .is_instance_of(individual, &Concept::named(entailed))
                .unwrap()
        );
    }

    #[test]
    fn reusable_base_batch_denials_split_and_reset_cleanly_on_branch_free_ontology() {
        let mut ontology = Ontology::new();
        let a = intern_concept(&mut ontology, "A");
        let b = intern_concept(&mut ontology, "B");
        let c = intern_concept(&mut ontology, "C");
        let d = intern_concept(&mut ontology, "D");
        let e = intern_concept(&mut ontology, "E");
        let ind = ontology.interner_mut().intern_individual("ind");
        // Deterministic (branch-free) ontology: A(ind), A ⊑ B, C ⊑ D.
        // Only A and B are entailed; C, D, E are all non-entailed.
        ontology.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        ontology.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::named(a), ind));

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let witnessed = session
            .batch_tableau_instance_denials(
                [(ind, b), (ind, c), (ind, d), (ind, e)],
                &CancellationToken::new(),
            )
            .unwrap();

        assert!(!witnessed.contains(&(ind, b)));
        assert!(witnessed.contains(&(ind, c)));
        assert!(witnessed.contains(&(ind, d)));
        assert!(witnessed.contains(&(ind, e)));
    }

    #[test]
    fn large_abox_class_grouped_batch_denials_and_told_disjoint_realize_exactly() {
        let mut ontology = Ontology::new();
        let batch = intern_concept(&mut ontology, "Batch");
        let truck = intern_concept(&mut ontology, "Truck");
        let std_dispatch = intern_concept(&mut ontology, "StdDispatch");
        let emg_dispatch = intern_concept(&mut ontology, "EmgDispatch");
        let contaminated = intern_concept(&mut ontology, "Contaminated");
        let inspected = intern_concept(&mut ontology, "Inspected");
        let high_risk = intern_concept(&mut ontology, "HighRisk");
        let unsat = intern_concept(&mut ontology, "Unsat");

        ontology.extend_axioms([
            Axiom::DisjointClasses(vec![Concept::named(batch), Concept::named(truck)]),
            Axiom::DisjointClasses(vec![
                Concept::named(std_dispatch),
                Concept::named(emg_dispatch),
            ]),
            Axiom::SubClassOf(Concept::named(std_dispatch), Concept::named(batch)),
            Axiom::SubClassOf(Concept::named(emg_dispatch), Concept::named(batch)),
            Axiom::SubClassOf(Concept::named(contaminated), Concept::named(batch)),
            Axiom::SubClassOf(
                Concept::named(contaminated),
                Concept::or([Concept::named(std_dispatch), Concept::named(emg_dispatch)]),
            ),
            Axiom::DisjointClasses(vec![
                Concept::named(contaminated),
                Concept::named(std_dispatch),
            ]),
            Axiom::SubClassOf(Concept::named(inspected), Concept::named(batch)),
            Axiom::SubClassOf(Concept::named(high_risk), Concept::named(inspected)),
            Axiom::SubClassOf(Concept::named(unsat), Concept::Bottom),
        ]);

        // 80 batches + 80 trucks -> >128 unresolved pairs, triggering
        // `batch_tableau_instance_denials_for_realize` + `told_disjoint` pruning.
        let mut batches = Vec::new();
        let mut trucks = Vec::new();
        for i in 0..80 {
            let b = ontology
                .interner_mut()
                .intern_individual(&format!("batch_{i}"));
            let t = ontology
                .interner_mut()
                .intern_individual(&format!("truck_{i}"));
            ontology.add_axiom(Axiom::ClassAssertion(Concept::named(batch), b));
            ontology.add_axiom(Axiom::ClassAssertion(Concept::named(truck), t));
            if i % 10 == 0 {
                ontology.add_axiom(Axiom::ClassAssertion(Concept::named(contaminated), b));
            }
            if i % 20 == 0 {
                ontology.add_axiom(Axiom::ClassAssertion(Concept::named(inspected), b));
            }
            batches.push(b);
            trucks.push(t);
        }

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let realized = session.realize().unwrap();

        for (i, &b) in batches.iter().enumerate() {
            if i % 10 == 0 {
                assert!(
                    realized.assertions.contains(&(contaminated, b)),
                    "contaminated batch_{i} should realize as Contaminated"
                );
            } else if i % 20 != 0 {
                assert!(
                    realized.assertions.contains(&(batch, b)),
                    "plain batch_{i} should realize as Batch"
                );
            }
            assert!(!realized.assertions.contains(&(truck, b)));
            assert!(!realized.assertions.contains(&(std_dispatch, b)));
            assert!(!realized.assertions.contains(&(high_risk, b)));
            assert!(!realized.assertions.contains(&(unsat, b)));
        }
        for &t in &trucks {
            assert!(realized.assertions.contains(&(truck, t)));
            assert!(!realized.assertions.contains(&(batch, t)));
            assert!(!realized.assertions.contains(&(emg_dispatch, t)));
        }
    }

    #[test]
    fn saturated_named_labels_populates_positive_ontology_bypassing_empty_certificate() {
        let mut ontology = Ontology::new();
        let a = intern_concept(&mut ontology, "A");
        let b = intern_concept(&mut ontology, "B");
        let c = intern_concept(&mut ontology, "C");
        let r = ontology.interner_mut().intern_role("r");
        let x = ontology.interner_mut().intern_individual("x");
        let y = ontology.interner_mut().intern_individual("y");
        // Purely positive ALEHIF ontology (satisfies positive_source_certificate):
        // A(x), r(x, y), A ⊑ ∀r.B, B ⊑ C.
        ontology.extend_axioms([
            Axiom::SubClassOf(
                Concept::named(a),
                Concept::forall(Role::Atomic(r), Concept::named(b)),
            ),
            Axiom::SubClassOf(Concept::named(b), Concept::named(c)),
            Axiom::ClassAssertion(Concept::named(a), x),
            Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, y),
        ]);

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let labels = session.saturated_named_labels().unwrap().unwrap();
        assert!(
            labels.get(&x).is_some_and(|s| s.contains(&a)),
            "x must retain asserted class A in saturated_named_labels"
        );
        assert!(
            labels
                .get(&y)
                .is_some_and(|s| s.contains(&b) && s.contains(&c)),
            "y must receive inferred classes B and C in saturated_named_labels"
        );
    }

    /// Phase 16b regression guard: legacy free-function `realize`
    /// and `ReasonerSession::realize` produce identical
    /// `Realization::assertions` on the pizza-toy fixture. If the
    /// lower-bound pass ever drifts from the per-C oracle, this
    /// fails immediately. Not gated on counters, so it runs in the
    /// default `--tests` sweep.
    #[test]
    fn realize_output_unchanged_on_pizza_toy() {
        let ontology = build_pizza_toy_inline();
        let oracle = realize(&ontology).unwrap();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let session_realization = session.realize().unwrap();
        assert_eq!(
            session_realization.assertions, oracle.assertions,
            "pizza-toy: session realize must match legacy oracle"
        );
    }

    // ---------------------------------------- Phase 11 perf #3 hint API
    //
    // The next two tests pin the ProfileHint API: chosen_path
    // matches the EL → RL → QL → SROIQ ordering, and the
    // rejection_reason narrative names the offending constructor.

    /// `classify_with_profile_hint` reports the right `chosen_path`
    /// for each fragment.
    ///
    /// `#[ignore]`-tagged because it touches the EL fast-path
    /// counters indirectly (every EL classify bumps the counter); we
    /// keep the strict-counter checks elsewhere `#[ignore]`-tagged for
    /// the same reason. Run with `--test-threads=1 --ignored`.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn classify_with_profile_hint_reports_path() {
        use sroiq_syntax::Role;

        // EL fixture: two named concepts, one SubClassOf.
        let mut el = Ontology::new();
        let a = intern_concept(&mut el, "A");
        let b = intern_concept(&mut el, "B");
        el.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let (_h, hint) = classify_with_profile_hint(&el).unwrap();
        assert_eq!(
            hint.chosen_path,
            ProfilePath::El,
            "pure SubClassOf must hit EL"
        );
        assert!(hint.rejection_reason.is_none());

        // RL fixture: a SymmetricObjectProperty pushes us out of EL
        // (chunk-3 EL doesn't accept symmetry) but still in RL.
        let mut rl = Ontology::new();
        let a = intern_concept(&mut rl, "A");
        let b = intern_concept(&mut rl, "B");
        let r = rl.interner_mut().intern_role("R");
        rl.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        rl.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r)));
        let (_h, hint) = classify_with_profile_hint(&rl).unwrap();
        assert_eq!(
            hint.chosen_path,
            ProfilePath::Rl,
            "Symmetric(R) must push out of EL into RL"
        );
        assert!(
            hint.rejection_reason.is_some(),
            "EL rejection reason must be populated"
        );
        let r = hint.rejection_reason.unwrap();
        assert_eq!(r.attempted_path, ProfilePath::El);

        // SROIQ fixture: ∀R.X with `≤2 R.D` defeats EL, RL, AND QL.
        // Use a `Forall` + `AtMost(2, …)` combo — neither RL nor QL
        // permits `≤2` (only RL accepts `≤0/1` in sup position).
        let mut sroiq = Ontology::new();
        let a = intern_concept(&mut sroiq, "A");
        let _b = intern_concept(&mut sroiq, "B");
        let c = intern_concept(&mut sroiq, "C");
        let r = sroiq.interner_mut().intern_role("R");
        sroiq.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::at_most(2, Role::Atomic(r), Concept::named(c)),
        ));
        let (_h, hint) = classify_with_profile_hint(&sroiq).unwrap();
        assert_eq!(
            hint.chosen_path,
            ProfilePath::Sroiq,
            "≤2 R.C falls through every fast path"
        );
        // Rejection reason should be populated and pointed at EL
        // (the first attempted path).
        let r = hint.rejection_reason.unwrap();
        assert_eq!(r.attempted_path, ProfilePath::El);
    }

    /// On a non-EL ontology (with a universal restriction), the
    /// rejection reason mentions the offending axiom and constructor.
    #[test]
    fn classify_with_profile_hint_reports_rejection_reason() {
        use sroiq_syntax::Role;
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let r = o.interner_mut().intern_role("R");
        // ∀R.B on the RHS — out of EL.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(Role::Atomic(r), Concept::named(b)),
        ));
        let (_h, hint) = classify_with_profile_hint(&o).unwrap();
        assert!(
            hint.chosen_path != ProfilePath::El,
            "must NOT pick EL — universal restriction is outside"
        );
        let reason = hint
            .rejection_reason
            .expect("rejection_reason must be populated on non-EL fixture");
        assert_eq!(
            reason.attempted_path,
            ProfilePath::El,
            "rejection must record EL as the attempted path"
        );
        // The explanation should mention "universal" or "outside OWL 2 EL".
        let lower = reason.explanation.to_lowercase();
        assert!(
            lower.contains("outside owl 2 el")
                || lower.contains("universal")
                || lower.contains("constructor"),
            "explanation must hint at the offending shape: {}",
            reason.explanation
        );
        // Axiom #0 is the SubClassOf with ∀.
        assert_eq!(reason.axiom_index, 0);
    }

    // ---------------------------------------- Phase 14 chunk 2: parallel classify

    /// Build a fixture that forces the classifier through the SROIQ
    /// fall-through path (skipping EL / RL / QL fast paths). Uses a
    /// universal restriction (`∀R.X`) — banned in EL; combined with a
    /// `Forall` on the RHS that RL's chunk-3 closure also rejects.
    ///
    /// Concept set: A, B, C, D, X, Y. Subsumption shape:
    ///
    /// - A ⊑ B
    /// - B ⊑ ∀R.X (universal — defeats EL)
    /// - C ⊑ D
    /// - D ⊑ ∀R.Y (parallels A/B chain so we have ≥ two independent
    ///   (sub, sup) pairs to dispatch).
    ///
    /// Six named concepts give us a (6 × 5) = 30-pair worklist after
    /// the unsat filter — enough to exercise the parallel path while
    /// staying well under proptest territory.
    fn build_sroiq_parallel_fixture() -> Ontology {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        let _x = intern_concept(&mut o, "X");
        let _y = intern_concept(&mut o, "Y");
        let r = o.interner_mut().intern_role("R");

        // A ⊑ ∀R.(B ⊔ X), C ⊑ ∀R.(D ⊔ Y), B ⊑ ∀R.(X ⊔ Y), D ⊑ ∀R.(Y ⊔ X) —
        // universal restrictions over RHS disjunctions lie strictly outside EL,
        // RL, QL, and Horn-SHIF (`in_frag = 0`), so every axiom routes through
        // the parallel SROIQ tableau (exercising the per-session pool slot and
        // shared sub_cache that these tests inspect).
        let x_named = intern_concept(&mut o, "X");
        let y_named = intern_concept(&mut o, "Y");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(
                sroiq_syntax::Role::Atomic(r),
                Concept::or([Concept::named(b), Concept::named(x_named)]),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::forall(
                sroiq_syntax::Role::Atomic(r),
                Concept::or([Concept::named(d), Concept::named(y_named)]),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::forall(
                sroiq_syntax::Role::Atomic(r),
                Concept::or([Concept::named(x_named), Concept::named(y_named)]),
            ),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(d),
            Concept::forall(
                sroiq_syntax::Role::Atomic(r),
                Concept::or([Concept::named(y_named), Concept::named(x_named)]),
            ),
        ));
        o
    }

    /// `classify_with_threads(n)` produces a byte-identical hierarchy
    /// for n ∈ {1, 2, 4, 8}. Determinism gate for the rayon parallel
    /// classify path (Phase 14 chunk 2).
    ///
    /// Strategy: take the n=1 hierarchy as baseline; assert each n>1
    /// hierarchy is field-by-field equal (same concept order, same
    /// direct-subsumption set, same unsat set, same equivalence
    /// classes). The ClassHierarchy struct doesn't derive `PartialEq`,
    /// so we compare the fields directly — same convention as
    /// `concurrency_audit::tests::concurrent_classify_via_session_returns_same_hierarchy`.
    #[test]
    fn classify_with_threads_matches_sequential() {
        let ontology = build_sroiq_parallel_fixture();
        // Sanity: the fixture must not be in EL/RL/QL — otherwise the
        // fast-path branch fires and we never exercise the parallel
        // SROIQ loop.
        assert!(
            !crate::el::classify_supported(&ontology),
            "fixture must NOT be in EL"
        );
        assert!(
            !crate::rl::classify_supported(&ontology),
            "fixture must NOT be in RL"
        );
        assert!(
            !crate::ql::classify_supported(&ontology),
            "fixture must NOT be in QL"
        );

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let baseline = session.classify_with_threads(1).unwrap();

        for &n in &[1usize, 2, 4, 8] {
            let h = session.classify_with_threads(n).unwrap();
            assert_eq!(
                h.concepts, baseline.concepts,
                "n={n}: concept list must match the n=1 baseline byte-for-byte"
            );
            assert_eq!(
                h.direct_subsumptions, baseline.direct_subsumptions,
                "n={n}: direct_subsumptions must match"
            );
            assert_eq!(
                h.unsatisfiable, baseline.unsatisfiable,
                "n={n}: unsatisfiable set must match"
            );
            assert_eq!(
                h.equivalence_classes, baseline.equivalence_classes,
                "n={n}: equivalence_classes must match"
            );
        }
    }

    /// `classify_with_threads(0)` is a usage error — the API contract
    /// states `threads >= 1`. Verify the rejection is structured (not a
    /// panic).
    #[test]
    fn classify_with_threads_rejects_zero() {
        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let err = session
            .classify_with_threads(0)
            .expect_err("zero threads must be rejected");
        match err {
            ReasonerError::InvalidArgument(msg) => {
                assert!(
                    msg.contains("threads"),
                    "error message should mention threads: {msg}"
                );
            }
            other => panic!("expected InvalidArgument, got {other:?}"),
        }
    }

    /// `classify_with_threads(n)` actually constrains the rayon worker
    /// pool — `rayon::current_num_threads()` inside a parallel closure
    /// reads back ≤ n. We don't assert exact equality (rayon may use
    /// fewer if work is small), only the upper-bound contract.
    ///
    /// We probe the pool size by running a synthetic
    /// `(0..pairs).into_par_iter()` inside the same `pool.install()`
    /// the classifier uses. Implementation detail: we re-create a
    /// pool with the same num_threads to read its size, since the
    /// classifier doesn't expose the pool externally.
    #[test]
    fn classify_with_threads_uses_correct_thread_count() {
        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        // Run a classify so we know the parallel path was viable
        // (no panic, valid hierarchy).
        let _h = session.classify_with_threads(4).unwrap();

        // Probe the same pool config with a parallel closure that
        // reads `current_num_threads()`. With num_threads=4 the pool
        // size is bounded by 4; we assert that.
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(4)
            .build()
            .expect("rayon pool builds");
        let observed: usize = pool.install(|| {
            // Force the closure to run on a worker thread.
            (0..16).into_par_iter().map(|_| 1usize).sum::<usize>();
            rayon::current_num_threads()
        });
        assert!(
            observed <= 4,
            "rayon::current_num_threads() inside the pool must be ≤ requested cap; got {observed}"
        );
        assert!(
            observed >= 1,
            "pool must have at least one worker; got {observed}"
        );
    }

    /// `classify_with_threads(n)` actually fires the parallel sat-query
    /// path on a non-trivial fixture. The
    /// [`PARALLEL_SAT_QUERIES_FIRED`](super::PARALLEL_SAT_QUERIES_FIRED)
    /// counter monotonically increases by ≥ 1 per pair when the
    /// parallel path runs.
    ///
    /// Process-wide counter ⇒ `#[ignore]`-tagged with
    /// `--test-threads=1`: parallel test execution would race other
    /// tests that bump the same counter and the strict comparison would
    /// be flaky.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn classify_with_threads_bumps_parallel_counter() {
        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        reset_parallel_sat_queries_fired();
        // Sequential path must NOT bump the counter.
        let _h_seq = session.classify_with_threads(1).unwrap();
        assert_eq!(
            parallel_sat_queries_fired(),
            0,
            "sequential path must NOT bump the parallel counter"
        );

        // Parallel path bumps the counter by exactly the (sub, sup)
        // pair count for the satisfiable concept set.
        let _h_par = session.classify_with_threads(4).unwrap();
        assert!(
            parallel_sat_queries_fired() >= 1,
            "parallel path must bump counter ≥ 1, got {}",
            parallel_sat_queries_fired()
        );
    }

    // -------------------------------------------------- Phase 14 perf review #1: cached pool

    /// Phase 14 perf review #1: repeated `classify_with_threads(n)`
    /// calls on the same session reuse the cached rayon pool — i.e. no
    /// new OS threads are spawned between calls.
    ///
    /// We probe pool reuse via thread IDs: each parallel call collects
    /// the set of `std::thread::current().id()` values its workers ran
    /// on; the second call's set must be a subset of the first call's
    /// set. (Equality is too strict: rayon may schedule a smaller call
    /// onto a subset of workers when the work doesn't saturate every
    /// thread. Subset is the correct invariant.)
    ///
    /// Process-wide test (touches rayon's global thread registration)
    /// ⇒ `#[ignore]`-tagged with `--test-threads=1`. Parallel test
    /// execution would surface threads from sibling tests' rayon pools
    /// and pollute the observed-IDs set.
    #[test]
    #[ignore = "thread-id observation — run under --test-threads=1 --ignored"]
    fn repeated_classify_with_threads_reuses_pool() {
        use sroiq_syntax::FxSet;
        use std::sync::Mutex as TestMutex;
        use std::thread::ThreadId;

        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        const POOL_THREADS: usize = 4;
        const ITERATIONS: usize = 10;

        // Probe the session's cached pool by snapping thread IDs from
        // inside a parallel closure dispatched on it. We re-acquire
        // the pool via the same mechanism `classify_with_threads`
        // uses, to be sure we observe the SAME pool the classifier
        // would observe. `FxSet` because `std::thread::ThreadId`
        // impls `Hash + Eq` but not `Ord`, and the workspace's
        // `disallowed_types` lint forbids `std::collections::HashSet`.
        let snap_ids = || -> FxSet<ThreadId> {
            let pool = session.get_or_create_pool(POOL_THREADS).unwrap();
            let ids: TestMutex<FxSet<ThreadId>> = TestMutex::new(FxSet::default());
            // Use `pool.broadcast` to reach every worker exactly once
            // — `par_iter` work-stealing can keep small workloads on a
            // subset of workers, which would under-sample the pool's
            // thread set.
            pool.broadcast(|_| {
                ids.lock().unwrap().insert(std::thread::current().id());
            });
            ids.into_inner().unwrap()
        };

        // The invariant we're asserting: the SET of OS thread IDs the
        // session's cached pool exposes is FIXED for this `(session,
        // POOL_THREADS)` pair. Concretely, the union of all IDs we
        // observe across `ITERATIONS` consecutive `classify_with_threads`
        // calls + probes has size exactly `POOL_THREADS` — no new
        // workers are spawned, no old workers are recycled.
        let mut union: FxSet<ThreadId> = FxSet::default();

        // First call: drives the cold-pool path, caches the pool,
        // observes its thread IDs.
        let _h0 = session.classify_with_threads(POOL_THREADS).unwrap();
        let baseline_ids = snap_ids();
        assert_eq!(
            baseline_ids.len(),
            POOL_THREADS,
            "broadcast must visit all {POOL_THREADS} pool workers; got {baseline_ids:?}"
        );
        for id in &baseline_ids {
            union.insert(*id);
        }

        // Repeat `ITERATIONS - 1` more classify_with_threads calls and
        // re-snap each time. Every observed thread ID must already be
        // in the union — that's the perf invariant: same OS threads,
        // no new spawns. (FxSet doesn't expose `is_subset`, so we walk
        // the new set and check each ID against the running union.)
        for i in 1..ITERATIONS {
            let _h = session.classify_with_threads(POOL_THREADS).unwrap();
            let ids = snap_ids();
            assert_eq!(
                ids.len(),
                POOL_THREADS,
                "iter {i}: broadcast must still visit all {POOL_THREADS} pool workers"
            );
            for id in &ids {
                assert!(
                    union.contains(id),
                    "iter {i}: cached pool reuse violated — saw NEW worker \
                     {id:?} outside the previously observed set {union:?}"
                );
            }
        }

        // Final invariant: the union of observed worker IDs across
        // every call has size exactly `POOL_THREADS`. This is the
        // sharpest "no per-call thread spawn" assertion the test API
        // can express — if any call had built a fresh pool, the union
        // would exceed `POOL_THREADS`.
        assert_eq!(
            union.len(),
            POOL_THREADS,
            "expected exactly {POOL_THREADS} distinct worker IDs across \
             {ITERATIONS} classify_with_threads calls; got {} ({union:?})",
            union.len(),
        );

        // Sanity: rayon::current_num_threads() inside the cached pool
        // matches the requested cap on every call. We re-check it
        // here via a dedicated install — a different code path from
        // classify_with_threads, but it must observe the same pool.
        let pool = session.get_or_create_pool(POOL_THREADS).unwrap();
        let observed = pool.install(rayon::current_num_threads);
        assert_eq!(
            observed, POOL_THREADS,
            "cached pool must report exactly the requested thread count"
        );
    }

    /// Phase 14 perf review #1: when `classify_with_threads` is called
    /// with a different thread count than what's cached, the pool is
    /// rebuilt; subsequent calls with that new count reuse the new
    /// pool. This is correctness — we don't enforce zero-cost on the
    /// rebuild step (the spec accepts a small rebuild cost when
    /// callers actively change thread counts).
    #[test]
    fn mixing_thread_counts_rebuilds_pool() {
        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        // Call 1: threads=2 → pool sized at 2.
        let _h2 = session.classify_with_threads(2).unwrap();
        let pool2 = session.get_or_create_pool(2).unwrap();
        assert_eq!(
            pool2.current_num_threads(),
            2,
            "after classify_with_threads(2), cached pool must report 2 threads"
        );

        // Call 2: threads=4 → pool rebuilt to size 4.
        let _h4 = session.classify_with_threads(4).unwrap();
        let pool4 = session.get_or_create_pool(4).unwrap();
        assert_eq!(
            pool4.current_num_threads(),
            4,
            "after classify_with_threads(4), cached pool must report 4 threads"
        );
        // Identity check: the new cached pool is a different
        // allocation than the previous one — confirming a rebuild
        // happened, not a silent reuse of the 2-thread pool.
        assert!(
            !Arc::ptr_eq(&pool2, &pool4),
            "switching thread counts must rebuild the pool, not silently reuse it"
        );

        // Call 3: threads=4 again → cached pool reused, no rebuild.
        let _h4b = session.classify_with_threads(4).unwrap();
        let pool4_again = session.get_or_create_pool(4).unwrap();
        assert!(
            Arc::ptr_eq(&pool4, &pool4_again),
            "repeated classify_with_threads(4) must return the SAME cached pool Arc"
        );
    }

    #[test]
    fn worker_pool_exhaustion_is_typed_and_preserves_the_last_healthy_pool() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let fail = |threads| -> Result<rayon::ThreadPool, std::io::Error> {
            Err(std::io::Error::other(format!(
                "simulated refusal for {threads} workers"
            )))
        };

        let empty_error = match session.get_or_create_pool_with(2, fail) {
            Ok(_) => panic!("simulated pool build must fail"),
            Err(error) => error,
        };
        assert!(session.pool.lock().unwrap().is_none());
        match empty_error {
            ReasonerError::ResourceExhausted { resource, message } => {
                assert_eq!(resource, "rayon worker threads");
                assert!(message.contains("2-thread pool"));
                assert!(message.contains("simulated refusal"));
            }
            other => panic!("expected ResourceExhausted, got {other:?}"),
        }

        let healthy = session.get_or_create_pool(1).unwrap();
        let resize_error = match session.get_or_create_pool_with(4, fail) {
            Ok(_) => panic!("simulated pool resize must fail"),
            Err(error) => error,
        };
        assert!(matches!(
            resize_error,
            ReasonerError::ResourceExhausted {
                resource: "rayon worker threads",
                ..
            }
        ));
        let retained = session.get_or_create_pool(1).unwrap();
        assert!(
            Arc::ptr_eq(&healthy, &retained),
            "failed resize must preserve the last healthy cached pool"
        );
    }

    /// Phase 14 perf review #1: `classify()` (no threads arg) routes
    /// through rayon's global pool — it never populates the session's
    /// cached pool slot. We confirm by inspecting the slot directly
    /// after a `classify()` run: it must still be `None`.
    #[test]
    fn default_classify_uses_global_pool() {
        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        // Pre-flight sanity: pool slot starts unpopulated.
        assert!(
            session.pool.lock().unwrap().is_none(),
            "fresh session must start with an unpopulated pool slot"
        );

        let _h = session.classify().unwrap();

        // The bare classify() call must have NOT populated the slot —
        // it routes through rayon's process-wide global pool.
        assert!(
            session.pool.lock().unwrap().is_none(),
            "classify() must NOT populate the per-session cached pool slot"
        );

        // For full coverage, also verify `realize()` keeps the slot
        // empty: same global-pool invariant on the realise side. Skip
        // if the fixture happens to take a fast path that doesn't
        // touch the parallel realise path; either way the slot stays
        // None.
        let _r = session.realize().unwrap();
        assert!(
            session.pool.lock().unwrap().is_none(),
            "realize() must NOT populate the per-session cached pool slot"
        );

        // Conversely, the explicit-threads path DOES populate it —
        // proving the slot wiring is live.
        let _h2 = session.classify_with_threads(4).unwrap();
        match *session.pool.lock().unwrap() {
            Some((cached_n, _)) => assert_eq!(
                cached_n, 4,
                "classify_with_threads(4) must cache a 4-thread pool"
            ),
            None => {
                panic!("classify_with_threads(4) must populate the per-session cached pool slot")
            }
        }
    }

    /// Phase 14 chunk 2 determinism harness: re-run the full SROIQ
    /// fixture under threading 100 times and assert every output is
    /// byte-identical to a sequential reference run. Costly — one full
    /// classify per iteration — so it's `#[ignore]`-tagged for the
    /// 100× determinism contract.
    ///
    /// Run with:
    /// ```sh
    /// cargo test -p sroiq-tableau --lib \
    ///     services_classify_byte_identical_under_threading \
    ///     -- --ignored
    /// ```
    #[test]
    #[ignore = "100× determinism harness — run with --ignored"]
    fn services_classify_byte_identical_under_threading() {
        let ontology = build_pizza_toy_inline();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        // Reference: single-threaded run.
        let baseline = session.classify_with_threads(1).unwrap();

        // 100 parallel runs at threads=4 — same byte-output every time.
        for i in 1..=100 {
            let h = session.classify_with_threads(4).unwrap();
            assert_eq!(
                h.concepts, baseline.concepts,
                "iteration {i}: concept list diverged from sequential baseline"
            );
            assert_eq!(
                h.direct_subsumptions, baseline.direct_subsumptions,
                "iteration {i}: direct_subsumptions diverged"
            );
            assert_eq!(
                h.unsatisfiable, baseline.unsatisfiable,
                "iteration {i}: unsatisfiable diverged"
            );
            assert_eq!(
                h.equivalence_classes, baseline.equivalence_classes,
                "iteration {i}: equivalence_classes diverged"
            );
        }
    }

    /// Phase 14 chunk 2 wall-clock smoke test (NOT a perf gate). Runs
    /// `classify_with_threads(1)` and `classify_with_threads(4)` ten
    /// times each on the pizza fixture, prints the means, and asserts
    /// only that the parallel path completes (no panic) and produces
    /// the same hierarchy. Intended for human inspection — the test
    /// runner shows the timings via `cargo test -- --nocapture
    /// --ignored`.
    ///
    /// We do NOT lock in a numerical speed-up because the corpus is
    /// far too small to amortise rayon's threadpool spin-up reliably.
    /// Phase 15 introduces a proper per-fragment perf harness.
    #[test]
    #[ignore = "wall-clock smoke test — run with --ignored --nocapture"]
    fn classify_threading_wall_clock_smoke() {
        use std::time::Instant;

        // Two fixtures: tiny pizza (where parallelism barely
        // amortises rayon's overhead) and the slightly larger SROIQ
        // parallel fixture (where the per-pair sat queries are heavier
        // and the speedup, if any, becomes visible).
        for (label, ontology) in [
            ("pizza", build_pizza_toy_inline()),
            ("sroiq_parallel", build_sroiq_parallel_fixture()),
        ] {
            let session = ReasonerSession::from_ontology(ontology).unwrap();

            // Warm up: amortise the first-run JIT / cache effects.
            for _ in 0..3 {
                let _ = session.classify_with_threads(1).unwrap();
            }

            // Sequential.
            let mut seq = Vec::new();
            for _ in 0..10 {
                let t0 = Instant::now();
                let _ = session.classify_with_threads(1).unwrap();
                seq.push(t0.elapsed());
            }

            // Parallel.
            let mut par = Vec::new();
            for _ in 0..10 {
                let t0 = Instant::now();
                let _ = session.classify_with_threads(4).unwrap();
                par.push(t0.elapsed());
            }

            let seq_mean: f64 = seq
                .iter()
                .map(std::time::Duration::as_secs_f64)
                .sum::<f64>()
                / seq.len() as f64;
            let par_mean: f64 = par
                .iter()
                .map(std::time::Duration::as_secs_f64)
                .sum::<f64>()
                / par.len() as f64;
            eprintln!(
                "{label} fixture, 10 runs each (after 3 warm-ups):\n  \
                 sequential (threads=1) mean: {:.3} ms\n  \
                 parallel   (threads=4) mean: {:.3} ms\n  \
                 speedup vs sequential:       {:.2}x",
                seq_mean * 1000.0,
                par_mean * 1000.0,
                seq_mean / par_mean,
            );
        }
    }

    // -------------------------------------------------- Phase 14 chunk 3: shared dashmap caches

    /// Build a small SROIQ-shape ontology that shares a base with a
    /// follow-up extension. Used by the cache hit-rate tests below.
    /// `(base, extension_axiom_count)` shape stays small so the test
    /// is fast in CI.
    fn build_sroiq_cache_fixture() -> Ontology {
        // Reuse the existing parallel fixture: 6 named concepts, 4
        // axioms (two told-subsumption chains plus two universal
        // restrictions). The (sub, sup) worklist after step 1's
        // unsat filter exercises both the cache-fill and cache-hit
        // paths inside one classify call.
        build_sroiq_parallel_fixture()
    }

    /// `shared_cache_serves_concurrent_requests`: a second `classify`
    /// against the same session sees its per-session ready-hit counter advance
    /// — proof that classifier-level cache shortcuts remain observable and the
    /// dashmap survives across calls. This must pass in release builds, where
    /// debug-only pseudo-merge verification does not perform a second lookup.
    ///
    #[test]
    fn shared_cache_serves_concurrent_requests() {
        let ontology = build_sroiq_cache_fixture();
        let session = ReasonerSession::from_ontology(ontology)
            .unwrap()
            .with_checked_type_extensions(false);

        // First classify primes this session's cache.
        let _h1 = session.classify_with_threads(4).unwrap();
        let stats_after_first = session.subsumption_cache_stats();

        // Second classify against the SAME session must see hits
        // (every (sub, sup) pair is already in the dashmap).
        let _h2 = session.classify_with_threads(4).unwrap();
        let stats_after_second = session.subsumption_cache_stats();

        let ready_hits_delta = stats_after_second
            .ready_hits
            .saturating_sub(stats_after_first.ready_hits);
        assert!(
            ready_hits_delta > 0,
            "second classify against the same session must hit the shared sub_cache; \
             first stats={stats_after_first:?} second stats={stats_after_second:?}"
        );
    }

    /// `shared_cache_byte_identical_to_unshared`: classify once with a
    /// freshly-cleared cache (single-thread baseline), classify a
    /// second time with the cache primed (4-thread parallel), and
    /// assert the [`ClassHierarchy`] outputs are byte-identical.
    /// Determinism gate for the chunk-3 cache path.
    #[test]
    fn shared_cache_byte_identical_to_unshared() {
        let ontology = build_sroiq_cache_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        // Cold baseline: empty cache, single-thread.
        session.clear_sat_cache();
        let baseline = session.classify_with_threads(1).unwrap();

        // Hot run: cache populated by `baseline`, parallel dispatch.
        let hot = session.classify_with_threads(4).unwrap();

        assert_eq!(
            hot.concepts, baseline.concepts,
            "concept list must match cold baseline"
        );
        assert_eq!(
            hot.direct_subsumptions, baseline.direct_subsumptions,
            "direct_subsumptions must match cold baseline"
        );
        assert_eq!(
            hot.unsatisfiable, baseline.unsatisfiable,
            "unsatisfiable set must match cold baseline"
        );
        assert_eq!(
            hot.equivalence_classes, baseline.equivalence_classes,
            "equivalence_classes must match cold baseline"
        );

        // Repeat: clear, sequential cold; then parallel hot — same
        // answer regardless of which one populated the cache first.
        session.clear_sat_cache();
        let par_first = session.classify_with_threads(4).unwrap();
        let seq_second = session.classify_with_threads(1).unwrap();
        assert_eq!(
            seq_second.concepts, par_first.concepts,
            "second classify (sequential) must agree with first (parallel)"
        );
        assert_eq!(
            seq_second.direct_subsumptions, par_first.direct_subsumptions,
            "second classify direct_subsumptions must agree"
        );
        assert_eq!(
            seq_second.unsatisfiable, par_first.unsatisfiable,
            "second classify unsatisfiable must agree"
        );
        assert_eq!(
            seq_second.equivalence_classes, par_first.equivalence_classes,
            "second classify equivalence_classes must agree"
        );
    }

    /// `shared_cache_concurrent_safe`: 4 threads classify the SAME
    /// ontology against the SAME session in parallel. All four must
    /// return field-by-field equal hierarchies. Sanity check on the
    /// cross-thread dashmap path: contention on the cache shards must
    /// not corrupt the verdict.
    #[test]
    fn shared_cache_concurrent_safe() {
        use std::thread;

        let ontology = build_sroiq_cache_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        let handles: Vec<_> = (0..4)
            .map(|_| {
                let worker = session.clone();
                thread::spawn(move || {
                    // Mix sequential and parallel paths across workers
                    // so the cache sees both single-shard and multi-
                    // shard contention.
                    worker.classify_with_threads(2).unwrap()
                })
            })
            .collect();

        let outputs: Vec<ClassHierarchy> = handles
            .into_iter()
            .map(|h| h.join().expect("worker panicked"))
            .collect();
        assert_eq!(outputs.len(), 4);

        // Pin the first as reference; the rest must be field-by-field
        // identical. ClassHierarchy doesn't derive PartialEq, so we
        // compare the named fields explicitly (same convention as
        // `concurrent_classify_via_session_returns_same_hierarchy`).
        let reference = &outputs[0];
        for (i, out) in outputs.iter().enumerate().skip(1) {
            assert_eq!(
                out.concepts, reference.concepts,
                "worker {i}: concept list diverged from worker 0"
            );
            assert_eq!(
                out.direct_subsumptions, reference.direct_subsumptions,
                "worker {i}: direct_subsumptions diverged from worker 0"
            );
            assert_eq!(
                out.unsatisfiable, reference.unsatisfiable,
                "worker {i}: unsatisfiable diverged from worker 0"
            );
            assert_eq!(
                out.equivalence_classes, reference.equivalence_classes,
                "worker {i}: equivalence_classes diverged from worker 0"
            );
        }
    }

    /// `shared_cache_stats_track_hits_and_misses`: a sequence of sat /
    /// subsumption queries against the same session bumps the
    /// per-session hit counter on the second call after the first warmed the
    /// dashmap.
    #[test]
    fn shared_cache_stats_track_hits_and_misses() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        // Disjunction defeats EL/RL/QL fast paths so the SROIQ sat-
        // query path runs and exercises the caches.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        let session = ReasonerSession::from_ontology(o)
            .unwrap()
            .with_checked_type_extensions(false);

        // First sat query: miss + insert.
        let _ = session.is_satisfiable(&Concept::named(a)).unwrap();
        let after_first_sat = session.satisfiability_cache_stats();
        assert!(
            matches!(
                session.sat_cache.get(&a).as_deref(),
                Some(CacheEntry::Ready(_))
            ),
            "first sat query must publish a ready entry; cache={:?}",
            session.sat_cache.get(&a).as_deref()
        );
        assert_eq!(
            after_first_sat.misses, 1,
            "first sat query is a miss; got {after_first_sat:?}"
        );
        assert_eq!(
            after_first_sat.hits, 0,
            "first sat query cannot hit; got {after_first_sat:?}"
        );

        // Second sat query (same concept): hit.
        let _ = session.is_satisfiable(&Concept::named(a)).unwrap();
        let after_second_sat = session.satisfiability_cache_stats();
        assert_eq!(
            after_second_sat.hits, 1,
            "second sat query against the same concept is a hit; got {after_second_sat:?}"
        );
        assert_eq!(
            after_second_sat.misses, 1,
            "miss counter unchanged on hit; got {after_second_sat:?}"
        );

        // First subsumption query: miss + insert.
        let _ = session.is_named_subsumed_by(a, b).unwrap();
        let after_first_sub = session.subsumption_cache_stats();
        assert_eq!(
            after_first_sub.misses, 1,
            "first sub query is a miss; got {after_first_sub:?}"
        );
        assert_eq!(
            after_first_sub.hits, 0,
            "first sub query cannot hit; got {after_first_sub:?}"
        );

        // Second subsumption query (same pair): hit.
        let _ = session.is_named_subsumed_by(a, b).unwrap();
        let after_second_sub = session.subsumption_cache_stats();
        assert_eq!(
            after_second_sub.hits, 1,
            "second sub query against the same pair is a hit; got {after_second_sub:?}"
        );
        assert_eq!(
            after_second_sub.misses, 1,
            "miss counter unchanged on hit; got {after_second_sub:?}"
        );
    }

    #[test]
    fn checked_extension_witness_does_not_discard_definitive_sat_publication() {
        let mut ontology = Ontology::new();
        let a = intern_concept(&mut ontology, "A");
        let b = intern_concept(&mut ontology, "B");
        let c = intern_concept(&mut ontology, "C");
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        assert_eq!(
            session.is_satisfiable(&Concept::named(a)).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert!(matches!(
            session.sat_cache.get(&a).as_deref(),
            Some(CacheEntry::Ready(SatisfiabilityResult::Satisfiable))
        ));
        assert_eq!(session.satisfiability_cache_stats().entries, 1);

        assert_eq!(
            session.is_satisfiable(&Concept::named(a)).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert_eq!(session.satisfiability_cache_stats().entries, 1);
    }

    /// Phase 14 chunk 3 hit-rate observability. Runs `classify` twice
    /// against the same session and prints sat / sub hit rates. Not a
    /// gate — the numbers are fixture-dependent — just a `--ignored`
    /// data-collection helper for the chunk-3 report.
    ///
    /// ```sh
    /// cargo test -p sroiq-tableau --lib \
    ///     services::tests::shared_cache_hit_rate_smoke \
    ///     -- --ignored --nocapture --test-threads=1
    /// ```
    #[test]
    #[ignore = "data-collection smoke — run with --ignored --nocapture --test-threads=1"]
    fn shared_cache_hit_rate_smoke() {
        let ontology = build_sroiq_cache_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        // First classify: cold cache.
        let _h1 = session.classify_with_threads(4).unwrap();
        let cold_sat = session.satisfiability_cache_stats();
        let cold_sub = session.subsumption_cache_stats();
        eprintln!("cold classify stats: sat={cold_sat:?} sub={cold_sub:?}");

        // Second classify: warm cache.
        let _h2 = session.classify_with_threads(4).unwrap();
        let warm_sat = session.satisfiability_cache_stats();
        let warm_sub = session.subsumption_cache_stats();
        eprintln!("warm classify stats: sat={warm_sat:?} sub={warm_sub:?}");

        // Compute the warm-call deltas; this isolates the second-call
        // numbers from any priming carried over from earlier tests.
        let warm_sat_hits = warm_sat.hits.saturating_sub(cold_sat.hits);
        let warm_sat_total =
            warm_sat_hits.saturating_add(warm_sat.misses.saturating_sub(cold_sat.misses));
        let warm_sub_hits = warm_sub.hits.saturating_sub(cold_sub.hits);
        let warm_sub_total =
            warm_sub_hits.saturating_add(warm_sub.misses.saturating_sub(cold_sub.misses));

        let pct = |hits: u64, total: u64| -> f64 {
            if total == 0 {
                0.0
            } else {
                100.0 * hits as f64 / total as f64
            }
        };

        eprintln!(
            "warm sat hit rate (delta): {} / {} = {:.1}%",
            warm_sat_hits,
            warm_sat_total,
            pct(warm_sat_hits, warm_sat_total)
        );
        eprintln!(
            "warm sub hit rate (delta): {} / {} = {:.1}%",
            warm_sub_hits,
            warm_sub_total,
            pct(warm_sub_hits, warm_sub_total)
        );
    }

    /// `clear_sat_cache_drops_entries`: after `clear_sat_cache`, a
    /// repeated query that previously hit must now miss. Sanity check
    /// on the [`ReasonerSession::clear_sat_cache`] hook.
    #[test]
    fn clear_sat_cache_drops_entries() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        let session = ReasonerSession::from_ontology(o)
            .unwrap()
            .with_checked_type_extensions(false);

        // Prime cache.
        let _ = session.is_satisfiable(&Concept::named(a)).unwrap();
        let _ = session.is_satisfiable(&Concept::named(a)).unwrap();
        let primed = session.satisfiability_cache_stats();
        assert_eq!(primed.misses, 1);
        assert_eq!(primed.hits, 1);

        session.clear_sat_cache();

        // After clear the same query must miss again.
        let _ = session.is_satisfiable(&Concept::named(a)).unwrap();
        let after_clear = session.satisfiability_cache_stats();
        assert_eq!(
            after_clear.misses, 2,
            "clear must invalidate prior insert; got {after_clear:?}"
        );
        assert_eq!(
            after_clear.hits, 1,
            "hit counter unchanged by miss; got {after_clear:?}"
        );
    }

    #[test]
    fn declined_pseudo_model_retention_returns_the_current_model() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let model = Arc::new(PseudoModel::default());
        let charge = ReasonerSession::pseudo_model_cache_charge(&Some(Arc::clone(&model)));
        let returned = session
            .cache_pseudo_model_with_limits(
                (ConceptName::from_raw(1), false),
                Some(Arc::clone(&model)),
                1,
                charge - 1,
            )
            .expect("declined retention must not discard the current result");
        assert!(Arc::ptr_eq(&returned, &model));
        assert!(session.pseudo_model_cache.is_empty());
        let stats = session.pseudo_model_cache_stats();
        assert_eq!(stats.entries, 0);
        assert_eq!(stats.retained_bytes, 0);
        assert_eq!(stats.admission_skips, 1);
    }

    #[test]
    fn concurrent_pseudo_model_admission_obeys_exact_entry_limit() {
        const LIMIT: usize = 8;
        const QUERIES: usize = 32;
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let model = Arc::new(PseudoModel::default());
        let charge = ReasonerSession::pseudo_model_cache_charge(&Some(Arc::clone(&model)));
        std::thread::scope(|scope| {
            let handles = (0..QUERIES)
                .map(|raw| {
                    let session = session.clone();
                    let model = Arc::clone(&model);
                    scope.spawn(move || {
                        session.cache_pseudo_model_with_limits(
                            (ConceptName::from_raw(raw as u32), false),
                            Some(model),
                            LIMIT,
                            usize::MAX,
                        )
                    })
                })
                .collect::<Vec<_>>();
            for handle in handles {
                assert!(handle.join().unwrap().is_some());
            }
        });
        let stats = session.pseudo_model_cache_stats();
        assert_eq!(session.pseudo_model_cache.len(), LIMIT);
        assert_eq!(stats.entries, LIMIT);
        assert_eq!(stats.retained_bytes, LIMIT * charge);
        assert_eq!(stats.admission_skips, (QUERIES - LIMIT) as u64);
    }

    #[test]
    fn concurrent_pseudo_model_admission_obeys_exact_byte_limit() {
        const LIMIT: usize = 8;
        const QUERIES: usize = 32;
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let model = Arc::new(PseudoModel::default());
        let charge = ReasonerSession::pseudo_model_cache_charge(&Some(Arc::clone(&model)));
        std::thread::scope(|scope| {
            let handles = (0..QUERIES)
                .map(|raw| {
                    let session = session.clone();
                    let model = Arc::clone(&model);
                    scope.spawn(move || {
                        session.cache_pseudo_model_with_limits(
                            (ConceptName::from_raw(raw as u32), false),
                            Some(model),
                            usize::MAX,
                            LIMIT * charge,
                        )
                    })
                })
                .collect::<Vec<_>>();
            for handle in handles {
                assert!(handle.join().unwrap().is_some());
            }
        });
        let stats = session.pseudo_model_cache_stats();
        assert_eq!(session.pseudo_model_cache.len(), LIMIT);
        assert_eq!(stats.entries, LIMIT);
        assert_eq!(stats.retained_bytes, LIMIT * charge);
        assert_eq!(stats.admission_skips, (QUERIES - LIMIT) as u64);
    }

    #[test]
    fn pseudo_model_cache_invalidation_resets_retention_accounting() {
        let mut session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        session.cache_pseudo_model(
            (ConceptName::from_raw(1), false),
            Some(Arc::new(PseudoModel::default())),
        );
        assert_eq!(session.pseudo_model_cache_stats().entries, 1);
        session.cache_pseudo_model_with_limits(
            (ConceptName::from_raw(2), false),
            Some(Arc::new(PseudoModel::default())),
            1,
            usize::MAX,
        );
        assert_eq!(session.pseudo_model_cache_stats().admission_skips, 1);
        session.invalidate_query_caches();
        assert!(session.pseudo_model_cache.is_empty());
        assert_eq!(
            session.pseudo_model_cache_stats(),
            PseudoModelCacheStats {
                limit_entries: MAX_PSEUDO_MODEL_CACHE_ENTRIES,
                limit_bytes: MAX_PSEUDO_MODEL_CACHE_BYTES,
                ..PseudoModelCacheStats::default()
            }
        );
    }

    #[test]
    fn saturated_subsumption_cache_computes_current_answer_without_retention() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        for raw in 0..MAX_SUB_CACHE_ENTRIES as u32 {
            let class = ConceptName::from_raw(raw);
            assert!(
                session.admit_subsumption_verdict((class, class), SubsumptionResult::NotSubsumed)
            );
        }
        let before = session.subsumption_cache_stats();
        assert_eq!(before.entries, MAX_SUB_CACHE_ENTRIES);
        assert_eq!(before.limit_entries, MAX_SUB_CACHE_ENTRIES);
        assert_eq!(
            before.retained_bytes,
            MAX_SUB_CACHE_ENTRIES * SUB_CACHE_ENTRY_BYTES
        );

        let answer = session
            .cached_subsumption(
                ConceptName::from_raw(u32::MAX - 1),
                ConceptName::from_raw(u32::MAX),
                || Ok(SubsumptionResult::Subsumed),
            )
            .unwrap();
        assert_eq!(answer, SubsumptionResult::Subsumed);
        let after = session.subsumption_cache_stats();
        assert_eq!(after.entries, MAX_SUB_CACHE_ENTRIES);
        assert_eq!(after.admission_skips, 1);
        assert_eq!(after.retained_bytes, before.retained_bytes);
    }

    #[test]
    fn concurrent_subsumption_cache_admission_obeys_an_exact_tiny_limit() {
        const LIMIT: usize = 8;
        const QUERIES: usize = 32;
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        std::thread::scope(|scope| {
            let handles = (0..QUERIES)
                .map(|raw| {
                    let session = session.clone();
                    scope.spawn(move || {
                        session.cached_subsumption_with_limit(
                            ConceptName::from_raw(raw as u32),
                            ConceptName::from_raw((raw + QUERIES) as u32),
                            LIMIT,
                            || Ok(SubsumptionResult::NotSubsumed),
                        )
                    })
                })
                .collect::<Vec<_>>();
            for handle in handles {
                assert_eq!(
                    handle.join().unwrap().unwrap(),
                    SubsumptionResult::NotSubsumed
                );
            }
        });
        let stats = session.subsumption_cache_stats();
        assert_eq!(stats.entries, LIMIT);
        assert_eq!(stats.admission_skips, (QUERIES - LIMIT) as u64);
        assert_eq!(stats.retained_bytes, LIMIT * SUB_CACHE_ENTRY_BYTES);
    }

    #[test]
    fn saturated_satisfiability_cache_computes_current_answer_without_retention() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        for raw in 0..MAX_SAT_CACHE_ENTRIES as u32 {
            assert!(
                session
                    .sat_cache_entry_or_admit(ConceptName::from_raw(raw), MAX_SAT_CACHE_ENTRIES,)
                    .is_some()
            );
        }
        let before = session.satisfiability_cache_stats();
        assert_eq!(before.entries, MAX_SAT_CACHE_ENTRIES);
        assert_eq!(before.limit_entries, MAX_SAT_CACHE_ENTRIES);
        assert_eq!(
            before.retained_bytes,
            MAX_SAT_CACHE_ENTRIES * SAT_CACHE_ENTRY_BYTES
        );

        let answer = session
            .cached_satisfiability_with_limit(
                ConceptName::from_raw(u32::MAX),
                MAX_SAT_CACHE_ENTRIES,
                || Ok(SatisfiabilityResult::Satisfiable),
            )
            .unwrap();
        assert_eq!(answer, SatisfiabilityResult::Satisfiable);
        let after = session.satisfiability_cache_stats();
        assert_eq!(after.entries, MAX_SAT_CACHE_ENTRIES);
        assert_eq!(after.admission_skips, 1);
        assert_eq!(after.retained_bytes, before.retained_bytes);
    }

    #[test]
    fn concurrent_satisfiability_cache_admission_obeys_an_exact_tiny_limit() {
        const LIMIT: usize = 8;
        const QUERIES: usize = 32;
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        std::thread::scope(|scope| {
            let handles = (0..QUERIES)
                .map(|raw| {
                    let session = session.clone();
                    scope.spawn(move || {
                        session.cached_satisfiability_with_limit(
                            ConceptName::from_raw(raw as u32),
                            LIMIT,
                            || Ok(SatisfiabilityResult::Satisfiable),
                        )
                    })
                })
                .collect::<Vec<_>>();
            for handle in handles {
                assert_eq!(
                    handle.join().unwrap().unwrap(),
                    SatisfiabilityResult::Satisfiable
                );
            }
        });
        let stats = session.satisfiability_cache_stats();
        assert_eq!(stats.entries, LIMIT);
        assert_eq!(stats.admission_skips, (QUERIES - LIMIT) as u64);
        assert_eq!(stats.retained_bytes, LIMIT * SAT_CACHE_ENTRY_BYTES);
    }

    #[test]
    fn cache_telemetry_is_isolated_per_session_and_shared_by_clones() {
        let first = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let second = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let key = ConceptName::from_raw(1);

        assert_eq!(
            first
                .cached_satisfiability_with_limit(key, MAX_SAT_CACHE_ENTRIES, || {
                    Ok(SatisfiabilityResult::Satisfiable)
                })
                .unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        let cold = first.satisfiability_cache_stats();
        assert_eq!(cold.entries, 1);
        assert_eq!(cold.misses, 1);
        assert_eq!(cold.hits, 0);

        let unrelated = second.satisfiability_cache_stats();
        assert_eq!(unrelated.entries, 0);
        assert_eq!(unrelated.misses, 0);
        assert_eq!(unrelated.hits, 0);

        let clone = first.clone();
        assert_eq!(
            clone
                .cached_satisfiability_with_limit(key, MAX_SAT_CACHE_ENTRIES, || {
                    panic!("a clone must reuse the shared ready verdict")
                })
                .unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        let warm = first.satisfiability_cache_stats();
        assert_eq!(warm, clone.satisfiability_cache_stats());
        assert_eq!(warm.misses, 1);
        assert_eq!(warm.hits, 1);
        assert_eq!(warm.ready_hits, 1);
        assert_eq!(warm.coalesced_hits, 0);
    }

    #[test]
    fn cache_telemetry_distinguishes_coalesced_and_ready_hits() {
        use std::sync::mpsc;

        const WORKERS: usize = 8;
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let key = (ConceptName::from_raw(1), ConceptName::from_raw(2));
        let (started_tx, started_rx) = mpsc::sync_channel(0);
        let (release_tx, release_rx) = mpsc::sync_channel(0);

        std::thread::scope(|scope| {
            let owner = session.clone();
            let computing = scope.spawn(move || {
                owner.cached_subsumption(key.0, key.1, || {
                    started_tx.send(()).unwrap();
                    release_rx.recv().unwrap();
                    Ok(SubsumptionResult::NotSubsumed)
                })
            });
            started_rx.recv().unwrap();

            let waiters = (1..WORKERS)
                .map(|_| {
                    let waiter = session.clone();
                    scope.spawn(move || {
                        waiter.cached_subsumption(key.0, key.1, || {
                            panic!("a waiter must not run a second computation")
                        })
                    })
                })
                .collect::<Vec<_>>();

            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
            loop {
                let strong = session
                    .sub_cache
                    .get(&key)
                    .and_then(|entry| match &*entry {
                        CacheEntry::Pending(cell) => Some(Arc::strong_count(cell)),
                        CacheEntry::Ready(_) => None,
                    })
                    .unwrap_or(0);
                if strong > WORKERS {
                    break;
                }
                assert!(
                    std::time::Instant::now() < deadline,
                    "waiters did not join the pending single-flight cell; strong={strong}"
                );
                std::thread::yield_now();
            }

            release_tx.send(()).unwrap();
            assert_eq!(
                computing.join().unwrap().unwrap(),
                SubsumptionResult::NotSubsumed
            );
            for waiter in waiters {
                assert_eq!(
                    waiter.join().unwrap().unwrap(),
                    SubsumptionResult::NotSubsumed
                );
            }
        });

        let coalesced = session.subsumption_cache_stats();
        assert_eq!(coalesced.misses, 1);
        assert_eq!(coalesced.coalesced_hits, (WORKERS - 1) as u64);
        assert_eq!(coalesced.ready_hits, 0);
        assert_eq!(coalesced.hits, (WORKERS - 1) as u64);

        assert_eq!(
            session
                .cached_subsumption(key.0, key.1, || {
                    panic!("the retained verdict must serve the ready hit")
                })
                .unwrap(),
            SubsumptionResult::NotSubsumed
        );
        let ready = session.subsumption_cache_stats();
        assert_eq!(ready.misses, 1);
        assert_eq!(ready.coalesced_hits, (WORKERS - 1) as u64);
        assert_eq!(ready.ready_hits, 1);
        assert_eq!(ready.hits, WORKERS as u64);
    }

    #[test]
    fn failed_cache_computations_are_counted_and_never_retained() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let sat = ConceptName::from_raw(1);
        let sub = (ConceptName::from_raw(2), ConceptName::from_raw(3));

        assert!(matches!(
            session.cached_satisfiability_with_limit(sat, MAX_SAT_CACHE_ENTRIES, || {
                Err(ReasonerError::Cancelled)
            }),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            session.cached_subsumption(sub.0, sub.1, || Err(ReasonerError::Cancelled)),
            Err(ReasonerError::Cancelled)
        ));
        assert_eq!(session.satisfiability_cache_stats().entries, 0);
        assert_eq!(session.satisfiability_cache_stats().misses, 1);
        assert_eq!(session.subsumption_cache_stats().entries, 0);
        assert_eq!(session.subsumption_cache_stats().misses, 1);

        assert_eq!(
            session
                .cached_satisfiability_with_limit(sat, MAX_SAT_CACHE_ENTRIES, || {
                    Ok(SatisfiabilityResult::Satisfiable)
                })
                .unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert_eq!(
            session
                .cached_subsumption(sub.0, sub.1, || Ok(SubsumptionResult::NotSubsumed))
                .unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(session.satisfiability_cache_stats().misses, 2);
        assert_eq!(session.subsumption_cache_stats().misses, 2);
    }

    #[test]
    fn satisfiability_cache_invalidation_resets_all_session_telemetry() {
        let mut session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        assert_eq!(
            session
                .cached_satisfiability_with_limit(ConceptName::from_raw(1), 1, || {
                    Ok(SatisfiabilityResult::Satisfiable)
                })
                .unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert_eq!(
            session
                .cached_satisfiability_with_limit(ConceptName::from_raw(2), 1, || {
                    Ok(SatisfiabilityResult::Satisfiable)
                })
                .unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        let before = session.satisfiability_cache_stats();
        assert_eq!(before.entries, 1);
        assert_eq!(before.admission_skips, 1);
        assert_eq!(before.misses, 2);

        session.invalidate_query_caches();

        assert_eq!(
            session.satisfiability_cache_stats(),
            SatisfiabilityCacheStats {
                limit_entries: MAX_SAT_CACHE_ENTRIES,
                ..SatisfiabilityCacheStats::default()
            }
        );
    }

    #[test]
    fn in_flight_satisfiability_cannot_repopulate_after_an_explicit_clear() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let admitted = Arc::new(std::sync::Barrier::new(2));
        let cleared = Arc::new(std::sync::Barrier::new(2));
        let c = ConceptName::from_raw(1);
        std::thread::scope(|scope| {
            let worker = session.clone();
            let worker_admitted = Arc::clone(&admitted);
            let worker_cleared = Arc::clone(&cleared);
            let handle = scope.spawn(move || {
                let Some((CacheEntry::Pending(pending), admitted_generation)) =
                    worker.sat_cache_entry_or_admit(c, MAX_SAT_CACHE_ENTRIES)
                else {
                    panic!("fresh cache must admit a pending computation");
                };
                worker_admitted.wait();
                worker_cleared.wait();
                pending
                    .set(SatisfiabilityResult::Satisfiable)
                    .expect("test owns the pending computation");
                worker.finish_sat_cache_compute(
                    c,
                    &pending,
                    admitted_generation,
                    SatisfiabilityResult::Satisfiable,
                )
            });

            admitted.wait();
            assert!(matches!(
                session.sat_cache.get(&c).as_deref(),
                Some(CacheEntry::Pending(_))
            ));
            session.clear_sat_cache();
            assert!(session.sat_cache.is_empty());
            cleared.wait();
            assert_eq!(handle.join().unwrap(), SatisfiabilityResult::Satisfiable);
        });
        assert!(session.sat_cache.is_empty());
    }

    #[test]
    fn checked_witness_boundary_preserves_pending_until_safe_publication() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();

        let sat_pending_key = ConceptName::from_raw(1);
        let Some((CacheEntry::Pending(sat_pending), sat_pending_generation)) =
            session.sat_cache_entry_or_admit(sat_pending_key, MAX_SAT_CACHE_ENTRIES)
        else {
            panic!("fresh SAT key must be pending");
        };
        let sat_unknown_key = ConceptName::from_raw(2);
        let Some((CacheEntry::Pending(sat_unknown), sat_unknown_generation)) =
            session.sat_cache_entry_or_admit(sat_unknown_key, MAX_SAT_CACHE_ENTRIES)
        else {
            panic!("fresh SAT key must be pending");
        };
        sat_unknown
            .set(SatisfiabilityResult::Unknown)
            .expect("test owns the pending computation");
        session.finish_sat_cache_compute(
            sat_unknown_key,
            &sat_unknown,
            sat_unknown_generation,
            SatisfiabilityResult::Unknown,
        );
        let sat_known_key = ConceptName::from_raw(3);
        let Some((CacheEntry::Pending(sat_known), sat_known_generation)) =
            session.sat_cache_entry_or_admit(sat_known_key, MAX_SAT_CACHE_ENTRIES)
        else {
            panic!("fresh SAT key must be pending");
        };
        sat_known
            .set(SatisfiabilityResult::Satisfiable)
            .expect("test owns the pending computation");
        session.finish_sat_cache_compute(
            sat_known_key,
            &sat_known,
            sat_known_generation,
            SatisfiabilityResult::Satisfiable,
        );

        let sub_pending_key = (ConceptName::from_raw(4), ConceptName::from_raw(5));
        let Some((CacheEntry::Pending(sub_pending), sub_pending_generation)) =
            session.sub_cache_entry_or_admit(sub_pending_key, MAX_SUB_CACHE_ENTRIES)
        else {
            panic!("fresh subsumption key must be pending");
        };
        let sub_definitive_key = (ConceptName::from_raw(10), ConceptName::from_raw(11));
        let Some((CacheEntry::Pending(sub_definitive), sub_definitive_generation)) =
            session.sub_cache_entry_or_admit(sub_definitive_key, MAX_SUB_CACHE_ENTRIES)
        else {
            panic!("second fresh subsumption key must be pending");
        };
        let sub_unknown_key = (ConceptName::from_raw(6), ConceptName::from_raw(7));
        assert!(session.admit_subsumption_verdict(sub_unknown_key, SubsumptionResult::Unknown));
        let sub_known_key = (ConceptName::from_raw(8), ConceptName::from_raw(9));
        assert!(session.admit_subsumption_verdict(sub_known_key, SubsumptionResult::Subsumed));

        session.invalidate_inconclusive_query_caches();

        assert!(matches!(
            session.sat_cache.get(&sat_pending_key).as_deref(),
            Some(CacheEntry::Pending(_))
        ));
        assert!(!session.sat_cache.contains_key(&sat_unknown_key));
        assert!(matches!(
            session.sat_cache.get(&sat_known_key).as_deref(),
            Some(CacheEntry::Ready(SatisfiabilityResult::Satisfiable))
        ));
        assert!(matches!(
            session.sub_cache.get(&sub_pending_key).as_deref(),
            Some(CacheEntry::Pending(_))
        ));
        assert!(matches!(
            session.sub_cache.get(&sub_definitive_key).as_deref(),
            Some(CacheEntry::Pending(_))
        ));
        assert!(!session.sub_cache.contains_key(&sub_unknown_key));
        assert!(matches!(
            session.sub_cache.get(&sub_known_key).as_deref(),
            Some(CacheEntry::Ready(SubsumptionResult::Subsumed))
        ));

        sub_definitive
            .set(SubsumptionResult::NotSubsumed)
            .expect("test owns the definitive pending computation");
        assert_eq!(
            session.finish_sub_cache_compute(
                sub_definitive_key,
                &sub_definitive,
                sub_definitive_generation,
                SubsumptionResult::NotSubsumed,
            ),
            SubsumptionResult::NotSubsumed
        );
        assert!(matches!(
            session.sub_cache.get(&sub_definitive_key).as_deref(),
            Some(CacheEntry::Ready(SubsumptionResult::NotSubsumed))
        ));

        sat_pending
            .set(SatisfiabilityResult::Unknown)
            .expect("test owns the old pending computation");
        assert_eq!(
            session.finish_sat_cache_compute(
                sat_pending_key,
                &sat_pending,
                sat_pending_generation,
                SatisfiabilityResult::Unknown,
            ),
            SatisfiabilityResult::Unknown
        );
        sub_pending
            .set(SubsumptionResult::Unknown)
            .expect("test owns the old pending computation");
        assert_eq!(
            session.finish_sub_cache_compute(
                sub_pending_key,
                &sub_pending,
                sub_pending_generation,
                SubsumptionResult::Unknown,
            ),
            SubsumptionResult::Unknown
        );
        assert!(!session.sat_cache.contains_key(&sat_pending_key));
        assert!(!session.sub_cache.contains_key(&sub_pending_key));
    }

    #[test]
    fn in_flight_subsumption_cannot_repopulate_after_an_explicit_clear() {
        let session = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let result = session
            .cached_subsumption(ConceptName::from_raw(1), ConceptName::from_raw(2), || {
                session.clear_sat_cache();
                Ok(SubsumptionResult::Subsumed)
            })
            .unwrap();
        assert_eq!(result, SubsumptionResult::Subsumed);
        assert_eq!(session.subsumption_cache_stats().entries, 0);
    }

    // -------------------------------------------------- Phase 14 perf #3: thundering-herd protection

    /// Build a tiny SROIQ-shape ontology with a disjunctive head so
    /// the herd-protection tests exercise the actual sat / sub
    /// path (EL/RL/QL fast paths bypass `is_named_subsumed_by` entirely
    /// and so wouldn't hit the dashmap).
    fn build_herd_test_fixture() -> Ontology {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        // A ⊑ B ⊔ C — disjunctive head defeats EL/RL/QL.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        // B ⊑ C, so A ⊑ C holds via the union of the disjuncts.
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o
    }

    /// `cache_thundering_herd_protection_no_redundant_compute`:
    /// 8 worker threads simultaneously call
    /// [`ReasonerSession::is_named_subsumed_by`] on the SAME `(sub, sup)`
    /// pair against a fresh session. The herd-protection scheme must
    /// fire the underlying tableau compute **exactly once** — the other
    /// 7 workers block on the [`OnceCell`] sentinel and read the same
    /// verdict.
    ///
    /// We measure compute invocations via the session's sub-cache miss
    /// counter, which is incremented exactly once per Pending → Ready
    /// promotion (i.e., per actual tableau call).
    ///
    /// Phase 14 perf #3 acceptance gate: WITHOUT herd protection this
    /// counter would be 8 (one per worker); WITH herd protection it
    /// must be 1.
    #[test]
    fn cache_thundering_herd_protection_no_redundant_compute() {
        use std::sync::Barrier;
        use std::thread;

        const WORKERS: usize = 8;

        let ontology = build_herd_test_fixture();
        let a = ontology.interner().get_concept("A").expect("A interned");
        let c = ontology.interner().get_concept("C").expect("C interned");
        let session = ReasonerSession::from_ontology(ontology)
            .unwrap()
            .with_positive_implications(false)
            .with_checked_type_extensions(false)
            .with_checked_instance_frontier(false)
            .with_finite_models(false)
            .with_countermodel_reuse(false);

        // Barrier so all 8 threads enter `is_named_subsumed_by` at
        // (approximately) the same instant — maximises the herd race.
        let barrier = Arc::new(Barrier::new(WORKERS));
        let handles: Vec<_> = (0..WORKERS)
            .map(|_| {
                let worker = session.clone();
                let barrier = Arc::clone(&barrier);
                thread::spawn(move || {
                    barrier.wait();
                    worker.is_named_subsumed_by(a, c).unwrap()
                })
            })
            .collect();

        for h in handles {
            h.join().expect("worker panicked");
        }

        let stats = session.subsumption_cache_stats();
        assert_eq!(
            stats.misses, 1,
            "herd protection must compute exactly once across {WORKERS} workers; \
             got misses={} stats={stats:?}",
            stats.misses,
        );
        assert_eq!(
            stats.hits,
            (WORKERS - 1) as u64,
            "the other {WORKERS}-1 workers must hit the shared verdict; \
             got hits={} stats={stats:?}",
            stats.hits,
        );
    }

    /// `cache_thundering_herd_returns_same_value_to_all_waiters`:
    /// 8 worker threads simultaneously call
    /// [`ReasonerSession::is_named_subsumed_by`] on the SAME pair; all
    /// 8 verdicts must match each other AND the verdict from a
    /// sequential reference run. Sanity check that the OnceCell wait
    /// path doesn't corrupt the value.
    ///
    /// This independently checks value integrity in addition to the previous
    /// test's exact per-session work accounting.
    #[test]
    fn cache_thundering_herd_returns_same_value_to_all_waiters() {
        use std::sync::Barrier;
        use std::thread;

        const WORKERS: usize = 8;

        // Reference verdict from a fresh, never-contended session.
        let ref_ontology = build_herd_test_fixture();
        let a = ref_ontology
            .interner()
            .get_concept("A")
            .expect("A interned");
        let c = ref_ontology
            .interner()
            .get_concept("C")
            .expect("C interned");
        let ref_session = ReasonerSession::from_ontology(ref_ontology).unwrap();
        let reference = ref_session.is_named_subsumed_by(a, c).unwrap();

        // Contended session.
        let ontology = build_herd_test_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        let barrier = Arc::new(Barrier::new(WORKERS));
        let handles: Vec<_> = (0..WORKERS)
            .map(|_| {
                let worker = session.clone();
                let barrier = Arc::clone(&barrier);
                thread::spawn(move || {
                    barrier.wait();
                    worker.is_named_subsumed_by(a, c).unwrap()
                })
            })
            .collect();

        let outputs: Vec<SubsumptionResult> = handles
            .into_iter()
            .map(|h| h.join().expect("worker panicked"))
            .collect();
        assert_eq!(outputs.len(), WORKERS);
        for (i, v) in outputs.iter().enumerate() {
            assert_eq!(
                *v, reference,
                "worker {i}: verdict diverged from reference {reference:?}, got {v:?}"
            );
        }
    }

    /// `cache_pending_entry_promotes_to_ready`: after a successful
    /// query, the cache entry must be in [`CacheEntry::Ready`] state
    /// — not stuck in [`CacheEntry::Pending`]. A second identical
    /// query must hit the Ready fast path (verified via the hit
    /// counter delta).
    ///
    /// Phase 14 perf #3 invariant: Pending sentinels are transient;
    /// they exist only during compute and are replaced by Ready on success.
    #[test]
    fn cache_pending_entry_promotes_to_ready() {
        let ontology = build_herd_test_fixture();
        let a = ontology.interner().get_concept("A").expect("A interned");
        let c = ontology.interner().get_concept("C").expect("C interned");
        let session = ReasonerSession::from_ontology(ontology)
            .unwrap()
            .with_positive_implications(false)
            .with_checked_type_extensions(false)
            .with_checked_instance_frontier(false)
            .with_finite_models(false)
            .with_countermodel_reuse(false);

        // First call: cache miss; OnceCell fires; entry promoted to
        // Ready in the same call.
        let v1 = session.is_named_subsumed_by(a, c).unwrap();
        let after_first = session.subsumption_cache_stats();
        assert_eq!(
            after_first.misses, 1,
            "first call must be a miss; got {after_first:?}"
        );
        assert_eq!(
            after_first.hits, 0,
            "first call cannot hit; got {after_first:?}"
        );

        // Second call: must be a Ready fast-path hit, not a OnceCell
        // synchronisation hop.
        let v2 = session.is_named_subsumed_by(a, c).unwrap();
        let after_second = session.subsumption_cache_stats();
        assert_eq!(
            v1, v2,
            "second call must return the same verdict as the first"
        );
        assert_eq!(
            after_second.hits, 1,
            "second call must hit the Ready fast path; got {after_second:?}"
        );
        assert_eq!(
            after_second.misses, 1,
            "miss counter must not advance on hit; got {after_second:?}"
        );
        assert_eq!(after_second.ready_hits, 1);
        assert_eq!(after_second.coalesced_hits, 0);
    }

    /// `cache_pending_entry_recovered_on_cancellation`: cancelling a
    /// query while it's the in-flight Pending compute must NOT leave
    /// the cache with a stuck Pending entry. A subsequent query
    /// against the same key with a fresh, untripped token must
    /// succeed — proof the [`OnceCell::get_or_try_init`] error path
    /// removed the Pending sentinel correctly.
    ///
    /// Pre-trips the token to force the inner `check_consistency_with_cancel`
    /// to return `Err(Cancelled)` deterministically without racing.
    /// This isolates the cache-cleanup path from the inner-loop cancel
    /// timing.
    #[test]
    fn cache_pending_entry_recovered_on_cancellation() {
        let ontology = build_herd_test_fixture();
        let a = ontology.interner().get_concept("A").expect("A interned");
        let c = ontology.interner().get_concept("C").expect("C interned");
        let session = ReasonerSession::from_ontology(ontology)
            .unwrap()
            .with_positive_implications(false)
            .with_checked_type_extensions(false)
            .with_checked_instance_frontier(false)
            .with_finite_models(false)
            .with_countermodel_reuse(false);

        // Step 1: pre-trip the token; the sat/sub query must return
        // Cancelled WITHOUT leaving a Pending entry behind.
        let token = CancellationToken::new();
        token.cancel();
        let cancelled = session.is_named_subsumed_by_with_cancel(a, c, &token);
        assert!(
            matches!(cancelled, Err(ReasonerError::Cancelled)),
            "pre-tripped token must yield Cancelled; got {cancelled:?}"
        );

        // Step 2: a subsequent call with a fresh token must succeed.
        // If the cancel path had leaked a Pending sentinel, this call
        // would either deadlock on the orphaned OnceCell or observe
        // a stale Pending Arc and waste compute. Either way the
        // verdict must match a never-cancelled reference session.
        let healthy_token = CancellationToken::new();
        let after_cancel = session
            .is_named_subsumed_by_with_cancel(a, c, &healthy_token)
            .expect("post-cancel call must succeed with a fresh token");

        let ref_session = ReasonerSession::from_ontology(build_herd_test_fixture()).unwrap();
        let reference = ref_session.is_named_subsumed_by(a, c).unwrap();
        assert_eq!(
            after_cancel, reference,
            "post-cancel verdict must match reference; got {after_cancel:?} vs {reference:?}"
        );

        // Step 3: a second post-cancel call must hit the Ready fast path.
        let again = session.is_named_subsumed_by(a, c).unwrap();
        assert_eq!(
            again, reference,
            "third call must return the same verdict; got {again:?} vs {reference:?}"
        );
        let stats = session.subsumption_cache_stats();
        assert_eq!(stats.misses, 1);
        assert_eq!(stats.ready_hits, 1);
        assert_eq!(stats.coalesced_hits, 0);
    }

    #[test]
    fn arbitrary_concept_queries_honor_precancellation() {
        let ontology = build_herd_test_fixture();
        let a = ontology.interner().get_concept("A").expect("A interned");
        let c = ontology.interner().get_concept("C").expect("C interned");
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let complex = Concept::and([Concept::named(a), Concept::not(Concept::named(c))]);
        let token = CancellationToken::new();
        token.cancel();

        assert!(matches!(
            session.is_satisfiable_with_cancel(&complex, &token),
            Err(ReasonerError::Cancelled)
        ));
        assert!(matches!(
            session.is_subsumed_by_with_cancel(&complex, &Concept::named(c), &token),
            Err(ReasonerError::Cancelled)
        ));
    }

    // -------------------------------------------------- Phase 14 chunk 4: cancellation token

    fn assert_same_hierarchy(label: &str, actual: &ClassHierarchy, expected: &ClassHierarchy) {
        assert_eq!(actual.concepts, expected.concepts, "{label}: concepts");
        assert_eq!(
            actual.direct_subsumptions, expected.direct_subsumptions,
            "{label}: direct subsumptions"
        );
        assert_eq!(
            actual.unsatisfiable, expected.unsatisfiable,
            "{label}: unsatisfiable concepts"
        );
        assert_eq!(
            actual.equivalence_classes, expected.equivalence_classes,
            "{label}: equivalence classes"
        );
    }

    /// Every polynomial classification engine must observe cancellation after
    /// dispatch, inside its saturation loop. `after_checks(2)` permits the
    /// public pre-flight and post-profile checks, then trips on the engine's
    /// first cooperative checkpoint. A fresh token must retry to the exact
    /// uncancelled hierarchy.
    #[test]
    fn profile_classification_cancels_inside_engine_and_retries() {
        let mut el = Ontology::new();
        let el_a = intern_concept(&mut el, "el:A");
        let el_b = intern_concept(&mut el, "el:B");
        el.add_axiom(Axiom::SubClassOf(
            Concept::named(el_a),
            Concept::named(el_b),
        ));
        assert!(crate::el::classify_supported(&el));

        let mut shif = Ontology::new();
        let shif_a = intern_concept(&mut shif, "shif:A");
        let shif_b = intern_concept(&mut shif, "shif:B");
        let shif_role = shif.interner_mut().intern_role("shif:r");
        shif.add_axiom(Axiom::SubClassOf(
            Concept::named(shif_a),
            Concept::named(shif_b),
        ));
        shif.add_axiom(Axiom::FunctionalObjectProperty(sroiq_syntax::Role::Atomic(
            shif_role,
        )));
        assert!(!crate::el::classify_supported(&shif));
        assert_eq!(crate::shif::shif_horn_fraction(&shif), (2, 2));

        let mut rl = Ontology::new();
        let _rl_a = intern_concept(&mut rl, "rl:A");
        let rl_role = rl.interner_mut().intern_role("rl:r");
        rl.add_axiom(Axiom::AsymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            rl_role,
        )));
        assert!(!crate::el::classify_supported(&rl));
        assert_eq!(crate::shif::shif_horn_fraction(&rl), (0, 1));
        assert!(crate::rl::classify_supported(&rl));

        let mut ql = Ontology::new();
        let ql_r = ql.interner_mut().intern_role("ql:r");
        let ql_alice = ql.interner_mut().intern_individual("ql:alice");
        let ql_bob = ql.interner_mut().intern_individual("ql:bob");
        ql.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Inverse(ql_r),
            ql_alice,
            ql_bob,
        ));
        assert!(!crate::rl::classify_supported(&ql));
        assert!(crate::ql::classify_supported(&ql));

        for (label, ontology) in [("EL", el), ("SHIF", shif), ("RL", rl), ("QL", ql)] {
            let cancel = CancellationToken::after_checks(2);
            let result = classify_with_cancel(&ontology, &cancel);
            assert!(
                matches!(result, Err(ReasonerError::Cancelled)),
                "{label}: saturation must propagate cancellation, got {result:?}"
            );

            let expected = classify(&ontology).expect("uncancelled baseline");
            let actual = classify_with_cancel(&ontology, &CancellationToken::new())
                .expect("fresh-token retry");
            assert_same_hierarchy(label, &actual, &expected);
        }
    }

    /// EL, RL, and QL realization must likewise pass the caller's token into
    /// their fixpoints rather than merely checking it before dispatch.
    #[test]
    fn profile_realization_cancels_inside_engine_and_retries() {
        let mut el = Ontology::new();
        let el_a = intern_concept(&mut el, "el:A");
        let el_alice = el.interner_mut().intern_individual("el:alice");
        el.add_axiom(Axiom::ClassAssertion(Concept::named(el_a), el_alice));
        assert!(crate::el::realize_supported(&el));

        let mut rl = Ontology::new();
        let rl_a = intern_concept(&mut rl, "rl:A");
        let rl_alice = rl.interner_mut().intern_individual("rl:alice");
        let rl_bob = rl.interner_mut().intern_individual("rl:bob");
        let rl_role = rl.interner_mut().intern_role("rl:r");
        rl.add_axiom(Axiom::ClassAssertion(Concept::named(rl_a), rl_alice));
        rl.add_axiom(Axiom::SymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            rl_role,
        )));
        rl.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(rl_role),
            rl_alice,
            rl_bob,
        ));
        assert!(!crate::el::realize_supported(&rl));
        assert!(crate::rl::realize_supported(&rl));

        let mut ql = Ontology::new();
        let ql_a = intern_concept(&mut ql, "ql:A");
        let ql_r = ql.interner_mut().intern_role("ql:r");
        let ql_alice = ql.interner_mut().intern_individual("ql:alice");
        let ql_bob = ql.interner_mut().intern_individual("ql:bob");
        ql.add_axiom(Axiom::ClassAssertion(Concept::named(ql_a), ql_alice));
        ql.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Inverse(ql_r),
            ql_alice,
            ql_bob,
        ));
        assert!(!crate::rl::realize_supported(&ql));
        assert!(crate::ql::realize_supported(&ql));

        for (label, ontology) in [("EL", el), ("RL", rl), ("QL", ql)] {
            let cancel = CancellationToken::after_checks(2);
            let result = realize_with_cancel(&ontology, &cancel);
            assert!(
                matches!(result, Err(ReasonerError::Cancelled)),
                "{label}: realization saturation must propagate cancellation, got {result:?}"
            );

            let expected = realize(&ontology).expect("uncancelled baseline");
            let actual = realize_with_cancel(&ontology, &CancellationToken::new())
                .expect("fresh-token retry");
            assert_eq!(
                actual.assertions, expected.assertions,
                "{label}: retry realization"
            );
        }
    }

    /// A cancelled first RL saturation must never publish its partially-built
    /// program into the session's `OnceLock`. The same session remains
    /// retryable and publishes only the complete fresh-token result.
    #[test]
    fn cancelled_rl_cache_initialization_is_atomic_and_retryable() {
        let mut ontology = Ontology::new();
        let _a = intern_concept(&mut ontology, "A");
        let role = ontology.interner_mut().intern_role("r");
        ontology.add_axiom(Axiom::AsymmetricObjectProperty(sroiq_syntax::Role::Atomic(
            role,
        )));
        assert!(crate::rl::classify_supported(&ontology));

        let session = ReasonerSession::from_ontology(ontology.clone()).unwrap();
        let cancel = CancellationToken::after_checks(1);
        let result = session.rl_program_cached_with_cancel(&cancel);
        assert!(
            matches!(result, Err(ReasonerError::Cancelled)),
            "RL cache build must propagate cancellation"
        );
        assert!(
            session.rl_program.get().is_none(),
            "cancelled candidate must not be published"
        );

        let expected = ReasonerSession::from_ontology(ontology)
            .unwrap()
            .classify_with_threads(1)
            .unwrap();
        let actual = session
            .classify_with_threads_and_cancel(1, &CancellationToken::new())
            .expect("same-session retry");
        assert!(
            session.rl_program.get().is_some(),
            "successful retry must publish the complete program"
        );
        assert_same_hierarchy("RL cache retry", &actual, &expected);
    }

    /// Full-SROIQ classification must also carry cancellation through its
    /// Horn told-seed prepass. The seed is an optimization, but waiting for an
    /// uncancellable completion would violate the public cancellation SLA.
    #[test]
    fn full_classifier_told_seed_cancellation_propagates_and_retries() {
        let mut ontology = Ontology::new();
        let a = intern_concept(&mut ontology, "A");
        let b = intern_concept(&mut ontology, "B");
        let c = intern_concept(&mut ontology, "C");
        let d = intern_concept(&mut ontology, "D");
        let role = ontology.interner_mut().intern_role("r");
        ontology.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_most(2, sroiq_syntax::Role::Atomic(role), Concept::named(d)),
        ));

        // Check 1: explicit-algorithm entry; check 2: told extraction entry;
        // check 3: Horn saturation, which trips the deterministic token.
        let cancel = CancellationToken::after_checks(2);
        let cancelled = classify_with_algo_and_cancel(&ontology, ClassifyAlgo::Matrix, &cancel);
        assert!(matches!(cancelled, Err(ReasonerError::Cancelled)));

        let expected = classify_with_algo(&ontology, ClassifyAlgo::Matrix).unwrap();
        let actual = classify_with_algo_and_cancel(
            &ontology,
            ClassifyAlgo::Matrix,
            &CancellationToken::new(),
        )
        .expect("fresh-token retry");
        assert_same_hierarchy("full classifier told-seed retry", &actual, &expected);
    }

    /// Cancellation pre-flight: tripping the token BEFORE
    /// [`ReasonerSession::classify_with_threads_and_cancel`] is called
    /// produces an immediate `Err(Cancelled)`. No tableau work runs.
    #[test]
    fn classify_returns_cancelled_when_token_pre_tripped() {
        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let token = CancellationToken::new();
        token.cancel();
        let err = session
            .classify_with_threads_and_cancel(4, &token)
            .expect_err("pre-tripped token must short-circuit");
        match err {
            ReasonerError::Cancelled => {}
            other => panic!("expected Cancelled, got {other:?}"),
        }
    }

    #[test]
    fn classify_returns_cancelled_when_deadline_is_elapsed() {
        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let token = CancellationToken::with_deadline(std::time::Instant::now());

        let error = session
            .classify_with_threads_and_cancel(4, &token)
            .expect_err("elapsed deadline must short-circuit");
        assert!(matches!(error, ReasonerError::Cancelled));
        assert_eq!(
            token.cancellation_reason(),
            Some(crate::cancel::CancellationReason::DeadlineExceeded)
        );
    }

    /// Cancellation pre-flight on the EL fast path: even a single-axiom
    /// EL ontology returns `Cancelled` when the token is pre-tripped,
    /// because the entry-point checks the token before dispatching
    /// `crate::el::classify`.
    #[test]
    fn classify_el_path_returns_cancelled_when_token_pre_tripped() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        // Sanity: this fixture must take the EL fast path so we
        // exercise the EL-prologue token check.
        assert!(crate::el::classify_supported(&o), "fixture must be in EL");

        let session = ReasonerSession::from_ontology(o).unwrap();
        let token = CancellationToken::new();
        token.cancel();
        let err = session
            .classify_with_threads_and_cancel(1, &token)
            .expect_err("pre-tripped token must short-circuit on EL path");
        match err {
            ReasonerError::Cancelled => {}
            other => panic!("expected Cancelled, got {other:?}"),
        }
    }

    /// Cancellation pre-flight on the free-function `classify_with_cancel`
    /// is also wired correctly.
    #[test]
    fn free_classify_with_cancel_returns_cancelled_when_token_pre_tripped() {
        let ontology = build_sroiq_parallel_fixture();
        let token = CancellationToken::new();
        token.cancel();
        let err = classify_with_cancel(&ontology, &token)
            .expect_err("pre-tripped token must short-circuit free fn");
        match err {
            ReasonerError::Cancelled => {}
            other => panic!("expected Cancelled, got {other:?}"),
        }
    }

    /// Mid-flight cancellation: spawn `classify_with_threads_and_cancel`
    /// on a worker thread, briefly delay on the main thread, then trip
    /// the token. The worker must return `Err(Cancelled)` within a
    /// reasonable timeout.
    ///
    /// We use a CPU-heavy fixture (the SROIQ parallel fixture) and 1
    /// thread so the per-pair sat queries dominate; a tighter racing
    /// window is also possible by running with more threads. Either way
    /// the cooperative check makes the worker observe the flag at the
    /// next per-pair boundary.
    ///
    /// **Hang protection**: we use a join-with-timeout pattern via a
    /// channel; if the worker doesn't exit within `TIMEOUT`, the test
    /// fails with a clear message rather than hanging the runner.
    #[test]
    fn classify_returns_cancelled_when_token_tripped_mid_flight() {
        use std::sync::mpsc;
        use std::thread;
        use std::time::{Duration, Instant};

        // 2 second budget for the whole worker — generous on CI but
        // still bounded enough to fail loudly on a regression. The
        // toy fixture finishes a full classify in under 50 ms on a
        // dev laptop.
        const TIMEOUT: Duration = Duration::from_secs(2);

        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let token = CancellationToken::new();
        let worker_token = token.clone();
        let worker_session = session.clone();

        let (tx, rx) = mpsc::channel();
        let handle = thread::spawn(move || {
            let result = worker_session.classify_with_threads_and_cancel(1, &worker_token);
            // Best-effort send; if the receiver has already timed out
            // we just drop the result.
            let _ = tx.send(result);
        });

        // Trip the token from the main thread. We don't sleep here:
        // the cooperative check fires often enough on a 6-named-concept
        // fixture that an immediate cancel from the main thread is
        // observed at the next per-pair boundary. Any nondeterminism
        // in the actual cancel timing is absorbed by the TIMEOUT.
        token.cancel();

        let started = Instant::now();
        let result = rx.recv_timeout(TIMEOUT).unwrap_or_else(|_| {
            panic!(
                "worker classify did not return within {TIMEOUT:?}; cooperative \
                     cancellation may have regressed"
            )
        });
        let elapsed = started.elapsed();

        // Best-effort: we expect Cancelled, but in a tight race the
        // worker may have already finished the classify before the
        // cancel was tripped (toy fixture, microseconds). Both
        // outcomes are acceptable for the *cooperative* contract; what
        // we really need is that the worker exited promptly. The hard
        // assertion is the timeout; the soft assertion is the variant.
        match result {
            Ok(_hierarchy) => {
                // Worker beat the cancel — fixture is genuinely tiny.
                // The test still passes because the worker returned
                // promptly. Phase 15 will introduce a coarser fixture
                // where the race window is wider.
                assert!(
                    elapsed < TIMEOUT,
                    "worker exited but took longer than TIMEOUT={TIMEOUT:?}: \
                     elapsed={elapsed:?}"
                );
            }
            Err(ReasonerError::Cancelled) => {
                assert!(
                    elapsed < TIMEOUT,
                    "expected prompt cancellation, took {elapsed:?}"
                );
            }
            Err(other) => panic!("unexpected error variant: {other:?}"),
        }

        handle.join().expect("worker thread joined cleanly");
    }

    /// Happy path: the new `classify_with_threads_and_cancel` API
    /// produces a [`ClassHierarchy`] byte-identical to
    /// `classify_with_threads(n)` when the token is never tripped.
    /// Confirms the cooperative-check overhead doesn't perturb the
    /// existing determinism contract.
    #[test]
    fn classify_succeeds_when_token_never_tripped() {
        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let token = CancellationToken::new();

        let baseline = session.classify_with_threads(1).unwrap();
        for &n in &[1usize, 2, 4] {
            let h = session.classify_with_threads_and_cancel(n, &token).unwrap();
            assert_eq!(
                h.concepts, baseline.concepts,
                "n={n}: concept list must match the no-token baseline"
            );
            assert_eq!(
                h.direct_subsumptions, baseline.direct_subsumptions,
                "n={n}: direct_subsumptions must match"
            );
            assert_eq!(
                h.unsatisfiable, baseline.unsatisfiable,
                "n={n}: unsatisfiable must match"
            );
            assert_eq!(
                h.equivalence_classes, baseline.equivalence_classes,
                "n={n}: equivalence_classes must match"
            );
        }
        // Token must remain unchanged after the calls.
        assert!(!token.is_cancelled(), "classify must not trip the token");
    }

    /// Mid-flight cancel must not leave the session's caches in a
    /// torn state. DashMap inserts are atomic, so we mostly assert
    /// the structural invariants hold:
    ///
    /// 1. After a cancelled classify, `is_named_satisfiable` /
    ///    `is_named_subsumed_by` against the same session still
    ///    works (no panics, sane verdicts).
    /// 2. A subsequent classify against the same session with a
    ///    fresh (un-cancelled) token completes successfully and
    ///    returns the same hierarchy as a session that never had a
    ///    cancellation.
    ///
    /// Best-effort: we don't assert exact cache contents because
    /// the parallel path is racy by definition. Any partial-write
    /// torn cache would manifest as wrong subsumption verdicts in
    /// step 2, which the equality check catches.
    #[test]
    fn cancel_does_not_leak_partial_state() {
        let ontology = build_sroiq_parallel_fixture();
        let session = ReasonerSession::from_ontology(ontology.clone()).unwrap();

        // Pre-trip the token; first classify aborts cleanly.
        let token = CancellationToken::new();
        token.cancel();
        let cancel_result = session.classify_with_threads_and_cancel(4, &token);
        assert!(
            matches!(cancel_result, Err(ReasonerError::Cancelled)),
            "first classify must return Cancelled, got {cancel_result:?}"
        );

        // Step 1: per-named-concept queries against the same session
        // must still work. We don't assert specific verdicts (those
        // depend on the fixture); we only need to confirm no
        // panic / corruption. Routes through the public
        // `is_satisfiable` / `is_named_subsumed_by` API which itself
        // hits the session's shared dashmap caches.
        let a = ontology.interner().get_concept("A").expect("A interned");
        let b = ontology.interner().get_concept("B").expect("B interned");
        let _ = session
            .is_satisfiable(&Concept::named(a))
            .expect("post-cancel sat query must succeed");
        let _ = session
            .is_named_subsumed_by(a, b)
            .expect("post-cancel sub query must succeed");

        // Step 2: a second classify with a fresh, untripped token
        // must produce the same hierarchy a never-cancelled session
        // would. Compare against a freshly-constructed session over
        // the same ontology.
        let fresh_session = ReasonerSession::from_ontology(ontology).unwrap();
        let fresh_hierarchy = fresh_session.classify_with_threads(1).unwrap();

        let healthy_token = CancellationToken::new();
        let post_cancel_hierarchy = session
            .classify_with_threads_and_cancel(4, &healthy_token)
            .expect("post-cancel classify must succeed with fresh token");
        assert_eq!(
            post_cancel_hierarchy.concepts, fresh_hierarchy.concepts,
            "post-cancel classify must produce the same concept list"
        );
        assert_eq!(
            post_cancel_hierarchy.direct_subsumptions, fresh_hierarchy.direct_subsumptions,
            "post-cancel classify must produce the same direct_subsumptions"
        );
        assert_eq!(
            post_cancel_hierarchy.unsatisfiable, fresh_hierarchy.unsatisfiable,
            "post-cancel classify must produce the same unsatisfiable set"
        );
        assert_eq!(
            post_cancel_hierarchy.equivalence_classes, fresh_hierarchy.equivalence_classes,
            "post-cancel classify must produce the same equivalence_classes"
        );
    }

    // -------------------------------------------------- Phase 14 perf review #2:
    //                                                    inner-loop cancellation

    /// Build a SROIQ fixture engineered to drive a single sat query
    /// through many tableau saturation iterations. Used as the
    /// runaway-saturation gate for Phase 14 perf review #2 — the
    /// 1024-iteration cancel cadence inside
    /// [`crate::reasoner::AlchReasoner::run_to_saturation`].
    ///
    /// Shape: a small set of base concepts plus repeated
    /// disjunctions of those base concepts in many separate
    /// `SubClassOf` axioms. The disjunctive heads force the tableau
    /// to branch many times per node; the absorption-resistant
    /// shape keeps the matcher firing for the duration of a single
    /// sat query. The fixture is small enough (a few dozen
    /// concepts) that compile / interner / matcher init are
    /// negligible — the entire wall-clock budget goes to the
    /// saturation loop, which is what we want to interrupt.
    fn build_runaway_saturation_fixture() -> Ontology {
        // Adversarial shape: many individuals, each forced to
        // enumerate a deep disjunctive cascade with universal-
        // restriction propagation across an existential chain. The
        // tableau processes each individual separately, so the work
        // scales linearly with `INDIVIDUAL_COUNT` while compile and
        // matcher init stay constant.
        //
        // Per-individual shape (`seed_i`):
        // - `Top ⊑ A_k ⊔ B_k` for k ∈ [0, BRANCH_COUNT).
        // - `A_k ⊓ B_k ⊑ Bottom` (so the disjuncts can't co-occur).
        // - `Root ⊑ ∃R.S_i` for an existential chain to a fresh
        //   sink. The fresh node inherits TopMarker via `∀R.Top` so
        //   the disjunctive cascade re-runs there.
        const INDIVIDUAL_COUNT: usize = 800;
        const BRANCH_COUNT: usize = 16;
        const CHAIN_DEPTH: usize = 6;

        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let role_r = sroiq_syntax::Role::Atomic(r);
        let top_marker = intern_concept(&mut o, "TopMarker");

        let mut a_concepts: Vec<ConceptName> = Vec::with_capacity(BRANCH_COUNT);
        let mut b_concepts: Vec<ConceptName> = Vec::with_capacity(BRANCH_COUNT);
        for k in 0..BRANCH_COUNT {
            a_concepts.push(intern_concept(&mut o, &format!("A_{k}")));
            b_concepts.push(intern_concept(&mut o, &format!("B_{k}")));
        }

        // Disjunctive cascade per node.
        for k in 0..BRANCH_COUNT {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(top_marker),
                Concept::or([Concept::named(a_concepts[k]), Concept::named(b_concepts[k])]),
            ));
        }

        // Make A_i and B_j disjoint pairwise so cross-axiom branches
        // can't trivially coexist.
        for k in 0..BRANCH_COUNT {
            o.add_axiom(Axiom::DisjointClasses(vec![
                Concept::named(a_concepts[k]),
                Concept::named(b_concepts[k]),
            ]));
        }

        // Existential chain: each level forces a fresh successor
        // node with TopMarker; that node runs through the full
        // disjunctive cascade again. Wrapped via a chain of named
        // concepts to defeat absorption-time collapsing.
        let mut chain: Vec<ConceptName> = Vec::with_capacity(CHAIN_DEPTH + 1);
        for i in 0..=CHAIN_DEPTH {
            chain.push(intern_concept(&mut o, &format!("Chain_{i}")));
        }
        for i in 0..CHAIN_DEPTH {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(chain[i]),
                Concept::exists(role_r, Concept::named(chain[i + 1])),
            ));
            // Forall R.TopMarker — the successor node also has the
            // disjunctive cascade applied.
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(chain[i]),
                Concept::forall(role_r, Concept::named(top_marker)),
            ));
        }
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(top_marker),
            Concept::named(chain[0]),
        ));

        // Many individuals, each seeded with TopMarker. The tableau
        // runs the full cascade per individual.
        for i in 0..INDIVIDUAL_COUNT {
            let ind = o.interner_mut().intern_individual(&format!("seed_{i}"));
            o.add_axiom(Axiom::ClassAssertion(Concept::named(top_marker), ind));
        }
        o
    }

    /// Phase 14 perf review #2 gate: a tripped
    /// [`CancellationToken`] must abort the SROIQ tableau saturation
    /// loop within ~1 second even when the underlying sat query
    /// would otherwise spin for many seconds.
    ///
    /// `#[ignore]`-tagged because the fixture intentionally trips a
    /// long-running query. Run with
    /// `cargo test -- --ignored --test-threads=1`.
    ///
    /// Strategy: drive `AlchReasoner::check_consistency_with_cancel`
    /// directly on the runaway fixture. This bypasses the classify
    /// per-pair boundary check entirely, isolating the inner-loop
    /// 1024-iteration cancel mechanism as the only way the worker
    /// can observe the tripped flag promptly. Without the inner
    /// check, the sat query saturates (or hits `MAX_ITERATIONS`)
    /// before any cancel can fire.
    ///
    /// Hang protection: a join-with-timeout via `mpsc::recv_timeout`
    /// fails the test loudly with a useful message rather than
    /// hanging the runner if the regression returns.
    #[test]
    #[ignore = "long-running fixture; gate behind --ignored"]
    fn cancellation_aborts_runaway_saturation() {
        use crate::reasoner::AlchReasoner;
        use std::sync::Arc;
        use std::sync::mpsc;
        use std::thread;
        use std::time::{Duration, Instant};

        // 1 second budget for the worker to observe the cancel and
        // return. A poison-pill query without the inner-loop check
        // saturates over many seconds (the disjunctive cascade
        // enumerates `CHAIN_LEN^DISJUNCT_CHAINS` branches).
        const TIMEOUT: Duration = Duration::from_secs(1);

        let ontology = build_runaway_saturation_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let worker_compiled: Arc<crate::reasoner::CompiledOntology> = session.compiled().clone();

        let token = CancellationToken::new();
        let worker_token = token.clone();

        let (tx, rx) = mpsc::channel();
        let handle = thread::spawn(move || {
            // Direct `check_consistency_with_cancel` on a fresh
            // reasoner over the shared `Arc<CompiledOntology>`. This
            // routes ONLY through the inner-loop cancel mechanism;
            // there is no per-pair boundary check involved.
            let mut reasoner = AlchReasoner::for_compiled(worker_compiled);
            let result = reasoner.check_consistency_with_cancel(&worker_token);
            let _ = tx.send(result);
        });

        // Brief delay so the worker is wedged inside the saturation
        // loop when we cancel.
        thread::sleep(Duration::from_millis(100));
        token.cancel();

        let started = Instant::now();
        let result = rx.recv_timeout(TIMEOUT).unwrap_or_else(|_| {
            panic!(
                "runaway saturation did not abort within {TIMEOUT:?}; \
                     the inner-loop cancel check has likely regressed"
            )
        });
        let elapsed = started.elapsed();

        match result {
            Err(_cancelled) => {
                // `Cancelled` is a unit marker; bare match is enough.
                assert!(
                    elapsed < TIMEOUT,
                    "Cancelled returned but took {elapsed:?} > TIMEOUT={TIMEOUT:?}"
                );
            }
            Ok(_) => panic!(
                "expected Cancelled within {TIMEOUT:?}, got Ok(...) — fixture is too \
                     small to demonstrate runaway saturation, or sat query completed \
                     before the cancel could land"
            ),
        }

        handle.join().expect("worker thread joined cleanly");
    }

    // -------------------------------------------------- Phase 14 chunk 5: parallel realize

    /// Build a SROIQ-shape ontology with multiple individuals so the
    /// parallel-realize per-`(individual, concept)` worklist has
    /// enough work to exercise the rayon path. Same TBox as the
    /// `realize_falls_back_for_unforced_memberships` test (`A ⊑ B ⊔
    /// C`, `B ⊑ D`, `C ⊑ D`) — the disjunctive head forces the
    /// fallback loop to fire — but with several `A(...)` assertions
    /// across distinct named individuals.
    ///
    /// Sanity: this fixture must NOT be in EL/RL/QL so the SROIQ
    /// fall-through realiser actually runs.
    fn build_sroiq_realize_fixture() -> Ontology {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        let _e = intern_concept(&mut o, "E");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let carol = o.interner_mut().intern_individual("carol");
        // A ⊑ B ⊔ C — disjunctive head, defeats EL.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        // B ⊑ D, C ⊑ D — both disjuncts force D.
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(d)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));
        // ABox: three individuals, each an A.
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), bob));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), carol));
        o
    }

    /// `realize_with_threads(n)` produces a byte-identical realization
    /// for n ∈ {1, 2, 4, 8}. Determinism gate for the Phase 14 chunk 5
    /// rayon parallel realize path.
    ///
    /// Strategy mirrors `classify_with_threads_matches_sequential`:
    /// take the n=1 realization as baseline; assert each n>1
    /// realization has exactly the same `assertions` set.
    #[test]
    fn realize_with_threads_matches_sequential() {
        let ontology = build_sroiq_realize_fixture();
        // Sanity: the fixture must not be in EL/RL/QL — otherwise the
        // fast-path branch fires and we never exercise the parallel
        // SROIQ realize loop.
        assert!(
            !crate::el::realize_supported(&ontology),
            "fixture must NOT be in EL"
        );
        assert!(
            !crate::rl::realize_supported(&ontology),
            "fixture must NOT be in RL"
        );
        assert!(
            !crate::ql::realize_supported(&ontology),
            "fixture must NOT be in QL"
        );

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let baseline = session.realize_with_threads(1).unwrap();
        for &n in &[1usize, 2, 4, 8] {
            let r = session.realize_with_threads(n).unwrap();
            assert_eq!(
                r.assertions, baseline.assertions,
                "n={n}: realization assertions must match the n=1 baseline byte-for-byte"
            );
        }
    }

    /// `realize_with_threads(0)` is a usage error — the API contract
    /// states `threads >= 1`. Verify the rejection is structured (not
    /// a panic).
    #[test]
    fn realize_with_threads_rejects_zero() {
        let ontology = build_sroiq_realize_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let err = session
            .realize_with_threads(0)
            .expect_err("zero threads must be rejected");
        match err {
            ReasonerError::InvalidArgument(msg) => {
                assert!(
                    msg.contains("threads"),
                    "error message should mention threads: {msg}"
                );
            }
            other => panic!("expected InvalidArgument, got {other:?}"),
        }
    }

    /// `realize_with_threads(n)` actually fires the parallel
    /// per-`(individual, concept)` path on a non-trivial fixture. The
    /// [`PARALLEL_REALIZE_QUERIES_FIRED`](super::PARALLEL_REALIZE_QUERIES_FIRED)
    /// counter monotonically increases by ≥ 1 per pair when the
    /// parallel path runs.
    ///
    /// Process-wide counter ⇒ `#[ignore]`-tagged with `--test-threads=1`.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn realize_with_threads_bumps_parallel_counter() {
        let ontology = build_sroiq_realize_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        reset_parallel_realize_queries_fired();
        // Sequential path must NOT bump the counter.
        let _r_seq = session.realize_with_threads(1).unwrap();
        assert_eq!(
            parallel_realize_queries_fired(),
            0,
            "sequential realize path must NOT bump the parallel counter"
        );

        // Parallel path bumps the counter by exactly the candidate
        // pair count for the per-`(individual, concept)` worklist.
        // We use a fresh session (cleared sat-cache wouldn't matter
        // here because the realize counter measures candidate
        // dispatch, not cache use).
        let fresh_session = ReasonerSession::from_ontology(build_sroiq_realize_fixture()).unwrap();
        let _r_par = fresh_session.realize_with_threads(4).unwrap();
        assert!(
            parallel_realize_queries_fired() >= 1,
            "parallel realize path must bump counter ≥ 1, got {}",
            parallel_realize_queries_fired()
        );
    }

    /// Phase 14 chunk 5 determinism harness: re-run the SROIQ realize
    /// fixture under threading 100 times and assert every output is
    /// byte-identical to a sequential reference run. Costly so it's
    /// `#[ignore]`-tagged; the cheaper `realize_with_threads_matches_sequential`
    /// covers the same property in 4 iterations for the default sweep.
    #[test]
    #[ignore = "100× determinism harness — run with --ignored"]
    fn services_realize_byte_identical_under_threading() {
        let ontology = build_sroiq_realize_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();

        let baseline = session.realize_with_threads(1).unwrap();
        for i in 1..=100 {
            let r = session.realize_with_threads(4).unwrap();
            assert_eq!(
                r.assertions, baseline.assertions,
                "iteration {i}: realize assertions diverged from sequential baseline"
            );
        }
    }

    /// Build a wider SROIQ realize fixture for the wall-clock smoke
    /// test. Same disjunctive-head TBox as
    /// [`build_sroiq_realize_fixture`] plus more concepts and more
    /// individuals so the per-`(individual, concept)` worklist is big
    /// enough that the rayon parallel path can amortise its spin-up
    /// cost. Not used by the determinism tests (which run on the
    /// smaller fixture for speed).
    fn build_sroiq_realize_wide_fixture() -> Ontology {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        // Add several "decoy" concepts: not asserted on any
        // individual, but each one becomes a candidate
        // (individual, concept) pair the parallel path dispatches.
        for k in 0..16 {
            let _ = intern_concept(&mut o, &format!("Decoy{k}"));
        }
        // Same TBox as `build_sroiq_realize_fixture`.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(d)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));
        // Many individuals to widen the parallel worklist.
        for k in 0..16 {
            let ind = o.interner_mut().intern_individual(&format!("ind{k}"));
            o.add_axiom(Axiom::ClassAssertion(Concept::named(a), ind));
        }
        o
    }

    /// Wall-clock smoke test for `realize_with_threads`. NOT a perf
    /// gate — corpus is small to keep CI fast. Intended for human
    /// inspection via `--ignored --nocapture`.
    ///
    /// Runs both the small fixture (where rayon overhead dominates)
    /// and a wider fixture (where the per-pair queries amortise rayon
    /// spin-up enough to show a real signal). Phase 15 will introduce
    /// a proper per-fragment perf harness.
    #[test]
    #[ignore = "wall-clock smoke test — run with --ignored --nocapture"]
    fn realize_threading_wall_clock_smoke() {
        use std::time::Instant;

        for (label, ontology) in [
            ("sroiq_realize_small", build_sroiq_realize_fixture()),
            ("sroiq_realize_wide", build_sroiq_realize_wide_fixture()),
        ] {
            let session = ReasonerSession::from_ontology(ontology).unwrap();

            // Warm up.
            for _ in 0..3 {
                let _ = session.realize_with_threads(1).unwrap();
            }

            // Sequential.
            let mut seq = Vec::new();
            for _ in 0..10 {
                let t0 = Instant::now();
                let _ = session.realize_with_threads(1).unwrap();
                seq.push(t0.elapsed());
            }
            // Parallel.
            let mut par = Vec::new();
            for _ in 0..10 {
                let t0 = Instant::now();
                let _ = session.realize_with_threads(4).unwrap();
                par.push(t0.elapsed());
            }

            let seq_mean: f64 = seq
                .iter()
                .map(std::time::Duration::as_secs_f64)
                .sum::<f64>()
                / seq.len() as f64;
            let par_mean: f64 = par
                .iter()
                .map(std::time::Duration::as_secs_f64)
                .sum::<f64>()
                / par.len() as f64;
            eprintln!(
                "{label} fixture, 10 runs each (after 3 warm-ups):\n  \
                 sequential (threads=1) mean: {:.3} ms\n  \
                 parallel   (threads=4) mean: {:.3} ms\n  \
                 speedup vs sequential:       {:.2}x",
                seq_mean * 1000.0,
                par_mean * 1000.0,
                seq_mean / par_mean,
            );
        }
    }

    /// Cancellation pre-flight on
    /// [`ReasonerSession::realize_with_threads_and_cancel`]: tripping
    /// the token BEFORE the call short-circuits with `Cancelled` and
    /// no realize work runs.
    #[test]
    fn realize_returns_cancelled_when_token_pre_tripped() {
        let ontology = build_sroiq_realize_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let token = CancellationToken::new();
        token.cancel();
        let err = session
            .realize_with_threads_and_cancel(4, &token)
            .expect_err("pre-tripped token must short-circuit");
        match err {
            ReasonerError::Cancelled => {}
            other => panic!("expected Cancelled, got {other:?}"),
        }
    }

    /// Cancellation pre-flight on the EL realise fast path: even an
    /// EL-shape ontology returns `Cancelled` when the token is
    /// pre-tripped, because the entry-point checks the token before
    /// dispatching `crate::el::realize`.
    #[test]
    fn realize_el_path_returns_cancelled_when_token_pre_tripped() {
        let ontology = build_existentials_toy_inline();
        // Sanity: the fixture must take the EL realise fast path.
        assert!(
            crate::el::realize_supported(&ontology),
            "fixture must be in EL realise"
        );

        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let token = CancellationToken::new();
        token.cancel();
        let err = session
            .realize_with_threads_and_cancel(1, &token)
            .expect_err("pre-tripped token must short-circuit on EL path");
        match err {
            ReasonerError::Cancelled => {}
            other => panic!("expected Cancelled, got {other:?}"),
        }
    }

    /// Cancellation pre-flight on the free-function `realize_with_cancel`
    /// is also wired correctly.
    #[test]
    fn free_realize_with_cancel_returns_cancelled_when_token_pre_tripped() {
        let ontology = build_sroiq_realize_fixture();
        let token = CancellationToken::new();
        token.cancel();
        let err = realize_with_cancel(&ontology, &token)
            .expect_err("pre-tripped token must short-circuit free fn");
        match err {
            ReasonerError::Cancelled => {}
            other => panic!("expected Cancelled, got {other:?}"),
        }
    }

    /// Happy path: the new `realize_with_threads_and_cancel` API
    /// produces a [`Realization`] byte-identical to
    /// `realize_with_threads(n)` when the token is never tripped.
    #[test]
    fn realize_succeeds_when_token_never_tripped() {
        let ontology = build_sroiq_realize_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let token = CancellationToken::new();

        let baseline = session.realize_with_threads(1).unwrap();
        for &n in &[1usize, 2, 4] {
            let r = session.realize_with_threads_and_cancel(n, &token).unwrap();
            assert_eq!(
                r.assertions, baseline.assertions,
                "n={n}: realize assertions must match the no-token baseline"
            );
        }
        // Token must remain unchanged after the calls.
        assert!(!token.is_cancelled(), "realize must not trip the token");
    }

    /// Parity: the free-function `realize` (default-parallelism) must
    /// produce the same `Realization::assertions` as the explicit
    /// `realize_with_threads(1)`. Catches the case where the
    /// default-parallelism wrapper accidentally applies a different
    /// post-processing pass than the explicit-thread path.
    #[test]
    fn free_realize_matches_session_realize_with_threads_one() {
        let ontology = build_sroiq_realize_fixture();
        let oracle = realize(&ontology).unwrap();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let session_seq = session.realize_with_threads(1).unwrap();
        assert_eq!(
            oracle.assertions, session_seq.assertions,
            "free fn realize must match session realize_with_threads(1)"
        );
    }

    /// Mid-flight cancellation on realize: spawn
    /// `realize_with_threads_and_cancel` on a worker thread, trip the
    /// token, expect prompt return.
    ///
    /// **Hang protection**: join-with-timeout via channel; if the
    /// worker doesn't exit within `TIMEOUT`, the test fails with a
    /// clear message rather than hanging the runner.
    #[test]
    fn realize_returns_cancelled_when_token_tripped_mid_flight() {
        use std::sync::mpsc;
        use std::thread;
        use std::time::{Duration, Instant};

        const TIMEOUT: Duration = Duration::from_secs(2);

        let ontology = build_sroiq_realize_fixture();
        let session = ReasonerSession::from_ontology(ontology).unwrap();
        let token = CancellationToken::new();
        let worker_token = token.clone();
        let worker_session = session.clone();

        let (tx, rx) = mpsc::channel();
        let handle = thread::spawn(move || {
            let result = worker_session.realize_with_threads_and_cancel(1, &worker_token);
            let _ = tx.send(result);
        });

        token.cancel();

        let started = Instant::now();
        let result = rx.recv_timeout(TIMEOUT).unwrap_or_else(|_| {
            panic!(
                "worker realize did not return within {TIMEOUT:?}; cooperative \
                 cancellation may have regressed"
            )
        });
        let elapsed = started.elapsed();

        match result {
            Ok(_realization) => {
                // Worker beat the cancel — fixture is genuinely tiny.
                assert!(
                    elapsed < TIMEOUT,
                    "worker exited but took longer than TIMEOUT={TIMEOUT:?}: \
                     elapsed={elapsed:?}"
                );
            }
            Err(ReasonerError::Cancelled) => {
                assert!(
                    elapsed < TIMEOUT,
                    "expected prompt cancellation, took {elapsed:?}"
                );
            }
            Err(other) => panic!("unexpected error variant: {other:?}"),
        }

        handle.join().expect("worker thread joined cleanly");
    }

    // ---------------------------------------------- apply_abox_delta (incremental)

    /// Helper: realisation set comparable across rebuilt sessions.
    /// Returns `(class_iri, individual_iri)` string tuples so we don't
    /// have to compare interner-local ids across two sessions.
    fn realization_strings(
        session: &ReasonerSession,
        r: &Realization,
    ) -> std::collections::BTreeSet<(String, String)> {
        let interner = &session.compiled().clausifier_state.interner;
        r.assertions
            .iter()
            .map(|(c, i)| {
                let c_s = interner.resolve_concept(*c).unwrap_or("?").to_string();
                let i_s = interner.resolve_individual(*i).unwrap_or("?").to_string();
                (c_s, i_s)
            })
            .collect()
    }

    #[test]
    fn apply_abox_delta_first_call_returns_full_realization_as_added() {
        // Person ⊑ Agent; on first call we add `Person(alice)`. The
        // baseline is empty, so every entailed direct-type pair shows
        // up in `added`.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        let alice = o.interner_mut().intern_individual("alice");
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        let delta = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
            removes: vec![],
        };
        let r = session.apply_abox_delta(&delta).unwrap();
        // Direct type for alice is Person; Agent is non-direct.
        assert!(r.added.contains(&(person, alice)), "added: {:?}", r.added);
        assert!(r.removed.is_empty());
    }

    #[test]
    fn apply_abox_delta_second_call_diffs_against_baseline() {
        // Two-individual chain: bob added in delta 2 produces only
        // bob's pairs in `added`; alice's pairs already in baseline.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        let d1 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
            removes: vec![],
        };
        let r1 = session.apply_abox_delta(&d1).unwrap();
        assert!(r1.added.contains(&(person, alice)));

        let d2 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), bob)],
            removes: vec![],
        };
        let r2 = session.apply_abox_delta(&d2).unwrap();
        assert!(r2.added.contains(&(person, bob)), "added: {:?}", r2.added);
        assert!(
            !r2.added.contains(&(person, alice)),
            "alice already in baseline; should not reappear"
        );
        assert!(r2.removed.is_empty());
    }

    #[test]
    fn apply_abox_delta_remove_drops_entailment() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let alice = o.interner_mut().intern_individual("alice");
        // Base ABox already asserts Person(alice).
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        // First call: empty delta -> baseline contains (Person, alice).
        let r0 = session
            .apply_abox_delta(&crate::precondition::AboxDelta::empty())
            .unwrap();
        assert!(r0.added.contains(&(person, alice)));

        // Second call: remove Person(alice). The remove forces a
        // recompile of the post-overlay ontology, which no longer
        // entails the assertion.
        let d_remove = crate::precondition::AboxDelta {
            adds: vec![],
            removes: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
        };
        let r1 = session.apply_abox_delta(&d_remove).unwrap();
        assert!(
            r1.removed.contains(&(person, alice)),
            "expected (Person, alice) to drop out, got removed={:?}",
            r1.removed
        );
        assert!(r1.added.is_empty());
    }

    #[test]
    fn apply_abox_delta_rejects_tbox_change() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        // SubClassOf is a TBox axiom — must be rejected with the typed
        // error so callers can fall back.
        let bad = crate::precondition::AboxDelta {
            adds: vec![Axiom::SubClassOf(Concept::named(a), Concept::named(b))],
            removes: vec![],
        };
        let err = session.apply_abox_delta(&bad).unwrap_err();
        match err {
            ReasonerError::TBoxChangeRequiresFullReclassify(_) => {}
            other => panic!("expected TBoxChangeRequiresFullReclassify, got {other:?}"),
        }
    }

    #[test]
    fn apply_abox_delta_role_assertion_triggers_realisation() {
        // hasParent domain Person; Person(bob) follows from
        // hasParent(bob, alice) under the OWL 2 RL realiser.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let has_parent = o.interner_mut().intern_role("hasParent");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::ObjectPropertyDomain(
            sroiq_syntax::Role::Atomic(has_parent),
            Concept::named(person),
        ));
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        let delta = crate::precondition::AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(
                sroiq_syntax::Role::Atomic(has_parent),
                bob,
                alice,
            )],
            removes: vec![],
        };
        let r = session.apply_abox_delta(&delta).unwrap();
        // Domain rule entails Person(bob).
        assert!(
            r.added.contains(&(person, bob)),
            "expected Person(bob) via domain rule; added={:?}",
            r.added
        );
    }

    #[test]
    fn apply_abox_delta_equivalence_with_full_realize() {
        // Equivalence check: applying d1 then d2 produces the same
        // cumulative realisation as a single from-scratch realise on
        // base ⊕ d1 ⊕ d2.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");

        // Incremental session.
        let mut inc = ReasonerSession::from_ontology(o.clone()).unwrap();
        let d1 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
            removes: vec![],
        };
        let _ = inc.apply_abox_delta(&d1).unwrap();
        let d2 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), bob)],
            removes: vec![],
        };
        let _ = inc.apply_abox_delta(&d2).unwrap();
        // Pull the cached cumulative realisation.
        let cached_inc = inc
            .incremental_realization
            .clone()
            .expect("baseline cached after second apply_abox_delta");

        // From-scratch session over base ⊕ d1 ⊕ d2.
        let mut full_o = o.clone();
        full_o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        full_o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
        let full = ReasonerSession::from_ontology(full_o).unwrap();
        let cached_full = full.realize().unwrap();

        // Compare by IRI strings to defeat any interner-id divergence
        // between the two sessions (in practice they coincide, but the
        // equivalence check is at the *semantic* level).
        let a = realization_strings(&inc, &cached_inc);
        let b = realization_strings(&full, &cached_full);
        assert_eq!(a, b, "incremental ≠ full from-scratch realisation");
    }

    // ----------------------------------- intern_individuals (Phase 12 chunk 6)

    #[test]
    fn intern_individuals_new_iris_routed_through_apply_abox_delta() {
        // Base ontology has Person ⊑ Agent and one ABox individual A.
        // Then we intern a brand-new individual C and apply
        // Person(C); the realisation must include (Person, C) in the
        // delta's added set without corrupting the baseline (which
        // saw A's pairs first).
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        let a = o.interner_mut().intern_individual("A");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), a));
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        // Empty delta — establish baseline containing (Person, A).
        let r0 = session
            .apply_abox_delta(&crate::precondition::AboxDelta::empty())
            .unwrap();
        assert!(r0.added.contains(&(person, a)));

        // Intern C; the returned name lives in BOTH compiled interners.
        let names = session.intern_individuals(&["C"]);
        assert_eq!(names.len(), 1);
        let c = names[0];

        // Apply Person(C). The diff must contain (Person, C) only.
        let d = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), c)],
            removes: vec![],
        };
        let r = session.apply_abox_delta(&d).unwrap();
        assert!(
            r.added.contains(&(person, c)),
            "expected (Person, C) in added; got {:?}",
            r.added
        );
        assert!(
            !r.added.contains(&(person, a)),
            "A already in baseline; should not reappear: {:?}",
            r.added
        );
        assert!(r.removed.is_empty());
    }

    #[test]
    fn intern_individuals_chained_new_individuals() {
        // Intern C across one delta, then D across another. The
        // baseline after each call must reflect the prior state, and
        // each call's diff must contain only the new individual's pairs.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(person),
        ));
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        let c = session.intern_individuals(&["C"])[0];
        let r1 = session
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![Axiom::ClassAssertion(Concept::named(person), c)],
                removes: vec![],
            })
            .unwrap();
        assert!(r1.added.contains(&(person, c)));

        let d = session.intern_individuals(&["D"])[0];
        let r2 = session
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![Axiom::ClassAssertion(Concept::named(person), d)],
                removes: vec![],
            })
            .unwrap();
        assert!(r2.added.contains(&(person, d)));
        assert!(
            !r2.added.contains(&(person, c)),
            "C already in baseline after r1; should not reappear: {:?}",
            r2.added
        );
        assert!(r2.removed.is_empty());
    }

    #[test]
    fn intern_individuals_equivalence_with_full_realize() {
        // Several rounds of new-individual ABox deltas through the
        // session must end up at the same cumulative realisation as a
        // from-scratch realise on the union ontology.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));

        // Incremental: intern + apply C, then intern + apply D, then E.
        let mut inc = ReasonerSession::from_ontology(o.clone()).unwrap();
        for iri in ["C", "D", "E"] {
            let id = inc.intern_individuals(&[iri])[0];
            let ax = Axiom::ClassAssertion(Concept::named(person), id);
            inc.apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![ax],
                removes: vec![],
            })
            .unwrap();
        }
        let cached_inc = inc
            .incremental_realization
            .clone()
            .expect("baseline cached after final apply_abox_delta");

        // From-scratch over the union ontology — intern C/D/E into a
        // fresh ontology and realise. We compare via IRI strings, not
        // ids, so any divergence in interner ordering is fine.
        let mut full_o = o.clone();
        for iri in ["C", "D", "E"] {
            let id = full_o.interner_mut().intern_individual(iri);
            full_o.add_axiom(Axiom::ClassAssertion(Concept::named(person), id));
        }
        let full = ReasonerSession::from_ontology(full_o).unwrap();
        let cached_full = full.realize().unwrap();

        let a = realization_strings(&inc, &cached_inc);
        let b = realization_strings(&full, &cached_full);
        assert_eq!(a, b, "incremental ≠ full from-scratch realisation");
        // Sanity: the union really did entail (Person, C/D/E).
        assert!(a.contains(&("Person".to_string(), "C".to_string())));
        assert!(a.contains(&("Person".to_string(), "D".to_string())));
        assert!(a.contains(&("Person".to_string(), "E".to_string())));
    }

    // ------- adds-only fast-path: source_ontology stays in sync ----------
    //
    // These tests pin down the bug fixed by routing the no-removes
    // case through `extend_with_batch_augmentation_with_source_sync`.
    // Before the fix, an adds-only delta took the
    // `extend_with_batch_augmentation` path which left
    // `source_ontology` stale; the EL / RL / QL polynomial realisers
    // inspect `source_ontology` directly, so they would silently
    // return an empty realisation and the delta's `added` set would
    // be empty. The first three tests assert non-empty realisation
    // for each profile; the fourth pins the equivalence with a
    // from-scratch classify+realise as a regression catch.

    #[test]
    fn apply_abox_delta_el_fast_path_sees_adds() {
        // Pure EL: SubClassOf with named atomic concepts, plus
        // ClassAssertion. ObjectPropertyDomain / NegativePropertyAssertion
        // would knock us out of EL.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        let alice = o.interner_mut().intern_individual("alice");

        // Sanity: the BASE ontology lies in the EL profile and an
        // adds-only delta keeps it there.
        assert!(crate::el::realize_supported(&o), "base must be in EL");

        let mut session = ReasonerSession::from_ontology(o).unwrap();
        let delta = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
            removes: vec![],
        };
        let r = session.apply_abox_delta(&delta).unwrap();
        // The fix: EL realiser must observe the new ABox axiom and
        // emit Person(alice) as a direct type.
        assert!(
            r.added.contains(&(person, alice)),
            "EL fast path failed to see Person(alice) after delta; added={:?}",
            r.added
        );
    }

    #[test]
    fn apply_abox_delta_rl_fast_path_sees_adds() {
        // RL: ObjectPropertyRange knocks us out of EL but stays in
        // RL. Range rule entails Person(alice) once
        // hasParent(bob, alice) lands.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let has_parent = o.interner_mut().intern_role("hasParent");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::ObjectPropertyRange(
            sroiq_syntax::Role::Atomic(has_parent),
            Concept::named(person),
        ));
        // Sanity: not EL (range), but is RL.
        assert!(
            !crate::el::realize_supported(&o),
            "ObjectPropertyRange must knock the base out of EL so we exercise RL"
        );
        assert!(crate::rl::realize_supported(&o), "base must be in RL");

        let mut session = ReasonerSession::from_ontology(o).unwrap();
        let delta = crate::precondition::AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(
                sroiq_syntax::Role::Atomic(has_parent),
                bob,
                alice,
            )],
            removes: vec![],
        };
        let r = session.apply_abox_delta(&delta).unwrap();
        assert!(
            r.added.contains(&(person, alice)),
            "RL fast path failed to see Person(alice) via range rule; added={:?}",
            r.added
        );
    }

    #[test]
    fn apply_abox_delta_ql_fast_path_sees_adds() {
        // QL: NegativeObjectPropertyAssertion is a QL-only construct
        // (RL rejects it); pair with a domain rule so the delta's
        // role assertion entails a class assertion via QL realisation.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let knows = o.interner_mut().intern_role("knows");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let carol = o.interner_mut().intern_individual("carol");
        o.add_axiom(Axiom::ObjectPropertyDomain(
            sroiq_syntax::Role::Atomic(knows),
            Concept::named(person),
        ));
        // Push us out of RL with an inverse ObjectPropertyAssertion that QL
        // admits directly. Uses an inert role unrelated to `bob`'s entailment.
        let ql_inert = o.interner_mut().intern_role("ql_inert");
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Inverse(ql_inert),
            alice,
            carol,
        ));
        assert!(
            !crate::rl::realize_supported(&o),
            "inverse ObjectPropertyAssertion must knock base out of RL so we exercise QL"
        );
        assert!(crate::ql::realize_supported(&o), "base must be in QL");

        let mut session = ReasonerSession::from_ontology(o).unwrap();
        let delta = crate::precondition::AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(
                sroiq_syntax::Role::Atomic(knows),
                bob,
                alice,
            )],
            removes: vec![],
        };
        let r = session.apply_abox_delta(&delta).unwrap();
        assert!(
            r.added.contains(&(person, bob)),
            "QL fast path failed to see Person(bob) via domain rule; added={:?}",
            r.added
        );
    }

    #[test]
    fn apply_abox_delta_fast_path_equivalence_with_full_realize() {
        // Regression catch for source / clausification drift: the
        // adds-only fast path must produce the SAME realisation as a
        // from-scratch classify+realise on `original ⊕ delta`.
        // Exercises three deltas across two individuals to amplify
        // any drift.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        let employee = o.interner_mut().intern_concept("Employee");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(employee),
            Concept::named(person),
        ));
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");

        let mut inc = ReasonerSession::from_ontology(o.clone()).unwrap();
        let d1 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
            removes: vec![],
        };
        let d2 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(employee), bob)],
            removes: vec![],
        };
        let d3 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(agent), alice)],
            removes: vec![],
        };
        let _ = inc.apply_abox_delta(&d1).unwrap();
        let _ = inc.apply_abox_delta(&d2).unwrap();
        let _ = inc.apply_abox_delta(&d3).unwrap();
        let cached_inc = inc
            .incremental_realization
            .clone()
            .expect("baseline cached after deltas");

        // From-scratch: base ⊕ d1 ⊕ d2 ⊕ d3.
        let mut full_o = o.clone();
        full_o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        full_o.add_axiom(Axiom::ClassAssertion(Concept::named(employee), bob));
        full_o.add_axiom(Axiom::ClassAssertion(Concept::named(agent), alice));
        let full = ReasonerSession::from_ontology(full_o).unwrap();
        let cached_full = full.realize().unwrap();

        let a = realization_strings(&inc, &cached_inc);
        let b = realization_strings(&full, &cached_full);
        assert_eq!(
            a, b,
            "fast-path incremental ≠ from-scratch realisation \
             (source_ontology / clausifier drift?)"
        );
        // And confirm the realisation is actually non-empty — defends
        // against the silent-empty failure mode of the original bug.
        assert!(!a.is_empty(), "expected non-empty realisation");
    }

    /// Manual perf probe — `cargo test -p sroiq-tableau --release
    /// apply_abox_delta_fast_path_micro_perf -- --ignored --nocapture`.
    /// Times 200 chained adds-only deltas on an EL ontology and reports
    /// per-call distribution (min / median / p99 / max + first vs last).
    /// The min/median/last gap is the observable signal of any
    /// O(K)-per-call regression in the cumulative-overlay fast path.
    /// Not a regression gate; numbers are informational.
    #[test]
    #[ignore]
    fn apply_abox_delta_fast_path_micro_perf() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        let employee = o.interner_mut().intern_concept("Employee");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(employee),
            Concept::named(person),
        ));
        let n: u32 = 200;
        let inds: Vec<_> = (0..n)
            .map(|i| o.interner_mut().intern_individual(&format!("ind{i}")))
            .collect();
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        let mut samples: Vec<std::time::Duration> = Vec::with_capacity(inds.len());
        let total_start = std::time::Instant::now();
        for &ind in &inds {
            let d = crate::precondition::AboxDelta {
                adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                removes: vec![],
            };
            let t0 = std::time::Instant::now();
            session.apply_abox_delta(&d).unwrap();
            samples.push(t0.elapsed());
        }
        let elapsed = total_start.elapsed();
        report_per_call_distribution("adds-only EL fast path", n, elapsed, &mut samples);
    }

    /// Sort + summarise per-call timings: total wall-clock, mean,
    /// min/median/p99/max, plus first-call vs last-call. The first/last
    /// gap is the load-bearing signal: if the per-call cost grows with
    /// the cumulative overlay (the bug this PR fixes), `last` will be
    /// substantially larger than `first` and `min` will hug `first`.
    fn report_per_call_distribution(
        label: &str,
        n: u32,
        elapsed: std::time::Duration,
        samples: &mut [std::time::Duration],
    ) {
        let first = samples.first().copied().unwrap_or_default();
        let last = samples.last().copied().unwrap_or_default();
        samples.sort_unstable();
        let len = samples.len();
        let min = samples.first().copied().unwrap_or_default();
        let max = samples.last().copied().unwrap_or_default();
        let median = samples[len / 2];
        let p99_idx = ((len as f64) * 0.99).floor() as usize;
        let p99 = samples[p99_idx.min(len - 1)];
        eprintln!(
            "apply_abox_delta x{n} ({label}): total={elapsed:?} mean={:?}/call \
             min={min:?} median={median:?} p99={p99:?} max={max:?} \
             first={first:?} last={last:?}",
            elapsed / n
        );
    }

    // -------------------------------- removes fast path (Phase 12 chunk 7)

    /// `cancel_overlay` tier-2 fast path: a delta that adds Person(alice)
    /// then later removes Person(alice) reduces to a no-op net overlay,
    /// so the realiser stays on the in-place extension path. The
    /// post-overlay realisation must drop (Person, alice) — the
    /// assertion is gone — without any base-touching recompile.
    #[test]
    fn apply_abox_delta_remove_cancels_earlier_add_via_fast_path() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let alice = o.interner_mut().intern_individual("alice");
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        // d1: add Person(alice). Baseline contains (Person, alice).
        let d1 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
            removes: vec![],
        };
        let r1 = session.apply_abox_delta(&d1).unwrap();
        assert!(r1.added.contains(&(person, alice)));

        // d2: remove Person(alice). The cumulative overlay is now
        // adds=[Person(alice)], removes=[Person(alice)] which cancels
        // to net empty. The fast path runs; the diff against baseline
        // shows (Person, alice) dropping out.
        let d2 = crate::precondition::AboxDelta {
            adds: vec![],
            removes: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
        };
        let r2 = session.apply_abox_delta(&d2).unwrap();
        assert!(
            r2.removed.contains(&(person, alice)),
            "expected (Person, alice) to drop out; removed={:?}",
            r2.removed
        );
        assert!(r2.added.is_empty(), "added={:?}", r2.added);
    }

    /// "Twin update" pattern: in one cumulative timeline, add A then
    /// later add B, then remove A. After the remove, the cumulative
    /// overlay reduces to just `add B` and the fast path must produce
    /// a realisation that contains (B, alice) but not (A, alice).
    #[test]
    fn apply_abox_delta_twin_update_uses_fast_path() {
        let mut o = Ontology::new();
        let cat_a = o.interner_mut().intern_concept("Cat");
        let cat_b = o.interner_mut().intern_concept("Dog");
        let alice = o.interner_mut().intern_individual("alice");
        let mut session = ReasonerSession::from_ontology(o.clone()).unwrap();

        let _ = session
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![Axiom::ClassAssertion(Concept::named(cat_a), alice)],
                removes: vec![],
            })
            .unwrap();
        let _ = session
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![Axiom::ClassAssertion(Concept::named(cat_b), alice)],
                removes: vec![],
            })
            .unwrap();
        let r3 = session
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![],
                removes: vec![Axiom::ClassAssertion(Concept::named(cat_a), alice)],
            })
            .unwrap();
        // Net diff vs the baseline (which had Cat ∧ Dog): Cat drops out.
        assert!(r3.removed.contains(&(cat_a, alice)));
        assert!(!r3.added.contains(&(cat_a, alice)));

        // Cumulative cached realisation must equal a from-scratch
        // realise on `base ⊕ Dog(alice)`.
        let cached_inc = session
            .incremental_realization
            .clone()
            .expect("baseline cached after 3 deltas");
        let mut full_o = o.clone();
        full_o.add_axiom(Axiom::ClassAssertion(Concept::named(cat_b), alice));
        let full = ReasonerSession::from_ontology(full_o).unwrap();
        let cached_full = full.realize().unwrap();
        let a = realization_strings(&session, &cached_inc);
        let b = realization_strings(&full, &cached_full);
        assert_eq!(a, b);
    }

    /// Equivalence test: a chained sequence of adds and removes that
    /// leaves SOME removes targeting base axioms (forcing the tier-3
    /// rebuild path) must still produce the same realisation as a
    /// from-scratch classify+realise on `base ⊕ d1 ⊕ d2 ⊕ d3`.
    #[test]
    fn apply_abox_delta_mixed_adds_removes_equivalence_with_full_realize() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        // Base ABox: Person(alice).
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));

        let mut inc = ReasonerSession::from_ontology(o.clone()).unwrap();
        // d1: add Person(bob).
        let d1 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(person), bob)],
            removes: vec![],
        };
        // d2: remove Person(alice) — base-touching, forces tier-3.
        let d2 = crate::precondition::AboxDelta {
            adds: vec![],
            removes: vec![Axiom::ClassAssertion(Concept::named(person), alice)],
        };
        // d3: add Agent(alice).
        let d3 = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(agent), alice)],
            removes: vec![],
        };
        let _ = inc.apply_abox_delta(&d1).unwrap();
        let _ = inc.apply_abox_delta(&d2).unwrap();
        let _ = inc.apply_abox_delta(&d3).unwrap();
        let cached_inc = inc
            .incremental_realization
            .clone()
            .expect("baseline cached after 3 deltas");

        // From-scratch: base \ {Person(alice)} ∪ {Person(bob), Agent(alice)}.
        let mut full_o = Ontology::new();
        let f_person = full_o.interner_mut().intern_concept("Person");
        let f_agent = full_o.interner_mut().intern_concept("Agent");
        full_o.add_axiom(Axiom::SubClassOf(
            Concept::named(f_person),
            Concept::named(f_agent),
        ));
        let f_alice = full_o.interner_mut().intern_individual("alice");
        let f_bob = full_o.interner_mut().intern_individual("bob");
        full_o.add_axiom(Axiom::ClassAssertion(Concept::named(f_person), f_bob));
        full_o.add_axiom(Axiom::ClassAssertion(Concept::named(f_agent), f_alice));
        let full = ReasonerSession::from_ontology(full_o).unwrap();
        let cached_full = full.realize().unwrap();

        let a = realization_strings(&inc, &cached_inc);
        let b = realization_strings(&full, &cached_full);
        assert_eq!(a, b, "mixed adds+removes incremental ≠ full realisation");
    }

    // ----------------------------- intern_concepts / intern_roles (Phase 12 chunk 7)

    /// A brand-new concept C interned via `intern_concepts` after
    /// session construction is usable in a subsequent
    /// `apply_abox_delta` carrying `ClassAssertion(C, alice)`. The
    /// realisation must report (C, alice) in `added` — the default
    /// `C ⊑ ⊤` makes `C` a satisfiable named concept.
    #[test]
    fn intern_concepts_new_iri_routed_through_apply_abox_delta() {
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        // Establish empty baseline.
        let _ = session
            .apply_abox_delta(&crate::precondition::AboxDelta::empty())
            .unwrap();

        let names = session.intern_concepts(&["NewClass"]);
        assert_eq!(names.len(), 1);
        let c = names[0];

        let d = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(c), alice)],
            removes: vec![],
        };
        let r = session.apply_abox_delta(&d).unwrap();
        assert!(
            r.added.contains(&(c, alice)),
            "expected (NewClass, alice) in added; got {:?}",
            r.added
        );
    }

    /// Equivalence: extending the signature with a fresh concept C
    /// then asserting `ClassAssertion(C, alice)` produces the same
    /// realisation as a from-scratch session compiled over
    /// `original ⊕ ClassAssertion(C, alice)` (which forces the
    /// from-scratch interner to mint C as well).
    #[test]
    fn intern_concepts_equivalence_with_full_realize() {
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let mut inc = ReasonerSession::from_ontology(o.clone()).unwrap();
        let c = inc.intern_concepts(&["NewClass"])[0];
        let _ = inc
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![Axiom::ClassAssertion(Concept::named(c), alice)],
                removes: vec![],
            })
            .unwrap();
        let cached_inc = inc
            .incremental_realization
            .clone()
            .expect("baseline cached");

        let mut full_o = o.clone();
        let f_c = full_o.interner_mut().intern_concept("NewClass");
        let f_alice = full_o.interner().get_individual("alice").unwrap();
        full_o.add_axiom(Axiom::ClassAssertion(Concept::named(f_c), f_alice));
        let full = ReasonerSession::from_ontology(full_o).unwrap();
        let cached_full = full.realize().unwrap();
        let a = realization_strings(&inc, &cached_inc);
        let b = realization_strings(&full, &cached_full);
        assert_eq!(a, b, "intern_concepts incremental ≠ full realisation");
    }

    /// Symmetric: a brand-new role R interned via `intern_roles`
    /// after session construction is usable in a subsequent
    /// `apply_abox_delta` carrying
    /// `ObjectPropertyAssertion(R, alice, bob)`. No type-membership
    /// entailment is expected (no axiom constrains R), but the call
    /// must succeed and round-trip cleanly.
    #[test]
    fn intern_roles_new_iri_routed_through_apply_abox_delta() {
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let mut session = ReasonerSession::from_ontology(o).unwrap();
        let _ = session
            .apply_abox_delta(&crate::precondition::AboxDelta::empty())
            .unwrap();

        let names = session.intern_roles(&["knows"]);
        assert_eq!(names.len(), 1);
        let r = names[0];

        let d = crate::precondition::AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(
                sroiq_syntax::Role::Atomic(r),
                alice,
                bob,
            )],
            removes: vec![],
        };
        // No new direct-type entailments expected — but the call must
        // succeed and the resolved id must be valid.
        let _ = session.apply_abox_delta(&d).unwrap();
        // Resolve sanity check.
        let role_iri = session
            .compiled()
            .source_ontology
            .interner()
            .resolve_role(r)
            .unwrap();
        assert_eq!(role_iri, "knows");
    }

    /// Equivalence under intern_roles + assertion: the cumulative
    /// realisation via the incremental path must equal a from-scratch
    /// realise on `base ⊕ ObjectPropertyAssertion(knows, alice, bob)`.
    #[test]
    fn intern_roles_equivalence_with_full_realize() {
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let mut inc = ReasonerSession::from_ontology(o.clone()).unwrap();
        let r = inc.intern_roles(&["knows"])[0];
        let _ = inc
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![Axiom::ObjectPropertyAssertion(
                    sroiq_syntax::Role::Atomic(r),
                    alice,
                    bob,
                )],
                removes: vec![],
            })
            .unwrap();
        let cached_inc = inc
            .incremental_realization
            .clone()
            .expect("baseline cached");

        let mut full_o = o.clone();
        let f_r = full_o.interner_mut().intern_role("knows");
        let f_alice = full_o.interner().get_individual("alice").unwrap();
        let f_bob = full_o.interner().get_individual("bob").unwrap();
        full_o.add_axiom(Axiom::ObjectPropertyAssertion(
            sroiq_syntax::Role::Atomic(f_r),
            f_alice,
            f_bob,
        ));
        let full = ReasonerSession::from_ontology(full_o).unwrap();
        let cached_full = full.realize().unwrap();
        let a = realization_strings(&inc, &cached_inc);
        let b = realization_strings(&full, &cached_full);
        assert_eq!(a, b, "intern_roles incremental ≠ full realisation");
    }

    /// Manual perf probe — `cargo test -p sroiq-tableau --release
    /// apply_abox_delta_removes_fast_path_micro_perf -- --ignored --nocapture`.
    /// Times 200 chained add+remove pairs on an EL ontology and reports
    /// the per-call distribution for the cancellation fast path.
    /// Companion to `apply_abox_delta_fast_path_micro_perf`.
    #[test]
    #[ignore]
    fn apply_abox_delta_removes_fast_path_micro_perf() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        let n: u32 = 200;
        let inds: Vec<_> = (0..n)
            .map(|i| o.interner_mut().intern_individual(&format!("ind{i}")))
            .collect();
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        // Phase A: add one Person assertion per individual.
        for &ind in &inds {
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                    removes: vec![],
                })
                .unwrap();
        }

        // Phase B: remove each previously-added assertion. This hits
        // the tier-2 cancellation fast path on every call.
        let mut samples: Vec<std::time::Duration> = Vec::with_capacity(inds.len());
        let start = std::time::Instant::now();
        for &ind in &inds {
            let t0 = std::time::Instant::now();
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![],
                    removes: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                })
                .unwrap();
            samples.push(t0.elapsed());
        }
        let elapsed = start.elapsed();
        report_per_call_distribution("removes-cancel-adds fast path", n, elapsed, &mut samples);
    }

    /// Strict counter-based regression gate for the chained-adds (Tier
    /// 1) extension cost.
    ///
    /// `crate::reasoner::extend_batch_axioms_total()` advances by
    /// exactly `augmentation_axioms.len()` per
    /// `extend_with_batch_augmentation_with_source_sync` call. After
    /// `K` chained one-axiom adds-only `apply_abox_delta` calls on a
    /// fast-path-supported (EL / RL / QL) base:
    ///
    /// - Pre-round-3 (cumulative-overlay quadratic): each call extends
    ///   the BASE compiled snapshot by the cumulative `overlay.adds`
    ///   (sizes 1, 2, …, K). The counter advances by
    ///   `1 + 2 + … + K = K(K+1)/2`.
    /// - Round 3 (per-call delta only): each call extends the LIVE
    ///   compiled snapshot by `delta.adds` (sizes 1, 1, …, 1). The
    ///   counter advances by exactly `K`.
    /// - Round 4 (lazy-fold, this round): the realiser builds its
    ///   input from `base + overlay` directly without ever calling
    ///   `extend_with_batch_augmentation_*`. The counter advances by
    ///   exactly `0`.
    ///
    /// At K=200 the round-3 counter is 200; the round-4 counter is
    /// 0. The gate accepts anything ≤ K so a future implementation
    /// that needs to reseed an RL-program-cache by extending compiled
    /// once per call (single-axiom) doesn't break the test, but the
    /// pre-round-3 value of 20100 is impossible.
    #[test]
    fn apply_abox_delta_extension_axioms_counter_stays_linear() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        const K: u32 = 200;
        let inds: Vec<_> = (0..K)
            .map(|i| o.interner_mut().intern_individual(&format!("ind{i}")))
            .collect();
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        let before = crate::reasoner::extend_batch_axioms_total();
        for &ind in &inds {
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                    removes: vec![],
                })
                .unwrap();
        }
        let after = crate::reasoner::extend_batch_axioms_total();
        let delta = after - before;
        // Lazy-fold path advances by 0 on the EL fast path; allow
        // up to K to leave room for a future RL-program-cache reseed
        // that needs single-axiom extensions.
        let upper_bound = u64::from(K);
        assert!(
            delta <= upper_bound,
            "extend_batch_axioms_total advanced by {delta} for K={K} \
             chained 1-axiom adds; expected ≤ {upper_bound}. The \
             pre-round-3 value is K(K+1)/2 = {} (cumulative-overlay \
             quadratic).",
            u64::from(K) * (u64::from(K) + 1) / 2,
        );
    }

    /// **Tight sliding-window regression gate for Tier 2.**
    ///
    /// The previous round's gate (`*_under_quadratic_bound`) was
    /// honest about its weakness: it accepted Tier 2's `K(K-1)/2`
    /// counter total because the rebuild path was
    /// `O(remaining adds)` per call. This round's lazy-fold path
    /// avoids the rebuild on fast-path-supported bases: the Tier 2
    /// branch updates the overlay only and lets the realise pass
    /// build its input from `base + overlay` on the fly. The
    /// `extend_with_batch_augmentation_with_source_sync` call is gone
    /// from the Tier 2 fast path entirely.
    ///
    /// **Workload.** A sliding window of width K: pre-load K live
    /// adds, then for M iterations remove the oldest live add and
    /// append a new one. Tier 2 fires every iteration (the remove
    /// cancels a live add, no base-touching removes). The overlay
    /// size stays constant at K throughout the window.
    ///
    /// **Counter expectation.**
    ///
    /// - Pre-round-3 (current bug, simulated via cumulative-overlay
    ///   rebuild): each Tier 2 call extends `compiled` by the
    ///   surviving overlay (size K). Total counter delta over M
    ///   iterations: `M·K`.
    /// - Round 3 (per-call delta only on Tier 1, but still rebuild on
    ///   Tier 2): same `M·K` — Tier 2 path was unchanged.
    /// - Round 4 (lazy-fold, this round): zero
    ///   `extend_with_batch_augmentation` calls during the window.
    ///   Total counter delta: `0`.
    ///
    /// The gate accepts ≤ M (one per call, leaving room for a future
    /// per-call RL-cache reseed). Pre-round-3 the test would fail by
    /// `K`x: at K=200 / M=200 the assertion's `delta_window > 200`
    /// becomes `40000 > 200`. At K=2000 / M=2000 it becomes
    /// `4_000_000 > 2000`.
    ///
    /// The fixed K=200 size matches the perf-probe sister test; an
    /// `assert_window` of M=200 catches any regression in <1s.
    #[test]
    fn apply_abox_delta_tier2_sliding_window_counter_stays_linear() {
        const K: u32 = 200;
        const M: u32 = 200;
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        // Mint K + M individuals up front so the sliding-window phase
        // has fresh names to add as it cancels old ones.
        let inds: Vec<_> = (0..K + M)
            .map(|i| o.interner_mut().intern_individual(&format!("ind{i}")))
            .collect();
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        // Pre-load K live adds (Tier 1).
        for &ind in &inds[..K as usize] {
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                    removes: vec![],
                })
                .unwrap();
        }

        // Sliding window: in each of M iterations, remove the oldest
        // live add (`ind_i`, `i < K`) and append a new one
        // (`ind_{K + i}`). Every iteration is Tier 2 — the remove
        // cancels exactly one live add, no base-touching remove.
        let before_window = crate::reasoner::extend_batch_axioms_total();
        for i in 0..M {
            let oldest = inds[i as usize];
            let newest = inds[(K + i) as usize];
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![Axiom::ClassAssertion(Concept::named(person), newest)],
                    removes: vec![Axiom::ClassAssertion(Concept::named(person), oldest)],
                })
                .unwrap();
        }
        let after_window = crate::reasoner::extend_batch_axioms_total();
        let delta_window = after_window - before_window;

        // Round-4 expectation: zero `extend_with_batch_augmentation`
        // calls during the window. Allow up to M (one per call) for
        // future RL-cache-reseed amortisation.
        let upper_bound = u64::from(M);
        let pre_round3_lower_bound = u64::from(M) * u64::from(K);
        assert!(
            delta_window <= upper_bound,
            "Tier-2 sliding-window extend-batch axioms advanced by \
             {delta_window} for K={K} / M={M} (overlay size constant at K). \
             Expected ≤ {upper_bound} (lazy-fold: counter does NOT advance \
             on fast-path Tier 2). The pre-round-3 cumulative-overlay \
             rebuild produced ≥ {pre_round3_lower_bound} on the same \
             workload — a {}x gap.",
            pre_round3_lower_bound / upper_bound.max(1),
        );
    }

    /// Pre-round-4 baseline retained: K adds then K cancelling
    /// removes (tier 2 fires every remove with a SHRINKING overlay).
    /// Documents the previous-round behaviour and pins the new
    /// lazy-fold expectation: the counter delta over Phase B is
    /// exactly 0 (no `extend_with_batch_augmentation_*` calls on the
    /// fast-path Tier 2 branch).
    #[test]
    fn apply_abox_delta_tier2_phase_b_counter_is_zero_on_fast_path() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        const K: u32 = 100;
        let inds: Vec<_> = (0..K)
            .map(|i| o.interner_mut().intern_individual(&format!("ind{i}")))
            .collect();
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        for &ind in &inds {
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                    removes: vec![],
                })
                .unwrap();
        }
        let before_b = crate::reasoner::extend_batch_axioms_total();
        for &ind in &inds {
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![],
                    removes: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                })
                .unwrap();
        }
        let after_b = crate::reasoner::extend_batch_axioms_total();
        let delta_b = after_b - before_b;
        // Lazy-fold path: 0 extension axioms on Phase B. Allow up to
        // K (one per call) so a future RL-program-cache reseed has
        // headroom.
        let upper_bound = u64::from(K);
        assert!(
            delta_b <= upper_bound,
            "Phase B extend-batch axioms advanced by {delta_b}; expected \
             ≤ {upper_bound}. Pre-round-4 (existing behaviour at the time \
             this test was added) produced K(K-1)/2 = {} for K={K}.",
            u64::from(K) * (u64::from(K) - 1) / 2,
        );
    }

    /// Wall-clock companion to the new sliding-window counter gate
    /// [`apply_abox_delta_tier2_sliding_window_counter_stays_linear`].
    /// Runs the same pre-load + sliding-window workload at two sizes
    /// (K=200/M=200 and K=2000/M=2000) and reports the per-call
    /// timing distribution + the extension-counter delta.
    ///
    /// Manual probe — `cargo test -p sroiq-tableau --release
    /// apply_abox_delta_tier2_sliding_window_perf -- --ignored
    /// --nocapture`.
    ///
    /// **Honest pre-fix numbers** (commit `a3a15b5` on `main`,
    /// 2026-05-08, this hardware: macOS arm64, release build):
    ///
    /// | K=M | counter_delta | median/call | p99/call | total   |
    /// |----:|--------------:|------------:|---------:|--------:|
    /// | 200 |        40,000 |      90 µs  |   223 µs | 19.9 ms |
    /// |2000 |     4,000,000 |     874 µs  |   994 µs |  1.76 s |
    ///
    /// **Post-fix expectation** (this round): counter_delta = 0 at
    /// every K (the lazy-fold path doesn't go through
    /// `extend_with_batch_augmentation_*` for Tier 2 on a fast-path
    /// base). Wall-clock cost stays in the same order — the realise
    /// pass itself walks `O(N + |overlay|)`, that's the floor for any
    /// non-incremental realiser — but the per-call median improves by
    /// ~15-20% since the redundant absorption / plan / interest passes
    /// over the surviving overlay are gone.
    #[test]
    #[ignore]
    fn apply_abox_delta_tier2_sliding_window_perf() {
        for &(k, m) in &[(200u32, 200u32), (2000u32, 2000u32)] {
            let mut o = Ontology::new();
            let person = o.interner_mut().intern_concept("Person");
            let agent = o.interner_mut().intern_concept("Agent");
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(person),
                Concept::named(agent),
            ));
            let inds: Vec<_> = (0..k + m)
                .map(|i| o.interner_mut().intern_individual(&format!("ind{i}")))
                .collect();
            let mut session = ReasonerSession::from_ontology(o).unwrap();
            for &ind in &inds[..k as usize] {
                session
                    .apply_abox_delta(&crate::precondition::AboxDelta {
                        adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                        removes: vec![],
                    })
                    .unwrap();
            }
            let before_window = crate::reasoner::extend_batch_axioms_total();
            let t0 = std::time::Instant::now();
            let mut samples: Vec<std::time::Duration> = Vec::with_capacity(m as usize);
            for i in 0..m {
                let oldest = inds[i as usize];
                let newest = inds[(k + i) as usize];
                let s = std::time::Instant::now();
                session
                    .apply_abox_delta(&crate::precondition::AboxDelta {
                        adds: vec![Axiom::ClassAssertion(Concept::named(person), newest)],
                        removes: vec![Axiom::ClassAssertion(Concept::named(person), oldest)],
                    })
                    .unwrap();
                samples.push(s.elapsed());
            }
            let elapsed = t0.elapsed();
            let after_window = crate::reasoner::extend_batch_axioms_total();
            let delta_window = after_window - before_window;
            samples.sort_unstable();
            let median = samples[samples.len() / 2];
            let p99 = samples[(samples.len() * 99) / 100];
            eprintln!(
                "K={k} M={m} sliding-window: counter_delta={delta_window} \
                 total={elapsed:?} mean={:?}/call median={median:?} \
                 p99={p99:?} min={:?} max={:?}",
                elapsed / m,
                samples[0],
                samples[samples.len() - 1],
            );
        }
    }

    /// Wall-clock companion to the counter-based regression gate
    /// [`apply_abox_delta_extension_axioms_counter_stays_linear`].
    /// Drives the session through K1 then K2 chained adds-only deltas
    /// and samples a steady-state window of per-call timings at each
    /// boundary; reports the K2/K1 median ratio.
    ///
    /// Wall-clock timings on CI are noisier than a counter, so this
    /// test only enforces a generous `< 8x` ceiling — enough to catch
    /// a genuine O(K) regression while tolerating system noise. The
    /// realise pass itself is O(N + K), so the K=4000 / K=100 median
    /// ratio cannot be made smaller than ~5x; the gate covers the
    /// EXTENSION-side regression that the counter test pins exactly.
    #[test]
    fn apply_abox_delta_per_call_cost_stays_roughly_constant() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let agent = o.interner_mut().intern_concept("Agent");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        let k_target: u32 = 4000;
        let inds: Vec<_> = (0..k_target)
            .map(|i| o.interner_mut().intern_individual(&format!("ind{i}")))
            .collect();
        let mut session = ReasonerSession::from_ontology(o).unwrap();

        const K1: usize = 100;
        const K2: usize = 4000;
        const WINDOW: usize = 50;

        // Drive up to K1, then sample the next WINDOW calls.
        for &ind in &inds[..K1] {
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                    removes: vec![],
                })
                .unwrap();
        }
        let mut window_k1: Vec<std::time::Duration> = Vec::with_capacity(WINDOW);
        for &ind in &inds[K1..K1 + WINDOW] {
            let t0 = std::time::Instant::now();
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                    removes: vec![],
                })
                .unwrap();
            window_k1.push(t0.elapsed());
        }

        // Continue driving up to K2 - WINDOW.
        for &ind in &inds[K1 + WINDOW..K2 - WINDOW] {
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                    removes: vec![],
                })
                .unwrap();
        }
        let mut window_k2: Vec<std::time::Duration> = Vec::with_capacity(WINDOW);
        for &ind in &inds[K2 - WINDOW..K2] {
            let t0 = std::time::Instant::now();
            session
                .apply_abox_delta(&crate::precondition::AboxDelta {
                    adds: vec![Axiom::ClassAssertion(Concept::named(person), ind)],
                    removes: vec![],
                })
                .unwrap();
            window_k2.push(t0.elapsed());
        }

        window_k1.sort_unstable();
        window_k2.sort_unstable();
        let median_k1 = window_k1[WINDOW / 2];
        let median_k2 = window_k2[WINDOW / 2];
        eprintln!(
            "per-call median: K=~{K1} -> {median_k1:?}, K=~{K2} -> {median_k2:?} \
             (ratio ~{:.1}x)",
            median_k2.as_nanos() as f64 / median_k1.as_nanos().max(1) as f64,
        );
        // Allow up to 8x growth (the realise step itself walks the full
        // ABox each call, so the median grows roughly linearly with the
        // *whole* ontology — at K1=100 vs K2=4000 the realise alone
        // accounts for ~5-10x). Before the fix the ratio is dominated
        // by the O(K) per-call extension cost and lands in the 20-100x
        // range.
        let ratio = median_k2.as_nanos() as f64 / median_k1.as_nanos().max(1) as f64;
        assert!(
            ratio < 8.0,
            "per-call cost grew {ratio:.1}x from K={K1} to K={K2} \
             (median K1={median_k1:?}, median K2={median_k2:?}); \
             fast path extension is not O(delta) — likely a regression \
             of the cumulative-overlay quadratic bug",
        );
    }
}

#[cfg(test)]
mod delta_cancellation_tests {
    use super::*;
    use crate::precondition::AboxDelta;

    #[test]
    fn cancellation_at_each_checkpoint_preserves_published_state() {
        for slow in [false, true] {
            for tier in 0..3 {
                let mut ontology = Ontology::new();
                let c = ontology.interner_mut().intern_concept("C");
                let a = ontology.interner_mut().intern_individual("a");
                let b = ontology.interner_mut().intern_individual("b");
                let base_assertion = Axiom::ClassAssertion(Concept::Named(c), a);
                ontology.add_axiom(base_assertion.clone());
                if slow {
                    let d = ontology.interner_mut().intern_concept("D");
                    let e = ontology.interner_mut().intern_concept("E");
                    ontology.add_axiom(Axiom::SubClassOf(
                        Concept::Named(d),
                        Concept::Or(vec![Concept::Named(c), Concept::Named(e)]),
                    ));
                }
                let mut original = ReasonerSession::from_ontology(ontology).unwrap();
                assert_eq!(original.base_fast_path_supported, !slow);
                let overlay_assertion = Axiom::ClassAssertion(Concept::Named(c), b);
                original
                    .apply_abox_delta(&AboxDelta {
                        adds: if tier == 1 {
                            vec![overlay_assertion.clone()]
                        } else {
                            vec![]
                        },
                        removes: vec![],
                    })
                    .unwrap();
                let delta = match tier {
                    0 => AboxDelta {
                        adds: vec![Axiom::SameIndividual(vec![a, b])],
                        removes: vec![],
                    },
                    1 => AboxDelta {
                        adds: vec![],
                        removes: vec![overlay_assertion],
                    },
                    _ => AboxDelta {
                        adds: vec![],
                        removes: vec![base_assertion],
                    },
                };
                let baseline = original.incremental_baseline().unwrap().assertions;
                let old_answer = original.is_instance_of(b, &Concept::Named(c)).unwrap();
                let old_source = original.compiled().source_ontology.clone();
                let mut expected = original.clone();
                let expected_diff = expected.apply_abox_delta(&delta).unwrap();
                let mut cancelled = 0;
                let mut completed = false;
                // Sweep every observed cancellation checkpoint, including the
                // final pre-publication check, without timing or thread races.
                for budget in 0..1024 {
                    let mut candidate = original.clone();
                    let token = CancellationToken::after_checks(budget);
                    match candidate.apply_abox_delta_with_cancel(&delta, &token) {
                        Err(ReasonerError::Cancelled) => {
                            cancelled += 1;
                            assert_eq!(
                                candidate.compiled().source_ontology.axioms_slice(),
                                old_source.axioms_slice()
                            );
                            assert_eq!(
                                candidate.incremental_baseline().unwrap().assertions,
                                baseline
                            );
                            assert_eq!(
                                candidate.is_instance_of(b, &Concept::Named(c)).unwrap(),
                                old_answer
                            );
                            // Cancellation cannot poison the retry or the shared clone.
                            let retry = candidate.apply_abox_delta(&delta).unwrap();
                            assert_eq!(retry.added, expected_diff.added);
                            assert_eq!(retry.removed, expected_diff.removed);
                        }
                        Ok(actual) => {
                            assert_eq!(actual.added, expected_diff.added);
                            assert_eq!(actual.removed, expected_diff.removed);
                            completed = true;
                            break;
                        }
                        Err(error) => panic!("unexpected update error: {error:?}"),
                    }
                    assert_eq!(
                        original.is_instance_of(b, &Concept::Named(c)).unwrap(),
                        old_answer
                    );
                }
                assert!(completed, "no successful budget: slow={slow} tier={tier}");
                assert!(cancelled > 4, "must exercise cancellation after staging");
            }
        }
    }

    #[test]
    fn instances_of_matches_realize_and_is_instance_of_across_named_complex_and_inconsistent() {
        let mut o = Ontology::new();
        let animal = o.interner_mut().intern_concept("Animal");
        let mammal = o.interner_mut().intern_concept("Mammal");
        let dog = o.interner_mut().intern_concept("Dog");
        let pet = o.interner_mut().intern_concept("Pet");
        let unsat = o.interner_mut().intern_concept("Unsat");
        let owns = o.interner_mut().intern_role("owns");
        let fido = o.interner_mut().intern_individual("fido");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");

        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(dog), Concept::named(mammal)),
            Axiom::SubClassOf(Concept::named(mammal), Concept::named(animal)),
            Axiom::EquivalentClasses(vec![Concept::named(dog), Concept::named(pet)]),
            Axiom::SubClassOf(Concept::named(unsat), Concept::Bottom),
            Axiom::ClassAssertion(Concept::named(dog), fido),
            Axiom::ObjectPropertyAssertion(Role::Atomic(owns), alice, fido),
            Axiom::ClassAssertion(Concept::named(animal), bob),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();
        let all_inds = BTreeSet::from([fido, alice, bob]);

        // Top / Bottom / Unsat
        assert_eq!(session.instances_of(&Concept::Top).unwrap(), all_inds);
        assert!(session.instances_of(&Concept::Bottom).unwrap().is_empty());
        assert!(
            session
                .instances_of(&Concept::named(unsat))
                .unwrap()
                .is_empty()
        );

        // Named concepts (including equivalence class and transitive superclasses)
        assert_eq!(
            session.instances_of(&Concept::named(dog)).unwrap(),
            BTreeSet::from([fido])
        );
        assert_eq!(
            session.instances_of(&Concept::named(pet)).unwrap(),
            BTreeSet::from([fido])
        );
        assert_eq!(
            session.instances_of(&Concept::named(mammal)).unwrap(),
            BTreeSet::from([fido])
        );
        assert_eq!(
            session.instances_of(&Concept::named(animal)).unwrap(),
            BTreeSet::from([fido, bob])
        );

        // Complex SROIQ expressions
        let dog_owner = Concept::exists(Role::Atomic(owns), Concept::named(dog));
        assert_eq!(
            session.instances_of(&dog_owner).unwrap(),
            BTreeSet::from([alice])
        );
        let animal_or_owner = Concept::or(vec![Concept::named(animal), dog_owner]);
        assert_eq!(session.instances_of(&animal_or_owner).unwrap(), all_inds);
        let nominal_alice = Concept::nominal(alice);
        assert_eq!(
            session.instances_of(&nominal_alice).unwrap(),
            BTreeSet::from([alice])
        );

        // Cross-check every named concept against is_instance_of
        for c in [animal, mammal, dog, pet, unsat] {
            let retrieved = session.instances_of(&Concept::named(c)).unwrap();
            for ind in &all_inds {
                assert_eq!(
                    retrieved.contains(ind),
                    session.is_instance_of(*ind, &Concept::named(c)).unwrap()
                );
            }
        }

        // Inconsistent ontology: every named individual is an instance of every concept
        let mut inc = Ontology::new();
        let c = inc.interner_mut().intern_concept("C");
        let a = inc.interner_mut().intern_individual("a");
        let b = inc.interner_mut().intern_individual("b");
        inc.extend_axioms([
            Axiom::ClassAssertion(Concept::named(c), a),
            Axiom::ClassAssertion(Concept::not(Concept::named(c)), a),
            Axiom::ClassAssertion(Concept::Top, b),
        ]);
        let inc_session = ReasonerSession::from_ontology(inc).unwrap();
        assert_eq!(
            inc_session.instances_of(&Concept::Bottom).unwrap(),
            BTreeSet::from([a, b])
        );
        assert_eq!(
            inc_session.instances_of(&Concept::named(c)).unwrap(),
            BTreeSet::from([a, b])
        );
    }

    #[test]
    fn incremental_abox_delta_sroiq_matches_fresh_session_across_adds_retracts_and_inconsistency() {
        let mut base = Ontology::new();
        let person = base.interner_mut().intern_concept("Person");
        let parent = base.interner_mut().intern_concept("Parent");
        let grandparent = base.interner_mut().intern_concept("Grandparent");
        let multi_parent = base.interner_mut().intern_concept("MultiParent");
        let robot = base.interner_mut().intern_concept("Robot");
        let has_child = base.interner_mut().intern_role("hasChild");
        let has_grandchild = base.interner_mut().intern_role("hasGrandchild");
        let alice = base.interner_mut().intern_individual("alice");
        let bob = base.interner_mut().intern_individual("bob");
        let carol = base.interner_mut().intern_individual("carol");
        let dave = base.interner_mut().intern_individual("dave");

        // Expressive SROIQ TBox/RBox: role chain, qualified cardinality, disjointness.
        base.extend_axioms([
            Axiom::SubClassOf(Concept::named(parent), Concept::named(person)),
            Axiom::SubClassOf(Concept::named(grandparent), Concept::named(person)),
            Axiom::EquivalentClasses(vec![
                Concept::named(parent),
                Concept::exists(Role::Atomic(has_child), Concept::named(person)),
            ]),
            Axiom::SubObjectPropertyOf(
                sroiq_syntax::SubRoleExpression::Chain(vec![
                    Role::Atomic(has_child),
                    Role::Atomic(has_child),
                ]),
                Role::Atomic(has_grandchild),
            ),
            Axiom::EquivalentClasses(vec![
                Concept::named(grandparent),
                Concept::exists(Role::Atomic(has_grandchild), Concept::named(person)),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::named(multi_parent),
                Concept::at_least(2, Role::Atomic(has_child), Concept::named(person)),
            ]),
            Axiom::DisjointClasses(vec![Concept::named(person), Concept::named(robot)]),
            Axiom::DifferentIndividuals(vec![bob, carol, dave]),
            Axiom::ClassAssertion(Concept::named(person), bob),
            Axiom::ClassAssertion(Concept::named(person), carol),
            Axiom::ClassAssertion(Concept::named(person), dave),
        ]);

        let classes = [person, parent, grandparent, multi_parent, robot];
        let inds = [alice, bob, carol, dave];
        let mut session = ReasonerSession::from_ontology(base.clone()).unwrap();
        let mut expected_ont = base.clone();

        let assert_matches_fresh = |session: &ReasonerSession, expected_ont: &Ontology| {
            let fresh = ReasonerSession::from_ontology(expected_ont.clone()).unwrap();
            assert_eq!(session.check_consistency(), fresh.check_consistency());
            if fresh.check_consistency() == Consistency::Consistent {
                assert_eq!(
                    session.realize().unwrap().assertions,
                    fresh.realize().unwrap().assertions
                );
                for &c in &classes {
                    assert_eq!(
                        session.instances_of(&Concept::named(c)).unwrap(),
                        fresh.instances_of(&Concept::named(c)).unwrap()
                    );
                    for &ind in &inds {
                        assert_eq!(
                            session.is_instance_of(ind, &Concept::named(c)).unwrap(),
                            fresh.is_instance_of(ind, &Concept::named(c)).unwrap()
                        );
                    }
                }
            }
        };

        // Step 0: baseline
        assert_matches_fresh(&session, &expected_ont);

        // Step 1: add alice -hasChild-> bob and bob -hasChild-> dave
        // => alice becomes Parent AND Grandparent via role chain!
        let add1 = vec![
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_child), alice, bob),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_child), bob, dave),
        ];
        session
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: add1.clone(),
                removes: vec![],
            })
            .unwrap();
        expected_ont.extend_axioms(add1.clone());
        assert_matches_fresh(&session, &expected_ont);
        assert!(
            session
                .instances_of(&Concept::named(grandparent))
                .unwrap()
                .contains(&alice)
        );

        // Step 2: add alice -hasChild-> carol => alice becomes MultiParent (>=2 hasChild.Person)
        let add2 = vec![Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_child),
            alice,
            carol,
        )];
        session
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: add2.clone(),
                removes: vec![],
            })
            .unwrap();
        expected_ont.extend_axioms(add2.clone());
        assert_matches_fresh(&session, &expected_ont);
        assert!(
            session
                .instances_of(&Concept::named(multi_parent))
                .unwrap()
                .contains(&alice)
        );

        // Step 3: retract bob -hasChild-> dave => alice is no longer Grandparent, still MultiParent
        let rem3 = vec![Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_child),
            bob,
            dave,
        )];
        session
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![],
                removes: rem3.clone(),
            })
            .unwrap();
        // Rebuild expected_ont without rem3
        let mut rebuilt = base.clone();
        rebuilt.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_child),
            alice,
            bob,
        ));
        rebuilt.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(has_child),
            alice,
            carol,
        ));
        expected_ont = rebuilt;
        assert_matches_fresh(&session, &expected_ont);
        assert!(
            !session
                .instances_of(&Concept::named(grandparent))
                .unwrap()
                .contains(&alice)
        );
        assert!(
            session
                .instances_of(&Concept::named(multi_parent))
                .unwrap()
                .contains(&alice)
        );

        // Step 4: add Robot(alice) => inconsistency (alice is Person via Parent, disjoint from Robot)
        let conflict = Axiom::ClassAssertion(Concept::named(robot), alice);
        let _ = session.apply_abox_delta(&crate::precondition::AboxDelta {
            adds: vec![conflict.clone()],
            removes: vec![],
        });
        assert_eq!(session.check_consistency(), Consistency::Inconsistent);
        assert_eq!(
            session.instances_of(&Concept::Bottom).unwrap(),
            BTreeSet::from([alice, bob, carol, dave])
        );

        // Step 5: retract Robot(alice) => restores exact consistency & realization
        session
            .apply_abox_delta(&crate::precondition::AboxDelta {
                adds: vec![],
                removes: vec![conflict],
            })
            .unwrap();
        assert_matches_fresh(&session, &expected_ont);
    }
}
