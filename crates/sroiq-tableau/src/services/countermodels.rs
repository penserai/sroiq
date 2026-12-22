//! Bounded immutable source programs and checked models per snapshot. Solving never
//! holds the cache mutex; a concurrent attempt declines instead of waiting.
use super::*;
use crate::finite_model::{
    Budget, CandidateLimits, CandidateMiss, ModelQuery, ModelRejection, ModelWitness,
    OwnedValidatedModel, PreparedCandidate, QueryLimits, quotient_model_with_budget,
    quotient_source_admissible, quotient_witness_with_budget,
};
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicUsize};
use std::sync::{Condvar, OnceLock};
use std::time::{Duration, Instant};

mod batch;
mod classification;
mod coverage;
mod facts;
mod proposals;
pub use classification::ClassificationBatchStats;
pub use coverage::CoverageStats;
use coverage::{CoverageIndex, RetainedModel};
pub use facts::CounterexampleStats;

const MAX_RETAINED_BYTES: usize = 16 * 1024 * 1024;
const MAX_PROGRAM_BYTES: usize = 64 * 1024 * 1024;
#[cfg(test)]
const MAX_MODELS: usize = 8;
const MAX_MODEL_CAPACITY: usize = 128;
const DEFAULT_MODEL_CAPACITY: usize = 128;
const MAX_SOLVERS: usize = 6;
// One guarded refinement remains small enough to validate cheaply while
// letting a countermodel discharge several nearby named-class denials.
const MAX_JOINT_REFINEMENT_TARGETS: usize = 8;
// A bounded portfolio may retain the base and up to fifteen progressively
// larger carriers. Every slot shares the same aggregate byte limit, exact
// source owner, and per-request solve budget; exhausting the portfolio remains
// a non-entailing miss.
const MAX_SMALL_FRESH_OBJECTS: usize = 15;
// Moderate sources can have a sharp minimum-domain boundary: every smaller
// carrier is UNSAT or difficult while the first sufficiently large carrier is
// immediate. Probe geometrically useful sizes before filling the gaps so one
// request budget reaches that boundary. The set is unchanged and every model
// is still independently validated against the complete source.
const MODERATE_FRESH_OBJECT_ORDER: [usize; MAX_SMALL_FRESH_OBJECTS + 1] =
    [0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15];

// Large TBoxes can have tiny checked countermodels even when expanding one
// existential root exhausts the tableau. Keep this portfolio separate from
// the public/default admission policy: at most four objects, and unchanged
// aggregate operation, memory and time budgets. No finite miss is a refutation.
const LARGE_MODEL_MAX_AXIOMS: usize = 100_000;
const LARGE_MODEL_MAX_ROLES: usize = 8_192;
const LARGE_MODEL_FRESH_OBJECT_ORDER: [usize; 4] = [1, 0, 2, 3];

// Session-level circuit breaker for automatic conditioned SAT pre-checks in
// `model_witness`: if a streak of consecutive misses spends at least 2 seconds
// without finding a witness, stop synthesizing new conditioned models for the
// rest of this session and fall straight through to retained-model checks and
// the tableau. Explicit callers of `prepare_query_countermodel` are unaffected.
const CONDITIONED_CIRCUIT_BREAKER_MIN_STREAK: u64 = 4;
const CONDITIONED_CIRCUIT_BREAKER_MIN_NS: u64 = 2_000_000_000;

fn large_model_limits() -> CandidateLimits {
    CandidateLimits {
        axioms: LARGE_MODEL_MAX_AXIOMS,
        source_nodes: 1_000_000,
        objects: 4,
        // Two independently reduced three-object representations plus a
        // four-object continuation remain bounded by the same two-second and
        // 256 MiB ceilings. Give each independent representation enough SAT
        // work to finish its bounded carrier; public/default candidate limits
        // stay unchanged.
        operations: 80_000_000,
        propagations: 40_000_000,
        ..CandidateLimits::default()
    }
}

#[derive(Default, Debug)]
struct Retained {
    models: VecDeque<RetainedModel>,
    coverage: Option<CoverageIndex>,
    coverage_stats: CoverageStats,
    model_bytes: usize,
    program: Option<Arc<PreparedCandidate>>,
    extended_program: Option<Arc<PreparedCandidate>>,
    unrestricted_extended_program: Option<Arc<PreparedCandidate>>,
    prefix2_program: Option<Arc<PreparedCandidate>>,
    additional_programs: [Option<Arc<PreparedCandidate>>; MAX_SMALL_FRESH_OBJECTS - 1],
    program_bytes: usize,
}

#[derive(Default, Debug)]
pub(super) struct CountermodelStore {
    retained: Mutex<Retained>,
    checked_facts: OnceLock<Mutex<facts::CheckedFacts>>,
    solvers: AtomicUsize,
    solver_wait: Mutex<()>,
    solver_available: Condvar,
    joint_refiner: AtomicBool,
    joint_refiner_wait: Mutex<()>,
    joint_refiner_available: Condvar,
    model_generation: AtomicU64,
    preparing: AtomicBool,
    prefix_miss: AtomicBool,
    prefix2_miss: AtomicBool,
    prefix2_init: Mutex<()>,
    reduction_miss: AtomicBool,
    small_source: OnceLock<bool>,
    quotient_source: OnceLock<bool>,
    conditioned_miss_streak: AtomicU64,
    conditioned_miss_streak_ns: AtomicU64,
    counters: Counters,
    native: Arc<crate::finite_model::native::NativePool>,
    native_epoch: u64,
}

impl CountermodelStore {
    #[cfg(test)]
    fn remember_checked_facts(
        &self,
        source: &Arc<Ontology>,
        model: &OwnedValidatedModel,
        budget: Option<&Budget<'_>>,
    ) {
        self.remember_checked_facts_from(source, model, 0, budget);
    }

    fn remember_checked_facts_from(
        &self,
        source: &Arc<Ontology>,
        model: &OwnedValidatedModel,
        start_object: usize,
        budget: Option<&Budget<'_>>,
    ) {
        if !Arc::ptr_eq(source, model.source()) {
            return;
        }
        if self.checked_facts.get().is_none() {
            if let Some(facts) =
                facts::CheckedFacts::new_with_budget(source, model.object_count(), budget)
            {
                // A declined construction leaves the slot uninitialized. A
                // concurrent successful constructor may publish first; record
                // this model against the single published source-bound store.
                let _ = self.checked_facts.set(Mutex::new(facts));
            }
        }
        if let Some(facts) = self.checked_facts.get() {
            // Optional cache work cannot reject a validated model admission.
            let _ = facts
                .lock()
                .unwrap()
                .observe_from(model, start_object, budget, facts::MAX_WORK);
        }
    }
    #[cfg(test)]
    pub(super) fn shares_native_authority(&self, other: &Self) -> bool {
        self.native.shares_admission(&other.native)
    }

    pub(super) fn with_process_admission(
        admission: Arc<crate::admission::ProcessAdmission>,
    ) -> Self {
        Self {
            native: Arc::new(
                crate::finite_model::native::NativePool::with_shared_admission(admission),
            ),
            ..Self::default()
        }
    }

    pub(super) fn fresh(&self) -> Self {
        let native = Arc::new(self.native.fork_source());
        let native_epoch = native.reset();
        Self {
            native,
            native_epoch,
            ..Self::default()
        }
    }
    pub(super) fn sat_fallback(&self) {
        self.counters.sat_fallbacks.fetch_add(1, Ordering::Relaxed);
    }
    pub(super) fn sub_fallback(&self) {
        self.counters.sub_fallbacks.fetch_add(1, Ordering::Relaxed);
    }
    pub(super) fn instance_fallback(&self) {
        self.counters
            .instance_fallbacks
            .fetch_add(1, Ordering::Relaxed);
    }
    pub(super) fn pseudo_model_build(&self) {
        self.counters
            .pseudo_model_builds
            .fetch_add(1, Ordering::Relaxed);
    }
    pub(super) fn completion_build(&self) {
        self.counters
            .completion_builds
            .fetch_add(1, Ordering::Relaxed);
    }
    pub(super) fn consistency_hit(&self) {
        self.counters
            .consistency_hits
            .fetch_add(1, Ordering::Relaxed);
    }
}

/// Bounded query-shape diagnostics. Nanoseconds are cumulative across workers,
/// not classification wall time; attempts count finite solver dispatches, or
/// one bounded carrier ladder for `CountermodelStats::conditioned_quotient`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ConditionedQueryStats {
    pub queries: u64,
    pub attempts: u64,
    pub witnesses: u64,
    pub misses: u64,
    pub bounded_unsat: u64,
    pub ns: u64,
    pub work: u64,
    pub copied_cnf_bytes: u64,
    pub costs: crate::finite_model::CandidateCosts,
    /// Time outside the disjoint measured phases (cache lookup/publication etc.).
    pub other_ns: u64,
}

#[derive(Default, Debug)]
struct ConditionedQueryCounters {
    queries: AtomicU64,
    attempts: AtomicU64,
    witnesses: AtomicU64,
    misses: AtomicU64,
    bounded_unsat: AtomicU64,
    ns: AtomicU64,
    work: AtomicU64,
    copied_cnf_bytes: AtomicU64,
    costs: [AtomicU64; crate::finite_model::PHASES],
    other_ns: AtomicU64,
}

impl ConditionedQueryCounters {
    fn measure<T>(
        &self,
        budget: &Budget<'_>,
        run: impl FnOnce() -> Result<T, CandidateMiss>,
    ) -> Result<T, CandidateMiss> {
        let before = budget.phase_ns();
        let work = budget.work.get();
        let copied = budget.copied_cnf_bytes.get();
        let start = Instant::now();
        let result = run();
        let ns = start.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64;
        let after = budget.phase_ns();
        let costs = std::array::from_fn(|i| after[i].saturating_sub(before[i]));
        let measured = crate::finite_model::CandidateCosts::from_array(costs).total_ns();
        debug_assert!(measured <= ns);
        self.queries.fetch_add(1, Ordering::Relaxed);
        self.attempts.fetch_add(1, Ordering::Relaxed);
        self.ns.fetch_add(ns, Ordering::Relaxed);
        self.other_ns
            .fetch_add(ns.saturating_sub(measured), Ordering::Relaxed);
        self.work.fetch_add(
            budget.work.get().saturating_sub(work) as u64,
            Ordering::Relaxed,
        );
        self.copied_cnf_bytes.fetch_add(
            budget.copied_cnf_bytes.get().saturating_sub(copied) as u64,
            Ordering::Relaxed,
        );
        for (slot, ns) in self.costs.iter().zip(costs) {
            slot.fetch_add(ns, Ordering::Relaxed);
        }
        if result.is_ok() {
            self.witnesses.fetch_add(1, Ordering::Relaxed);
        } else {
            self.misses.fetch_add(1, Ordering::Relaxed);
        }
        if matches!(&result, Err(CandidateMiss::BoundedUnsat)) {
            self.bounded_unsat.fetch_add(1, Ordering::Relaxed);
        }
        result
    }
    fn snapshot(&self) -> ConditionedQueryStats {
        ConditionedQueryStats {
            queries: self.queries.load(Ordering::Relaxed),
            attempts: self.attempts.load(Ordering::Relaxed),
            witnesses: self.witnesses.load(Ordering::Relaxed),
            misses: self.misses.load(Ordering::Relaxed),
            bounded_unsat: self.bounded_unsat.load(Ordering::Relaxed),
            ns: self.ns.load(Ordering::Relaxed),
            work: self.work.load(Ordering::Relaxed),
            copied_cnf_bytes: self.copied_cnf_bytes.load(Ordering::Relaxed),
            costs: crate::finite_model::CandidateCosts::from_array(std::array::from_fn(|i| {
                self.costs[i].load(Ordering::Relaxed)
            })),
            other_ns: self.other_ns.load(Ordering::Relaxed),
        }
    }
}

#[derive(Default, Debug)]
struct Counters {
    classification_batch: classification::Counters,
    conditioned_by_query: [ConditionedQueryCounters; 3],
    conditioned_by_program: [ConditionedQueryCounters; 4],
    conditioned_quotient: ConditionedQueryCounters,
    batch_runs: AtomicU64,
    batch_considered: AtomicU64,
    batch_denials: AtomicU64,
    batch_duplicates: AtomicU64,
    batch_positive_skipped: AtomicU64,
    batch_cached_skipped: AtomicU64,
    batch_attempts: AtomicU64,
    batch_model_admissions: AtomicU64,
    batch_witnesses: AtomicU64,
    batch_unsat: AtomicU64,
    batch_splits: AtomicU64,
    batch_budget_misses: AtomicU64,
    batch_unsupported: AtomicU64,
    batch_busy: AtomicU64,
    batch_solver_unknown: AtomicU64,
    batch_rejected: AtomicU64,
    batch_cancelled: AtomicU64,
    batch_work: AtomicU64,
    batch_bytes: AtomicU64,
    batch_copied_cnf_bytes: AtomicU64,
    batch_propagations_reserved: AtomicU64,
    batch_ns: AtomicU64,
    program_attempts: AtomicU64,
    program_builds: AtomicU64,
    program_hits: AtomicU64,
    clause_reductions: AtomicU64,
    prefix_builds: AtomicU64,
    prefix_misses: AtomicU64,
    prefix_witnesses: AtomicU64,
    conditioned_attempts: AtomicU64,
    conditioned_witnesses: AtomicU64,
    conditioned_misses: AtomicU64,
    post_wait_rechecks: AtomicU64,
    post_wait_witnesses: AtomicU64,
    joint_refinement_scans: AtomicU64,
    joint_refinement_targets: AtomicU64,
    joint_refinement_attempts: AtomicU64,
    joint_refinement_models: AtomicU64,
    joint_refinement_fallbacks: AtomicU64,
    joint_refinement_waits: AtomicU64,
    joint_refinement_reuses: AtomicU64,
    bounded_unsat_misses: AtomicU64,
    cancellations: AtomicU64,
    copied_cnf_bytes: AtomicU64,
    conditioned_ns: AtomicU64,
    conditioned_work: AtomicU64,
    evictions: AtomicU64,
    packing_attempts: AtomicU64,
    packing_misses: AtomicU64,
    packing_ns: AtomicU64,
    edit_proposal_attempts: AtomicU64,
    edit_proposal_accepted: AtomicU64,
    edit_proposal_rejected: AtomicU64,
    edit_proposal_budget_misses: AtomicU64,
    edit_proposal_cancellations: AtomicU64,
    quotient_attempts: AtomicU64,
    quotient_found: AtomicU64,
    quotient_misses: AtomicU64,
    quotient_bounded_unsat: AtomicU64,
    quotient_cancellations: AtomicU64,

    attempts: AtomicU64,
    found: AtomicU64,
    misses: AtomicU64,
    preparation_ns: AtomicU64,
    consistency_hits: AtomicU64,
    query_checks: AtomicU64,
    satisfiable_hits: AtomicU64,
    subsumption_hits: AtomicU64,
    instance_hits: AtomicU64,
    inconclusive: AtomicU64,
    query_rejections: AtomicU64,
    sat_fallbacks: AtomicU64,
    sub_fallbacks: AtomicU64,
    instance_fallbacks: AtomicU64,
    pseudo_model_builds: AtomicU64,
    completion_builds: AtomicU64,
}

/// Snapshot-scoped diagnostic counters. Fallback counters count dispatches,
/// not completed proofs; model hits skip the rest of that query's search path.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CountermodelStats {
    pub coverage: CoverageStats,
    pub checked_counterexamples: CounterexampleStats,
    /// Prefix, base, unrestricted +1, and other carriers; dispatch costs only.
    pub conditioned_programs: [ConditionedQueryStats; 4],
    /// Ephemeral declaration-heavy quotient search. Each attempt is one bounded
    /// carrier ladder; no prepared/native program is retained, and every
    /// witness is source-validated.
    pub conditioned_quotient: ConditionedQueryStats,
    pub retained_sat: crate::finite_model::native::NativeReuseStats,
    pub classification_batch: ClassificationBatchStats,
    pub conditioned_satisfiable: ConditionedQueryStats,
    pub conditioned_subsumption: ConditionedQueryStats,
    pub conditioned_instance: ConditionedQueryStats,
    /// Speculative batching diagnostics, never logical answers. Model admissions
    /// count accepted store calls, not distinct interpretations.
    pub batch_runs: u64,
    pub batch_considered: u64,
    pub batch_denials: u64,
    pub batch_duplicates: u64,
    pub batch_positive_skipped: u64,
    pub batch_cached_skipped: u64,
    pub batch_attempts: u64,
    pub batch_model_admissions: u64,
    pub batch_witnesses: u64,
    pub batch_unsat: u64,
    pub batch_splits: u64,
    pub batch_budget_misses: u64,
    pub batch_unsupported: u64,
    pub batch_busy: u64,
    pub batch_solver_unknown: u64,
    pub batch_rejected: u64,
    pub batch_cancelled: u64,
    pub batch_work: u64,
    pub batch_bytes: u64,
    pub batch_copied_cnf_bytes: u64,
    pub batch_propagations_reserved: u64,
    pub batch_ns: u64,
    pub program_attempts: u64,
    pub program_builds: u64,
    pub program_hits: u64,
    pub clause_reductions: u64,
    pub prefix_builds: u64,
    pub prefix_misses: u64,
    pub prefix_witnesses: u64,
    pub conditioned_attempts: u64,
    pub conditioned_witnesses: u64,
    pub conditioned_misses: u64,
    /// Retained-model lookups repeated after a solver wait observed publication.
    pub post_wait_rechecks: u64,
    /// Rechecks that found a concrete source-validated witness and skipped SAT.
    pub post_wait_witnesses: u64,
    pub joint_refinement_scans: u64,
    pub joint_refinement_targets: u64,
    pub joint_refinement_attempts: u64,
    pub joint_refinement_models: u64,
    pub joint_refinement_fallbacks: u64,
    pub joint_refinement_waits: u64,
    pub joint_refinement_reuses: u64,
    pub bounded_unsat_misses: u64,
    pub cancellations: u64,
    pub copied_cnf_bytes: u64,
    pub conditioned_ns: u64,
    pub conditioned_work: u64,
    pub evictions: u64,
    pub packing_attempts: u64,
    pub packing_misses: u64,
    pub packing_ns: u64,
    /// Exact-source model proposals translated and fully revalidated after an
    /// atomic ABox edit. Rejections and resource misses are optimization-only.
    pub edit_proposal_attempts: u64,
    pub edit_proposal_accepted: u64,
    pub edit_proposal_rejected: u64,
    pub edit_proposal_budget_misses: u64,
    pub edit_proposal_cancellations: u64,
    /// Ephemeral declaration-heavy mappings. These programs are neither
    /// retained nor installed in the native execution-owner pool.
    pub quotient_attempts: u64,
    pub quotient_found: u64,
    pub quotient_misses: u64,
    pub quotient_bounded_unsat: u64,
    pub quotient_cancellations: u64,
    pub compact_models: usize,
    pub model_capacity: usize,
    pub retained_models: usize,
    pub retained_program_bytes: usize,
    pub attempts: u64,
    pub found: u64,
    pub misses: u64,
    pub preparation_ns: u64,
    pub retained_bytes: usize,
    pub consistency_hits: u64,
    pub query_checks: u64,
    pub satisfiable_hits: u64,
    pub subsumption_hits: u64,
    pub instance_hits: u64,
    pub inconclusive: u64,
    pub query_rejections: u64,
    pub sat_fallbacks: u64,
    pub sub_fallbacks: u64,
    pub instance_fallbacks: u64,
    pub pseudo_model_builds: u64,
    pub completion_builds: u64,
}

pub(super) fn enabled_from_env(name: &str) -> bool {
    std::env::var(name)
        .map(|value| value != "0" && !value.eq_ignore_ascii_case("false"))
        .unwrap_or(true)
}

pub(super) fn compact_from_env() -> bool {
    std::env::var("SROIQ_COMPACT_COUNTERMODELS")
        .map(|v| v != "0" && !v.eq_ignore_ascii_case("false"))
        .unwrap_or(true)
}
pub(super) fn capacity_from_env() -> usize {
    std::env::var("SROIQ_COUNTERMODEL_CAPACITY")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .unwrap_or(DEFAULT_MODEL_CAPACITY)
        .min(MAX_MODEL_CAPACITY)
}

struct Preparing<'a>(&'a AtomicBool);
impl Drop for Preparing<'_> {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

struct SolverLease<'a>(&'a CountermodelStore);
impl Drop for SolverLease<'_> {
    fn drop(&mut self) {
        self.0.solvers.fetch_sub(1, Ordering::Release);
        self.0.solver_available.notify_one();
    }
}

struct JointRefinementLease<'a>(&'a CountermodelStore);
impl Drop for JointRefinementLease<'_> {
    fn drop(&mut self) {
        self.0.joint_refiner.store(false, Ordering::Release);
        self.0.joint_refiner_available.notify_all();
    }
}
impl CountermodelStore {
    #[allow(
        deprecated,
        reason = "AtomicUsize::try_update is newer than the workspace Rust 1.88 MSRV"
    )]
    fn solver(&self) -> Result<SolverLease<'_>, CandidateMiss> {
        self.solvers
            .fetch_update(Ordering::Acquire, Ordering::Relaxed, |n| {
                (n < MAX_SOLVERS).then_some(n + 1)
            })
            .map_err(|_| CandidateMiss::SolverUnknown)?;
        Ok(SolverLease(self))
    }

    /// Conditioned per-query solving is a complete fallback for sources whose
    /// tableau can conservatively return Unknown. Serialize excess callers
    /// behind the fixed solver cap instead of turning ordinary parallelism
    /// into a semantic miss. The caller's deadline and cancellation token are
    /// checked at least once per millisecond.
    fn solver_waiting(&self, budget: &Budget<'_>) -> Result<SolverLease<'_>, CandidateMiss> {
        loop {
            match self.solver() {
                Ok(lease) => return Ok(lease),
                Err(CandidateMiss::SolverUnknown) => {
                    budget.check()?;
                    let guard = self.solver_wait.lock().unwrap_or_else(|p| p.into_inner());
                    match self
                        .solver_available
                        .wait_timeout(guard, Duration::from_millis(1))
                    {
                        Ok((guard, _)) => drop(guard),
                        Err(poisoned) => drop(poisoned.into_inner().0),
                    }
                }
                Err(miss) => return Err(miss),
            }
        }
    }

    /// Coalesce overlapping multi-target refinements. Ordinary independent
    /// finite solves still use the two-slot solver pool; only queries that can
    /// publish a model for several peers serialize here.
    fn joint_refiner_waiting(
        &self,
        budget: &Budget<'_>,
    ) -> Result<JointRefinementLease<'_>, CandidateMiss> {
        let mut waited = false;
        loop {
            if self
                .joint_refiner
                .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_ok()
            {
                if waited {
                    self.counters
                        .joint_refinement_waits
                        .fetch_add(1, Ordering::Relaxed);
                }
                return Ok(JointRefinementLease(self));
            }
            waited = true;
            budget.check()?;
            let guard = self
                .joint_refiner_wait
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            match self
                .joint_refiner_available
                .wait_timeout(guard, Duration::from_millis(1))
            {
                Ok((guard, _)) => drop(guard),
                Err(poisoned) => drop(poisoned.into_inner().0),
            }
        }
    }
}

impl ReasonerSession {
    /// Release idle native search owners, returning the number released now.
    ///
    /// Validated models and immutable prepared programs remain cached. Existing
    /// solves continue, but their owners are discarded when they return. New
    /// concurrent queries may create and retain owners under the ordinary cap.
    /// Realization calls this at entry because its instance denials do not use
    /// guarded native retention. This avoids keeping classification's learned
    /// state live alongside realization's independent working storage.
    pub fn release_idle_search(&self) -> usize {
        self.countermodels.native.release_idle()
    }
    /// Reuse bounded native learned state for guarded existential candidates.
    /// Misses preserve ordinary source-validated query and carrier fallback.
    #[must_use]
    pub fn with_retained_sat(mut self, enabled: bool) -> Self {
        self.retained_sat = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }
    /// Store fresh source-validated models in an exact compact representation.
    /// Existing query caches, programs and models are detached when switching.
    #[must_use]
    pub fn with_compact_countermodels(mut self, enabled: bool) -> Self {
        self.compact_countermodels = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }

    /// Experimental bounded named-witness coverage and marginal-coverage
    /// replacement. Every candidate hit still uses the ordinary model checker.
    /// Disabled by default; changing policy detaches existing query state.
    #[must_use]
    pub fn with_countermodel_coverage(mut self, enabled: bool) -> Self {
        self.countermodel_coverage = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }

    /// Set the retained-model count cap, independently of the 16 MiB byte cap.
    /// Zero disables model admission; values above 128 are limited to 128.
    #[must_use]
    pub fn with_countermodel_capacity(mut self, models: usize) -> Self {
        self.countermodel_capacity = models.min(MAX_MODEL_CAPACITY);
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }

    fn pack_checked<T>(
        &self,
        checked: T,
        budget: &Budget<'_>,
        pack: impl FnOnce(T) -> (T, Result<(), CandidateMiss>),
    ) -> Result<T, CandidateMiss> {
        if !self.compact_countermodels {
            return Ok(checked);
        }
        let c = &self.countermodels.counters;
        c.packing_attempts.fetch_add(1, Ordering::Relaxed);
        let _phase = budget.phase(crate::finite_model::Phase::Packing);
        let start = Instant::now();
        let (checked, result) = pack(checked);
        c.packing_ns.fetch_add(
            start.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64,
            Ordering::Relaxed,
        );
        if let Err(miss) = result {
            c.packing_misses.fetch_add(1, Ordering::Relaxed);
            if miss == CandidateMiss::Cancelled {
                return Err(miss);
            }
        }
        if budget.check() == Err(CandidateMiss::Cancelled) {
            return Err(CandidateMiss::Cancelled);
        }
        // An optional packing miss preserves the already checked full-form
        // witness. It never retains a partial packed interpretation.
        Ok(checked)
    }

    /// Disable the bounded-model portfolio as well as cached model shortcuts.
    /// Switching detaches verdicts, pseudo-models, models and worker pools.
    #[must_use]
    pub fn with_finite_models(mut self, enabled: bool) -> Self {
        self.finite_models = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }

    /// Reuse only independently validated source models. Disabling reuse keeps
    /// the existing consistency proposer available, but does not retain/use it.
    #[must_use]
    pub fn with_countermodel_reuse(mut self, enabled: bool) -> Self {
        self.countermodel_reuse = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }

    /// Enable private named-query solves on prepared original-source programs
    /// and ephemeral declaration-heavy quotient proposals.
    #[must_use]
    pub fn with_conditioned_models(mut self, enabled: bool) -> Self {
        self.conditioned_models = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }

    fn complete_model_source(&self) -> bool {
        let compiled = self.compiled();
        self.finite_models
            && self.countermodel_reuse
            && compiled.clausifier_state.normalization_error.is_none()
            && compiled.source_axiom_count as usize == compiled.source_ontology.len()
    }

    fn small_model_source(&self) -> bool {
        let compiled = self.compiled();
        self.finite_models
            && compiled.clausifier_state.normalization_error.is_none()
            && compiled.source_axiom_count as usize == compiled.source_ontology.len()
            && *self.countermodels.small_source.get_or_init(|| {
                crate::finite_model::small_source_admissible(&compiled.source_ontology)
            })
    }

    /// Sources large enough to miss the tiny-source admission gate can still
    /// need more than one fresh carrier object for a checked named query. Keep
    /// that optional search tightly bounded by the source signature; every
    /// candidate remains subject to the ordinary per-request resource limits
    /// and independent full-source validation.
    fn moderate_conditioned_model_source(&self) -> bool {
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        let signature = source.interner();
        self.complete_model_source()
            && source.len() <= 2_048
            && signature.individual_count() <= 64
            && signature.concept_count() <= 512
            && signature.role_count() <= 256
            && signature.data_property_count() <= 64
    }

    fn quotient_model_source(&self) -> bool {
        let compiled = self.compiled();
        self.finite_models
            && compiled.clausifier_state.normalization_error.is_none()
            && compiled.source_axiom_count as usize == compiled.source_ontology.len()
            && *self
                .countermodels
                .quotient_source
                .get_or_init(|| quotient_source_admissible(&compiled.source_ontology))
    }

    /// Immutable models of this exact complete source, oldest first.
    pub fn cached_countermodels(&self) -> Vec<Arc<OwnedValidatedModel>> {
        if !self.complete_model_source() {
            return Vec::new();
        }
        let source = &self.compiled().source_ontology;
        self.countermodels
            .retained
            .lock()
            .unwrap()
            .models
            .iter()
            .filter(|m| Arc::ptr_eq(m.model.source(), source))
            .map(|m| Arc::clone(&m.model))
            .collect()
    }

    /// Compatibility accessor for the oldest retained model.
    pub fn cached_countermodel(&self) -> Option<Arc<OwnedValidatedModel>> {
        if !self.complete_model_source() {
            return None;
        }
        let model = self
            .countermodels
            .retained
            .lock()
            .unwrap()
            .models
            .front()
            .map(|m| Arc::clone(&m.model))?;
        Arc::ptr_eq(model.source(), &self.compiled().source_ontology).then_some(model)
    }

    pub fn cached_candidate_program(&self) -> Option<Arc<PreparedCandidate>> {
        self.cached_program_for(0)
    }
    fn cached_program_for(&self, additional_objects: usize) -> Option<Arc<PreparedCandidate>> {
        if !self.complete_model_source() {
            return None;
        }
        let program = {
            let retained = self.countermodels.retained.lock().unwrap();
            match additional_objects {
                0 => &retained.program,
                1 => &retained.extended_program,
                2..=MAX_SMALL_FRESH_OBJECTS => {
                    &retained.additional_programs[additional_objects - 2]
                }
                _ => return None,
            }
            .clone()?
        };
        Arc::ptr_eq(program.source(), &self.compiled().source_ontology).then_some(program)
    }

    fn candidate_program(
        &self,
        budget: &Budget<'_>,
        additional_objects: usize,
    ) -> Result<Arc<PreparedCandidate>, CandidateMiss> {
        budget.check()?;
        // Reject before preparing or modifying byte accounting. A caller cannot
        // turn an unsupported carrier into retained, unaddressable storage.
        if additional_objects > MAX_SMALL_FRESH_OBJECTS {
            return Err(CandidateMiss::Unsupported);
        }
        if let Some(program) = self.cached_program_for(additional_objects) {
            self.countermodels
                .counters
                .program_hits
                .fetch_add(1, Ordering::Relaxed);
            return Ok(program);
        }
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if !self.finite_models
            || compiled.clausifier_state.normalization_error.is_some()
            || compiled.source_axiom_count as usize != source.len()
        {
            return Err(CandidateMiss::Unsupported);
        }
        if self
            .countermodels
            .preparing
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            return Err(CandidateMiss::SolverUnknown);
        }
        let _preparing = Preparing(&self.countermodels.preparing);
        if let Some(program) = self.cached_program_for(additional_objects) {
            return Ok(program);
        }
        let c = &self.countermodels.counters;
        c.program_attempts.fetch_add(1, Ordering::Relaxed);
        let original = PreparedCandidate::prepare_extended_with_budget(
            Arc::clone(source),
            additional_objects,
            budget,
        )?;
        // The +1 carrier is also the source for prefix specialization, which
        // needs its unrestricted clauses. Larger carriers can safely use the
        // same forced-value compaction as the base program: it preserves every
        // completion while materially shrinking guarded named-query solves.
        let program = if self.positive_implications && additional_objects != 1 {
            match original.reduce_clauses_with_budget(budget) {
                Ok(reduced) => {
                    c.clause_reductions.fetch_add(1, Ordering::Relaxed);
                    reduced
                }
                Err(CandidateMiss::Cancelled) => return Err(CandidateMiss::Cancelled),
                Err(_) => {
                    budget.check()?;
                    original
                }
            }
        } else {
            original
        };
        let program = Arc::new(program);
        budget.check()?;
        c.program_builds.fetch_add(1, Ordering::Relaxed);
        let bytes = program.estimated_bytes();
        if self.complete_model_source()
            && Arc::ptr_eq(program.source(), &self.compiled().source_ontology)
            && bytes <= MAX_PROGRAM_BYTES
        {
            let mut retained = self.countermodels.retained.lock().unwrap();
            // This store belongs to the same immutable snapshot as this &self.
            // Edits detach the whole store rather than changing its source.
            if retained.program_bytes.saturating_add(bytes) <= MAX_PROGRAM_BYTES {
                retained.program_bytes += bytes;
                match additional_objects {
                    0 => {
                        self.countermodels
                            .native
                            .install(self.countermodels.native_epoch, Some(Arc::clone(&program)));
                        retained.program = Some(Arc::clone(&program));
                    }
                    1 => {
                        retained.extended_program = Some(Arc::clone(&program));
                    }
                    2..=MAX_SMALL_FRESH_OBJECTS => {
                        retained.additional_programs[additional_objects - 2] =
                            Some(Arc::clone(&program));
                    }
                    _ => unreachable!("carrier bound checked before preparation"),
                }
            }
        }
        Ok(program)
    }

    fn reduce_cached_program(&self, budget: &Budget<'_>) -> Result<(), CandidateMiss> {
        budget.check()?;
        if !self.positive_implications || !self.complete_model_source() {
            return Err(CandidateMiss::Unsupported);
        }
        let Some(original) = self.cached_program_for(0) else {
            return Err(CandidateMiss::Unsupported);
        };
        if original.is_clause_reduced() || self.countermodels.reduction_miss.load(Ordering::Acquire)
        {
            return Ok(());
        }
        if self
            .countermodels
            .preparing
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            return Err(CandidateMiss::SolverUnknown);
        }
        let _preparing = Preparing(&self.countermodels.preparing);
        let result = (|| {
            let reduced_val = match original.reduce_equivalences_with_budget(budget) {
                Ok(r) => r,
                Err(CandidateMiss::Cancelled) => return Err(CandidateMiss::Cancelled),
                Err(_) => {
                    budget.check()?;
                    original.reduce_clauses_with_budget(budget)?
                }
            };
            let reduced = Arc::new(reduced_val);
            budget.check()?;
            let mut retained = self.countermodels.retained.lock().unwrap();
            if !retained
                .program
                .as_ref()
                .is_some_and(|p| Arc::ptr_eq(p, &original))
            {
                return Err(CandidateMiss::SolverUnknown);
            }
            let bytes = retained
                .program_bytes
                .saturating_sub(original.estimated_bytes())
                .checked_add(reduced.estimated_bytes())
                .ok_or(CandidateMiss::Budget)?;
            if bytes > MAX_PROGRAM_BYTES {
                return Err(CandidateMiss::Budget);
            }
            budget.check()?;
            self.countermodels
                .native
                .install(self.countermodels.native_epoch, Some(Arc::clone(&reduced)));
            retained.program = Some(reduced);
            retained.program_bytes = bytes;
            self.countermodels
                .counters
                .clause_reductions
                .fetch_add(1, Ordering::Relaxed);
            Ok(())
        })();
        if matches!(
            result,
            Err(CandidateMiss::Budget
                | CandidateMiss::BoundedUnsat
                | CandidateMiss::Rejected
                | CandidateMiss::Unsupported)
        ) {
            self.countermodels
                .reduction_miss
                .store(true, Ordering::Release);
        }
        tracing::debug!(target: "sroiq::query_progress", stage = "unrestricted_reduction", result = ?result);
        result
    }

    /// Replace the extended template with a smaller search subset. The retained
    /// prefix is a model choice, never a source premise. Execution owners are
    /// keyed to the exact replacement Arc and invalidated on replacement.
    fn specialize_cached_prefix(&self, budget: &Budget<'_>) -> Result<(), CandidateMiss> {
        budget.check()?;
        if !self.positive_implications || !self.complete_model_source() {
            return Err(CandidateMiss::Unsupported);
        }
        let Some(extended) = self.cached_program_for(1) else {
            return Err(CandidateMiss::Unsupported);
        };
        if extended.is_prefix_specialized()
            || self.countermodels.prefix_miss.load(Ordering::Acquire)
        {
            return Ok(());
        }
        let Some(prefix) = self
            .cached_countermodels()
            .into_iter()
            .find(|model| model.object_count().checked_add(1) == Some(extended.stats().objects))
        else {
            return Err(CandidateMiss::Unsupported);
        };
        if self
            .countermodels
            .preparing
            .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            return Err(CandidateMiss::SolverUnknown);
        }
        let _preparing = Preparing(&self.countermodels.preparing);
        let result = (|| {
            let specialized = Arc::new(extended.specialize_prefix_with_budget(&prefix, budget)?);
            budget.check()?;
            let mut retained = self.countermodels.retained.lock().unwrap();
            if !retained
                .extended_program
                .as_ref()
                .is_some_and(|p| Arc::ptr_eq(p, &extended))
            {
                return Err(CandidateMiss::SolverUnknown);
            }
            // Prefer retaining both variants: the specialized prefix is a
            // cheap first probe, while a bounded-UNSAT prefix cannot replace
            // the unrestricted +1-object completeness fallback. If both do
            // not fit, preserve the former bounded-memory replacement policy.
            let preserved_bytes = retained
                .program_bytes
                .checked_add(specialized.estimated_bytes())
                .ok_or(CandidateMiss::Budget)?;
            let (bytes, unrestricted) = if preserved_bytes <= MAX_PROGRAM_BYTES {
                (preserved_bytes, Some(Arc::clone(&extended)))
            } else {
                let replaced_bytes = retained
                    .program_bytes
                    .saturating_sub(extended.estimated_bytes())
                    .checked_add(specialized.estimated_bytes())
                    .ok_or(CandidateMiss::Budget)?;
                if replaced_bytes > MAX_PROGRAM_BYTES {
                    return Err(CandidateMiss::Budget);
                }
                (replaced_bytes, None)
            };
            budget.check()?;
            self.countermodels
                .native
                .install_prefix(self.countermodels.native_epoch, Some(Arc::clone(&specialized)));
            retained.unrestricted_extended_program = unrestricted;
            retained.extended_program = Some(specialized);
            retained.program_bytes = bytes;
            self.countermodels
                .counters
                .prefix_builds
                .fetch_add(1, Ordering::Relaxed);
            Ok(())
        })();
        tracing::debug!(target: "sroiq::query_progress", stage = "prefix_preparation", result = ?result);
        if matches!(
            result,
            Err(CandidateMiss::Budget
                | CandidateMiss::BoundedUnsat
                | CandidateMiss::Unsupported
                | CandidateMiss::Rejected)
        ) {
            self.countermodels
                .prefix_miss
                .store(true, Ordering::Release);
            self.countermodels
                .counters
                .prefix_misses
                .fetch_add(1, Ordering::Relaxed);
        }
        result
    }

    fn cached_prefix2_program(&self) -> Option<Arc<PreparedCandidate>> {
        if !self.complete_model_source() {
            return None;
        }
        let program = self
            .countermodels
            .retained
            .lock()
            .unwrap()
            .prefix2_program
            .clone()?;
        Arc::ptr_eq(program.source(), &self.compiled().source_ontology).then_some(program)
    }

    fn prepare_cached_prefix2(
        &self,
        budget: &Budget<'_>,
    ) -> Result<Option<Arc<PreparedCandidate>>, CandidateMiss> {
        budget.check()?;
        if !self.positive_implications || !self.complete_model_source() {
            return Ok(None);
        }
        if let Some(p) = self.cached_prefix2_program() {
            return Ok(Some(p));
        }
        if self.countermodels.prefix2_miss.load(Ordering::Acquire) {
            return Ok(None);
        }
        let source = &self.compiled().source_ontology;
        if source.len() > 2_048 {
            self.countermodels
                .prefix2_miss
                .store(true, Ordering::Release);
            return Ok(None);
        }
        let _init = self
            .countermodels
            .prefix2_init
            .lock()
            .unwrap_or_else(|p| p.into_inner());
        budget.check()?;
        if let Some(p) = self.cached_prefix2_program() {
            return Ok(Some(p));
        }
        if self.countermodels.prefix2_miss.load(Ordering::Acquire) {
            return Ok(None);
        }
        let Some(prefix) = self.cached_countermodel() else {
            return Ok(None);
        };
        let prep_limits = CandidateLimits::default();
        let prep_budget = Budget::new(&prep_limits, budget.token());
        let build = (|| -> Result<Arc<PreparedCandidate>, CandidateMiss> {
            let mut specialized = None;
            for free_cells in [4usize, 3, 2] {
                let try_budget = Budget::new(&prep_limits, budget.token());
                match PreparedCandidate::prepare_prefix_with_budget(
                    Arc::clone(source),
                    &prefix,
                    free_cells,
                    &try_budget,
                ) {
                    Ok(p) => {
                        specialized = Some(Arc::new(p));
                        break;
                    }
                    Err(CandidateMiss::Cancelled) => return Err(CandidateMiss::Cancelled),
                    Err(_) => continue,
                }
            }
            let specialized = specialized.ok_or(CandidateMiss::Budget)?;
            prep_budget.check()?;
            let mut retained = self.countermodels.retained.lock().unwrap();
            let bytes = retained
                .program_bytes
                .checked_add(specialized.estimated_bytes())
                .ok_or(CandidateMiss::Budget)?;
            if bytes > MAX_PROGRAM_BYTES {
                return Err(CandidateMiss::Budget);
            }
            self.countermodels
                .native
                .install_prefix2(self.countermodels.native_epoch, Some(Arc::clone(&specialized)));
            retained.prefix2_program = Some(Arc::clone(&specialized));
            retained.program_bytes = bytes;
            Ok(specialized)
        })();
        match build {
            Ok(specialized) => Ok(Some(specialized)),
            Err(CandidateMiss::Cancelled) => Err(CandidateMiss::Cancelled),
            Err(_) => {
                self.countermodels
                    .prefix2_miss
                    .store(true, Ordering::Release);
                Ok(None)
            }
        }
    }

    fn unrestricted_extended_program(
        &self,
        budget: &Budget<'_>,
    ) -> Result<Arc<PreparedCandidate>, CandidateMiss> {
        let extended = self.candidate_program(budget, 1)?;
        if !extended.is_prefix_specialized() {
            return Ok(extended);
        }
        if let Some(unrestricted) = self
            .countermodels
            .retained
            .lock()
            .unwrap()
            .unrestricted_extended_program
            .clone()
            .filter(|program| Arc::ptr_eq(program.source(), &self.compiled().source_ontology))
        {
            return Ok(unrestricted);
        }
        // The specialization occupies the second retained slot. Broader fallback
        // is ephemeral and charged to the same request when retaining both
        // variants would exceed the aggregate byte limit.
        Ok(Arc::new(PreparedCandidate::prepare_extended_with_budget(
            Arc::clone(&self.compiled().source_ontology),
            1,
            budget,
        )?))
    }

    /// Install a model produced by the original-source validator, for example
    /// after validating an offline interpretation. No unchecked cache API exists.
    pub fn retain_countermodel(
        &self,
        model: Arc<OwnedValidatedModel>,
    ) -> Result<(), ModelRejection> {
        self.retain_countermodel_with_budget(model, None)
    }

    fn retain_countermodel_with_budget(
        &self,
        model: Arc<OwnedValidatedModel>,
        budget: Option<&Budget<'_>>,
    ) -> Result<(), ModelRejection> {
        self.retain_countermodel_with_budget_from(model, 0, budget)
    }

    fn retain_countermodel_with_budget_from(
        &self,
        model: Arc<OwnedValidatedModel>,
        start_object: usize,
        budget: Option<&Budget<'_>>,
    ) -> Result<(), ModelRejection> {
        let compiled = self.compiled();
        if compiled.source_axiom_count as usize != compiled.source_ontology.len()
            || !Arc::ptr_eq(model.source(), &compiled.source_ontology)
        {
            self.countermodels
                .retained
                .lock()
                .unwrap()
                .coverage_stats
                .source_rejections += 1;
            return Err(ModelRejection::SourceMismatch);
        }
        if !self.finite_models
            || !self.countermodel_reuse
            || compiled.clausifier_state.normalization_error.is_some()
        {
            return Err(ModelRejection::Unsupported);
        }
        if self.countermodel_capacity == 0 || model.estimated_bytes() > MAX_RETAINED_BYTES {
            return Err(ModelRejection::Resource(CandidateMiss::Budget));
        }
        let fact_model = Arc::clone(&model);
        let installed = {
            let mut retained = self.countermodels.retained.lock().unwrap();
            let (installed, evictions) = retained
                .insert_model_budget(
                    model,
                    self.countermodel_capacity,
                    self.countermodel_coverage,
                    budget,
                )
                .map_err(ModelRejection::Resource)?;
            self.countermodels
                .counters
                .evictions
                .fetch_add(evictions as u64, Ordering::Relaxed);
            installed
        };
        if installed {
            self.countermodels.remember_checked_facts_from(
                &compiled.source_ontology,
                &fact_model,
                start_object,
                budget,
            );
            self.countermodels
                .model_generation
                .fetch_add(1, Ordering::Release);
            // A later validated witness can resolve an earlier resource miss.
            // Drop both retained Unknowns and in-flight sentinels so an older
            // probe cannot republish inconclusive state after this boundary.
            self.invalidate_inconclusive_query_caches();
        }
        Ok(())
    }

    /// An explicit bounded attempt, also used by automatic dispatch. A miss
    /// conveys no semantic verdict. Cancellation and misses are never cached.
    /// A racing attempt declines, so no caller waits behind another SAT solve.
    pub fn prepare_countermodel(
        &self,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(CandidateMiss::Cancelled);
        }
        if let Some(model) = self.cached_countermodel() {
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(CandidateMiss::Cancelled);
            }
            return Ok(model);
        }
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if !self.finite_models
            || compiled.clausifier_state.normalization_error.is_some()
            || compiled.source_axiom_count as usize != source.len()
        {
            return Err(CandidateMiss::Unsupported);
        }
        let _solver = self.countermodels.solver()?;
        let budget = Budget::new(limits, token).with_native_pool(&self.countermodels.native);
        let use_quotient = source.interner().individual_count().max(1) > limits.objects.min(256);
        let program = if use_quotient {
            None
        } else {
            Some(self.candidate_program(&budget, 0)?)
        };
        // Preparation may race a successful publisher. Solving holds no lock.
        if let Some(model) = self.cached_countermodel() {
            budget.check()?;
            return Ok(model);
        }
        let c = &self.countermodels.counters;
        c.attempts.fetch_add(1, Ordering::Relaxed);
        let started = Instant::now();
        if use_quotient {
            c.quotient_attempts.fetch_add(1, Ordering::Relaxed);
        }
        let result = if let Some(program) = program {
            program.model_with_budget(source, None, &budget)
        } else {
            quotient_model_with_budget(source, &budget)
        };
        c.preparation_ns.fetch_add(
            started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64,
            Ordering::Relaxed,
        );
        let model = match result {
            Ok(model) => model,
            Err(miss) => {
                if use_quotient {
                    c.quotient_misses.fetch_add(1, Ordering::Relaxed);
                    if miss == CandidateMiss::BoundedUnsat {
                        c.quotient_bounded_unsat.fetch_add(1, Ordering::Relaxed);
                    }
                    if miss == CandidateMiss::Cancelled {
                        c.quotient_cancellations.fetch_add(1, Ordering::Relaxed);
                    }
                }
                c.misses.fetch_add(1, Ordering::Relaxed);
                return Err(miss);
            }
        };
        if token.is_some_and(CancellationToken::is_cancelled) {
            if use_quotient {
                c.quotient_misses.fetch_add(1, Ordering::Relaxed);
                c.quotient_cancellations.fetch_add(1, Ordering::Relaxed);
            }
            c.misses.fetch_add(1, Ordering::Relaxed);
            return Err(CandidateMiss::Cancelled);
        }
        let model = match self.pack_checked(model, &budget, |m| m.compact_with_budget(&budget)) {
            Ok(model) => model,
            Err(miss) => {
                if use_quotient {
                    c.quotient_misses.fetch_add(1, Ordering::Relaxed);
                    if miss == CandidateMiss::Cancelled {
                        c.quotient_cancellations.fetch_add(1, Ordering::Relaxed);
                    }
                }
                c.misses.fetch_add(1, Ordering::Relaxed);
                return Err(miss);
            }
        };
        if use_quotient {
            c.quotient_found.fetch_add(1, Ordering::Relaxed);
        }
        c.found.fetch_add(1, Ordering::Relaxed);
        if self.countermodel_reuse {
            // A model too large to retain still proves this consistency call.
            let _ = self.retain_countermodel_with_budget(Arc::clone(&model), Some(&budget));
            if budget.check() == Err(CandidateMiss::Cancelled) {
                return Err(CandidateMiss::Cancelled);
            }
        }
        Ok(model)
    }

    /// Evaluate a denial against the retained model; expose the checked object
    /// and query for diagnostics. Misses reach the ordinary query path.
    pub fn countermodel_witness(
        &self,
        query: ModelQuery<'_>,
        limits: &QueryLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Option<ModelWitness>, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let budget_limits = CandidateLimits {
            source_nodes: limits.nodes,
            expression_cells: limits.expression_cells,
            operations: limits.operations,
            time: limits.time,
            ..CandidateLimits::default()
        };
        let budget =
            Budget::new(&budget_limits, token).with_native_pool(&self.countermodels.native);
        let models = match self.query_countermodels(query, &budget) {
            Ok(models) => models,
            Err(CandidateMiss::Cancelled) => return Err(ReasonerError::Cancelled),
            Err(_) => {
                self.countermodels
                    .counters
                    .query_rejections
                    .fetch_add(1, Ordering::Relaxed);
                return Ok(None);
            }
        };
        let c = &self.countermodels.counters;
        for model in models {
            c.query_checks.fetch_add(1, Ordering::Relaxed);
            match model.witness_with_budget(&self.compiled().source_ontology, query, &budget) {
                Ok(Some(witness)) => {
                    self.witness_hit(query);
                    return Ok(Some(witness));
                }
                Ok(None) => (),
                Err(ModelRejection::Resource(CandidateMiss::Cancelled)) => {
                    return Err(ReasonerError::Cancelled);
                }
                Err(_) => {
                    c.query_rejections.fetch_add(1, Ordering::Relaxed);
                    return Ok(None);
                }
            }
        }
        c.inconclusive.fetch_add(1, Ordering::Relaxed);
        Ok(None)
    }

    fn query_countermodels(
        &self,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<Vec<Arc<OwnedValidatedModel>>, CandidateMiss> {
        budget.check()?;
        if !self.complete_model_source() {
            return Ok(Vec::new());
        }
        self.countermodels.retained.lock().unwrap().query_models(
            &self.compiled().source_ontology,
            query,
            budget,
        )
    }

    fn witness_hit(&self, query: ModelQuery<'_>) {
        let c = &self.countermodels.counters;
        match query {
            ModelQuery::Satisfiable(_) => &c.satisfiable_hits,
            ModelQuery::NotSubsumed(..) => &c.subsumption_hits,
            ModelQuery::NotInstance(..) => &c.instance_hits,
        }
        .fetch_add(1, Ordering::Relaxed);
    }

    fn retained_query_witness(
        &self,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<Option<ModelWitness>, CandidateMiss> {
        for model in self.query_countermodels(query, budget)? {
            match model.witness_with_budget(&self.compiled().source_ontology, query, budget) {
                Ok(Some(witness)) => {
                    self.witness_hit(query);
                    return Ok(Some(witness));
                }
                Ok(None) => (),
                Err(ModelRejection::Resource(miss)) => return Err(miss),
                Err(_) => return Err(CandidateMiss::Unsupported),
            }
        }
        Ok(None)
    }

    /// If a retained model already witnesses the positive endpoint but makes
    /// the requested superclass true, collect a small set of its other true
    /// named types that are not certified consequences of the endpoint.  A
    /// later finite solve may negate them jointly.  This is only search
    /// guidance: the resulting model and every denial are independently
    /// checked, and a miss falls back to the ordinary single query.
    fn joint_refinement_targets(
        &self,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
        token: Option<&CancellationToken>,
    ) -> Result<Vec<(Concept, Concept)>, CandidateMiss> {
        let ModelQuery::NotSubsumed(Concept::Named(sub), Concept::Named(sup)) = query else {
            return Ok(Vec::new());
        };
        self.countermodels
            .counters
            .joint_refinement_scans
            .fetch_add(1, Ordering::Relaxed);
        let positive = Concept::named(*sub);
        let source = &self.compiled().source_ontology;
        for model in self.query_countermodels(ModelQuery::Satisfiable(&positive), budget)? {
            let Some(witness) = model
                .witness_with_budget(source, ModelQuery::Satisfiable(&positive), budget)
                .map_err(|error| match error {
                    ModelRejection::Resource(miss) => miss,
                    _ => CandidateMiss::Unsupported,
                })?
            else {
                continue;
            };
            let object = witness.object();
            if !model.class_member(*sup, object) {
                continue;
            }
            let mut targets = vec![(positive.clone(), Concept::named(*sup))];
            for raw in 0..source.interner().concept_count() {
                budget.tick()?;
                let class = ConceptName::from_raw(raw as u32);
                if class == *sub || class == *sup || !model.class_member(class, object) {
                    continue;
                }
                match self.checked_subsumption(*sub, class, token) {
                    Ok(Some(_)) => continue,
                    Ok(None) => targets.push((positive.clone(), Concept::named(class))),
                    Err(ReasonerError::Cancelled) => return Err(CandidateMiss::Cancelled),
                    Err(_) => return Err(CandidateMiss::Unsupported),
                }
                if targets.len() == MAX_JOINT_REFINEMENT_TARGETS {
                    break;
                }
            }
            self.countermodels
                .counters
                .joint_refinement_targets
                .fetch_add(targets.len() as u64, Ordering::Relaxed);
            return Ok(targets);
        }
        Ok(Vec::new())
    }

    /// Propose a query witness within one budget. A miss is never an entailment.
    /// The public method permits small controlled sources as well as the
    /// automatically selected classification portfolio.
    pub fn prepare_query_countermodel(
        &self,
        query: ModelQuery<'_>,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<ModelWitness, CandidateMiss> {
        let budget = Budget::new(limits, token).with_native_pool(&self.countermodels.native);
        self.prepare_query_countermodel_in_budget(query, token, budget, false)
    }

    fn prepare_query_countermodel_in_budget(
        &self,
        query: ModelQuery<'_>,
        token: Option<&CancellationToken>,
        budget: Budget<'_>,
        large_source: bool,
    ) -> Result<ModelWitness, CandidateMiss> {
        let limits = budget.limits;
        budget.check()?;
        if !self.conditioned_models || !self.complete_model_source() {
            return Err(CandidateMiss::Unsupported);
        }
        if self.retained_sat {
            budget.share_sat_work();
        }
        // Capture before the lookup: a publication racing the scan must either
        // be visible in that scan or change this generation for the post-wait
        // recheck below.
        let generation = self.countermodels.model_generation.load(Ordering::Acquire);
        if let Some(witness) = self.retained_query_witness(query, &budget)? {
            return Ok(witness);
        }
        let _solver = self.countermodels.solver_waiting(&budget)?;
        let c = &self.countermodels.counters;
        if self.countermodels.model_generation.load(Ordering::Acquire) != generation {
            c.post_wait_rechecks.fetch_add(1, Ordering::Relaxed);
            if let Some(witness) = self.retained_query_witness(query, &budget)? {
                c.post_wait_witnesses.fetch_add(1, Ordering::Relaxed);
                return Ok(witness);
            }
        }
        let source = &self.compiled().source_ontology;
        let use_quotient = source.interner().individual_count().max(1) > limits.objects.min(256);
        let shape = &c.conditioned_by_query[match query {
            ModelQuery::Satisfiable(_) => 0,
            ModelQuery::NotSubsumed(..) => 1,
            ModelQuery::NotInstance(..) => 2,
        }];
        shape.queries.fetch_add(1, Ordering::Relaxed);
        let phase_start = budget.phase_ns();
        let started = Instant::now();
        let result = (|| {
            if large_source {
                c.conditioned_attempts.fetch_add(1, Ordering::Relaxed);
                shape.attempts.fetch_add(1, Ordering::Relaxed);
                match crate::finite_model::locality::witness(source, query, &budget) {
                    Ok(witness) => {
                        let witness = self
                            .pack_checked(witness, &budget, |w| w.compact_with_budget(&budget))?;
                        let _ = self.retain_countermodel_with_budget(
                            Arc::clone(witness.model()),
                            Some(&budget),
                        );
                        budget.check()?;
                        self.witness_hit(query);
                        return Ok(witness);
                    }
                    Err(CandidateMiss::Cancelled) => return Err(CandidateMiss::Cancelled),
                    Err(miss) => {
                        tracing::debug!(target: "sroiq::query_progress", stage = "locality_model_miss", ?query, ?miss);
                        // Continue the original portfolio under the SAME time,
                        // work, memory and SAT-propagation allowance.
                        budget.check()?;
                    }
                }
            }
            if use_quotient {
                c.conditioned_attempts.fetch_add(1, Ordering::Relaxed);
                shape.attempts.fetch_add(1, Ordering::Relaxed);
                let witness = c.conditioned_quotient.measure(&budget, || {
                    quotient_witness_with_budget(source, query, &budget)
                })?;
                budget.check()?;
                let witness =
                    self.pack_checked(witness, &budget, |w| w.compact_with_budget(&budget))?;
                let _ = self
                    .retain_countermodel_with_budget(Arc::clone(witness.model()), Some(&budget));
                if budget.check() == Err(CandidateMiss::Cancelled) {
                    return Err(CandidateMiss::Cancelled);
                }
                self.witness_hit(query);
                return Ok(witness);
            }
            if let Some(prefix) = self
                .cached_program_for(1)
                .filter(|p| p.is_prefix_specialized())
                .or_else(|| self.cached_prefix2_program())
            {
                let using_prefix2_directly = self
                    .cached_prefix2_program()
                    .is_some_and(|p2| Arc::ptr_eq(&p2, &prefix));
                c.conditioned_attempts.fetch_add(1, Ordering::Relaxed);
                shape.attempts.fetch_add(1, Ordering::Relaxed);
                if self.retained_sat {
                    budget.native_idle_eviction.set(false);
                }
                let result = c.conditioned_by_program[0].measure(&budget, || {
                    if self.retained_sat && !matches!(query, ModelQuery::NotInstance(..)) {
                        match self.countermodels.native.witness(
                            self.countermodels.native_epoch,
                            &prefix,
                            &self.compiled().source_ontology,
                            query,
                            &budget,
                        ) {
                            Ok(w) => Ok(w),
                            Err(CandidateMiss::Cancelled) => Err(CandidateMiss::Cancelled),
                            Err(CandidateMiss::BoundedUnsat) => Err(CandidateMiss::BoundedUnsat),
                            Err(_) => {
                                c.conditioned_attempts.fetch_add(1, Ordering::Relaxed);
                                shape.attempts.fetch_add(1, Ordering::Relaxed);
                                prefix.witness_with_budget(
                                    &self.compiled().source_ontology,
                                    query,
                                    &budget,
                                )
                            }
                        }
                    } else {
                        prefix.witness_with_budget(&self.compiled().source_ontology, query, &budget)
                    }
                });
                match result {
                    Ok(witness) => {
                        budget.check()?;
                        let witness = self
                            .pack_checked(witness, &budget, |w| w.compact_with_budget(&budget))?;
                        let start_object = if self.countermodels.checked_facts.get().is_some() {
                            self.cached_countermodel()
                                .map(|m| m.object_count())
                                .unwrap_or(0)
                        } else {
                            0
                        };
                        let _ = self.retain_countermodel_with_budget_from(
                            Arc::clone(witness.model()),
                            start_object,
                            Some(&budget),
                        );
                        if budget.check() == Err(CandidateMiss::Cancelled) {
                            return Err(CandidateMiss::Cancelled);
                        }
                        self.witness_hit(query);
                        c.prefix_witnesses.fetch_add(1, Ordering::Relaxed);
                        return Ok(witness);
                    }
                    Err(CandidateMiss::Cancelled) => return Err(CandidateMiss::Cancelled),
                    Err(CandidateMiss::BoundedUnsat) => {
                        c.bounded_unsat_misses.fetch_add(1, Ordering::Relaxed);
                        shape.bounded_unsat.fetch_add(1, Ordering::Relaxed);
                        if !using_prefix2_directly
                            && !matches!(query, ModelQuery::NotInstance(..))
                            && let Some(prefix2) = self.prepare_cached_prefix2(&budget)?
                        {
                            c.conditioned_attempts.fetch_add(1, Ordering::Relaxed);
                            shape.attempts.fetch_add(1, Ordering::Relaxed);
                            let res2 = c.conditioned_by_program[0].measure(&budget, || {
                                if self.retained_sat {
                                    match self.countermodels.native.witness(
                                        self.countermodels.native_epoch,
                                        &prefix2,
                                        &self.compiled().source_ontology,
                                        query,
                                        &budget,
                                    ) {
                                        Ok(w) => Ok(w),
                                        Err(CandidateMiss::Cancelled) => {
                                            Err(CandidateMiss::Cancelled)
                                        }
                                        Err(CandidateMiss::BoundedUnsat) => {
                                            Err(CandidateMiss::BoundedUnsat)
                                        }
                                        Err(_) => prefix2.witness_with_budget(
                                            &self.compiled().source_ontology,
                                            query,
                                            &budget,
                                        ),
                                    }
                                } else {
                                    prefix2.witness_with_budget(
                                        &self.compiled().source_ontology,
                                        query,
                                        &budget,
                                    )
                                }
                            });
                            match res2 {
                                Ok(witness) => {
                                    budget.check()?;
                                    let witness = self.pack_checked(witness, &budget, |w| {
                                        w.compact_with_budget(&budget)
                                    })?;
                                    let start_object =
                                        if self.countermodels.checked_facts.get().is_some() {
                                            self.cached_countermodel()
                                                .map(|m| m.object_count())
                                                .unwrap_or(0)
                                        } else {
                                            0
                                        };
                                    let _ = self.retain_countermodel_with_budget_from(
                                        Arc::clone(witness.model()),
                                        start_object,
                                        Some(&budget),
                                    );
                                    if budget.check() == Err(CandidateMiss::Cancelled) {
                                        return Err(CandidateMiss::Cancelled);
                                    }
                                    self.witness_hit(query);
                                    c.prefix_witnesses.fetch_add(1, Ordering::Relaxed);
                                    return Ok(witness);
                                }
                                Err(CandidateMiss::Cancelled) => {
                                    return Err(CandidateMiss::Cancelled);
                                }
                                Err(CandidateMiss::BoundedUnsat) => {
                                    c.bounded_unsat_misses.fetch_add(1, Ordering::Relaxed);
                                    shape.bounded_unsat.fetch_add(1, Ordering::Relaxed);
                                }
                                Err(_) => {}
                            }
                        }
                    }
                    Err(miss) => {
                        tracing::debug!(target: "sroiq::query_progress", stage = "prefix_query_miss", ?query, ?miss,
                            cnf_bytes = prefix.cnf_bytes(), work = budget.work.get());
                    }
                }
            }
            // Speculative prefix probes may decline when the two native
            // owners hold learned base state. Genuine carrier fallback can
            // evict idle owners under the same aggregate reservation.
            budget.native_idle_eviction.set(true);
            let small_source = self.small_model_source();
            let moderate_source = self.moderate_conditioned_model_source();
            let last_carrier = if large_source {
                3
            } else if small_source || moderate_source {
                MAX_SMALL_FRESH_OBJECTS
            } else {
                1
            };
            let mut checked = None;
            let mut refinement_targets = Vec::new();
            let mut refinement_checked = false;
            // Keep the coalescing lease through checked-model publication;
            // releasing it after SAT but before retention would wake a peer
            // too early to observe the joint witness.
            let mut joint_refiner = None;
            let carrier_order: Vec<usize> = if large_source {
                LARGE_MODEL_FRESH_OBJECT_ORDER.to_vec()
            } else if moderate_source && !small_source {
                MODERATE_FRESH_OBJECT_ORDER.to_vec()
            } else {
                (0..=last_carrier).collect()
            };
            for additional in carrier_order {
                budget.check()?;
                // Only pay for candidate discovery after the base carrier has
                // actually failed. Most classification queries never need it.
                // Large-source requests use the measured single-denial path;
                // speculative joint denials must not spend its solve budget.
                if additional > 0 && !refinement_checked && !large_source {
                    refinement_targets = match self.joint_refinement_targets(query, &budget, token)
                    {
                        Ok(targets) => targets,
                        Err(CandidateMiss::Cancelled) => return Err(CandidateMiss::Cancelled),
                        // Target discovery is search guidance only. Resource,
                        // support, and positive-check misses must preserve the
                        // complete ordinary single-query path.
                        Err(_) => Vec::new(),
                    };
                    refinement_checked = true;
                }
                let program_result = if additional == 1 {
                    self.unrestricted_extended_program(&budget)
                } else {
                    self.candidate_program(&budget, additional)
                };
                let program = match program_result {
                    Ok(program) => program,
                    Err(miss) => {
                        tracing::debug!(target: "sroiq::query_progress", stage = "carrier_program_miss", ?query,
                            additional, ?miss, work = budget.work.get(), charged_bytes = budget.bytes.get());
                        return Err(miss);
                    }
                };
                if additional > 0 && refinement_targets.len() > 1 && joint_refiner.is_none() {
                    let lease = self.countermodels.joint_refiner_waiting(&budget)?;
                    // A preceding joint refiner may have published exactly the
                    // model this query needed while we were queued.
                    if let Some(witness) = self.retained_query_witness(query, &budget)? {
                        c.joint_refinement_reuses.fetch_add(1, Ordering::Relaxed);
                        return Ok(witness);
                    }
                    joint_refiner = Some(lease);
                }
                c.conditioned_attempts.fetch_add(1, Ordering::Relaxed);
                shape.attempts.fetch_add(1, Ordering::Relaxed);
                let slot = match additional {
                    0 => 1,
                    1 => 2,
                    _ => 3,
                };
                match c.conditioned_by_program[slot].measure(&budget, || {
                    if self.retained_sat
                        && additional == 0
                        && !matches!(query, ModelQuery::NotInstance(..))
                    {
                        match self.countermodels.native.witness(
                            self.countermodels.native_epoch,
                            &program,
                            &self.compiled().source_ontology,
                            query,
                            &budget,
                        ) {
                            Ok(w) => Ok(w),
                            Err(CandidateMiss::Cancelled) => Err(CandidateMiss::Cancelled),
                            // Guarded queries encode the complete existential
                            // denial. Finite UNSAT still decides no ontology fact.
                            Err(CandidateMiss::BoundedUnsat) => Err(CandidateMiss::BoundedUnsat),
                            Err(_) => {
                                c.conditioned_attempts.fetch_add(1, Ordering::Relaxed);
                                shape.attempts.fetch_add(1, Ordering::Relaxed);
                                program.witness_with_budget(
                                    &self.compiled().source_ontology,
                                    query,
                                    &budget,
                                )
                            }
                        }
                    } else if additional > 0 && refinement_targets.len() > 1 {
                        c.joint_refinement_attempts
                            .fetch_add(1, Ordering::Relaxed);
                        let refined = program
                            .classification_model_with_budget(
                                &self.compiled().source_ontology,
                                &refinement_targets,
                                &budget,
                            )
                            .and_then(|model| {
                                model
                                    .witness_with_budget(
                                        &self.compiled().source_ontology,
                                        query,
                                        &budget,
                                    )
                                    .map_err(|error| match error {
                                        ModelRejection::Resource(miss) => miss,
                                        _ => CandidateMiss::Rejected,
                                    })?
                                    .ok_or(CandidateMiss::Rejected)
                            });
                        match refined {
                            Ok(witness) => {
                                c.joint_refinement_models.fetch_add(1, Ordering::Relaxed);
                                Ok(witness)
                            }
                            Err(CandidateMiss::Cancelled) => Err(CandidateMiss::Cancelled),
                            Err(miss) => {
                                c.joint_refinement_fallbacks
                                    .fetch_add(1, Ordering::Relaxed);
                                tracing::debug!(target: "sroiq::query_progress", stage = "joint_refinement_miss", ?query, ?miss,
                                    targets = refinement_targets.len(), work = budget.work.get());
                                program.witness_with_budget(
                                    &self.compiled().source_ontology,
                                    query,
                                    &budget,
                                )
                            }
                        }
                    } else {
                        program.witness_with_budget(
                            &self.compiled().source_ontology,
                            query,
                            &budget,
                        )
                    }
                }) {
                    Ok(witness) => {
                        checked = Some(witness);
                        break;
                    }
                    Err(CandidateMiss::BoundedUnsat) if additional < last_carrier => {
                        tracing::debug!(target: "sroiq::query_progress", stage = "carrier_query_miss", ?query,
                            additional, work = budget.work.get());
                        c.bounded_unsat_misses.fetch_add(1, Ordering::Relaxed);
                        shape.bounded_unsat.fetch_add(1, Ordering::Relaxed);
                    }
                    Err(CandidateMiss::SolverUnknown) if additional < last_carrier => {
                        // Unknown is local to this finite carrier and SAT
                        // allowance. A larger carrier can contain a much easier
                        // witness (especially just above a minimum-domain
                        // boundary), so keep the bounded portfolio fail-open.
                        tracing::debug!(target: "sroiq::query_progress", stage = "carrier_query_unknown", ?query,
                            additional, work = budget.work.get());
                    }
                    Err(miss) => return Err(miss),
                }
            }
            let witness = checked.ok_or(CandidateMiss::BoundedUnsat)?;
            budget.check()?;
            // Validation and the requested denial have BOTH been checked.
            let witness =
                self.pack_checked(witness, &budget, |w| w.compact_with_budget(&budget))?;
            let _ =
                self.retain_countermodel_with_budget(Arc::clone(witness.model()), Some(&budget));
            if budget.check() == Err(CandidateMiss::Cancelled) {
                return Err(CandidateMiss::Cancelled);
            }
            self.witness_hit(query);
            Ok(witness)
        })();
        let ns = started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64;
        c.conditioned_ns.fetch_add(ns, Ordering::Relaxed);
        shape.ns.fetch_add(ns, Ordering::Relaxed);
        let costs = std::array::from_fn(|i| budget.phase_ns()[i].saturating_sub(phase_start[i]));
        let measured = crate::finite_model::CandidateCosts::from_array(costs).total_ns();
        debug_assert!(measured <= ns, "conditioned phase timers overlap");
        shape
            .other_ns
            .fetch_add(ns.saturating_sub(measured), Ordering::Relaxed);
        for (slot, ns) in shape.costs.iter().zip(costs) {
            slot.fetch_add(ns, Ordering::Relaxed);
        }
        shape
            .work
            .fetch_add(budget.work.get() as u64, Ordering::Relaxed);
        shape
            .copied_cnf_bytes
            .fetch_add(budget.copied_cnf_bytes.get() as u64, Ordering::Relaxed);
        c.conditioned_work
            .fetch_add(budget.work.get() as u64, Ordering::Relaxed);
        c.copied_cnf_bytes
            .fetch_add(budget.copied_cnf_bytes.get() as u64, Ordering::Relaxed);
        match &result {
            Ok(_) => {
                self.countermodels
                    .conditioned_miss_streak
                    .store(0, Ordering::Relaxed);
                self.countermodels
                    .conditioned_miss_streak_ns
                    .store(0, Ordering::Relaxed);
                c.conditioned_witnesses.fetch_add(1, Ordering::Relaxed);
                shape.witnesses.fetch_add(1, Ordering::Relaxed);
            }
            Err(miss) => {
                if *miss != CandidateMiss::Cancelled {
                    self.countermodels
                        .conditioned_miss_streak
                        .fetch_add(1, Ordering::Relaxed);
                    self.countermodels
                        .conditioned_miss_streak_ns
                        .fetch_add(ns, Ordering::Relaxed);
                }
                tracing::debug!(target: "sroiq::query_progress", stage = "candidate_query_miss", ?query, ?miss,
                    work = budget.work.get(), charged_bytes = budget.bytes.get(), copied_cnf_bytes = budget.copied_cnf_bytes.get(),
                    seconds = started.elapsed().as_secs_f64());
                c.conditioned_misses.fetch_add(1, Ordering::Relaxed);
                shape.misses.fetch_add(1, Ordering::Relaxed);
                match miss {
                    CandidateMiss::BoundedUnsat => {
                        c.bounded_unsat_misses.fetch_add(1, Ordering::Relaxed);
                        shape.bounded_unsat.fetch_add(1, Ordering::Relaxed);
                    }
                    CandidateMiss::Cancelled => {
                        c.cancellations.fetch_add(1, Ordering::Relaxed);
                    }
                    CandidateMiss::Rejected => {
                        c.query_rejections.fetch_add(1, Ordering::Relaxed);
                    }
                    _ => (),
                }
            }
        }
        result
    }

    pub fn countermodel_stats(&self) -> CountermodelStats {
        let c = &self.countermodels.counters;
        let read = |counter: &AtomicU64| counter.load(Ordering::Relaxed);
        let (retained_bytes, retained_program_bytes, retained_models, compact_models, coverage) = {
            let retained = self.countermodels.retained.lock().unwrap();
            (
                if retained.models.capacity() == 0 {
                    0
                } else {
                    retained.estimated_bytes()
                },
                retained.program_bytes,
                retained.models.len(),
                retained
                    .models
                    .iter()
                    .filter(|m| m.model.is_compact())
                    .count(),
                retained.coverage_snapshot(self.countermodel_coverage),
            )
        };
        CountermodelStats {
            coverage,
            checked_counterexamples: self
                .countermodels
                .checked_facts
                .get()
                .map(|f| f.lock().unwrap().stats())
                .unwrap_or_default(),
            conditioned_programs: std::array::from_fn(|i| c.conditioned_by_program[i].snapshot()),
            conditioned_quotient: c.conditioned_quotient.snapshot(),
            retained_sat: self.countermodels.native.snapshot(),
            classification_batch: c.classification_batch.snapshot(),
            conditioned_satisfiable: c.conditioned_by_query[0].snapshot(),
            conditioned_subsumption: c.conditioned_by_query[1].snapshot(),
            conditioned_instance: c.conditioned_by_query[2].snapshot(),
            batch_runs: read(&c.batch_runs),
            batch_considered: read(&c.batch_considered),
            batch_denials: read(&c.batch_denials),
            batch_duplicates: read(&c.batch_duplicates),
            batch_positive_skipped: read(&c.batch_positive_skipped),
            batch_cached_skipped: read(&c.batch_cached_skipped),
            batch_attempts: read(&c.batch_attempts),
            batch_model_admissions: read(&c.batch_model_admissions),
            batch_witnesses: read(&c.batch_witnesses),
            batch_unsat: read(&c.batch_unsat),
            batch_splits: read(&c.batch_splits),
            batch_budget_misses: read(&c.batch_budget_misses),
            batch_unsupported: read(&c.batch_unsupported),
            batch_busy: read(&c.batch_busy),
            batch_solver_unknown: read(&c.batch_solver_unknown),
            batch_rejected: read(&c.batch_rejected),
            batch_cancelled: read(&c.batch_cancelled),
            batch_work: read(&c.batch_work),
            batch_bytes: read(&c.batch_bytes),
            batch_copied_cnf_bytes: read(&c.batch_copied_cnf_bytes),
            batch_propagations_reserved: read(&c.batch_propagations_reserved),
            batch_ns: read(&c.batch_ns),
            program_attempts: read(&c.program_attempts),
            program_builds: read(&c.program_builds),
            program_hits: read(&c.program_hits),
            clause_reductions: read(&c.clause_reductions),
            prefix_builds: read(&c.prefix_builds),
            prefix_misses: read(&c.prefix_misses),
            prefix_witnesses: read(&c.prefix_witnesses),
            conditioned_attempts: read(&c.conditioned_attempts),
            conditioned_witnesses: read(&c.conditioned_witnesses),
            conditioned_misses: read(&c.conditioned_misses),
            post_wait_rechecks: read(&c.post_wait_rechecks),
            post_wait_witnesses: read(&c.post_wait_witnesses),
            joint_refinement_scans: read(&c.joint_refinement_scans),
            joint_refinement_targets: read(&c.joint_refinement_targets),
            joint_refinement_attempts: read(&c.joint_refinement_attempts),
            joint_refinement_models: read(&c.joint_refinement_models),
            joint_refinement_fallbacks: read(&c.joint_refinement_fallbacks),
            joint_refinement_waits: read(&c.joint_refinement_waits),
            joint_refinement_reuses: read(&c.joint_refinement_reuses),
            bounded_unsat_misses: read(&c.bounded_unsat_misses),
            cancellations: read(&c.cancellations),
            copied_cnf_bytes: read(&c.copied_cnf_bytes),
            conditioned_ns: read(&c.conditioned_ns),
            conditioned_work: read(&c.conditioned_work),
            evictions: read(&c.evictions),
            packing_attempts: read(&c.packing_attempts),
            packing_misses: read(&c.packing_misses),
            packing_ns: read(&c.packing_ns),
            edit_proposal_attempts: read(&c.edit_proposal_attempts),
            edit_proposal_accepted: read(&c.edit_proposal_accepted),
            edit_proposal_rejected: read(&c.edit_proposal_rejected),
            edit_proposal_budget_misses: read(&c.edit_proposal_budget_misses),
            edit_proposal_cancellations: read(&c.edit_proposal_cancellations),
            quotient_attempts: read(&c.quotient_attempts),
            quotient_found: read(&c.quotient_found),
            quotient_misses: read(&c.quotient_misses),
            quotient_bounded_unsat: read(&c.quotient_bounded_unsat),
            quotient_cancellations: read(&c.quotient_cancellations),
            compact_models,
            model_capacity: self.countermodel_capacity,

            attempts: read(&c.attempts),
            found: read(&c.found),
            misses: read(&c.misses),
            preparation_ns: read(&c.preparation_ns),
            retained_bytes,
            retained_program_bytes,
            retained_models,
            consistency_hits: read(&c.consistency_hits),
            query_checks: read(&c.query_checks),
            satisfiable_hits: read(&c.satisfiable_hits),
            subsumption_hits: read(&c.subsumption_hits),
            instance_hits: read(&c.instance_hits),
            inconclusive: read(&c.inconclusive),
            query_rejections: read(&c.query_rejections),
            sat_fallbacks: read(&c.sat_fallbacks),
            sub_fallbacks: read(&c.sub_fallbacks),
            instance_fallbacks: read(&c.instance_fallbacks),
            pseudo_model_builds: read(&c.pseudo_model_builds),
            completion_builds: read(&c.completion_builds),
        }
    }

    pub(super) fn finite_model_selected(&self) -> bool {
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        let named = source.interner().individual_count();
        let certified_refutation = self.population_reasoning
            && compiled
                .population
                .divisibility
                .as_ref()
                .is_some_and(|certificate| Arc::ptr_eq(&certificate.certificate().source, source));
        self.finite_models
            && !certified_refutation
            && compiled.source_axiom_count as usize == source.len()
            && (self.small_model_source()
                || self.quotient_model_source()
                // A large branching TBox need not have many named objects.
                // The original-AST proposer, carrier/work/byte limits and
                // independent validation still bound and check every attempt.
                || (named <= 256
                    && (64..=10_000).contains(&source.len())
                    && (compiled
                        .absorbed
                        .iter()
                        .any(|clause| clause.body.is_empty() && clause.head.len() > 1)
                        || compiled
                            .absorbed
                            .iter()
                            .filter(|clause| clause.head.len() > 1)
                            .take(32)
                            .count()
                            == 32)))
    }

    pub(crate) fn warm_countermodel(&self, token: &CancellationToken) -> Result<(), ReasonerError> {
        if self.countermodel_reuse
            && self.cached_countermodel().is_none()
            && self.finite_model_selected()
        {
            if let Err(CandidateMiss::Cancelled) =
                self.prepare_countermodel(&CandidateLimits::default(), Some(token))
            {
                return Err(ReasonerError::Cancelled);
            }
        }
        if self.conditioned_models
            && self.countermodel_reuse
            && self.finite_model_selected()
            && !self.quotient_model_source()
        {
            let limits = CandidateLimits::default();
            let prefer_multi_cell_prefix = self.cached_countermodel().is_some_and(|m| {
                m.object_count() >= 32
                    && m.object_count() + 4 <= limits.objects
                    && self.compiled().source_ontology.len() <= 2_048
            });
            if !prefer_multi_cell_prefix {
                let budget = Budget::new(&limits, Some(token));
                if let Err(CandidateMiss::Cancelled) = self.reduce_cached_program(&budget) {
                    return Err(ReasonerError::Cancelled);
                }
            }
            if prefer_multi_cell_prefix {
                let budget = Budget::new(&limits, Some(token));
                if let Err(CandidateMiss::Cancelled) = self.prepare_cached_prefix2(&budget) {
                    return Err(ReasonerError::Cancelled);
                }
            }
            if self.cached_prefix2_program().is_none() {
                let budget = Budget::new(&limits, Some(token));
                if let Err(CandidateMiss::Cancelled) = self.candidate_program(&budget, 1) {
                    return Err(ReasonerError::Cancelled);
                }
                let budget = Budget::new(&limits, Some(token));
                if let Err(CandidateMiss::Cancelled) = self.specialize_cached_prefix(&budget) {
                    return Err(ReasonerError::Cancelled);
                }
            }
        }
        tracing::debug!(target: "sroiq::query_progress", stage = "query_program_warm", stats = ?self.countermodel_stats());
        Ok(())
    }

    pub(crate) fn model_witness(
        &self,
        query: ModelQuery<'_>,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        if self.finite_models && self.countermodel_reuse && self.countermodel_capacity > 0 {
            if let Some(facts) = self.countermodels.checked_facts.get() {
                let hit = facts
                    .lock()
                    .unwrap()
                    .contains(&self.compiled().source_ontology, query);
                if hit {
                    if token.is_some_and(CancellationToken::is_cancelled) {
                        return Err(ReasonerError::Cancelled);
                    }
                    self.witness_hit(query);
                    return Ok(true);
                }
            }
        }
        let conditioned_allowed = self.conditioned_models
            && self.countermodel_reuse
            && !self.conditioned_circuit_open();
        if conditioned_allowed && self.large_model_source() {
            let limits = large_model_limits();
            let budget = Budget::new(&limits, token)
                .with_role_names_limit(LARGE_MODEL_MAX_ROLES)
                .with_native_pool(&self.countermodels.native);
            match self.prepare_query_countermodel_in_budget(query, token, budget, true) {
                Ok(_) => return Ok(true),
                Err(CandidateMiss::Cancelled) => return Err(ReasonerError::Cancelled),
                Err(_) => return Ok(false),
            }
        }
        if conditioned_allowed && self.finite_model_selected() {
            match self.prepare_query_countermodel(query, &CandidateLimits::default(), token) {
                Ok(_) => return Ok(true),
                Err(CandidateMiss::Cancelled) => return Err(ReasonerError::Cancelled),
                Err(_) => return Ok(false),
            }
        }
        Ok(self
            .countermodel_witness(query, &QueryLimits::default(), token)?
            .is_some())
    }

    fn conditioned_circuit_open(&self) -> bool {
        self.countermodels
            .conditioned_miss_streak
            .load(Ordering::Relaxed)
            >= CONDITIONED_CIRCUIT_BREAKER_MIN_STREAK
            && self
                .countermodels
                .conditioned_miss_streak_ns
                .load(Ordering::Relaxed)
                >= CONDITIONED_CIRCUIT_BREAKER_MIN_NS
    }

    pub(super) fn has_prefix_program(&self) -> bool {
        self.cached_prefix2_program().is_some()
            || self
                .cached_program_for(1)
                .is_some_and(|p| p.is_prefix_specialized())
    }

    pub(super) fn checked_facts_contains(&self, query: ModelQuery<'_>) -> bool {
        self.countermodels
            .checked_facts
            .get()
            .is_some_and(|f| f.lock().unwrap().contains(&self.compiled().source_ontology, query))
    }

    pub(super) fn preharvest_prefix_non_subsumptions(
        &self,
        pairs: &[(ConceptName, ConceptName)],
        token: Option<&CancellationToken>,
    ) -> Result<Vec<(ConceptName, ConceptName)>, ReasonerError> {
        use rayon::prelude::*;
        if pairs.is_empty() || !self.conditioned_models || !self.complete_model_source() {
            return Ok(Vec::new());
        }
        let Some(prefix) = self
            .cached_program_for(1)
            .filter(|p| p.is_prefix_specialized())
            .or_else(|| self.cached_prefix2_program())
        else {
            return Ok(Vec::new());
        };
        let source = &self.compiled().source_ontology;
        let start_object = self
            .cached_countermodel()
            .map(|m| m.object_count())
            .unwrap_or(0);
        let limits = CandidateLimits::default();
        let cancelled = AtomicBool::new(false);
        let misses: Vec<(ConceptName, ConceptName)> = pairs
            .par_iter()
            .filter_map(|&(sub, sup)| {
                if cancelled.load(Ordering::Relaxed)
                    || token.is_some_and(CancellationToken::is_cancelled)
                {
                    cancelled.store(true, Ordering::Relaxed);
                    return None;
                }
                let sub_c = Concept::Named(sub);
                let sup_c = Concept::Named(sup);
                let query = ModelQuery::NotSubsumed(&sub_c, &sup_c);
                if self.checked_facts_contains(query) {
                    return None;
                }
                let budget =
                    Budget::new(&limits, token).with_native_pool(&self.countermodels.native);
                let Ok(_solver) = self.countermodels.solver_waiting(&budget) else {
                    return Some((sub, sup));
                };
                if self.checked_facts_contains(query) {
                    return None;
                }
                let res = if self.retained_sat {
                    self.countermodels.native.witness(
                        self.countermodels.native_epoch,
                        &prefix,
                        source,
                        query,
                        &budget,
                    )
                } else {
                    prefix.witness_with_budget(source, query, &budget)
                };
                match res {
                    Ok(witness) => {
                        if let Ok(witness) =
                            self.pack_checked(witness, &budget, |w| w.compact_with_budget(&budget))
                        {
                            let _ = self.retain_countermodel_with_budget_from(
                                Arc::clone(witness.model()),
                                if self.countermodels.checked_facts.get().is_some() {
                                    start_object
                                } else {
                                    0
                                },
                                Some(&budget),
                            );
                        }
                        None
                    }
                    Err(CandidateMiss::Cancelled) => {
                        cancelled.store(true, Ordering::Relaxed);
                        None
                    }
                    Err(_) => Some((sub, sup)),
                }
            })
            .collect();
        if cancelled.load(Ordering::Relaxed) || token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        Ok(misses)
    }

    pub(crate) fn conditioned_model_selected(&self) -> bool {
        self.conditioned_models && self.complete_model_source() && self.finite_model_selected()
    }

    fn large_model_source(&self) -> bool {
        let source = &self.compiled().source_ontology;
        self.finite_models
            && self.complete_model_source()
            && self.reasoning_limits == ReasoningLimits::default()
            && (10_000..=LARGE_MODEL_MAX_AXIOMS).contains(&source.len())
            && source.interner().individual_count() == 0
            && source.interner().concept_count() <= 50_000
            && source.interner().role_count() <= LARGE_MODEL_MAX_ROLES
    }
}

#[cfg(test)]
mod tests;
