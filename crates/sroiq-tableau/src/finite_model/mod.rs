//! Bounded finite interpretations are witnesses, never refutations.
//!
//! The proposer is intentionally incomplete. Its SAT clauses do not enter the
//! tableau. Only [`validate_model`] can construct a [`ValidatedModel`], by
//! evaluating the original input independently of normalization and SAT.
mod candidate;
mod certificate;
mod cnf;
mod costs;
pub(crate) mod empty_class;
mod equivalence;
pub(crate) mod full_class;
pub(crate) mod locality;
pub(crate) mod named;
pub(crate) mod native;
mod packed;
mod program;
mod quotient;
mod sat;
mod specialize;
mod translate;
mod validate;

pub(crate) const MAX_INSTANCE_DENIALS: usize = 8_192;

pub use certificate::{Interpretation, UncheckedModel};
pub use costs::CandidateCosts;
pub(crate) use costs::{PHASES, Phase};
pub(crate) use program::MAX_CLASSIFICATION_TARGETS;
pub use program::PreparedCandidate;
pub use quotient::{find_primary_quotient_model_with_fresh_objects, find_quotient_model};
pub(crate) use quotient::{
    quotient_model_with_budget, quotient_source_admissible, quotient_witness_with_budget,
};
pub(crate) use translate::translate_model_proposal;
pub use validate::{
    ModelQuery, ModelRejection, ModelWitness, OwnedValidatedModel, QueryLimits, ValidatedModel,
    WitnessQuery, validate_model,
};

use crate::CancellationToken;
use sroiq_syntax::Ontology;
use std::cell::Cell;
use std::time::{Duration, Instant};

/// Cost admission for the small-source carrier portfolio, not a semantic
/// certificate. The bounded grammar scan uses the same original-source checker
/// as validation; no vocabulary labels or expected query answers select it.
pub(crate) fn small_source_admissible(source: &Ontology) -> bool {
    let signature = source.interner();
    if source.len() > 128
        || signature.individual_count() > 8
        || signature.concept_count() > 128
        || signature.role_count() > 8
        || signature.data_property_count() != 0
    {
        return false;
    }
    let limits = CandidateLimits {
        objects: 8,
        axioms: 128,
        source_nodes: 2_048,
        operations: 16_384,
        rust_bytes: 256 * 1024,
        ..CandidateLimits::default()
    };
    validate::check_source(source, &Budget::new(&limits, None)).is_ok()
}

/// All limits apply to a candidate attempt, not to ontology semantics.
#[derive(Clone, Debug)]
pub struct CandidateLimits {
    /// Maximum number of public individual names admitted from the source
    /// signature. This is independent of `objects`: OWL does not impose a
    /// unique-name assumption, so many names may denote one carrier object.
    pub individual_names: usize,
    pub objects: usize,
    pub axioms: usize,
    pub source_nodes: usize,
    pub edges: usize,
    pub variables: usize,
    pub clauses: usize,
    pub cnf_literals: usize,
    pub expression_cells: usize,
    pub operations: usize,
    pub sat_bytes: usize,
    /// Conservative charges for Rust buffers, separately from the C solver.
    pub rust_bytes: usize,
    pub propagations: u64,
    /// Shared wall-clock slice for preparation, solving and validation.
    pub time: Duration,
}

impl Default for CandidateLimits {
    fn default() -> Self {
        Self {
            individual_names: 4_096,
            objects: 256,
            axioms: 10_000,
            source_nodes: 100_000,
            edges: 250_000,
            variables: 500_000,
            clauses: 2_000_000,
            cnf_literals: 12_000_000,
            expression_cells: 1_000_000,
            operations: 50_000_000,
            sat_bytes: 256 * 1024 * 1024,
            rust_bytes: 256 * 1024 * 1024,
            propagations: 10_000_000,
            time: Duration::from_millis(2_000),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CandidateMiss {
    Unsupported,
    UnresolvedImports,
    Budget,
    Cancelled,
    /// No model in this candidate space. Not an ontology refutation.
    BoundedUnsat,
    SolverUnknown,
    Rejected,
}

#[derive(Debug)]
pub enum CandidateResult<'a> {
    Found(Box<UncheckedModel<'a>>),
    Miss(CandidateMiss),
}

#[derive(Clone, Debug, Default)]
pub struct CandidateStats {
    pub objects: usize,
    pub edges: usize,
    pub variables: usize,
    pub clauses: usize,
    pub preparation: Duration,
    pub solving: Duration,
    pub validation: Duration,
    pub expression_nodes: usize,
    pub expression_edges: usize,
    pub expression_intern_hits: usize,
    pub expression_work: usize,
    pub expression_bytes: usize,
    pub expression_cache_hits: usize,
    pub copied_cnf_bytes: usize,
    pub operations: usize,
}

pub(crate) struct Budget<'a> {
    pub limits: &'a CandidateLimits,
    // Ordinary finite-model search retains its narrow signature bound. A
    // separately bounded singleton proposal may validate a wider signature.
    role_names_limit: usize,
    token: Option<&'a CancellationToken>,
    deadline: Instant,
    pub(crate) work: Cell<usize>,
    pub(crate) bytes: Cell<usize>,
    pub(crate) copied_cnf_bytes: Cell<usize>,
    sat_slices: Cell<Option<(usize, u64)>>,
    pub(crate) sat_reserved: Cell<u64>,
    phase_ns: [Cell<u64>; PHASES],
    shared_sat_remaining: Cell<Option<u64>>,
    pub(crate) native_pool: Option<&'a native::NativePool>,
    pub(crate) native_idle_eviction: Cell<bool>,
}

impl<'a> Budget<'a> {
    pub(crate) fn new(limits: &'a CandidateLimits, token: Option<&'a CancellationToken>) -> Self {
        let now = Instant::now();
        Self {
            limits,
            role_names_limit: 256,
            token,
            deadline: now.checked_add(limits.time).unwrap_or(now),
            work: Cell::new(0),
            bytes: Cell::new(0),
            copied_cnf_bytes: Cell::new(0),
            sat_slices: Cell::new(None),
            sat_reserved: Cell::new(0),
            phase_ns: std::array::from_fn(|_| Cell::new(0)),
            shared_sat_remaining: Cell::new(None),
            native_pool: None,
            native_idle_eviction: Cell::new(true),
        }
    }
    pub(crate) fn with_role_names_limit(mut self, limit: usize) -> Self {
        self.role_names_limit = limit;
        self
    }
    /// Optional indexing shares its caller's cancellation and earlier deadline.
    /// The caller also caps the child limits and accounts its work/allocations.
    pub(crate) fn bounded_child<'b>(&'b self, limits: &'b CandidateLimits) -> Budget<'b> {
        let mut child = Budget::new(limits, self.token);
        child.deadline = child.deadline.min(self.deadline);
        child.role_names_limit = self.role_names_limit;
        child.native_pool = self.native_pool;
        child
    }
    /// Charge a completed sequential child attempt back to this aggregate
    /// budget. Child limits must already be capped to the parent's remaining
    /// work and allocation allowances. Phase and CNF-copy diagnostics are
    /// folded into the parent only after those hard charges succeed.
    pub(crate) fn absorb_child(&self, child: &Budget<'_>) -> Result<(), CandidateMiss> {
        self.charge(child.work.get())?;
        self.allocate(child.bytes.get())?;
        self.copied_cnf_bytes.set(
            self.copied_cnf_bytes
                .get()
                .checked_add(child.copied_cnf_bytes.get())
                .ok_or(CandidateMiss::Budget)?,
        );
        for (parent, child) in self.phase_ns.iter().zip(&child.phase_ns) {
            parent.set(parent.get().saturating_add(child.get()));
        }
        self.check()
    }
    pub(crate) const fn token(&self) -> Option<&'a CancellationToken> {
        self.token
    }
    pub(crate) const fn deadline(&self) -> Instant {
        self.deadline
    }
    pub(crate) fn with_native_pool(mut self, pool: &'a native::NativePool) -> Self {
        self.native_pool = Some(pool);
        self
    }
    pub(crate) fn share_sat_work(&self) {
        if self.shared_sat_remaining.get().is_none() {
            self.shared_sat_remaining
                .set(Some(self.limits.propagations));
        }
    }
    pub(crate) fn record_sat_work(&self, used: u64) {
        if let Some(left) = self.shared_sat_remaining.get() {
            self.shared_sat_remaining
                .set(Some(left.saturating_sub(used)));
        }
    }
    pub(crate) fn phase(&self, phase: Phase) -> costs::PhaseTimer<'_> {
        costs::PhaseTimer::new(&self.phase_ns[phase as usize])
    }
    pub(crate) fn phase_ns(&self) -> [u64; PHASES] {
        std::array::from_fn(|i| self.phase_ns[i].get())
    }
    /// Reserve disjoint propagation slices for bounded speculative solves.
    /// Unused slices are not renewed or transferred. Ordinary single-query
    /// budgets retain their existing solver policy.
    pub(crate) fn with_sat_slices(self, attempts: usize) -> Self {
        let divisor = u64::try_from(attempts).unwrap_or(u64::MAX);
        self.sat_slices.set(Some((
            attempts,
            self.limits.propagations.checked_div(divisor).unwrap_or(0),
        )));
        self
    }

    pub(super) fn reserve_sat_propagations(&self) -> Result<u64, CandidateMiss> {
        self.check()?;
        if let Some(left) = self.shared_sat_remaining.get() {
            return if left == 0 {
                Err(CandidateMiss::Budget)
            } else {
                Ok(left)
            };
        }
        let Some((remaining, slice)) = self.sat_slices.get() else {
            return Ok(self.limits.propagations);
        };
        if remaining == 0 || slice == 0 {
            return Err(CandidateMiss::Budget);
        }
        let reserved = self
            .sat_reserved
            .get()
            .checked_add(slice)
            .filter(|n| *n <= self.limits.propagations)
            .ok_or(CandidateMiss::Budget)?;
        self.sat_slices.set(Some((remaining - 1, slice)));
        self.sat_reserved.set(reserved);
        Ok(slice)
    }

    pub fn check(&self) -> Result<(), CandidateMiss> {
        if self.token.is_some_and(CancellationToken::is_cancelled) {
            Err(CandidateMiss::Cancelled)
        } else if Instant::now() >= self.deadline || self.work.get() > self.limits.operations {
            Err(CandidateMiss::Budget)
        } else {
            Ok(())
        }
    }
    pub fn charge(&self, work: usize) -> Result<(), CandidateMiss> {
        let n = self
            .work
            .get()
            .checked_add(work)
            .ok_or(CandidateMiss::Budget)?;
        self.work.set(n);
        self.check()
    }
    pub fn allocate(&self, bytes: usize) -> Result<(), CandidateMiss> {
        self.check()?;
        let n = self
            .bytes
            .get()
            .checked_add(bytes)
            .ok_or(CandidateMiss::Budget)?;
        if n > self.limits.rust_bytes {
            return Err(CandidateMiss::Budget);
        }
        self.bytes.set(n);
        Ok(())
    }
    pub fn tick(&self) -> Result<(), CandidateMiss> {
        let n = self.work.get().saturating_add(1);
        self.work.set(n);
        if n & 4095 == 0 || n > self.limits.operations {
            self.check()?;
        }
        Ok(())
    }
}

/// Propose a bounded interpretation. Even `Found` carries no semantic verdict.
pub fn propose<'a>(
    source: &'a Ontology,
    limits: &CandidateLimits,
    token: Option<&CancellationToken>,
) -> CandidateResult<'a> {
    match candidate::propose(source, &Budget::new(limits, token)) {
        Ok(model) => CandidateResult::Found(Box::new(model)),
        Err(miss) => CandidateResult::Miss(miss),
    }
}

/// Attempt and validate within one shared budget. Misses must fall back.
pub fn find_model<'a>(
    source: &'a Ontology,
    limits: &CandidateLimits,
    token: Option<&CancellationToken>,
) -> Result<ValidatedModel<'a>, CandidateMiss> {
    let budget = Budget::new(limits, token);
    let candidate = candidate::propose(source, &budget)?;
    validate::validate(source, candidate, &budget).map_err(|error| match error {
        ModelRejection::Resource(miss) => miss,
        _ => CandidateMiss::Rejected,
    })
}

#[cfg(test)]
mod periodic_tests;

#[cfg(test)]
mod tests;
