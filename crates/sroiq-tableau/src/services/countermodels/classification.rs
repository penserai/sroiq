//! Bounded classification speculation; only checked model witnesses are retained.
use super::*;
use crate::finite_model::MAX_CLASSIFICATION_TARGETS;

const MAX_SOLVES: usize = 4;

/// Snapshot counters, never verdicts. Time is cumulative, reservations are ceilings.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ClassificationBatchStats {
    pub runs: u64,
    pub considered: u64,
    pub selected: u64,
    pub duplicates: u64,
    pub known_skipped: u64,
    pub cached_skipped: u64,
    pub attempts: u64,
    pub models: u64,
    pub witnesses: u64,
    pub unsat: u64,
    pub unknown: u64,
    pub splits: u64,
    pub budget_misses: u64,
    pub cancelled: u64,
    pub rejected: u64,
    pub unsupported: u64,
    pub busy: u64,
    pub work: u64,
    pub bytes: u64,
    pub copied_cnf_bytes: u64,
    pub propagations_reserved: u64,
    pub ns: u64,
}

#[derive(Default, Debug)]
pub(super) struct Counters {
    runs: AtomicU64,
    considered: AtomicU64,
    selected: AtomicU64,
    duplicates: AtomicU64,
    known_skipped: AtomicU64,
    cached_skipped: AtomicU64,
    attempts: AtomicU64,
    models: AtomicU64,
    witnesses: AtomicU64,
    unsat: AtomicU64,
    unknown: AtomicU64,
    splits: AtomicU64,
    budget_misses: AtomicU64,
    cancelled: AtomicU64,
    rejected: AtomicU64,
    unsupported: AtomicU64,
    busy: AtomicU64,
    work: AtomicU64,
    bytes: AtomicU64,
    copied_cnf_bytes: AtomicU64,
    propagations_reserved: AtomicU64,
    ns: AtomicU64,
}
impl Counters {
    pub(super) fn snapshot(&self) -> ClassificationBatchStats {
        ClassificationBatchStats {
            runs: self.runs.load(Ordering::Relaxed),
            considered: self.considered.load(Ordering::Relaxed),
            selected: self.selected.load(Ordering::Relaxed),
            duplicates: self.duplicates.load(Ordering::Relaxed),
            known_skipped: self.known_skipped.load(Ordering::Relaxed),
            cached_skipped: self.cached_skipped.load(Ordering::Relaxed),
            attempts: self.attempts.load(Ordering::Relaxed),
            models: self.models.load(Ordering::Relaxed),
            witnesses: self.witnesses.load(Ordering::Relaxed),
            unsat: self.unsat.load(Ordering::Relaxed),
            unknown: self.unknown.load(Ordering::Relaxed),
            splits: self.splits.load(Ordering::Relaxed),
            budget_misses: self.budget_misses.load(Ordering::Relaxed),
            cancelled: self.cancelled.load(Ordering::Relaxed),
            rejected: self.rejected.load(Ordering::Relaxed),
            unsupported: self.unsupported.load(Ordering::Relaxed),
            busy: self.busy.load(Ordering::Relaxed),
            work: self.work.load(Ordering::Relaxed),
            bytes: self.bytes.load(Ordering::Relaxed),
            copied_cnf_bytes: self.copied_cnf_bytes.load(Ordering::Relaxed),
            propagations_reserved: self.propagations_reserved.load(Ordering::Relaxed),
            ns: self.ns.load(Ordering::Relaxed),
        }
    }
}
fn rejection(error: ModelRejection) -> CandidateMiss {
    match error {
        ModelRejection::Resource(m) => m,
        _ => CandidateMiss::Rejected,
    }
}
impl ReasonerSession {
    /// Explicitly enable or disable speculative classification batching.
    /// Without an override, large sources use the calibrated automatic gate.
    /// Policy changes detach source-owned caches; queries still check each witness.
    #[must_use]
    pub fn with_batched_classification(mut self, enabled: bool) -> Self {
        self.batched_classification = if enabled {
            BatchedClassificationPolicy::Enabled
        } else {
            BatchedClassificationPolicy::Disabled
        };
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }
    pub(crate) fn prewarm_subsumption_countermodels(
        &self,
        candidates: impl IntoIterator<Item = (ConceptName, ConceptName)>,
        known_positive: impl Fn(ConceptName, ConceptName) -> bool,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<usize, CandidateMiss> {
        if !self.classification_batching_enabled()
            || !self.conditioned_models
            || !self.complete_model_source()
            || self.countermodel_capacity == 0
        {
            return Err(CandidateMiss::Unsupported);
        }
        let budget = Budget::new(limits, token)
            .with_native_pool(&self.countermodels.native)
            .with_sat_slices(MAX_SOLVES);
        let started = Instant::now();
        let c = &self.countermodels.counters.classification_batch;
        c.runs.fetch_add(1, Ordering::Relaxed);
        let result = (|| {
            budget.check()?;
            budget
                .allocate(MAX_CLASSIFICATION_TARGETS * std::mem::size_of::<(Concept, Concept)>())?;
            let mut targets = Vec::new();
            targets
                .try_reserve_exact(MAX_CLASSIFICATION_TARGETS)
                .map_err(|_| CandidateMiss::Budget)?;
            budget
                .allocate(MAX_MODEL_CAPACITY * std::mem::size_of::<Arc<OwnedValidatedModel>>())?;
            {
                let models = self.cached_countermodels();
                for (a, b) in candidates {
                    budget.tick()?;
                    c.considered.fetch_add(1, Ordering::Relaxed);
                    if a == b || known_positive(a, b) {
                        c.known_skipped.fetch_add(1, Ordering::Relaxed);
                        continue;
                    }
                    let pair = (Concept::Named(a), Concept::Named(b));
                    budget.charge(targets.len())?;
                    if targets.contains(&pair) {
                        c.duplicates.fetch_add(1, Ordering::Relaxed);
                        continue;
                    }
                    let mut witnessed = false;
                    for model in &models {
                        budget.tick()?;
                        if model
                            .witness_with_budget(
                                &self.compiled().source_ontology,
                                ModelQuery::NotSubsumed(&pair.0, &pair.1),
                                &budget,
                            )
                            .map_err(rejection)?
                            .is_some()
                        {
                            witnessed = true;
                            break;
                        }
                    }
                    if witnessed {
                        c.cached_skipped.fetch_add(1, Ordering::Relaxed);
                        continue;
                    }
                    targets.push(pair);
                    c.selected.fetch_add(1, Ordering::Relaxed);
                    if targets.len() == MAX_CLASSIFICATION_TARGETS {
                        break;
                    }
                }
            }
            if targets.is_empty() {
                return Ok(0);
            }
            let _solver = self.countermodels.solver()?;
            let program = self.candidate_program(&budget, 0)?;
            let source = &self.compiled().source_ontology;
            let mut lower = targets.len().div_ceil(2);
            let mut upper = targets.len();
            let mut covered = 0;
            for _ in 0..MAX_SOLVES {
                if lower > upper {
                    break;
                }
                budget.check()?;
                let required = lower;
                c.attempts.fetch_add(1, Ordering::Relaxed);
                let found = if required == targets.len() {
                    program
                        .classification_model_with_budget(source, &targets, &budget)
                        .map(|model| (model, targets.len()))
                } else {
                    program.covering_classification_model_with_budget(
                        source, &targets, required, &budget,
                    )
                };
                match found {
                    Ok((model, count)) => {
                        let model =
                            self.pack_checked(model, &budget, |m| m.compact_with_budget(&budget))?;
                        budget.check()?;
                        self.retain_countermodel_with_budget(model, Some(&budget))
                            .map_err(rejection)?;
                        c.models.fetch_add(1, Ordering::Relaxed);
                        c.witnesses.fetch_add(count as u64, Ordering::Relaxed);
                        covered = covered.max(count);
                        lower = if count < targets.len() && upper == targets.len() {
                            targets.len()
                        } else {
                            upper + 1
                        };
                    }
                    Err(miss @ (CandidateMiss::BoundedUnsat | CandidateMiss::SolverUnknown)) => {
                        if miss == CandidateMiss::BoundedUnsat {
                            c.unsat.fetch_add(1, Ordering::Relaxed);
                        } else {
                            c.unknown.fetch_add(1, Ordering::Relaxed);
                        }
                        // Only search guidance on this finite carrier. Neither
                        // failure nor the resulting bound is a logical verdict.
                        upper = required - 1;
                        lower = covered + 1;
                        if lower <= upper {
                            lower += (upper - lower) / 2;
                        }
                        c.splits.fetch_add(1, Ordering::Relaxed);
                    }
                    Err(miss) => return Err(miss),
                }
            }
            budget.check()?;
            Ok(covered)
        })();
        c.work
            .fetch_add(budget.work.get() as u64, Ordering::Relaxed);
        c.bytes
            .fetch_add(budget.bytes.get() as u64, Ordering::Relaxed);
        c.copied_cnf_bytes
            .fetch_add(budget.copied_cnf_bytes.get() as u64, Ordering::Relaxed);
        c.propagations_reserved
            .fetch_add(budget.sat_reserved.get(), Ordering::Relaxed);
        c.ns.fetch_add(
            started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64,
            Ordering::Relaxed,
        );
        if let Err(miss) = result {
            let counter = match miss {
                CandidateMiss::Budget => &c.budget_misses,
                CandidateMiss::Cancelled => &c.cancelled,
                CandidateMiss::Rejected => &c.rejected,
                CandidateMiss::SolverUnknown => &c.busy,
                _ => &c.unsupported,
            };
            counter.fetch_add(1, Ordering::Relaxed);
        }
        result
    }

    pub(in crate::services) fn classification_batching_enabled(&self) -> bool {
        match self.batched_classification {
            BatchedClassificationPolicy::Enabled => true,
            BatchedClassificationPolicy::Disabled => false,
            BatchedClassificationPolicy::Auto => {
                automatic_batched_classification_source(&self.compiled().source_ontology)
            }
        }
    }
}
#[cfg(test)]
mod tests;
