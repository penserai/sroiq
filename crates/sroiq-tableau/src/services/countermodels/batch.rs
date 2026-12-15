//! Speculation seeds the ordinary checked model store, never query verdicts.
use super::*;
use crate::finite_model::MAX_INSTANCE_DENIALS;

const MAX_BATCH_SOLVES: usize = 4;

fn model_miss(error: ModelRejection) -> CandidateMiss {
    match error {
        ModelRejection::Resource(miss) => miss,
        _ => CandidateMiss::Rejected,
    }
}

impl ReasonerSession {
    /// Prewarm expressive realization with bounded source-validated models.
    /// Enabled by default; disabling preserves ordinary per-query search. A
    /// model can witness several denials, but unsuccessful conjunctions never
    /// decide an individual assertion. Switching detaches snapshot caches.
    #[must_use]
    pub fn with_batched_countermodels(mut self, enabled: bool) -> Self {
        self.batched_countermodels = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }

    pub(crate) fn prewarm_named_countermodels(
        &self,
        candidates: impl IntoIterator<Item = (IndividualName, ConceptName)>,
        known_positive: impl Fn(IndividualName, ConceptName) -> bool,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<usize, CandidateMiss> {
        if !self.batched_countermodels
            || !self.conditioned_models
            || !self.complete_model_source()
            || self.countermodel_capacity == 0
        {
            return Err(CandidateMiss::Unsupported);
        }
        let budget = Budget::new(limits, token)
            .with_native_pool(&self.countermodels.native)
            .with_sat_slices(MAX_BATCH_SOLVES);
        let started = Instant::now();
        let c = &self.countermodels.counters;
        c.batch_runs.fetch_add(1, Ordering::Relaxed);
        let result = (|| {
            budget.check()?;
            budget.allocate(
                MAX_INSTANCE_DENIALS * std::mem::size_of::<(IndividualName, Concept)>(),
            )?;
            let mut denials = Vec::new();
            denials
                .try_reserve_exact(MAX_INSTANCE_DENIALS)
                .map_err(|_| CandidateMiss::Budget)?;
            // This bounded snapshot is dropped before solving. It introduces no
            // persistent index or second model portfolio, and holds no lock.
            budget
                .allocate(MAX_MODEL_CAPACITY * std::mem::size_of::<Arc<OwnedValidatedModel>>())?;
            {
                let models = self.cached_countermodels();
                for (individual, class) in candidates {
                    budget.tick()?;
                    c.batch_considered.fetch_add(1, Ordering::Relaxed);
                    if known_positive(individual, class) {
                        c.batch_positive_skipped.fetch_add(1, Ordering::Relaxed);
                        continue;
                    }
                    let concept = Concept::Named(class);
                    budget.charge(denials.len())?;
                    if denials
                        .iter()
                        .any(|(i, k)| *i == individual && *k == concept)
                    {
                        c.batch_duplicates.fetch_add(1, Ordering::Relaxed);
                        continue;
                    }
                    let mut witnessed = false;
                    for model in &models {
                        budget.tick()?;
                        if model
                            .witness_with_budget(
                                &self.compiled().source_ontology,
                                ModelQuery::NotInstance(individual, &concept),
                                &budget,
                            )
                            .map_err(model_miss)?
                            .is_some()
                        {
                            witnessed = true;
                            break;
                        }
                    }
                    if witnessed {
                        c.batch_cached_skipped.fetch_add(1, Ordering::Relaxed);
                        continue;
                    }
                    denials.push((individual, concept));
                    c.batch_denials.fetch_add(1, Ordering::Relaxed);
                    if denials.len() == MAX_INSTANCE_DENIALS {
                        break;
                    }
                }
            }
            if denials.is_empty() {
                return Ok(0);
            }
            let _solver = self.countermodels.solver()?;
            // Named-instance denials need no new query object. Reuse the base
            // carrier/program, including its sound clause reduction, throughout.
            // Failure on this carrier remains an optimization miss.
            let program = self.candidate_program(&budget, 0)?;
            let source = &self.compiled().source_ontology;
            let mut pending = [(0usize, 0usize); MAX_BATCH_SOLVES + 1];
            budget.charge(pending.len())?;
            pending[0] = (0, denials.len());
            let mut pending_len = 1;
            let mut attempts = 0;
            let mut covered = 0;
            while pending_len != 0 && attempts < MAX_BATCH_SOLVES {
                budget.check()?;
                pending_len -= 1;
                let (start, end) = pending[pending_len];
                attempts += 1;
                c.batch_attempts.fetch_add(1, Ordering::Relaxed);
                match program.batch_model_with_budget(source, &denials[start..end], &budget) {
                    Ok(model) => {
                        let model =
                            self.pack_checked(model, &budget, |m| m.compact_with_budget(&budget))?;
                        // An exhausted allowance cannot publish after packing.
                        budget.check()?;
                        self.retain_countermodel_with_budget(model, Some(&budget))
                            .map_err(model_miss)?;
                        c.batch_model_admissions.fetch_add(1, Ordering::Relaxed);
                        c.batch_witnesses
                            .fetch_add((end - start) as u64, Ordering::Relaxed);
                        covered += end - start;
                    }
                    Err(miss @ (CandidateMiss::BoundedUnsat | CandidateMiss::SolverUnknown)) => {
                        if miss == CandidateMiss::BoundedUnsat {
                            c.batch_unsat.fetch_add(1, Ordering::Relaxed);
                        } else {
                            c.batch_solver_unknown.fetch_add(1, Ordering::Relaxed);
                        }
                        if end - start > 1 && attempts < MAX_BATCH_SOLVES {
                            let middle = start + (end - start) / 2;
                            // At most one extra pending range per consumed
                            // attempt. The fixed stack therefore has spare room.
                            pending[pending_len] = (middle, end);
                            pending[pending_len + 1] = (start, middle);
                            pending_len += 2;
                            c.batch_splits.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                    Err(miss) => return Err(miss),
                }
            }
            budget.check()?;
            Ok(covered)
        })();
        c.batch_work
            .fetch_add(budget.work.get() as u64, Ordering::Relaxed);
        c.batch_bytes
            .fetch_add(budget.bytes.get() as u64, Ordering::Relaxed);
        c.batch_copied_cnf_bytes
            .fetch_add(budget.copied_cnf_bytes.get() as u64, Ordering::Relaxed);
        // Reservations are upper bounds; these are not measured propagations.
        c.batch_propagations_reserved
            .fetch_add(budget.sat_reserved.get(), Ordering::Relaxed);
        c.batch_ns.fetch_add(
            started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64,
            Ordering::Relaxed,
        );
        if let Err(miss) = result {
            let counter = match miss {
                CandidateMiss::Budget => &c.batch_budget_misses,
                CandidateMiss::Cancelled => &c.batch_cancelled,
                CandidateMiss::Rejected => &c.batch_rejected,
                CandidateMiss::BoundedUnsat => &c.batch_unsat,
                CandidateMiss::SolverUnknown => &c.batch_busy,
                _ => &c.batch_unsupported,
            };
            counter.fetch_add(1, Ordering::Relaxed);
        }
        result
    }
}

#[cfg(test)]
mod tests;
