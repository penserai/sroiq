//! Bounded model transport for edited immutable source snapshots.
//!
//! Old interpretations are merely proposals. Vocabulary is translated by IRI,
//! the complete target AST is independently validated, and only a target-owned
//! checked model can enter the new session store.

use super::*;

const MAX_EDIT_PROPOSALS: usize = 2;

fn edit_proposal_limits() -> CandidateLimits {
    CandidateLimits {
        operations: 5_000_000,
        rust_bytes: 64 * 1024 * 1024,
        time: std::time::Duration::from_millis(100),
        ..CandidateLimits::default()
    }
}

impl ReasonerSession {
    /// Enable bounded old-model proposals across staged ABox edits. Every
    /// proposal is translated by IRI and revalidated against the complete
    /// target source; disabling this only removes an optimization.
    #[must_use]
    pub fn with_countermodel_edit_proposals(mut self, enabled: bool) -> Self {
        self.countermodel_edit_proposals = enabled;
        self
    }

    pub(crate) fn edit_countermodel_proposals(&self) -> Vec<Arc<OwnedValidatedModel>> {
        // `cached_countermodels` resolves the session's lazy overlay source.
        // Avoid forcing that compile on the overwhelmingly common cold-store
        // path: it would turn fast-profile sliding-window edits back into a
        // cumulative-overlay rebuild even though there is nothing to propose.
        if !self.finite_models
            || !self.countermodel_reuse
            || !self.countermodel_edit_proposals
            || self.countermodel_capacity == 0
            || self
                .countermodels
                .retained
                .lock()
                .unwrap()
                .models
                .is_empty()
        {
            return Vec::new();
        }
        self.cached_countermodels()
            .into_iter()
            .take(MAX_EDIT_PROPOSALS)
            .collect()
    }

    /// Translate and validate proposals into the already-staged target store.
    /// Every non-cancellation failure is a conservative miss. The caller owns
    /// atomic publication by invoking this only on a cloned staged session.
    pub(crate) fn retain_edit_countermodel_proposals(
        &self,
        proposals: &[Arc<OwnedValidatedModel>],
        token: &CancellationToken,
    ) -> Result<(), ReasonerError> {
        if proposals.is_empty()
            || !self.finite_models
            || !self.countermodel_reuse
            || !self.countermodel_edit_proposals
            || self.countermodel_capacity == 0
        {
            return Ok(());
        }
        if token.is_cancelled() {
            self.countermodels
                .counters
                .edit_proposal_cancellations
                .fetch_add(1, Ordering::Relaxed);
            return Err(ReasonerError::Cancelled);
        }

        let limits = edit_proposal_limits();
        let budget = Budget::new(&limits, Some(token));
        let target = Arc::clone(&self.compiled().source_ontology);
        let counters = &self.countermodels.counters;
        for proposal in proposals.iter().take(MAX_EDIT_PROPOSALS) {
            counters
                .edit_proposal_attempts
                .fetch_add(1, Ordering::Relaxed);
            match crate::finite_model::translate_model_proposal(
                proposal,
                Arc::clone(&target),
                &budget,
            ) {
                Ok(model) => match self.retain_countermodel_with_budget(model, Some(&budget)) {
                    Ok(()) => {
                        counters
                            .edit_proposal_accepted
                            .fetch_add(1, Ordering::Relaxed);
                    }
                    Err(ModelRejection::Resource(CandidateMiss::Cancelled)) => {
                        counters
                            .edit_proposal_cancellations
                            .fetch_add(1, Ordering::Relaxed);
                        return Err(ReasonerError::Cancelled);
                    }
                    Err(ModelRejection::Resource(CandidateMiss::Budget)) => {
                        counters
                            .edit_proposal_budget_misses
                            .fetch_add(1, Ordering::Relaxed);
                        break;
                    }
                    Err(_) => {
                        counters
                            .edit_proposal_rejected
                            .fetch_add(1, Ordering::Relaxed);
                    }
                },
                Err(ModelRejection::Resource(CandidateMiss::Cancelled)) => {
                    counters
                        .edit_proposal_cancellations
                        .fetch_add(1, Ordering::Relaxed);
                    return Err(ReasonerError::Cancelled);
                }
                Err(ModelRejection::Resource(CandidateMiss::Budget)) => {
                    counters
                        .edit_proposal_budget_misses
                        .fetch_add(1, Ordering::Relaxed);
                    break;
                }
                Err(_) => {
                    counters
                        .edit_proposal_rejected
                        .fetch_add(1, Ordering::Relaxed);
                }
            }
        }
        if token.is_cancelled() {
            counters
                .edit_proposal_cancellations
                .fetch_add(1, Ordering::Relaxed);
            return Err(ReasonerError::Cancelled);
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "proposals_tests.rs"]
mod tests;
