//! Optional bounded witness coverage. Nothing here can construct a witness.
use super::*;
use crate::finite_model::named::{NamedLayout, NamedProjection, zeroes};
use std::time::Duration;

const INDEX_WORK: usize = 2_000_000;
const INDEX_TIME: Duration = Duration::from_millis(25);

/// Optimization diagnostics, not logical verdicts or a process memory quota.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CoverageStats {
    pub enabled: bool,
    pub attempts: u64,
    pub accepted: u64,
    pub rejected: u64,
    pub duplicates: u64,
    pub evictions: u64,
    pub fifo_evictions: u64,
    pub signature_misses: u64,
    pub resource_misses: u64,
    pub projection_misses: u64,
    pub selection_misses: u64,
    pub source_rejections: u64,
    pub lookups: u64,
    pub hits: u64,
    pub misses: u64,
    pub fallback_lookups: u64,
    pub work: u64,
    pub ns: u64,
    pub index_bytes: usize,
    pub indexed_models: usize,
    pub peak_estimated_bytes: usize,
}

#[derive(Debug)]
pub(super) struct RetainedModel {
    pub model: Arc<OwnedValidatedModel>,
    projection: Option<NamedProjection>,
}

#[derive(Debug)]
pub(super) struct CoverageIndex {
    layout: NamedLayout,
    counts: Vec<u16>,
    unique: Vec<u64>,
}
impl CoverageIndex {
    fn new(layout: NamedLayout, budget: &Budget<'_>) -> Result<Self, CandidateMiss> {
        let counts = zeroes(layout.facts(), budget)?;
        let unique = zeroes(layout.words(), budget)?;
        Ok(Self {
            layout,
            counts,
            unique,
        })
    }
    fn bytes(&self) -> usize {
        self.counts.capacity() * size_of::<u16>() + self.unique.capacity() * size_of::<u64>()
    }
    fn update(
        &mut self,
        projection: &NamedProjection,
        add: bool,
        budget: &Budget<'_>,
    ) -> Result<(), CandidateMiss> {
        for (k, &word) in projection.words().iter().enumerate() {
            budget.charge(1 + word.count_ones() as usize)?;
            let mut left = word;
            while left != 0 {
                let bit = left.trailing_zeros() as usize;
                let f = k * 64 + bit;
                let old = self.counts.get_mut(f).ok_or(CandidateMiss::Budget)?;
                *old = if add {
                    old.checked_add(1)
                } else {
                    old.checked_sub(1)
                }
                .ok_or(CandidateMiss::Budget)?;
                if *old == 1 {
                    self.unique[k] |= 1 << bit;
                } else {
                    self.unique[k] &= !(1 << bit);
                }
                left &= left - 1;
            }
        }
        Ok(())
    }
    fn unique_count(
        &self,
        projection: &NamedProjection,
        budget: &Budget<'_>,
    ) -> Result<usize, CandidateMiss> {
        let mut count = 0;
        for (&word, &unique) in projection.words().iter().zip(&self.unique) {
            budget.charge(1)?;
            count += (word & unique).count_ones() as usize;
        }
        Ok(count)
    }
}

impl Retained {
    pub(super) fn estimated_bytes(&self) -> usize {
        size_of::<Self>()
            + self.model_bytes
            + self.models.capacity() * size_of::<RetainedModel>()
            + self.index_bytes()
    }
    fn index_bytes(&self) -> usize {
        self.coverage.as_ref().map_or(0, CoverageIndex::bytes)
            + self
                .models
                .iter()
                .filter_map(|m| m.projection.as_ref())
                .map(NamedProjection::bytes)
                .sum::<usize>()
    }
    fn drop_index(&mut self) {
        self.coverage = None;
        for entry in &mut self.models {
            entry.projection = None;
        }
    }
    pub(super) fn coverage_snapshot(&self, enabled: bool) -> CoverageStats {
        CoverageStats {
            enabled,
            index_bytes: self.index_bytes(),
            indexed_models: self
                .models
                .iter()
                .filter(|m| m.projection.is_some())
                .count(),
            ..self.coverage_stats
        }
    }
    fn remove_model(&mut self, index: usize) -> RetainedModel {
        let entry = self.models.remove(index).unwrap();
        self.model_bytes -= entry.model.estimated_bytes();
        entry
    }
    fn insert_fifo(&mut self, model: Arc<OwnedValidatedModel>, capacity: usize) -> (bool, usize) {
        // Dropping an incomplete index keeps the fallback simple and exact.
        // A new snapshot/clear can try indexing again; queries always can retry.
        self.drop_index();
        let bytes = model.estimated_bytes();
        let mut evictions = 0;
        while !self.models.is_empty()
            && (self.models.len() >= capacity
                || self.estimated_bytes().saturating_add(bytes) > MAX_RETAINED_BYTES)
        {
            self.remove_model(0);
            evictions += 1;
        }
        self.coverage_stats.fifo_evictions += evictions as u64;
        if self.estimated_bytes().saturating_add(bytes) > MAX_RETAINED_BYTES {
            return (false, evictions);
        }
        self.model_bytes += bytes;
        self.models.push_back(RetainedModel {
            model,
            projection: None,
        });
        (true, evictions)
    }
    #[cfg(test)]
    pub(super) fn insert_model(
        &mut self,
        model: Arc<OwnedValidatedModel>,
        capacity: usize,
        coverage: bool,
    ) -> Result<(bool, usize), CandidateMiss> {
        self.insert_model_budget(model, capacity, coverage, None)
    }
    pub(super) fn insert_model_budget(
        &mut self,
        model: Arc<OwnedValidatedModel>,
        capacity: usize,
        coverage: bool,
        parent: Option<&Budget<'_>>,
    ) -> Result<(bool, usize), CandidateMiss> {
        if let Some(parent) = parent {
            parent.check()?;
        }
        self.coverage_stats.attempts += 1;
        if self
            .models
            .iter()
            .any(|m| m.model.same_interpretation(&model))
        {
            self.coverage_stats.duplicates += 1;
            return Ok((false, 0));
        }
        if self.models.capacity() == 0 {
            // One fixed queue allocation includes the incoming replacement slot.
            let bytes = (MAX_MODEL_CAPACITY + 1) * size_of::<RetainedModel>();
            if self.estimated_bytes().saturating_add(bytes) > MAX_RETAINED_BYTES {
                return Err(CandidateMiss::Budget);
            }
            self.models
                .try_reserve_exact(MAX_MODEL_CAPACITY + 1)
                .map_err(|_| CandidateMiss::Budget)?;
        }
        let result = if coverage {
            let started = Instant::now();
            let result = self.insert_covered(Arc::clone(&model), capacity, parent);
            self.coverage_stats.ns = self
                .coverage_stats
                .ns
                .saturating_add(started.elapsed().as_nanos().min(u128::from(u64::MAX)) as u64);
            match result {
                Some(result) => result,
                None => {
                    if let Some(parent) = parent {
                        parent.check()?;
                    }
                    self.insert_fifo(model, capacity)
                }
            }
        } else {
            self.insert_fifo(model, capacity)
        };
        if result.0 {
            self.coverage_stats.accepted += 1;
        } else {
            self.coverage_stats.rejected += 1;
        }
        self.coverage_stats.peak_estimated_bytes = self
            .coverage_stats
            .peak_estimated_bytes
            .max(self.estimated_bytes());
        debug_assert!(self.estimated_bytes() <= MAX_RETAINED_BYTES);
        Ok(result)
    }
    fn insert_covered(
        &mut self,
        model: Arc<OwnedValidatedModel>,
        capacity: usize,
        parent: Option<&Budget<'_>>,
    ) -> Option<(bool, usize)> {
        // A partial generation uses FIFO throughout. Re-indexing all its old
        // models on each miss would evade the per-admission work bound.
        if self.coverage.is_none() && !self.models.is_empty() {
            self.coverage_stats.resource_misses += 1;
            return None;
        }
        let layout = match NamedLayout::new(model.source()) {
            Ok(l) => l,
            Err(_) => {
                self.coverage_stats.signature_misses += 1;
                return None;
            }
        };
        let scratch = match layout.scratch_bytes(&model) {
            Ok(n) => n,
            Err(_) => {
                self.coverage_stats.resource_misses += 1;
                return None;
            }
        };
        let index = if self.coverage.is_none() {
            layout.facts() * size_of::<u16>() + layout.bitmap_bytes()
        } else {
            0
        };
        // Account for the incoming model, its bitmap, aggregate counts/unique
        // bitmap and temporary class rows BEFORE any quadratic allocation.
        let extra = model
            .estimated_bytes()
            .checked_add(layout.bitmap_bytes())?
            .checked_add(scratch)?
            .checked_add(index)?;
        let peak = self.estimated_bytes().checked_add(extra)?;
        if peak > MAX_RETAINED_BYTES {
            self.coverage_stats.resource_misses += 1;
            return None;
        }
        self.coverage_stats.peak_estimated_bytes =
            self.coverage_stats.peak_estimated_bytes.max(peak);
        let limits = CandidateLimits {
            operations: parent.map_or(INDEX_WORK, |p| {
                INDEX_WORK.min(p.limits.operations.saturating_sub(p.work.get()))
            }),
            rust_bytes: parent.map_or(extra, |p| {
                extra.min(p.limits.rust_bytes.saturating_sub(p.bytes.get()))
            }),
            time: INDEX_TIME,
            ..CandidateLimits::default()
        };
        let budget =
            parent.map_or_else(|| Budget::new(&limits, None), |p| p.bounded_child(&limits));
        let mut accounted = false;
        let result = (|| {
            let projection = layout
                .project(&model, &budget)
                .inspect_err(|_| self.coverage_stats.projection_misses += 1)?;
            if self.coverage.is_none() {
                self.coverage = Some(CoverageIndex::new(layout, &budget)?);
            }
            let index = self.coverage.as_mut().unwrap();
            if !Arc::ptr_eq(index.layout.source(), model.source()) {
                return Err(CandidateMiss::Unsupported);
            }
            index.update(&projection, true, &budget)?;
            let incoming_bytes = model.estimated_bytes() + projection.bytes();
            let mut victim = self.models.len();
            if self.models.len() >= capacity {
                let index = self.coverage.as_ref().unwrap();
                let mut score = (usize::MAX, 1);
                for (i, entry) in self.models.iter().enumerate() {
                    let unique = index.unique_count(entry.projection.as_ref().unwrap(), &budget)?;
                    let bytes =
                        entry.model.estimated_bytes() + entry.projection.as_ref().unwrap().bytes();
                    if (unique as u128) * (score.1 as u128) < (score.0 as u128) * (bytes as u128) {
                        victim = i;
                        score = (unique, bytes);
                    }
                }
                let unique = index.unique_count(&projection, &budget)?;
                // Strict comparison gives all old entries priority as victims
                // on equal scores, including the zero-unique-coverage case.
                if (unique as u128) * (score.1 as u128)
                    < (score.0 as u128) * (incoming_bytes as u128)
                {
                    victim = self.models.len();
                }
                let removed = if victim < self.models.len() {
                    self.models[victim].projection.as_ref().unwrap()
                } else {
                    &projection
                };
                self.coverage
                    .as_mut()
                    .unwrap()
                    .update(removed, false, &budget)?;
            }
            budget.check()?;
            accounted = true;
            if let Some(parent) = parent {
                let work = parent.charge(budget.work.get());
                let bytes = parent.allocate(budget.bytes.get());
                work?;
                bytes?;
                parent.check()?;
            }
            // All fallible indexing/selection completes before publication or
            // removing an old model. A miss cannot partially evict a portfolio.
            if self.models.len() >= capacity && victim == self.models.len() {
                return Ok((false, 0));
            }
            let evictions = if self.models.len() >= capacity {
                self.remove_model(victim);
                1
            } else {
                0
            };
            self.model_bytes += model.estimated_bytes();
            self.models.push_back(RetainedModel {
                model: Arc::clone(&model),
                projection: Some(projection),
            });
            self.coverage_stats.evictions += evictions as u64;
            Ok((true, evictions))
        })();
        if !accounted && let Some(parent) = parent {
            let _ = parent.charge(budget.work.get());
            let _ = parent.allocate(budget.bytes.get());
        }
        self.coverage_stats.work = self
            .coverage_stats
            .work
            .saturating_add(budget.work.get() as u64);
        match result {
            Ok(r) => Some(r),
            Err(_) => {
                self.coverage_stats.selection_misses += 1;
                self.drop_index();
                None
            }
        }
    }
    pub(super) fn query_models(
        &mut self,
        source: &Arc<Ontology>,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<Vec<Arc<OwnedValidatedModel>>, CandidateMiss> {
        self.coverage_stats.lookups += 1;
        let fact = self
            .coverage
            .as_ref()
            .filter(|i| Arc::ptr_eq(i.layout.source(), source))
            .and_then(|i| i.layout.fact(query));
        if fact.is_none() {
            self.coverage_stats.fallback_lookups += 1;
        }
        budget.allocate(self.models.len() * size_of::<Arc<OwnedValidatedModel>>())?;
        // The portfolio contains at most 128 entries. Reserve the complete
        // scan's work once, then check cancellation/deadline again before
        // exposing any result. Polling the clock for every tiny entry adds
        // substantial cost to full classification even with indexing disabled.
        budget.charge(self.models.len())?;
        let mut result = Vec::new();
        result
            .try_reserve_exact(self.models.len())
            .map_err(|_| CandidateMiss::Budget)?;
        for entry in &self.models {
            if !Arc::ptr_eq(entry.model.source(), source) {
                self.coverage_stats.source_rejections += 1;
                continue;
            }
            if fact.is_none_or(|f| entry.projection.as_ref().is_none_or(|p| p.contains(f))) {
                result.push(Arc::clone(&entry.model));
            }
        }
        if fact.is_some() {
            if result.is_empty() {
                self.coverage_stats.misses += 1;
            } else {
                self.coverage_stats.hits += 1;
            }
        }
        budget.check()?;
        Ok(result)
    }
}

#[cfg(test)]
#[path = "coverage_tests.rs"]
mod tests;
