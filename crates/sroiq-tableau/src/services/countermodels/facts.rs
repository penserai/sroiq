//! Bounded result-only closure of already validated counterexamples.
//!
//! Facts from different interpretations may be accumulated for the SAME
//! immutable source. They never describe a joint model, prove entailment, or
//! satisfy a model-witness request. An unset bit is only a cache miss.
use crate::finite_model::{Budget, CandidateMiss, ModelQuery, OwnedValidatedModel};
use sroiq_syntax::{Concept, ConceptName, Ontology};
use std::sync::Arc;

const MAX_CLASSES: usize = 512;
const MAX_OBJECTS: usize = 256;
const MAX_BYTES: usize = 128 * 1024;
pub(super) const MAX_WORK: usize = 350_000;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CounterexampleStats {
    pub enabled: bool,
    pub observations: u64,
    pub derived_facts: u64,
    pub queries: u64,
    pub hits: u64,
    pub source_rejections: u64,
    pub budget_misses: u64,
    pub cancellations: u64,
    pub work: u64,
    pub bytes: usize,
}

#[derive(Debug)]
pub(super) struct CheckedFacts {
    source: Arc<Ontology>,
    concepts: usize,
    classes: usize,
    words: usize,
    public: Vec<u64>,
    satisfiable: Vec<u64>,
    not_subsumed: Vec<u64>,
    stats: CounterexampleStats,
}

fn zeroes(n: usize) -> Option<Vec<u64>> {
    let mut v = Vec::new();
    v.try_reserve_exact(n).ok()?;
    v.resize(n, 0);
    Some(v)
}

impl CheckedFacts {
    #[cfg(test)]
    pub(super) fn new(source: &Arc<Ontology>, objects: usize) -> Option<Self> {
        Self::new_with_budget(source, objects, None)
    }

    pub(super) fn new_with_budget(
        source: &Arc<Ontology>,
        objects: usize,
        budget: Option<&Budget<'_>>,
    ) -> Option<Self> {
        if objects == 0 || objects > MAX_OBJECTS {
            return None;
        }
        let concepts = source.interner().concept_count();
        let classes = concepts.checked_add(2).filter(|n| *n <= MAX_CLASSES)?;
        let words = classes.div_ceil(64);
        let rows = classes.checked_mul(words)?;
        // Persistent rows plus the largest transactional delta and object
        // scratch fit one fixed allocation budget. Source bytes are already
        // owned by the session and are not duplicated here.
        let bounded_bytes = rows
            .checked_mul(2)?
            .checked_add(4 * words)?
            .checked_add(MAX_OBJECTS * words)?
            .checked_mul(size_of::<u64>())?
            .checked_add(size_of::<Self>())?;
        if bounded_bytes > MAX_BYTES {
            return None;
        }
        if let Some(b) = budget {
            b.check().ok()?;
            b.allocate(size_of::<Self>() + (rows + 2 * words) * size_of::<u64>())
                .ok()?;
            b.charge(concepts).ok()?;
        }
        let mut public = zeroes(words)?;
        for c in 0..concepts {
            if source
                .interner()
                .is_public_concept(ConceptName::from_raw(c as u32))
            {
                public[c / 64] |= 1 << (c % 64);
            }
        }
        public[concepts / 64] |= 1 << (concepts % 64); // Top
        public[(concepts + 1) / 64] |= 1 << ((concepts + 1) % 64); // Bottom
        let satisfiable = zeroes(words)?;
        let not_subsumed = zeroes(rows)?;
        let bytes = size_of::<Self>()
            + size_of::<u64>()
                * (public.capacity() + satisfiable.capacity() + not_subsumed.capacity());
        Some(Self {
            source: Arc::clone(source),
            concepts,
            classes,
            words,
            public,
            satisfiable,
            not_subsumed,
            stats: CounterexampleStats {
                enabled: true,
                bytes,
                ..Default::default()
            },
        })
    }

    fn class(&self, c: &Concept) -> Option<usize> {
        match c {
            Concept::Top => Some(self.concepts),
            Concept::Bottom => Some(self.concepts + 1),
            Concept::Named(n) => {
                let c = n.as_u32() as usize;
                (c < self.concepts && self.public[c / 64] & (1 << (c % 64)) != 0).then_some(c)
            }
            _ => None,
        }
    }

    pub(super) fn contains(&mut self, source: &Arc<Ontology>, query: ModelQuery<'_>) -> bool {
        if !Arc::ptr_eq(source, &self.source) {
            self.stats.source_rejections += 1;
            return false;
        }
        let hit = match query {
            ModelQuery::Satisfiable(c) => {
                let Some(c) = self.class(c) else { return false };
                self.satisfiable[c / 64] & (1 << (c % 64)) != 0
            }
            ModelQuery::NotSubsumed(a, b) => {
                let (Some(a), Some(b)) = (self.class(a), self.class(b)) else {
                    return false;
                };
                self.not_subsumed[a * self.words + b / 64] & (1 << (b % 64)) != 0
            }
            _ => return false,
        };
        self.stats.queries += 1;
        self.stats.hits += u64::from(hit);
        hit
    }

    /// For every actual object x, C(x) and not D(x) prove C not-subsumed-by D.
    /// Union the corresponding class bit rows. This is O(objects * classes *
    /// class_words), with a fixed work cap; it does not scan all query pairs.
    /// Publish only a completed delta, so cancellation/limits leave no partial
    /// authority. Every input interpretation has already passed source checking.
    #[cfg(test)]
    pub(super) fn observe(
        &mut self,
        model: &OwnedValidatedModel,
        budget: Option<&Budget<'_>>,
        max_work: usize,
    ) -> Result<(), CandidateMiss> {
        self.observe_from(model, 0, budget, max_work)
    }

    pub(super) fn observe_from(
        &mut self,
        model: &OwnedValidatedModel,
        start_object: usize,
        budget: Option<&Budget<'_>>,
        max_work: usize,
    ) -> Result<(), CandidateMiss> {
        let result = self.delta(model, start_object, budget, max_work);
        match result {
            Ok((sat, pairs, work)) => {
                let mut added = 0u64;
                for (old, new) in self.satisfiable.iter_mut().zip(sat) {
                    added += u64::from((new & !*old).count_ones());
                    *old |= new;
                }
                for (old, new) in self.not_subsumed.iter_mut().zip(pairs) {
                    added += u64::from((new & !*old).count_ones());
                    *old |= new;
                }
                self.stats.observations += 1;
                self.stats.derived_facts += added;
                self.stats.work += work as u64;
                Ok(())
            }
            Err(miss) => {
                match miss {
                    CandidateMiss::Cancelled => self.stats.cancellations += 1,
                    CandidateMiss::Unsupported => self.stats.source_rejections += 1,
                    _ => self.stats.budget_misses += 1,
                }
                Err(miss)
            }
        }
    }

    fn delta(
        &self,
        model: &OwnedValidatedModel,
        start_object: usize,
        budget: Option<&Budget<'_>>,
        max_work: usize,
    ) -> Result<(Vec<u64>, Vec<u64>, usize), CandidateMiss> {
        if !Arc::ptr_eq(model.source(), &self.source) {
            return Err(CandidateMiss::Unsupported);
        }
        let objects = model.object_count();
        if objects == 0 || objects > MAX_OBJECTS {
            return Err(CandidateMiss::Budget);
        }
        if let Some(b) = budget {
            b.check()?;
        }
        let mut work = 0usize;
        let mut charge = |n: usize| -> Result<(), CandidateMiss> {
            work = work
                .checked_add(n)
                .filter(|w| *w <= max_work)
                .ok_or(CandidateMiss::Budget)?;
            if let Some(b) = budget {
                b.charge(n)?;
            }
            Ok(())
        };
        if let Some(b) = budget {
            b.allocate((self.classes + 2) * self.words * size_of::<u64>())?;
        }
        let mut sat = zeroes(self.words).ok_or(CandidateMiss::Budget)?;
        let mut pairs = zeroes(self.classes * self.words).ok_or(CandidateMiss::Budget)?;
        let mut positive = zeroes(self.words).ok_or(CandidateMiss::Budget)?;
        for x in start_object.min(objects)..objects {
            charge(self.concepts)?;
            positive.fill(0);
            positive[self.concepts / 64] |= 1 << (self.concepts % 64);
            for c in 0..self.concepts {
                if self.public[c / 64] & (1 << (c % 64)) != 0
                    && model.class_member(ConceptName::from_raw(c as u32), x)
                {
                    positive[c / 64] |= 1 << (c % 64);
                }
            }
            for k in 0..self.words {
                sat[k] |= positive[k];
                let mut classes = positive[k];
                if classes == 0 {
                    continue;
                }
                charge((classes.count_ones() as usize) * self.words)?;
                while classes != 0 {
                    let a = 64 * k + classes.trailing_zeros() as usize;
                    classes &= classes - 1;
                    for j in 0..self.words {
                        pairs[a * self.words + j] |= self.public[j] & !positive[j];
                    }
                }
            }
        }
        if let Some(b) = budget {
            b.check()?;
        }
        Ok((sat, pairs, work))
    }

    pub(super) fn stats(&self) -> CounterexampleStats {
        self.stats
    }
}

#[cfg(test)]
#[path = "facts_tests.rs"]
mod tests;
