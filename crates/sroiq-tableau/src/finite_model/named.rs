//! Bounded, exact named-query projections of already validated source models.
//! These bits prioritize witnesses; they are never entailment certificates.
use super::{Budget, CandidateMiss, ModelQuery, OwnedValidatedModel};
use sroiq_syntax::{Concept, ConceptName, Ontology};
use std::sync::Arc;

pub(crate) const MAX_FACTS: usize = 262_144;
const MAX_CLASSES: usize = 512;
const MAX_INDIVIDUALS: usize = 2_048;
const MAX_OBJECTS: usize = 1_024;

#[derive(Debug)]
pub(crate) struct NamedLayout {
    source: Arc<Ontology>,
    classes: usize,
    individuals: usize,
    facts: usize,
}

impl NamedLayout {
    pub(crate) fn new(source: &Arc<Ontology>) -> Result<Self, CandidateMiss> {
        let classes = source
            .interner()
            .concept_count()
            .checked_add(2)
            .filter(|n| *n <= MAX_CLASSES)
            .ok_or(CandidateMiss::Budget)?;
        let individuals = source.interner().individual_count();
        if individuals > MAX_INDIVIDUALS {
            return Err(CandidateMiss::Budget);
        }
        let facts = classes
            .checked_add(classes.checked_mul(classes).ok_or(CandidateMiss::Budget)?)
            .and_then(|n| n.checked_add(individuals.checked_mul(classes)?))
            .filter(|n| *n <= MAX_FACTS)
            .ok_or(CandidateMiss::Budget)?;
        Ok(Self {
            source: Arc::clone(source),
            classes,
            individuals,
            facts,
        })
    }
    pub(crate) fn facts(&self) -> usize {
        self.facts
    }
    pub(crate) fn words(&self) -> usize {
        self.facts.div_ceil(64)
    }
    pub(crate) fn bitmap_bytes(&self) -> usize {
        self.words() * size_of::<u64>()
    }
    pub(crate) fn source(&self) -> &Arc<Ontology> {
        &self.source
    }
    pub(crate) fn scratch_bytes(
        &self,
        model: &OwnedValidatedModel,
    ) -> Result<usize, CandidateMiss> {
        if model.object_count() > MAX_OBJECTS {
            return Err(CandidateMiss::Budget);
        }
        Ok(self.classes * model.object_count().div_ceil(64) * size_of::<u64>())
    }
    fn public(&self, class: usize) -> bool {
        class >= self.classes - 2
            || self
                .source
                .interner()
                .is_public_concept(ConceptName::from_raw(class as u32))
    }
    fn class(&self, c: &Concept) -> Option<usize> {
        match c {
            Concept::Top => Some(self.classes - 2),
            Concept::Bottom => Some(self.classes - 1),
            Concept::Named(n)
                if (n.as_u32() as usize) < self.classes - 2
                    && self.source.interner().is_public_concept(*n) =>
            {
                Some(n.as_u32() as usize)
            }
            _ => None,
        }
    }
    pub(crate) fn fact(&self, query: ModelQuery<'_>) -> Option<usize> {
        Some(match query {
            ModelQuery::Satisfiable(c) => self.class(c)?,
            ModelQuery::NotSubsumed(a, b) => {
                self.classes + self.class(a)? * self.classes + self.class(b)?
            }
            ModelQuery::NotInstance(i, c) if (i.as_u32() as usize) < self.individuals => {
                self.classes
                    + self.classes * self.classes
                    + i.as_u32() as usize * self.classes
                    + self.class(c)?
            }
            _ => return None,
        })
    }
    pub(crate) fn project(
        &self,
        model: &OwnedValidatedModel,
        budget: &Budget<'_>,
    ) -> Result<NamedProjection, CandidateMiss> {
        budget.check()?;
        if !Arc::ptr_eq(model.source(), &self.source) {
            return Err(CandidateMiss::Unsupported);
        }
        let scratch = self.scratch_bytes(model)?;
        let words = model.object_count().div_ceil(64);
        let mut rows = zeroes::<u64>(scratch / size_of::<u64>(), budget)?;
        let mut result = NamedProjection {
            bits: zeroes(self.words(), budget)?,
        };
        for a in 0..self.classes {
            if !self.public(a) {
                continue;
            }
            for x in 0..model.object_count() {
                budget.charge(1)?;
                let member = if a == self.classes - 2 {
                    true
                } else if a == self.classes - 1 {
                    false
                } else {
                    model.class_member(ConceptName::from_raw(a as u32), x)
                };
                if member {
                    rows[a * words + x / 64] |= 1 << (x % 64);
                    result.set(a);
                }
            }
        }
        // Every object is represented, including unnamed objects. Padding in
        // the final word is zero in every class, so it cannot create a witness.
        for a in 0..self.classes {
            if !self.public(a) {
                continue;
            }
            for b in 0..self.classes {
                if !self.public(b) {
                    continue;
                }
                for k in 0..words {
                    budget.charge(1)?;
                    if rows[a * words + k] & !rows[b * words + k] != 0 {
                        result.set(self.classes + a * self.classes + b);
                        break;
                    }
                }
            }
        }
        for i in 0..self.individuals {
            let x = model.individual_object(sroiq_syntax::IndividualName::from_raw(i as u32));
            for a in 0..self.classes {
                budget.charge(1)?;
                if self.public(a) && rows[a * words + x / 64] & (1 << (x % 64)) == 0 {
                    result.set(self.classes + self.classes * self.classes + i * self.classes + a);
                }
            }
        }
        budget.check()?;
        Ok(result)
    }
}

pub(crate) fn zeroes<T: Default + Clone>(
    len: usize,
    budget: &Budget<'_>,
) -> Result<Vec<T>, CandidateMiss> {
    let bytes = len
        .checked_mul(size_of::<T>())
        .ok_or(CandidateMiss::Budget)?;
    budget.allocate(bytes)?;
    let mut v = Vec::new();
    v.try_reserve_exact(len)
        .map_err(|_| CandidateMiss::Budget)?;
    budget.allocate((v.capacity() - len) * size_of::<T>())?;
    v.resize(len, T::default());
    Ok(v)
}

#[derive(Debug)]
pub(crate) struct NamedProjection {
    bits: Vec<u64>,
}
impl NamedProjection {
    fn set(&mut self, fact: usize) {
        self.bits[fact / 64] |= 1 << (fact % 64);
    }
    pub(crate) fn contains(&self, fact: usize) -> bool {
        self.bits[fact / 64] & (1 << (fact % 64)) != 0
    }
    pub(crate) fn bytes(&self) -> usize {
        self.bits.capacity() * size_of::<u64>()
    }
    pub(crate) fn words(&self) -> &[u64] {
        &self.bits
    }
}

#[cfg(test)]
#[path = "named_tests.rs"]
mod tests;
