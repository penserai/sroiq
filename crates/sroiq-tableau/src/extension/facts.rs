//! Compact result-only facts learned from independently checked extensions.
//!
//! Every row is existential evidence from one or more fresh points for the
//! same immutable source. Rows are never combined into an interpretation and
//! therefore cannot answer instance or model-witness queries. An unset bit is
//! only a cache miss.

use super::{CheckedTypeExtension, ExtensionMiss};
use sroiq_syntax::{ConceptName, Ontology};
use std::sync::Arc;

const MAX_CONCEPTS: usize = 512;
const MAX_BYTES: usize = 64 * 1024;

fn zeroes(len: usize) -> Option<Vec<u64>> {
    let mut values = Vec::new();
    values.try_reserve_exact(len).ok()?;
    values.resize(len, 0);
    Some(values)
}

/// Exact-source existential facts. Only a checked extension may add bits.
#[derive(Debug)]
pub(crate) struct CheckedExtensionFacts {
    source: Arc<Ontology>,
    concepts: usize,
    words: usize,
    public: Vec<u64>,
    satisfiable: Vec<u64>,
    not_subsumed: Vec<u64>,
}

impl CheckedExtensionFacts {
    pub(crate) fn new(source: &Arc<Ontology>) -> Option<Self> {
        let concepts = source.interner().concept_count();
        if concepts == 0 || concepts > MAX_CONCEPTS {
            return None;
        }
        let words = concepts.div_ceil(64);
        let rows = concepts.checked_mul(words)?;
        let bytes = size_of::<Self>().checked_add(
            (rows.checked_add(words.checked_mul(2)?)?).checked_mul(size_of::<u64>())?,
        )?;
        if bytes > MAX_BYTES {
            return None;
        }
        let mut public = zeroes(words)?;
        for raw in 0..concepts {
            let concept = ConceptName::from_raw(raw as u32);
            if source.interner().is_public_concept(concept) {
                public[raw / 64] |= 1 << (raw % 64);
            }
        }
        let facts = Self {
            source: Arc::clone(source),
            concepts,
            words,
            public,
            satisfiable: zeroes(words)?,
            not_subsumed: zeroes(rows)?,
        };
        (facts.bytes() <= MAX_BYTES).then_some(facts)
    }

    fn public_index(&self, concept: ConceptName) -> Option<usize> {
        let raw = concept.as_u32() as usize;
        (raw < self.concepts && self.public[raw / 64] & (1 << (raw % 64)) != 0).then_some(raw)
    }

    pub(crate) fn contains(
        &self,
        source: &Arc<Ontology>,
        positive: ConceptName,
        negative: Option<ConceptName>,
    ) -> bool {
        if !Arc::ptr_eq(source, &self.source) {
            return false;
        }
        let Some(positive) = self.public_index(positive) else {
            return false;
        };
        match negative {
            None => self.satisfiable[positive / 64] & (1 << (positive % 64)) != 0,
            Some(negative) => {
                let Some(negative) = self.public_index(negative) else {
                    return false;
                };
                self.not_subsumed[positive * self.words + negative / 64] & (1 << (negative % 64))
                    != 0
            }
        }
    }

    /// Add all named SAT and non-subsumption facts witnessed by one checked
    /// point. The delta is prepared before publication, so allocation failure
    /// leaves the authority unchanged.
    pub(crate) fn observe(
        &mut self,
        certificate: &CheckedTypeExtension,
    ) -> Result<u64, ExtensionMiss> {
        if !certificate.is_for(&self.source) {
            return Err(ExtensionMiss::SourceMismatch);
        }
        let mut positive = zeroes(self.words).ok_or(ExtensionMiss::Budget)?;
        for &concept in certificate.classes() {
            let raw = concept.as_u32() as usize;
            if raw >= self.concepts {
                return Err(ExtensionMiss::Malformed);
            }
            if self.public[raw / 64] & (1 << (raw % 64)) != 0 {
                positive[raw / 64] |= 1 << (raw % 64);
            }
        }

        let mut sat_delta = zeroes(self.words).ok_or(ExtensionMiss::Budget)?;
        sat_delta.copy_from_slice(&positive);
        let mut pair_delta = zeroes(
            self.concepts
                .checked_mul(self.words)
                .ok_or(ExtensionMiss::Budget)?,
        )
        .ok_or(ExtensionMiss::Budget)?;
        for word in 0..self.words {
            let mut members = positive[word];
            while members != 0 {
                let sub = word * 64 + members.trailing_zeros() as usize;
                members &= members - 1;
                if sub >= self.concepts {
                    return Err(ExtensionMiss::Malformed);
                }
                for column in 0..self.words {
                    pair_delta[sub * self.words + column] = self.public[column] & !positive[column];
                }
            }
        }

        let mut added = 0u64;
        for (old, delta) in self.satisfiable.iter_mut().zip(sat_delta) {
            added += u64::from((delta & !*old).count_ones());
            *old |= delta;
        }
        for (old, delta) in self.not_subsumed.iter_mut().zip(pair_delta) {
            added += u64::from((delta & !*old).count_ones());
            *old |= delta;
        }
        Ok(added)
    }

    /// Transactionally union another exact-source result-only store.
    pub(crate) fn merge(&mut self, other: &Self) -> Result<u64, ExtensionMiss> {
        if !Arc::ptr_eq(&self.source, &other.source)
            || self.concepts != other.concepts
            || self.words != other.words
            || self.public != other.public
        {
            return Err(ExtensionMiss::SourceMismatch);
        }
        let mut added = 0u64;
        for (old, new) in self.satisfiable.iter_mut().zip(&other.satisfiable) {
            added += u64::from((*new & !*old).count_ones());
            *old |= *new;
        }
        for (old, new) in self.not_subsumed.iter_mut().zip(&other.not_subsumed) {
            added += u64::from((*new & !*old).count_ones());
            *old |= *new;
        }
        Ok(added)
    }

    pub(crate) fn bytes(&self) -> usize {
        size_of::<Self>()
            + size_of::<u64>()
                * (self.public.capacity()
                    + self.satisfiable.capacity()
                    + self.not_subsumed.capacity())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::{ExtensionLimits, propose, verify};
    use crate::services::CheckedConsistency;
    use sroiq_syntax::Ontology;
    use sroiq_syntax::datatype::CheckerRegistry;

    #[test]
    fn checked_points_add_only_their_own_existential_facts() {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("A");
        let b = source.interner_mut().intern_concept("B");
        let source = Arc::new(source);
        let registry = CheckerRegistry::new();
        let limits = ExtensionLimits::default();
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));
        let proposal = propose(Arc::clone(&source), &registry, a, None, limits, None)
            .unwrap()
            .remove(0);
        let certificate = verify(&source, &authority, &registry, proposal, limits, None).unwrap();
        let mut facts = CheckedExtensionFacts::new(&source).unwrap();
        assert_eq!(facts.observe(&certificate).unwrap(), 2);
        assert!(facts.contains(&source, a, None));
        assert!(facts.contains(&source, a, Some(b)));
        assert!(!facts.contains(&source, b, None));
        assert!(!facts.contains(&source, b, Some(a)));
    }

    #[test]
    fn foreign_sources_never_merge_or_answer() {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("A");
        let source = Arc::new(source);
        let foreign = Arc::new((*source).clone());
        let mut facts = CheckedExtensionFacts::new(&source).unwrap();
        let other = CheckedExtensionFacts::new(&foreign).unwrap();
        assert!(matches!(
            facts.merge(&other),
            Err(ExtensionMiss::SourceMismatch)
        ));
        assert!(!facts.contains(&foreign, a, None));
    }

    #[test]
    fn private_concepts_never_become_public_query_facts() {
        let mut source = Ontology::new();
        let public = source.interner_mut().intern_concept("Public");
        let hidden = source.interner_mut().intern_private_concept("Hidden");
        let other = source.interner_mut().intern_concept("Other");
        let source = Arc::new(source);
        let registry = CheckerRegistry::new();
        let limits = ExtensionLimits::default();
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));
        let proposal = propose(Arc::clone(&source), &registry, public, None, limits, None)
            .unwrap()
            .remove(0);
        let certificate = verify(&source, &authority, &registry, proposal, limits, None).unwrap();
        let mut facts = CheckedExtensionFacts::new(&source).unwrap();
        facts.observe(&certificate).unwrap();

        assert!(facts.contains(&source, public, None));
        assert!(facts.contains(&source, public, Some(other)));
        assert!(!facts.contains(&source, hidden, None));
        assert!(!facts.contains(&source, public, Some(hidden)));
    }
}
