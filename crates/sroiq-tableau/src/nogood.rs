//! Bounded, proof-carrying search nogoods.
//!
//! A tableau branch is a temporary set of assumptions.  When a complete
//! branch context has produced a clash, the same ground assumptions can be
//! rejected immediately if they occur again after a conflict-directed
//! backjump.  [`NogoodStore`] is deliberately a small per-run table rather
//! than a global cache: node ids and proof ids are local to a tableau run and
//! must never escape a reset boundary.
//!
//! The store contains no inference by itself.  The reasoner replays an entry
//! only after independently finding every recorded ground literal in the
//! current index and checking that the retained source proof is still a clash.
//! A failed check is a miss, so stale or unsupported entries fail closed.

use crate::ground::GroundAtom;
use sroiq_syntax::ProofNodeId;

/// One learned conjunction that is known to be inconsistent.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LearnedNogood {
    /// Ground branch choices that jointly led to `proof`.
    pub literals: Vec<GroundAtom>,
    /// Append-only proof of a clash under the original choices.
    pub proof: ProofNodeId,
}

/// Diagnostic counters for the bounded learned-search table.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct NogoodStats {
    pub checks: u64,
    pub learned: u64,
    pub replays: u64,
    pub evictions: u64,
}

/// FIFO bounded store for proof-carrying nogoods.
///
/// Entries are intentionally kept in insertion order. Search runs tend to
/// revisit the most recent conflict first, while the bounded FIFO prevents an
/// adversarial ontology from retaining an unbounded proof/literal table.
#[derive(Clone, Debug)]
pub struct NogoodStore {
    entries: Vec<LearnedNogood>,
    capacity: usize,
    stats: NogoodStats,
}

impl Default for NogoodStore {
    fn default() -> Self {
        Self::with_capacity(2_048)
    }
}

impl NogoodStore {
    /// Construct a store with a hard entry bound. A zero capacity disables
    /// learning while preserving the replay API and counters.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::new(),
            capacity,
            stats: NogoodStats::default(),
        }
    }

    /// Remove all entries and reset counters at a new tableau-run boundary.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.stats = NogoodStats::default();
    }

    /// Drop proof-bearing entries when the tableau rolls back, retaining the
    /// counters for the enclosing run. Proof and node ids are local to the
    /// discarded suffix, so keeping an entry across this boundary would be
    /// unsafe even though its diagnostics are still useful.
    pub fn invalidate_entries(&mut self) {
        self.entries.clear();
    }

    /// Learn a conjunction unless it is empty, over the configured bound, or
    /// already present. Returns whether a new entry was retained.
    pub fn learn(&mut self, mut literals: Vec<GroundAtom>, proof: ProofNodeId) -> bool {
        if self.capacity == 0 || literals.is_empty() {
            return false;
        }
        // A large conjunction is expensive to check on every firing and is
        // unlikely to recur. Keeping the bound fixed also caps replay work.
        if literals.len() > 32 {
            return false;
        }
        // Branch choices are collected in stack order. Deduplicate exact
        // repeats while retaining that deterministic order for diagnostics.
        let mut unique = Vec::with_capacity(literals.len());
        for literal in literals.drain(..) {
            if !unique.contains(&literal) {
                unique.push(literal);
            }
        }
        if unique.is_empty() || self.entries.iter().any(|entry| entry.literals == unique) {
            return false;
        }
        if self.entries.len() >= self.capacity {
            self.entries.remove(0);
            self.stats.evictions = self.stats.evictions.saturating_add(1);
        }
        self.entries.push(LearnedNogood {
            literals: unique,
            proof,
        });
        self.stats.learned = self.stats.learned.saturating_add(1);
        true
    }

    /// Record one replay check and inspect entries in newest-first order. A
    /// matching entry is cloned so the caller can release the store borrow
    /// before assembling current proof dependencies.
    pub fn first_matching<F>(&mut self, mut predicate: F) -> Option<LearnedNogood>
    where
        F: FnMut(&LearnedNogood) -> bool,
    {
        self.stats.checks = self.stats.checks.saturating_add(1);
        self.entries
            .iter()
            .rev()
            .find(|entry| predicate(entry))
            .cloned()
    }

    /// Record a successful replay.
    pub fn record_replay(&mut self) {
        self.stats.replays = self.stats.replays.saturating_add(1);
    }

    #[must_use]
    pub fn stats(&self) -> NogoodStats {
        self.stats
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slotmap::Key;
    use sroiq_syntax::{ConceptName, NodeId, Polarity};

    fn atom(c: u32, n: u32) -> GroundAtom {
        GroundAtom::Concept {
            c: ConceptName::from_raw(c),
            polarity: Polarity::Pos,
            n: NodeId::from(slotmap::KeyData::from_ffi(n as u64)),
        }
    }

    #[test]
    fn bounded_store_deduplicates_and_evicts_fifo() {
        let mut store = NogoodStore::with_capacity(2);
        let proof = ProofNodeId::null();
        assert!(store.learn(vec![atom(1, 1), atom(2, 1)], proof));
        assert!(!store.learn(vec![atom(1, 1), atom(2, 1)], proof));
        assert!(store.learn(vec![atom(3, 1)], proof));
        assert!(store.learn(vec![atom(4, 1)], proof));
        assert_eq!(store.len(), 2);
        assert_eq!(store.stats().evictions, 1);
        let newest = store.first_matching(|_| true).expect("retained entry");
        assert_eq!(newest.literals, vec![atom(4, 1)]);
    }
}
