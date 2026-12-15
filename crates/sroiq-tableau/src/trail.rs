//! Trail + backjumping (PLAN §4.7).
//!
//! Phase 4's branching mechanism needs O(1) undo of every mutation since
//! a chosen branch point. The [`Trail`] is an append-only log of
//! [`TrailEntry`] records — one per state-changing operation on the
//! [`Tableau`]. To backjump, the engine pops a sub-suffix of the trail
//! and applies each entry's inverse.
//!
//! ## What the trail records
//!
//! - **`AtomAdded` / `AtomRemoved`** — every change to the
//!   [`GroundIndex`](crate::ground::GroundIndex). On undo, swap inserts
//!   for removes and vice-versa.
//! - **`EdgeAdded` / `EdgeRemoved`** — every change to
//!   [`WorkingAbox`](crate::abox::WorkingAbox)'s edge index. Symmetric.
//! - **`NodeCreated`** — slotmap key allocation. On undo, remove the
//!   node (slotmap reclaims the slot for future allocations).
//! - **`ForwardingSet`** — `forwarding[absorbed] = surviving`. On undo,
//!   restore the previous mapping (or remove the entry).
//! - **`SymbolicDataEdgeAdded` / `SymbolicDataEdgesMigrated`** — retained
//!   symbolic witness bindings. On undo, remove a branch binding or restore
//!   the exact source/destination buckets touched by an identity merge.
//! - **`ClashRecorded`** — pop the clash from `Tableau::clashes`. The
//!   `ProofNode` itself stays in the [`ProofGraph`](crate::proof::ProofGraph)
//!   per PLAN §1.4 (proof DAG is append-only).
//! - **`BranchPoint`** — sentinel marking a branching choice. The
//!   [`Tableau::backjump_to`](crate::engine::Tableau::backjump_to)
//!   helper pops back to (and consumes) the matching `BranchPoint`.
//!
//! ## What's *not* recorded
//!
//! - Proof-DAG additions: PLAN §1.4 says backjumps "drop references but
//!   never delete nodes". The DAG grows monotonically.
//! - The sentinel `Tableau::depth` counter: maintained by branch
//!   push/pop directly, not via individual trail entries.
//!
//! ## Iteration order
//!
//! Backjump walks the trail in **reverse insertion order**. With
//! `FxMap`-backed structures throughout, this gives byte-identical
//! state across runs given identical inputs (PLAN §1.3 determinism
//! contract).

use crate::ground::GroundAtom;
use crate::symbolic_data::{SymbolicDataEdge, SymbolicDataMigration};
use sroiq_rbox::StateId;
use sroiq_syntax::{DependencySet, NodeId, ProofNodeId, Role};

/// Key identifying one ∀-propagation automaton token at a node (incremental
/// ∀-propagation, `ForallMode::Incremental`). `source_proof` discriminates
/// distinct ∀-restrictions that share one role-keyed DFA (e.g. `∀R.A` and
/// `∀R.B`); `dfa_id` is the role-equivalence representative; `state` is the
/// DFA state reached at the node. See
/// `docs/design/sroiq-reasoner/INCREMENTAL_FORALL_2026-05.md`.
pub type ForallTokenKey = (ProofNodeId, Role, StateId);

/// Identifier for a disjunctive branch point. Sequential integer; the
/// reasoner allocates one per `BranchPoint` push so dependency sets can
/// reference branches symbolically.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub struct BranchId(u32);

impl BranchId {
    #[inline]
    pub const fn from_raw(id: u32) -> Self {
        Self(id)
    }

    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

/// One reversible operation recorded on the trail.
#[derive(Clone, Debug)]
pub enum TrailEntry {
    /// `assert_ground` inserted an atom; undo by removing it.
    AtomAdded(GroundAtom),
    /// A merge made `a` and `b` equal. Equality is not stored in the ground
    /// index, but its proof must accompany the reactive matcher event so a
    /// DifferentIndividuals clash retains the merge decision's dependencies.
    EqualityAdded {
        a: NodeId,
        b: NodeId,
        proof: Option<ProofNodeId>,
    },
    /// A merge migration removed an atom from a node; undo by re-inserting
    /// with the recorded proof.
    AtomRemoved {
        atom: GroundAtom,
        proof: ProofNodeId,
    },
    /// A merge or rule introduced a new edge in `WorkingAbox`.
    EdgeAdded {
        from: NodeId,
        role: Role,
        to: NodeId,
    },
    /// A merge migration removed an edge.
    EdgeRemoved {
        from: NodeId,
        role: Role,
        to: NodeId,
    },
    /// A blockable or nominal node was allocated. Undo removes the slot.
    NodeCreated(NodeId),
    /// A merge set `forwarding[absorbed]`. `prev` records what was there
    /// before (`None` if the slot was empty). Undo restores `prev` or
    /// removes the entry.
    ForwardingSet {
        absorbed: NodeId,
        prev: Option<NodeId>,
    },
    /// A merge combined the branch dependencies supporting two identity
    /// components. Undo restores both entries exactly.
    IdentityDependenciesMerged {
        absorbed: NodeId,
        surviving: NodeId,
        absorbed_prev: Option<DependencySet>,
        surviving_prev: Option<DependencySet>,
        absorbed_proof: Option<ProofNodeId>,
        surviving_proof: Option<ProofNodeId>,
    },
    /// A clash was recorded; undo pops `Tableau::clashes`.
    ClashRecorded(ProofNodeId),
    /// An explicit pairwise-distinctness constraint was recorded. Undo pops
    /// the most recent entry (push order matches trail order, and the trail
    /// unwinds LIFO).
    DistinctPairAdded,
    /// The ≥-rule recorded one compact all-different witness group. Undo
    /// removes its membership-index entries and pops the group.
    DistinctGroupAdded,
    /// An identity merge combined the compact distinct-group memberships of
    /// two canonical components. Undo restores both buckets exactly.
    DistinctMembershipsMerged {
        absorbed: NodeId,
        surviving: NodeId,
        surviving_previous_len: usize,
        surviving_existed: bool,
    },
    /// Phase 10 hardening — the bounded data-universal rule recorded a firing-cache
    /// entry for `(node, property, forall_concept)`. Undo removes the
    /// entry from `Tableau::data_forall_history` so the rule fires
    /// again in the alternative branch with that branch's value set.
    DataForallHistoryAdded {
        node: NodeId,
        property: sroiq_syntax::DataPropertyName,
        forall_concept: sroiq_syntax::ConceptName,
    },
    /// Incremental ∀-propagation: a fresh automaton token `key` was inserted
    /// at `node`. Undo `shift_remove`s it (NOT `swap_remove` — the per-node
    /// token map is iterated for the edge step, so order must be
    /// path-independent of backjump history for determinism).
    TokenAdded { node: NodeId, key: ForallTokenKey },
    /// Incremental ∀-propagation: a token's dependency set grew from `prev`
    /// (union with a newly-reaching path). Undo restores `prev`.
    TokenDepsUpdated {
        node: NodeId,
        key: ForallTokenKey,
        prev: DependencySet,
    },
    /// Incremental ∀-propagation: a node merge moved token `key` from
    /// `absorbed` to `surviving`. `abs_deps` is the deps it carried on
    /// `absorbed`; `surviving_prev` is `surviving`'s deps for `key` before the
    /// migration (`None` if `key` was newly added to `surviving`). Undo
    /// re-inserts `key→abs_deps` on `absorbed` and restores/removes `key` on
    /// `surviving` — exactly reversing the migration so a backjump that
    /// restores `forwarding[absorbed]` also restores its tokens.
    TokenMigrated {
        absorbed: NodeId,
        surviving: NodeId,
        key: ForallTokenKey,
        abs_deps: DependencySet,
        surviving_prev: Option<DependencySet>,
    },
    /// A symbolic data witness binding was inserted for the current branch.
    /// Undo removes the subject/property/network/variable binding while
    /// retaining the datatype network's own immutable ids.
    SymbolicDataEdgeAdded {
        edge: SymbolicDataEdge,
        created_bucket: bool,
    },
    /// A node merge migrated symbolic data bindings from `absorbed` to
    /// `surviving`. The payload records destination collisions so undo is
    /// byte-exact and never removes a pre-existing survivor binding.
    SymbolicDataEdgesMigrated(SymbolicDataMigration),
    /// Sentinel: the engine took a branching choice with this id. The
    /// `backjump_to` helper pops up to (and including) this entry.
    BranchPoint(BranchId),
}

/// Append-only log of trail entries, with marks for backjumping.
#[derive(Default, Debug, Clone)]
pub struct Trail {
    entries: Vec<TrailEntry>,
}

impl Trail {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, entry: TrailEntry) {
        self.entries.push(entry);
    }

    /// Current trail length. Useful as a "mark" to backjump to.
    pub fn mark(&self) -> usize {
        self.entries.len()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Iterate every entry from `mark` to the end, in **reverse insertion
    /// order**. Truncates the trail to `mark` after iteration.
    ///
    /// The caller applies the inverse of each yielded entry to undo the
    /// state changes. After this returns, `self.mark() == mark`.
    pub fn drain_back_to(&mut self, mark: usize) -> impl Iterator<Item = TrailEntry> + '_ {
        debug_assert!(mark <= self.entries.len(), "mark out of range");
        let rest = self.entries.split_off(mark);
        rest.into_iter().rev()
    }

    /// Pop the most-recently-pushed entry, returning `None` once the
    /// trail length reaches `mark`. Hot-path iterator companion to
    /// [`Self::drain_back_to`] — avoids the allocation of a separate
    /// `Vec` for the drained tail. Used by `Tableau::backjump_to` so
    /// each `reset_to_seed_state` call doesn't pay a per-call alloc on
    /// the classify pair-test hot path.
    pub fn pop_until(&mut self, mark: usize) -> Option<TrailEntry> {
        if self.entries.len() <= mark {
            None
        } else {
            self.entries.pop()
        }
    }

    pub fn entries(&self) -> &[TrailEntry] {
        &self.entries
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{ConceptName, NodeId, Polarity};

    fn nodes() -> slotmap::SlotMap<NodeId, ()> {
        slotmap::SlotMap::with_key()
    }

    #[test]
    fn empty_trail_is_empty() {
        let t = Trail::new();
        assert!(t.is_empty());
        assert_eq!(t.mark(), 0);
    }

    #[test]
    fn push_and_mark_track_position() {
        let mut t = Trail::new();
        let mut nm = nodes();
        let alice = nm.insert(());
        t.push(TrailEntry::NodeCreated(alice));
        assert_eq!(t.mark(), 1);
        t.push(TrailEntry::AtomAdded(GroundAtom::Concept {
            c: ConceptName::from_raw(0),
            polarity: Polarity::Pos,
            n: alice,
        }));
        assert_eq!(t.mark(), 2);
    }

    #[test]
    fn drain_back_to_yields_reverse_and_truncates() {
        let mut t = Trail::new();
        let mut nm = nodes();
        let a = nm.insert(());
        let b = nm.insert(());
        let c = nm.insert(());
        t.push(TrailEntry::NodeCreated(a));
        t.push(TrailEntry::NodeCreated(b));
        t.push(TrailEntry::NodeCreated(c));
        let mark = 1;
        let drained: Vec<TrailEntry> = t.drain_back_to(mark).collect();
        // Reverse insertion order: c then b.
        assert_eq!(drained.len(), 2);
        match (&drained[0], &drained[1]) {
            (TrailEntry::NodeCreated(x), TrailEntry::NodeCreated(y)) => {
                assert_eq!(*x, c);
                assert_eq!(*y, b);
            }
            _ => panic!("unexpected drain order"),
        }
        // Trail truncated to mark.
        assert_eq!(t.mark(), 1);
    }

    #[test]
    fn drain_back_to_zero_clears_trail() {
        let mut t = Trail::new();
        let mut nm = nodes();
        for _ in 0..5 {
            t.push(TrailEntry::NodeCreated(nm.insert(())));
        }
        let drained: Vec<_> = t.drain_back_to(0).collect();
        assert_eq!(drained.len(), 5);
        assert!(t.is_empty());
    }

    #[test]
    fn branch_id_round_trip() {
        let id = BranchId::from_raw(42);
        assert_eq!(id.as_u32(), 42);
    }
}
