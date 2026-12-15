//! Dependency sets for backjumping.
//!
//! A [`DependencySet`] records which branch points a derived fact depends on.
//! When a branch is abandoned, every fact whose dependency set mentions that
//! branch is retracted from the ground index (the proof DAG itself is
//! append-only — see PLAN §4.7).
//!
//! Facts pulled from an external `AboxSource` carry an empty dependency set
//! (true unconditionally; never retracted on backjump). Only tableau-introduced
//! facts (existential successors, disjunction choices, merges) carry
//! dependencies.
//!
//! # Invariant
//!
//! `branches` is **strictly increasing** (sorted, deduplicated). All
//! constructors and mutators preserve this invariant, so `==` on the inline
//! buffer is structural equality on sets.

use smallvec::SmallVec;
use std::fmt;
use std::sync::Arc;

const INLINE: usize = 4;

#[derive(Clone, Eq, PartialEq, Hash)]
enum BranchStorage {
    Inline(SmallVec<[u32; INLINE]>),
    Shared(Arc<[u32]>),
}

impl BranchStorage {
    #[inline]
    fn as_slice(&self) -> &[u32] {
        match self {
            Self::Inline(branches) => branches.as_slice(),
            Self::Shared(branches) => branches,
        }
    }

    fn from_sorted_unique(branches: Vec<u32>) -> Self {
        if branches.len() <= INLINE {
            Self::Inline(branches.into_iter().collect())
        } else {
            Self::Shared(branches.into())
        }
    }
}

#[derive(Clone, Eq, PartialEq, Hash)]
pub struct DependencySet {
    branches: BranchStorage,
}

impl DependencySet {
    /// The empty set — "true unconditionally".
    #[inline]
    pub fn empty() -> Self {
        Self {
            branches: BranchStorage::Inline(SmallVec::new()),
        }
    }

    /// Set containing exactly one branch.
    #[inline]
    pub fn singleton(branch: u32) -> Self {
        let mut v = SmallVec::new();
        v.push(branch);
        Self {
            branches: BranchStorage::Inline(v),
        }
    }

    /// Construct from an arbitrary iterator of branch IDs. Sorts and
    /// deduplicates internally.
    ///
    /// Equivalent to `iter.into_iter().collect::<DependencySet>()` — both
    /// honour the sorted-unique invariant.
    pub fn from_branches<I: IntoIterator<Item = u32>>(iter: I) -> Self {
        iter.into_iter().collect()
    }

    /// Insert a single branch. O(n) worst case; n is typically tiny (≤ depth
    /// of the open branch).
    pub fn insert(&mut self, branch: u32) {
        match self.branches.as_slice().binary_search(&branch) {
            Ok(_) => {}
            Err(pos) => match &mut self.branches {
                BranchStorage::Inline(branches) if branches.len() < INLINE => {
                    branches.insert(pos, branch);
                }
                _ => {
                    let mut branches = self.branches.as_slice().to_vec();
                    branches.insert(pos, branch);
                    self.branches = BranchStorage::from_sorted_unique(branches);
                }
            },
        }
    }

    /// Sorted union. Allocates a fresh set; both inputs are unchanged.
    pub fn union(&self, other: &Self) -> Self {
        if self.is_subset_of(other) {
            return other.clone();
        }
        if other.is_subset_of(self) {
            return self.clone();
        }
        let mut out = Vec::with_capacity(self.len() + other.len());
        let mut a = self.iter().peekable();
        let mut b = other.iter().peekable();
        loop {
            match (a.peek(), b.peek()) {
                (None, None) => break,
                (Some(_), None) => {
                    out.extend(a.by_ref());
                    break;
                }
                (None, Some(_)) => {
                    out.extend(b.by_ref());
                    break;
                }
                (Some(&x), Some(&y)) => {
                    if x < y {
                        out.push(x);
                        a.next();
                    } else if x > y {
                        out.push(y);
                        b.next();
                    } else {
                        out.push(x);
                        a.next();
                        b.next();
                    }
                }
            }
        }
        Self {
            branches: BranchStorage::from_sorted_unique(out),
        }
    }

    /// In-place union: `self ← self ∪ other`. Cheaper than [`union`] when one
    /// side is hot.
    pub fn union_with(&mut self, other: &Self) {
        // For typical sizes (≤ 4) the rebuild path is faster than incremental
        // splice-insertion. Benchmark before optimizing.
        *self = self.union(other);
    }

    /// Remove `branch` if present. Returns `true` iff a removal happened.
    /// Used by CDBJ when a branch's id is being discharged (every disjunct
    /// has been attempted) so its dep is no longer outstanding.
    pub fn remove(&mut self, branch: u32) -> bool {
        match self.branches.as_slice().binary_search(&branch) {
            Ok(pos) => {
                match &mut self.branches {
                    BranchStorage::Inline(branches) => {
                        branches.remove(pos);
                    }
                    BranchStorage::Shared(_) => {
                        let mut branches = self.branches.as_slice().to_vec();
                        branches.remove(pos);
                        self.branches = BranchStorage::from_sorted_unique(branches);
                    }
                }
                true
            }
            Err(_) => false,
        }
    }

    #[inline]
    pub fn contains(&self, branch: u32) -> bool {
        self.branches.as_slice().binary_search(&branch).is_ok()
    }

    /// `true` iff every branch in `self` is also in `other`.
    pub fn is_subset_of(&self, other: &Self) -> bool {
        if self.len() > other.len() {
            return false;
        }
        let mut o = other.iter();
        for x in self.iter() {
            loop {
                match o.next() {
                    None => return false,
                    Some(y) if y == x => break,
                    Some(y) if y > x => return false,
                    Some(_) => continue,
                }
            }
        }
        true
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.branches.as_slice().is_empty()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.branches.as_slice().len()
    }

    #[cfg(test)]
    fn shared_storage_identity(&self) -> Option<usize> {
        match &self.branches {
            BranchStorage::Inline(_) => None,
            BranchStorage::Shared(branches) => Some(Arc::as_ptr(branches) as *const u32 as usize),
        }
    }

    /// Iterate branches in ascending order.
    pub fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        self.branches.as_slice().iter().copied()
    }

    /// Largest branch ID present, or `None` if empty. Used by the backjumping
    /// trail to find the "deepest reason" for a derivation.
    #[inline]
    pub fn max(&self) -> Option<u32> {
        self.branches.as_slice().last().copied()
    }
}

impl Default for DependencySet {
    fn default() -> Self {
        Self::empty()
    }
}

impl FromIterator<u32> for DependencySet {
    fn from_iter<I: IntoIterator<Item = u32>>(iter: I) -> Self {
        let mut branches: Vec<u32> = iter.into_iter().collect();
        branches.sort_unstable();
        branches.dedup();
        Self {
            branches: BranchStorage::from_sorted_unique(branches),
        }
    }
}

impl fmt::Debug for DependencySet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_set_is_empty() {
        let d = DependencySet::empty();
        assert!(d.is_empty());
        assert_eq!(d.len(), 0);
        assert_eq!(d.max(), None);
        assert!(!d.contains(0));
    }

    #[test]
    fn singleton_contains_only_its_branch() {
        let d = DependencySet::singleton(5);
        assert!(!d.is_empty());
        assert_eq!(d.len(), 1);
        assert!(d.contains(5));
        assert!(!d.contains(4));
        assert!(!d.contains(6));
        assert_eq!(d.max(), Some(5));
    }

    #[test]
    fn from_iter_sorts_and_dedups() {
        let d = DependencySet::from_iter([3, 1, 2, 1, 3, 2]);
        assert_eq!(d.iter().collect::<Vec<_>>(), vec![1, 2, 3]);
    }

    #[test]
    fn insert_preserves_sorted_unique() {
        let mut d = DependencySet::empty();
        d.insert(5);
        d.insert(3);
        d.insert(7);
        d.insert(5); // duplicate, no effect
        d.insert(1);
        assert_eq!(d.iter().collect::<Vec<_>>(), vec![1, 3, 5, 7]);
    }

    #[test]
    fn large_clones_share_storage_and_mutate_copy_on_write() {
        let original = DependencySet::from_iter([1, 3, 5, 7, 9, 11]);
        let mut clone = original.clone();
        assert_eq!(
            original.shared_storage_identity(),
            clone.shared_storage_identity()
        );

        clone.insert(13);
        assert_ne!(
            original.shared_storage_identity(),
            clone.shared_storage_identity()
        );
        assert!(!original.contains(13));
        assert!(clone.contains(13));

        clone.remove(13);
        assert_eq!(clone, original);
        assert_ne!(
            original.shared_storage_identity(),
            clone.shared_storage_identity(),
            "value equality does not require global interning"
        );
    }

    #[test]
    fn union_is_commutative() {
        let a = DependencySet::from_iter([1, 3, 5]);
        let b = DependencySet::from_iter([2, 3, 4]);
        let ab = a.union(&b);
        let ba = b.union(&a);
        assert_eq!(ab, ba);
        assert_eq!(ab.iter().collect::<Vec<_>>(), vec![1, 2, 3, 4, 5]);
    }

    #[test]
    fn union_with_empty_is_identity() {
        let a = DependencySet::from_iter([1, 2, 3]);
        let e = DependencySet::empty();
        assert_eq!(a.union(&e), a);
        assert_eq!(e.union(&a), a);
    }

    #[test]
    fn union_is_idempotent() {
        let a = DependencySet::from_iter([2, 4, 6]);
        assert_eq!(a.union(&a), a);
    }

    #[test]
    fn union_with_in_place_matches_pure_union() {
        let a = DependencySet::from_iter([1, 4]);
        let b = DependencySet::from_iter([2, 4, 7]);
        let pure = a.union(&b);
        let mut acc = a.clone();
        acc.union_with(&b);
        assert_eq!(acc, pure);
    }

    #[test]
    fn subset_basics() {
        let a = DependencySet::from_iter([1, 3]);
        let b = DependencySet::from_iter([1, 2, 3, 4]);
        let c = DependencySet::from_iter([1, 5]);
        assert!(a.is_subset_of(&b));
        assert!(!b.is_subset_of(&a));
        assert!(!c.is_subset_of(&b));
        assert!(DependencySet::empty().is_subset_of(&a));
        assert!(a.is_subset_of(&a));
    }

    #[test]
    fn debug_formatting_uses_set_syntax() {
        let d = DependencySet::from_iter([3, 1, 2]);
        assert_eq!(format!("{d:?}"), "{1, 2, 3}");
    }
}
