//! Reversible indexing for symbolic data-property edges.
//!
//! A [`SymbolicDataNetwork`](sroiq_syntax::datatype::SymbolicDataNetwork)
//! describes values, while this module records where those values occur in
//! the tableau.  Keeping the two concerns separate lets the datatype solver
//! remain independent of ABox identity and gives merge/backjump code one
//! explicit place to maintain the object-to-value binding.
//!
//! The index is deliberately small and deterministic.  Edges are keyed by
//! canonical subject and data property, then kept in insertion order. A data
//! variable is local to one symbolic network, so a binding is unique only by
//! its `(network, variable)` pair within one subject/property bucket. All
//! public mutations have a local checkpoint/rollback trail. The tableau uses
//! the untrailed primitives and records the corresponding operation in its own
//! trail so object merges and branch backjumps are atomic with the rest of the
//! ABox.

use sroiq_syntax::datatype::DataVarId;
use sroiq_syntax::{DataPropertyName, FxMap, NodeId, ProofNodeId};

/// Identity of one retained symbolic data network.
///
/// `DataVarId` allocation is intentionally local to a
/// `SymbolicDataNetwork`. Two live witness branches can consequently both
/// own `DataVarId::from_raw(0)`; this id keeps their object-side bindings
/// separate until a future consumer explicitly joins the networks.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SymbolicNetworkId(u32);

impl SymbolicNetworkId {
    /// Construct an id from a tableau-owned monotonic allocation.
    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    /// Return the tableau-owned raw identifier.
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

/// One symbolic data edge in the tableau.
///
/// `reason` is an optional proof node supplied by the caller.  The index
/// treats it as provenance only; datatype satisfiability is decided by the
/// network associated with `variable`.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct SymbolicDataEdge {
    pub subject: NodeId,
    pub property: DataPropertyName,
    pub network: SymbolicNetworkId,
    pub variable: DataVarId,
    pub reason: Option<ProofNodeId>,
}

/// Exact state needed to undo one subject migration.
///
/// `moved` contains every edge originally owned by `absorbed`.  `added`
/// contains only edges that were newly inserted into `surviving`; destination
/// collisions are retained at the survivor and therefore are not listed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolicDataMigration {
    absorbed: NodeId,
    surviving: NodeId,
    moved: Vec<SymbolicDataEdge>,
    added: Vec<SymbolicDataEdge>,
    created_destinations: Vec<(NodeId, DataPropertyName)>,
}

impl SymbolicDataMigration {
    /// The source node whose edges were migrated.
    #[must_use]
    pub const fn absorbed(&self) -> NodeId {
        self.absorbed
    }

    /// The destination node that received the migrated edges.
    #[must_use]
    pub const fn surviving(&self) -> NodeId {
        self.surviving
    }

    /// Edges that belonged to the absorbed node before migration.
    #[must_use]
    pub fn moved(&self) -> &[SymbolicDataEdge] {
        &self.moved
    }

    /// Edges newly added at the surviving node.
    #[must_use]
    pub fn added(&self) -> &[SymbolicDataEdge] {
        &self.added
    }

    /// Whether migration changed the index.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.moved.is_empty()
    }
}

#[derive(Clone, Debug)]
enum TrailEntry {
    Inserted {
        edge: SymbolicDataEdge,
        created_bucket: bool,
    },
    Removed {
        edge: SymbolicDataEdge,
        edge_index: usize,
    },
    Migrated(SymbolicDataMigration),
}

/// Deterministic, reversible index of symbolic data edges.
#[derive(Clone, Debug, Default)]
pub struct SymbolicDataEdgeIndex {
    by_subject_property: FxMap<(NodeId, DataPropertyName), Vec<SymbolicDataEdge>>,
    trail: Vec<TrailEntry>,
}

impl SymbolicDataEdgeIndex {
    /// Create an empty index.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of indexed symbolic edges.
    #[must_use]
    pub fn len(&self) -> usize {
        self.by_subject_property.values().map(Vec::len).sum()
    }

    /// Whether no symbolic edges are indexed.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Current local mutation mark.
    #[must_use]
    pub fn checkpoint(&self) -> usize {
        self.trail.len()
    }

    /// Return all edges for one subject/property pair in insertion order.
    pub fn edges_for(
        &self,
        subject: NodeId,
        property: DataPropertyName,
    ) -> impl Iterator<Item = &SymbolicDataEdge> {
        self.by_subject_property
            .get(&(subject, property))
            .into_iter()
            .flatten()
    }

    /// Return all edges for one subject in deterministic bucket/edge order.
    #[must_use]
    pub fn edges_from(&self, subject: NodeId) -> Vec<SymbolicDataEdge> {
        self.by_subject_property
            .iter()
            .filter(|((candidate, _), _)| *candidate == subject)
            .flat_map(|(_, edges)| edges.iter().cloned())
            .collect()
    }

    /// Return every binding owned by one symbolic network.
    ///
    /// Consumers use this projection when applying an object-side rule to a
    /// retained datatype component. It intentionally returns cloned edges:
    /// the index must remain borrowable while a caller mutates the owning
    /// network or tableau trail.
    #[must_use]
    pub fn edges_for_network(&self, network: SymbolicNetworkId) -> Vec<SymbolicDataEdge> {
        self.edges_for_network_iter(network).cloned().collect()
    }

    /// Borrow every binding owned by one symbolic network without allocating
    /// a cloned projection. Internal bounded scans use this iterator so they
    /// can charge each inspected edge before retaining any copy.
    pub(crate) fn edges_for_network_iter(
        &self,
        network: SymbolicNetworkId,
    ) -> impl Iterator<Item = &SymbolicDataEdge> {
        self.by_subject_property
            .values()
            .flat_map(move |edges| edges.iter().filter(move |edge| edge.network == network))
    }

    /// Return every edge in deterministic insertion order.
    #[must_use]
    pub fn edges(&self) -> Vec<SymbolicDataEdge> {
        self.by_subject_property
            .values()
            .flat_map(|edges| edges.iter().cloned())
            .collect()
    }

    /// Check whether one network-local variable is already bound for a
    /// subject/property pair.
    #[must_use]
    pub fn contains(
        &self,
        subject: NodeId,
        property: DataPropertyName,
        network: SymbolicNetworkId,
        variable: DataVarId,
    ) -> bool {
        self.edges_for(subject, property)
            .any(|edge| edge.network == network && edge.variable == variable)
    }

    /// Insert an edge and record the operation on this index's local trail.
    /// Duplicate `(subject, property, network, variable)` bindings are no-ops.
    pub fn insert(&mut self, edge: SymbolicDataEdge) -> bool {
        let (inserted, created_bucket) = self.insert_untrailed_with_receipt(edge.clone());
        if inserted {
            self.trail.push(TrailEntry::Inserted {
                edge,
                created_bucket,
            });
            true
        } else {
            false
        }
    }

    /// Remove an edge by its subject/property/variable identity and record
    /// the exact stored edge for rollback.
    pub fn remove(&mut self, edge: &SymbolicDataEdge) -> bool {
        let Some((removed, edge_index)) = self.remove_untrailed_entry(edge) else {
            return false;
        };
        self.trail.push(TrailEntry::Removed {
            edge: removed,
            edge_index,
        });
        true
    }

    /// Migrate all edges from `absorbed` to `surviving`, preserving order and
    /// deduplicating variables already present at the destination.
    pub fn migrate_subject(
        &mut self,
        absorbed: NodeId,
        surviving: NodeId,
    ) -> SymbolicDataMigration {
        let migration = self.migrate_subject_untrailed(absorbed, surviving);
        if !migration.is_empty() {
            self.trail.push(TrailEntry::Migrated(migration.clone()));
        }
        migration
    }

    /// Roll back every local mutation after `mark`.
    pub fn rollback(&mut self, mark: usize) {
        debug_assert!(mark <= self.trail.len(), "symbolic edge mark out of range");
        while self.trail.len() > mark {
            let Some(entry) = self.trail.pop() else {
                break;
            };
            match entry {
                TrailEntry::Inserted {
                    edge,
                    created_bucket,
                } => {
                    self.undo_insert(&edge, created_bucket);
                }
                TrailEntry::Removed { edge, edge_index } => {
                    self.insert_untrailed_at(edge, edge_index);
                }
                TrailEntry::Migrated(migration) => {
                    self.undo_migration(&migration);
                }
            }
        }
    }

    /// Tableau-only insertion primitive.  The caller records the returned
    /// edge in `TrailEntry::SymbolicDataEdgeAdded`.
    pub(crate) fn insert_untrailed(&mut self, edge: SymbolicDataEdge) -> bool {
        self.insert_untrailed_with_receipt(edge).0
    }

    pub(crate) fn insert_untrailed_with_receipt(&mut self, edge: SymbolicDataEdge) -> (bool, bool) {
        let key = (edge.subject, edge.property);
        let created_bucket = !self.by_subject_property.contains_key(&key);
        let bucket = self.by_subject_property.entry(key).or_default();
        if bucket.iter().any(|candidate| {
            candidate.network == edge.network && candidate.variable == edge.variable
        }) {
            return (false, false);
        }
        bucket.push(edge);
        (true, created_bucket)
    }

    /// Undo a tableau-trail insertion, including the bucket when this edge
    /// created a new subject/property key.
    pub(crate) fn undo_insert(&mut self, edge: &SymbolicDataEdge, created_bucket: bool) {
        self.remove_untrailed_entry(edge);
        if created_bucket {
            self.remove_empty_bucket((edge.subject, edge.property));
        }
    }

    /// Tableau-only subject migration primitive.  The returned payload is
    /// stored in the tableau trail and passed to `undo_migration` on a
    /// backjump.
    pub(crate) fn migrate_subject_untrailed(
        &mut self,
        absorbed: NodeId,
        surviving: NodeId,
    ) -> SymbolicDataMigration {
        let empty = SymbolicDataMigration {
            absorbed,
            surviving,
            moved: Vec::new(),
            added: Vec::new(),
            created_destinations: Vec::new(),
        };
        if absorbed == surviving {
            return empty;
        }

        let keys: Vec<_> = self
            .by_subject_property
            .keys()
            .filter(|(subject, _)| *subject == absorbed)
            .copied()
            .collect();
        if keys.is_empty() {
            return empty;
        }

        let mut moved = Vec::new();
        for key in keys {
            if let Some(edges) = self.by_subject_property.get_mut(&key) {
                moved.extend(std::mem::take(edges));
            }
        }

        let mut added = Vec::new();
        let mut created_destinations = Vec::new();
        for edge in &moved {
            let migrated = SymbolicDataEdge {
                subject: surviving,
                property: edge.property,
                network: edge.network,
                variable: edge.variable,
                reason: edge.reason,
            };
            let destination = (surviving, edge.property);
            if !self.by_subject_property.contains_key(&destination) {
                created_destinations.push(destination);
            }
            if self.insert_untrailed(migrated.clone()) {
                added.push(migrated);
            }
        }
        SymbolicDataMigration {
            absorbed,
            surviving,
            moved,
            added,
            created_destinations,
        }
    }

    /// Undo one previously applied subject migration.
    pub(crate) fn undo_migration(&mut self, migration: &SymbolicDataMigration) {
        for edge in migration.added.iter().rev() {
            self.remove_untrailed_entry(edge);
        }
        for &destination in migration.created_destinations.iter().rev() {
            self.remove_empty_bucket(destination);
        }
        for edge in &migration.moved {
            self.insert_untrailed(edge.clone());
        }
    }

    fn remove_untrailed_entry(
        &mut self,
        edge: &SymbolicDataEdge,
    ) -> Option<(SymbolicDataEdge, usize)> {
        let key = (edge.subject, edge.property);
        let bucket = self.by_subject_property.get_mut(&key)?;
        let position = bucket.iter().position(|candidate| {
            candidate.network == edge.network && candidate.variable == edge.variable
        })?;
        let removed = bucket.remove(position);
        Some((removed, position))
    }

    fn insert_untrailed_at(&mut self, edge: SymbolicDataEdge, position: usize) {
        let bucket = self
            .by_subject_property
            .entry((edge.subject, edge.property))
            .or_default();
        if bucket.iter().any(|candidate| {
            candidate.network == edge.network && candidate.variable == edge.variable
        }) {
            return;
        }
        bucket.insert(position.min(bucket.len()), edge);
    }

    fn remove_empty_bucket(&mut self, key: (NodeId, DataPropertyName)) {
        if self
            .by_subject_property
            .get(&key)
            .is_some_and(Vec::is_empty)
        {
            self.by_subject_property.shift_remove(&key);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slotmap::SlotMap;

    fn edge(
        subject: NodeId,
        property: DataPropertyName,
        network: u32,
        variable: u32,
    ) -> SymbolicDataEdge {
        SymbolicDataEdge {
            subject,
            property,
            network: SymbolicNetworkId::from_raw(network),
            variable: DataVarId::from_raw(variable),
            reason: None,
        }
    }

    #[test]
    fn checkpoint_rollback_restores_insert_and_remove() {
        let mut nodes = SlotMap::<NodeId, ()>::with_key();
        let subject = nodes.insert(());
        let property = DataPropertyName::from_raw(0);
        let first = edge(subject, property, 0, 0);
        let second = edge(subject, property, 0, 1);
        let mut index = SymbolicDataEdgeIndex::new();
        assert!(index.insert(first.clone()));
        let mark = index.checkpoint();
        assert!(index.insert(second.clone()));
        assert!(index.remove(&first));
        assert_eq!(index.edges(), vec![second]);
        index.rollback(mark);
        assert_eq!(index.edges(), vec![first]);
    }

    #[test]
    fn migration_deduplicates_and_rolls_back_exactly() {
        let mut nodes = SlotMap::<NodeId, ()>::with_key();
        let absorbed = nodes.insert(());
        let surviving = nodes.insert(());
        let property = DataPropertyName::from_raw(3);
        let absorbed_edge = edge(absorbed, property, 0, 0);
        let surviving_edge = edge(surviving, property, 0, 0);
        let mut index = SymbolicDataEdgeIndex::new();
        assert!(index.insert(absorbed_edge.clone()));
        assert!(index.insert(surviving_edge.clone()));
        let mark = index.checkpoint();
        let migration = index.migrate_subject(absorbed, surviving);
        assert_eq!(migration.moved(), std::slice::from_ref(&absorbed_edge));
        assert!(migration.added().is_empty());
        assert!(index.edges_from(absorbed).is_empty());
        assert_eq!(index.edges_for(surviving, property).count(), 1);
        index.rollback(mark);
        assert_eq!(index.edges(), vec![absorbed_edge, surviving_edge]);
    }

    #[test]
    fn migration_moves_multiple_properties_in_stable_order() {
        let mut nodes = SlotMap::<NodeId, ()>::with_key();
        let absorbed = nodes.insert(());
        let surviving = nodes.insert(());
        let first = edge(absorbed, DataPropertyName::from_raw(1), 0, 0);
        let second = edge(absorbed, DataPropertyName::from_raw(2), 0, 1);
        let mut index = SymbolicDataEdgeIndex::new();
        assert!(index.insert(first.clone()));
        assert!(index.insert(second.clone()));
        let migration = index.migrate_subject(absorbed, surviving);
        assert_eq!(migration.moved(), &[first.clone(), second.clone()]);
        assert_eq!(
            index.edges(),
            vec![
                SymbolicDataEdge {
                    subject: surviving,
                    ..first
                },
                SymbolicDataEdge {
                    subject: surviving,
                    ..second
                },
            ]
        );
    }

    #[test]
    fn independent_networks_with_the_same_variable_do_not_collide() {
        let mut nodes = SlotMap::<NodeId, ()>::with_key();
        let subject = nodes.insert(());
        let property = DataPropertyName::from_raw(4);
        let first = edge(subject, property, 10, 0);
        let second = edge(subject, property, 11, 0);
        let mut index = SymbolicDataEdgeIndex::new();

        assert!(index.insert(first.clone()));
        assert!(index.insert(second.clone()));
        assert!(!index.insert(first.clone()));
        assert_eq!(index.edges_for(subject, property).count(), 2);
        assert!(index.contains(
            subject,
            property,
            SymbolicNetworkId::from_raw(10),
            DataVarId::from_raw(0),
        ));
        assert!(index.contains(
            subject,
            property,
            SymbolicNetworkId::from_raw(11),
            DataVarId::from_raw(0),
        ));
        assert_eq!(
            index.edges_for_network(SymbolicNetworkId::from_raw(10)),
            vec![first.clone()]
        );

        let mark = index.checkpoint();
        assert!(index.remove(&first));
        assert_eq!(index.edges(), vec![second.clone()]);
        index.rollback(mark);
        assert_eq!(index.edges(), vec![first, second]);
    }

    #[test]
    fn migration_preserves_same_raw_variable_from_distinct_networks() {
        let mut nodes = SlotMap::<NodeId, ()>::with_key();
        let absorbed = nodes.insert(());
        let surviving = nodes.insert(());
        let property = DataPropertyName::from_raw(5);
        let first = edge(absorbed, property, 1, 0);
        let second = edge(absorbed, property, 2, 0);
        let mut index = SymbolicDataEdgeIndex::new();
        assert!(index.insert(first.clone()));
        assert!(index.insert(second.clone()));

        let mark = index.checkpoint();
        let migration = index.migrate_subject(absorbed, surviving);
        assert_eq!(migration.added().len(), 2);
        assert_eq!(index.edges_for(surviving, property).count(), 2);
        index.rollback(mark);
        assert_eq!(index.edges(), vec![first, second]);
    }
}
