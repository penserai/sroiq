//! Working ABox: the tableau's mutable view of the ground state.
//!
//! Owns:
//!
//! - **Nodes** — both *blockable* (anonymous, introduced by ∃ / ≥ rules,
//!   eligible for blocking and merging) and *nominal* (named individuals,
//!   persistent, never deleted).
//! - **Forwarding map** — when a merge happens, the absorbed node forwards
//!   to its surviving partner. Lookups chase the chain to find the
//!   canonical representative without destroying state, so backjumps can
//!   undo merges in O(1).
//! - **Edge index** — bidirectional role-edge lookup, **nested** so that
//!   "all outgoing edges of node `n` across roles" is O(degree(n)) instead
//!   of O(|E|). Concept and self labels live in the `GroundIndex`
//!   (chunk 2), not here.
//!
//! ## Edge index shape
//!
//! `forward: FxMap<NodeId, FxMap<Role, FxSet<NodeId>>>` — keyed by source
//! node first, then role. Trade: one extra map indirection per lookup
//! versus O(degree) outgoing scan instead of O(|E|). The PLAN §4.4 shape
//! prioritised role-keyed lookup; we prioritise node-keyed because the
//! ∀-rule's product traversal scans all outgoing edges of a single node
//! per step.
//!
//! ## What's *not* here yet
//!
//! - `GroundIndex` (concept / self / nominal label storage) — chunk 2.
//! - `Trail` for backjumping — chunk 4 (Phase 4). Today's
//!   [`WorkingAbox::forward`] is destructive on the edge index; Phase 4
//!   will redesign for O(1) trail-based undo.
//! - Blocking index — chunk 4 (Phase 4).

use slotmap::SlotMap;
use sroiq_syntax::{FxMap, FxSet, IndividualName, NodeId, Role};

/// A single ABox node.
#[derive(Clone, Debug)]
pub struct Node {
    pub kind: NodeKind,
    /// The TREE parent for rule-created blockable nodes (the node whose
    /// ∃/≥-rule firing minted this one). Blocking's pairwise condition
    /// compares against the tree predecessor; deriving it from incoming
    /// STORED edges is wrong once declared-inverse partner edges are
    /// materialised (children's back-edges make every interior node
    /// look multi-predecessor, so nothing ever blocks — the GALEN
    /// expansion blowup found by the 2026-06 bisection). `None` for
    /// nominals and for test-constructed nodes (blocking then falls
    /// back to the unique-incoming-edge heuristic).
    pub tree_parent: Option<NodeId>,
}

#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum NodeKind {
    Blockable,
    Nominal(IndividualName),
}

impl Node {
    pub fn blockable() -> Self {
        Self {
            kind: NodeKind::Blockable,
            tree_parent: None,
        }
    }

    pub fn blockable_child(parent: NodeId) -> Self {
        Self {
            kind: NodeKind::Blockable,
            tree_parent: Some(parent),
        }
    }

    pub fn nominal(name: IndividualName) -> Self {
        Self {
            kind: NodeKind::Nominal(name),
            tree_parent: None,
        }
    }

    pub fn is_blockable(&self) -> bool {
        matches!(self.kind, NodeKind::Blockable)
    }

    pub fn is_nominal(&self) -> bool {
        matches!(self.kind, NodeKind::Nominal(_))
    }

    pub fn nominal_name(&self) -> Option<IndividualName> {
        match self.kind {
            NodeKind::Nominal(name) => Some(name),
            NodeKind::Blockable => None,
        }
    }
}

/// Bidirectional role-edge index.
///
/// `forward[source][role]` is the set of canonical targets reachable via
/// `role`; `backward[target][role]` is its symmetric reverse. Nesting
/// trades one extra map indirection on lookup for O(degree(n)) iteration
/// of all role-edges incident to `n` — critical for the ∀-rule's product
/// traversal and the merge rewrite.
#[derive(Default, Debug, Clone)]
pub struct EdgeIndex {
    forward: FxMap<NodeId, FxMap<Role, FxSet<NodeId>>>,
    backward: FxMap<NodeId, FxMap<Role, FxSet<NodeId>>>,
}

impl EdgeIndex {
    pub fn new() -> Self {
        Self::default()
    }

    /// Add an edge `from --role--> to`. Idempotent. Returns `true` if
    /// newly inserted.
    pub fn insert(&mut self, from: NodeId, role: Role, to: NodeId) -> bool {
        let inserted_fwd = self
            .forward
            .entry(from)
            .or_default()
            .entry(role)
            .or_default()
            .insert(to);
        let inserted_bwd = self
            .backward
            .entry(to)
            .or_default()
            .entry(role)
            .or_default()
            .insert(from);
        debug_assert_eq!(inserted_fwd, inserted_bwd);
        inserted_fwd
    }

    pub fn remove(&mut self, from: NodeId, role: Role, to: NodeId) -> bool {
        let removed_fwd = self
            .forward
            .get_mut(&from)
            .and_then(|by_role| by_role.get_mut(&role))
            .is_some_and(|set| set.swap_remove(&to));
        let removed_bwd = self
            .backward
            .get_mut(&to)
            .and_then(|by_role| by_role.get_mut(&role))
            .is_some_and(|set| set.swap_remove(&from));
        debug_assert_eq!(removed_fwd, removed_bwd);
        removed_fwd
    }

    /// Targets reachable from `source` via `role`. O(1) lookup +
    /// O(degree) iteration.
    pub fn successors(&self, source: NodeId, role: Role) -> impl Iterator<Item = NodeId> + '_ {
        self.forward
            .get(&source)
            .and_then(|by_role| by_role.get(&role))
            .into_iter()
            .flat_map(|set| set.iter().copied())
    }

    /// Sources that reach `target` via `role`.
    pub fn predecessors(&self, target: NodeId, role: Role) -> impl Iterator<Item = NodeId> + '_ {
        self.backward
            .get(&target)
            .and_then(|by_role| by_role.get(&role))
            .into_iter()
            .flat_map(|set| set.iter().copied())
    }

    /// Every outgoing edge of `source` across all roles. O(degree(source))
    /// — no scan over the full edge population. The ∀-rule's product
    /// traversal lives or dies on this lookup being cheap.
    pub fn outgoing(&self, source: NodeId) -> impl Iterator<Item = (Role, NodeId)> + '_ {
        self.forward.get(&source).into_iter().flat_map(|by_role| {
            by_role
                .iter()
                .flat_map(|(role, targets)| targets.iter().map(move |to| (*role, *to)))
        })
    }

    /// Every incoming edge of `target` across all roles.
    pub fn incoming(&self, target: NodeId) -> impl Iterator<Item = (NodeId, Role)> + '_ {
        self.backward.get(&target).into_iter().flat_map(|by_role| {
            by_role
                .iter()
                .flat_map(|(role, sources)| sources.iter().map(move |from| (*from, *role)))
        })
    }

    pub fn len(&self) -> usize {
        self.forward
            .values()
            .map(|by_role| by_role.values().map(|s| s.len()).sum::<usize>())
            .sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// Tableau's mutable working ABox.
#[derive(Default, Debug, Clone)]
pub struct WorkingAbox {
    nodes: SlotMap<NodeId, Node>,
    forwarding: FxMap<NodeId, NodeId>,
    edges: EdgeIndex,
    individuals: FxMap<IndividualName, NodeId>,
}

impl WorkingAbox {
    pub fn new() -> Self {
        Self::default()
    }

    // -------------------------------------------------------- node creation

    pub fn create_blockable_node(&mut self) -> NodeId {
        self.nodes.insert(Node::blockable())
    }

    /// Rule-created blockable successor: records `parent` as the TREE
    /// predecessor for the blocking condition.
    pub fn create_blockable_child(&mut self, parent: NodeId) -> NodeId {
        let parent = self.canonical(parent);
        self.nodes.insert(Node::blockable_child(parent))
    }

    pub fn create_or_lookup_nominal(&mut self, name: IndividualName) -> NodeId {
        if let Some(existing) = self.node_for_individual(name) {
            return existing;
        }
        let id = self.nodes.insert(Node::nominal(name));
        self.individuals.insert(name, id);
        id
    }

    pub fn node_for_individual(&self, name: IndividualName) -> Option<NodeId> {
        let id = *self.individuals.get(&name)?;
        let canonical = self.canonical(id);
        self.nodes.contains_key(canonical).then_some(canonical)
    }

    /// True if any named individual from the source ontology (`raw < source_individual_count`)
    /// has been materialised in this working ABox.
    pub fn has_source_nominal(&self, source_individual_count: u32) -> bool {
        self.individuals
            .keys()
            .any(|name| name.as_u32() < source_individual_count)
    }

    // -------------------------------------------------------- node lookups

    pub fn get(&self, id: NodeId) -> Option<&Node> {
        self.nodes.get(self.canonical(id))
    }

    pub fn nodes(&self) -> impl Iterator<Item = (NodeId, &Node)> + '_ {
        self.nodes
            .iter()
            .filter(move |(id, _)| !self.is_forwarded(*id))
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len() - self.forwarding.len()
    }

    pub fn raw_node_count(&self) -> usize {
        self.nodes.len()
    }

    // ----------------------------------------------------------- forwarding

    pub fn is_forwarded(&self, id: NodeId) -> bool {
        self.forwarding.contains_key(&id)
    }

    pub fn canonical(&self, id: NodeId) -> NodeId {
        let mut current = id;
        while let Some(&next) = self.forwarding.get(&current) {
            current = next;
        }
        current
    }

    /// Low-level merge primitive: redirect `absorbed` to `surviving` and
    /// rewrite incident edges in [`EdgeIndex`].
    ///
    /// # Soundness note
    ///
    /// This **does not migrate concept / self / nominal labels** — those
    /// live in [`GroundIndex`](crate::ground::GroundIndex), which
    /// `WorkingAbox` doesn't know about. Callers should use
    /// [`Tableau::merge`](crate::engine::Tableau::merge) instead, which
    /// orchestrates the full migration. Calling `forward` directly is
    /// only safe when no labels exist on `absorbed`.
    ///
    /// Phase 4 will redesign this around a non-destructive trail to
    /// support O(1) backjump.
    ///
    /// # Panics
    ///
    /// Panics if `absorbed == surviving`.
    pub fn forward(&mut self, absorbed: NodeId, surviving: NodeId) -> Option<NodeId> {
        assert_ne!(absorbed, surviving, "cannot forward a node onto itself");
        let prev = self.forwarding.insert(absorbed, surviving);
        self.rewrite_edges(absorbed, surviving);
        prev
    }

    fn rewrite_edges(&mut self, absorbed: NodeId, surviving: NodeId) {
        // Snapshot outgoing edges (now O(degree(absorbed)) thanks to the
        // nested EdgeIndex) before mutation.
        let outgoing: Vec<(Role, NodeId)> = self.edges.outgoing(absorbed).collect();
        for (role, to) in outgoing {
            self.edges.remove(absorbed, role, to);
            let canon_to = self.canonical(to);
            self.edges.insert(surviving, role, canon_to);
        }

        let incoming: Vec<(NodeId, Role)> = self.edges.incoming(absorbed).collect();
        for (from, role) in incoming {
            self.edges.remove(from, role, absorbed);
            let canon_from = self.canonical(from);
            self.edges.insert(canon_from, role, surviving);
        }
    }

    // ----------------------------------------------------------------- edges

    pub fn add_edge(&mut self, from: NodeId, role: Role, to: NodeId) -> bool {
        let cf = self.canonical(from);
        let ct = self.canonical(to);
        self.edges.insert(cf, role, ct)
    }

    pub fn remove_edge(&mut self, from: NodeId, role: Role, to: NodeId) -> bool {
        let cf = self.canonical(from);
        let ct = self.canonical(to);
        self.edges.remove(cf, role, ct)
    }

    /// Targets reachable from `from` via `role`.
    ///
    /// **Universal role lazy materialisation (Phase 4 chunk 7):** for
    /// `Role::Top` the result is every canonical node in the ABox
    /// (including `from` itself). No edges are stored — `Role::Top`
    /// holds vacuously across all pairs by definition, and
    /// materialising O(n²) edges would defeat the lazy strategy.
    pub fn successors(&self, from: NodeId, role: Role) -> Box<dyn Iterator<Item = NodeId> + '_> {
        if matches!(role, Role::Top) {
            return Box::new(self.canonical_node_ids());
        }
        let cf = self.canonical(from);
        Box::new(self.edges.successors(cf, role))
    }

    pub fn predecessors(&self, to: NodeId, role: Role) -> Box<dyn Iterator<Item = NodeId> + '_> {
        if matches!(role, Role::Top) {
            return Box::new(self.canonical_node_ids());
        }
        let ct = self.canonical(to);
        Box::new(self.edges.predecessors(ct, role))
    }

    /// All canonical node IDs in the ABox (skipping forwarded slots).
    /// Used by the universal-role lookup path.
    pub fn canonical_node_ids(&self) -> impl Iterator<Item = NodeId> + '_ {
        self.nodes
            .iter()
            .map(|(id, _)| id)
            .filter(|id| !self.is_forwarded(*id))
    }

    /// All outgoing role-edges of `from` across every role. O(degree(from)).
    pub fn outgoing(&self, from: NodeId) -> impl Iterator<Item = (Role, NodeId)> + '_ {
        let cf = self.canonical(from);
        self.edges.outgoing(cf)
    }

    /// All incoming role-edges of `to` across every role. O(degree(to)).
    pub fn incoming(&self, to: NodeId) -> impl Iterator<Item = (NodeId, Role)> + '_ {
        let ct = self.canonical(to);
        self.edges.incoming(ct)
    }

    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    pub fn edges(&self) -> &EdgeIndex {
        &self.edges
    }

    // -------------------------------------------------- trail-managed ops

    /// Trail-managed counterparts of the destructive mutators. These
    /// bypass the public API's higher-level checks; the [`Trail`](crate::trail::Trail)
    /// recorded by `Tableau` is the only thing keeping consistency
    /// across backjumps.
    ///
    /// External callers should prefer
    /// [`Tableau`](crate::engine::Tableau)'s wrappers, which push trail
    /// entries automatically. These exist for the backjump path.
    pub fn remove_node_unchecked(&mut self, node: NodeId) {
        if let Some(removed) = self.nodes.remove(node)
            && let Some(name) = removed.nominal_name()
        {
            // NI names persist across backjumps, but their branch-local node
            // allocations do not. A later lookup must allocate a live root,
            // never merge a blockable candidate into a removed slot.
            self.individuals.swap_remove(&name);
        }
    }

    pub fn set_forwarding_unchecked(&mut self, absorbed: NodeId, surviving: NodeId) {
        self.forwarding.insert(absorbed, surviving);
    }

    pub fn clear_forwarding_unchecked(&mut self, absorbed: NodeId) {
        self.forwarding.swap_remove(&absorbed);
    }

    pub fn add_edge_unchecked(&mut self, from: NodeId, role: Role, to: NodeId) -> bool {
        self.edges.insert(from, role, to)
    }

    pub fn remove_edge_unchecked(&mut self, from: NodeId, role: Role, to: NodeId) -> bool {
        self.edges.remove(from, role, to)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{IndividualName, RoleName};

    fn role(id: u32) -> Role {
        Role::Atomic(RoleName::from_raw(id))
    }
    fn ind(id: u32) -> IndividualName {
        IndividualName::from_raw(id)
    }

    #[test]
    fn fresh_abox_is_empty() {
        let abox = WorkingAbox::new();
        assert_eq!(abox.node_count(), 0);
        assert_eq!(abox.edge_count(), 0);
    }

    #[test]
    fn create_blockable_and_nominal_nodes() {
        let mut abox = WorkingAbox::new();
        let a = abox.create_blockable_node();
        let alice = abox.create_or_lookup_nominal(ind(0));
        assert_eq!(abox.node_count(), 2);
        assert!(abox.get(a).unwrap().is_blockable());
        assert!(abox.get(alice).unwrap().is_nominal());
        assert_eq!(abox.get(alice).unwrap().nominal_name(), Some(ind(0)));
    }

    #[test]
    fn create_nominal_is_idempotent() {
        let mut abox = WorkingAbox::new();
        let alice1 = abox.create_or_lookup_nominal(ind(0));
        let alice2 = abox.create_or_lookup_nominal(ind(0));
        assert_eq!(alice1, alice2);
        assert_eq!(abox.node_count(), 1);
    }

    #[test]
    fn add_and_remove_edges() {
        let mut abox = WorkingAbox::new();
        let a = abox.create_blockable_node();
        let b = abox.create_blockable_node();
        let r = role(0);

        assert!(abox.add_edge(a, r, b));
        assert!(!abox.add_edge(a, r, b));
        assert_eq!(abox.edge_count(), 1);

        let succ: Vec<NodeId> = abox.successors(a, r).collect();
        assert_eq!(succ, vec![b]);
        let pred: Vec<NodeId> = abox.predecessors(b, r).collect();
        assert_eq!(pred, vec![a]);

        assert!(abox.remove_edge(a, r, b));
        assert_eq!(abox.edge_count(), 0);
        assert!(!abox.remove_edge(a, r, b));
    }

    #[test]
    fn forwarding_makes_canonical_lookup_chase_chain() {
        let mut abox = WorkingAbox::new();
        let a = abox.create_blockable_node();
        let b = abox.create_blockable_node();
        let c = abox.create_blockable_node();

        abox.forward(a, b);
        abox.forward(b, c);

        assert_eq!(abox.canonical(a), c);
        assert_eq!(abox.canonical(b), c);
        assert_eq!(abox.canonical(c), c);
        assert!(abox.is_forwarded(a));
        assert!(abox.is_forwarded(b));
        assert!(!abox.is_forwarded(c));
    }

    #[test]
    fn merge_rewrites_edges_to_survivor() {
        let mut abox = WorkingAbox::new();
        let alice = abox.create_or_lookup_nominal(ind(0));
        let bob = abox.create_or_lookup_nominal(ind(1));
        let carol = abox.create_or_lookup_nominal(ind(2));
        let r = role(0);

        abox.add_edge(alice, r, bob);
        abox.add_edge(carol, r, alice);
        assert_eq!(abox.edge_count(), 2);

        abox.forward(alice, bob);

        let bob_succ: Vec<NodeId> = abox.successors(bob, r).collect();
        assert_eq!(bob_succ, vec![bob]);

        let carol_succ: Vec<NodeId> = abox.successors(carol, r).collect();
        assert_eq!(carol_succ, vec![bob]);
    }

    #[test]
    fn merge_keeps_blockable_node_count_consistent() {
        let mut abox = WorkingAbox::new();
        let a = abox.create_blockable_node();
        let b = abox.create_blockable_node();
        let c = abox.create_blockable_node();
        assert_eq!(abox.node_count(), 3);

        abox.forward(a, b);
        assert_eq!(abox.node_count(), 2);
        assert_eq!(abox.raw_node_count(), 3);

        abox.forward(c, b);
        assert_eq!(abox.node_count(), 1);
        assert_eq!(abox.raw_node_count(), 3);
    }

    #[test]
    fn nominal_lookup_after_forward_returns_canonical() {
        let mut abox = WorkingAbox::new();
        let alice = abox.create_or_lookup_nominal(ind(0));
        let bob = abox.create_or_lookup_nominal(ind(1));
        abox.forward(alice, bob);
        assert_eq!(abox.node_for_individual(ind(0)), Some(bob));
    }

    #[test]
    fn removed_nominal_can_be_recreated_after_backjump() {
        let mut abox = WorkingAbox::new();
        let original = abox.create_or_lookup_nominal(ind(0));
        abox.remove_node_unchecked(original);
        assert_eq!(abox.node_for_individual(ind(0)), None);
        let replacement = abox.create_or_lookup_nominal(ind(0));
        assert_ne!(replacement, original);
        assert!(abox.get(replacement).unwrap().is_nominal());
        assert_eq!(abox.node_for_individual(ind(0)), Some(replacement));
    }

    #[test]
    fn add_edge_canonicalizes_endpoints() {
        let mut abox = WorkingAbox::new();
        let a = abox.create_blockable_node();
        let b = abox.create_blockable_node();
        let c = abox.create_blockable_node();
        abox.forward(a, b);
        abox.add_edge(a, role(0), c);
        let bc_succ: Vec<NodeId> = abox.successors(b, role(0)).collect();
        assert_eq!(bc_succ, vec![c]);
    }

    #[test]
    fn predecessors_includes_after_merge() {
        let mut abox = WorkingAbox::new();
        let a = abox.create_blockable_node();
        let b = abox.create_blockable_node();
        let c = abox.create_blockable_node();
        let r = role(0);
        abox.add_edge(a, r, c);
        abox.add_edge(b, r, c);
        abox.forward(a, b);
        let preds: Vec<NodeId> = abox.predecessors(c, r).collect();
        assert_eq!(preds, vec![b]);
    }

    #[test]
    fn forward_panics_on_self_merge() {
        use std::panic::{AssertUnwindSafe, catch_unwind};
        let mut abox = WorkingAbox::new();
        let a = abox.create_blockable_node();
        let result = catch_unwind(AssertUnwindSafe(|| {
            abox.forward(a, a);
        }));
        assert!(result.is_err(), "self-forward should panic");
    }

    #[test]
    fn determinism_of_node_iteration() {
        let mut a1 = WorkingAbox::new();
        let mut a2 = WorkingAbox::new();
        for i in 0..5 {
            a1.create_or_lookup_nominal(ind(i));
            a2.create_or_lookup_nominal(ind(i));
        }
        let n1: Vec<IndividualName> = a1.nodes().filter_map(|(_, n)| n.nominal_name()).collect();
        let n2: Vec<IndividualName> = a2.nodes().filter_map(|(_, n)| n.nominal_name()).collect();
        assert_eq!(n1, n2);
        assert_eq!(n1, (0..5).map(ind).collect::<Vec<_>>());
    }

    #[test]
    fn edge_index_remains_consistent_under_compound_forwarding() {
        let mut abox = WorkingAbox::new();
        let a = abox.create_blockable_node();
        let b = abox.create_blockable_node();
        let c = abox.create_blockable_node();
        let x = abox.create_blockable_node();
        let r = role(0);
        abox.add_edge(x, r, a);

        abox.forward(a, b);
        abox.forward(b, c);

        let succ: Vec<NodeId> = abox.successors(x, r).collect();
        assert_eq!(succ, vec![c]);
    }

    #[test]
    fn outgoing_iterates_all_roles_for_a_node() {
        let mut abox = WorkingAbox::new();
        let alice = abox.create_blockable_node();
        let bob = abox.create_blockable_node();
        let carol = abox.create_blockable_node();
        let r0 = role(0);
        let r1 = role(1);

        abox.add_edge(alice, r0, bob);
        abox.add_edge(alice, r1, carol);
        abox.add_edge(bob, r0, carol); // unrelated

        let mut outgoing: Vec<(Role, NodeId)> = abox.outgoing(alice).collect();
        outgoing.sort_by_key(|(r, n)| (r.name().map(|x| x.as_u32()).unwrap_or(0), *n));
        assert_eq!(outgoing.len(), 2);
        assert!(outgoing.contains(&(r0, bob)));
        assert!(outgoing.contains(&(r1, carol)));
    }
}
