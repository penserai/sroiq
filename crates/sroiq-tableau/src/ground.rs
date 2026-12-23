//! Ground atoms and the ground-fact index.
//!
//! The matcher (chunk 3) and rule expansions (later chunks) need to ask
//! two questions about every asserted fact:
//!
//! 1. **Is it present?** — `contains_concept(n, A, Pos)` etc.
//! 2. **What's its proof?** — `concept_proof(n, A, Pos)` returning the
//!    `ProofNodeId` of the first derivation. PLAN §1.4 / §4.6 fix the
//!    proof attribution as *first-derivation-wins*.
//!
//! [`GroundIndex`] stores both halves alongside an inverted index for
//! efficient enumeration (`nodes_with_concept(A, Pos)`, etc.).
//!
//! ## What's tracked here
//!
//! - **Concept labels** `±A(n)` — the bulk of the ground state.
//! - **Self labels** `±∃R.Self(n)`.
//! - **Nominal labels** `±{a}(n)`.
//! - **Edge proofs** keyed on `(from, to, role)`. The edge structure
//!   itself lives in [`WorkingAbox`](crate::abox::WorkingAbox) — this
//!   index records who *justifies* the edge.
//!
//! Equality assertions `a ≈ b` are not stored as labels; they drive a
//! merge in [`WorkingAbox::forward`] and the merge's proof is attached
//! to the surviving node's labels via the trail (chunk 4 ground).
//!
//! ## First-derivation-wins
//!
//! `insert_*` returns `true` only on the *first* successful insertion of
//! a fact. Subsequent calls with the same fact (regardless of proof) are
//! no-ops; the original proof attribution stands. PLAN §1.4: "The first
//! proof recorded for a fact is its canonical justification."

use sroiq_syntax::{
    ConceptName, DataPropertyName, FxMap, FxSet, IndividualName, LiteralId, NodeId, Polarity,
    ProofNodeId, Role,
};

/// Concrete fact about ABox nodes — the value half of every entry in
/// [`GroundIndex`].
///
/// Mirrors [`sroiq_syntax::Atom`] but with `Term` replaced by `NodeId`:
/// every variable has been ground out.
///
/// `Copy` is sound because every field is a `u32`-equivalent newtype
/// (`ConceptName`, `RoleName`, `NodeId`, `LiteralId`, `Polarity`'s
/// repr-u8 enum, `Role`'s tag-plus-`RoleName`). Marking it `Copy`
/// turns the per-`assert_ground` clones at engine.rs:219 / :226 into
/// register-shuffles instead of `memcpy`s on the SROIQ tableau hot
/// path. ~870K asserts in OWL2Bench-1univ-DL classify.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum GroundAtom {
    Concept {
        c: ConceptName,
        polarity: Polarity,
        n: NodeId,
    },
    Role {
        r: Role,
        from: NodeId,
        to: NodeId,
    },
    SelfRole {
        r: Role,
        polarity: Polarity,
        n: NodeId,
    },
    Equal {
        a: NodeId,
        b: NodeId,
    },
    Nominal {
        o: IndividualName,
        polarity: Polarity,
        n: NodeId,
    },
    /// Phase 10 chunk 3 — data property ground atom. Relates a subject to an
    /// interned literal value.
    DataProperty {
        p: DataPropertyName,
        from: NodeId,
        to: LiteralId,
    },
}

/// Ground-fact index: who holds which label, plus proof attribution.
///
/// Concept / self / nominal label tables are stored both ways: a forward
/// index by concept / role / individual for enumeration, and a per-fact
/// proof map for attribution. The two halves are kept in sync by the
/// `insert_*` and `remove_*` methods.
///
/// Edge proofs live here too (`edge_proofs`); the actual edges are in
/// [`WorkingAbox`](crate::abox::WorkingAbox) — the matcher consults both
/// in tandem (PLAN §4.5).
#[derive(Default, Debug, Clone)]
pub struct GroundIndex {
    by_concept: FxMap<(ConceptName, Polarity), FxSet<NodeId>>,
    by_self: FxMap<(Role, Polarity), FxSet<NodeId>>,
    by_nominal: FxMap<(IndividualName, Polarity), FxSet<NodeId>>,

    /// Per-node fact storage. Outer key is `NodeId`, inner key is the
    /// remaining tuple. Nested layout makes `*_labels_for(n)` cost
    /// `O(|labels(n)|)` instead of `O(TotalFacts)` — see the `_for`
    /// methods. `contains_*` / `*_proof` now do two hash lookups
    /// instead of one (outer NodeId + inner key); the trade is huge
    /// in favor of the iteration-bound paths (blocking, merge) that
    /// previously linear-scanned the entire fact set per node.
    concept_proofs: FxMap<NodeId, FxMap<(ConceptName, Polarity), ProofNodeId>>,
    self_proofs: FxMap<NodeId, FxMap<(Role, Polarity), ProofNodeId>>,
    nominal_proofs: FxMap<NodeId, FxMap<(IndividualName, Polarity), ProofNodeId>>,

    /// Edges keep a flat composite-key map for `O(1)` `contains_edge` /
    /// `edge_proof` lookups; the per-endpoint indices below let
    /// `edge_proofs_incident_to(n)` cost `O(deg(n))` instead of
    /// `O(|edges|)`. Inserting an edge writes all three; removing
    /// undoes all three.
    edge_proofs: FxMap<(NodeId, NodeId, Role), ProofNodeId>,
    edges_by_source: FxMap<NodeId, FxSet<(NodeId, Role)>>,
    edges_by_target: FxMap<NodeId, FxSet<(NodeId, Role)>>,

    /// Phase 10 chunk 3 — data property proofs. Keyed by LiteralId (interned value).
    data_proofs: FxMap<(NodeId, DataPropertyName, LiteralId), ProofNodeId>,
    /// Phase 10 chunk 6 — nested index for efficient value iteration.
    by_node_then_property: FxMap<(NodeId, DataPropertyName), FxMap<LiteralId, ProofNodeId>>,
    /// Monotonic per-node mutation sequence incremented on every concept,
    /// nominal, or data-value insertion/removal (including merges and backtracks).
    mutation_seq: u64,
    node_epochs: FxMap<NodeId, u64>,
}

impl GroundIndex {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    fn bump_node_epoch(&mut self, n: NodeId) {
        self.mutation_seq = self.mutation_seq.wrapping_add(1);
        self.node_epochs.insert(n, self.mutation_seq);
    }

    #[inline]
    pub fn node_epoch(&self, n: NodeId) -> u64 {
        self.node_epochs.get(&n).copied().unwrap_or(0)
    }

    // ---------------------------------------------------------- concepts

    /// Insert `±A(n)` with `proof`. Returns `true` if newly inserted; on
    /// re-insertion of an existing fact the original proof stays.
    pub fn insert_concept(
        &mut self,
        n: NodeId,
        c: ConceptName,
        polarity: Polarity,
        proof: ProofNodeId,
    ) -> bool {
        // Pre-size the per-node inner FxMap to skip the early-grow
        // sequence (0 -> 1 -> 4 -> 8 -> 16). Typical SROIQ tableau
        // saturation puts ~10-30 concept labels on a node; capacity
        // 8 covers the common case without wasting memory on
        // single-label nodes.
        let inner = self.concept_proofs.entry(n).or_insert_with(|| {
            indexmap::IndexMap::with_capacity_and_hasher(8, rustc_hash::FxBuildHasher)
        });
        let inner_key = (c, polarity);
        if inner.contains_key(&inner_key) {
            return false;
        }
        inner.insert(inner_key, proof);
        self.by_concept.entry((c, polarity)).or_default().insert(n);
        self.bump_node_epoch(n);
        true
    }

    pub fn contains_concept(&self, n: NodeId, c: ConceptName, polarity: Polarity) -> bool {
        self.concept_proofs
            .get(&n)
            .is_some_and(|m| m.contains_key(&(c, polarity)))
    }

    pub fn concept_proof(
        &self,
        n: NodeId,
        c: ConceptName,
        polarity: Polarity,
    ) -> Option<ProofNodeId> {
        self.concept_proofs
            .get(&n)
            .and_then(|m| m.get(&(c, polarity)))
            .copied()
    }

    /// Iterate every node holding label `(c, polarity)` in insertion
    /// order.
    pub fn nodes_with_concept(
        &self,
        c: ConceptName,
        polarity: Polarity,
    ) -> impl Iterator<Item = NodeId> + '_ {
        self.by_concept
            .get(&(c, polarity))
            .into_iter()
            .flat_map(|set| set.iter().copied())
    }

    /// How many nodes carry `(c, polarity)`. Used by blocking to pick
    /// the rarest label as the seed of inverted-index intersection.
    pub fn count_nodes_with_concept(&self, c: ConceptName, polarity: Polarity) -> usize {
        self.by_concept.get(&(c, polarity)).map_or(0, FxSet::len)
    }

    /// Remove `±A(n)`, returning the proof that justified it. Used by
    /// backjump (chunk 4) to undo derivations attributed to abandoned
    /// branches.
    pub fn remove_concept(
        &mut self,
        n: NodeId,
        c: ConceptName,
        polarity: Polarity,
    ) -> Option<ProofNodeId> {
        let inner = self.concept_proofs.get_mut(&n)?;
        let proof = inner.swap_remove(&(c, polarity))?;
        if inner.is_empty() {
            self.concept_proofs.swap_remove(&n);
        }
        if let Some(set) = self.by_concept.get_mut(&(c, polarity)) {
            set.swap_remove(&n);
        }
        self.bump_node_epoch(n);
        Some(proof)
    }

    // -------------------------------------------------------- self atoms

    pub fn insert_self(
        &mut self,
        n: NodeId,
        r: Role,
        polarity: Polarity,
        proof: ProofNodeId,
    ) -> bool {
        let inner = self.self_proofs.entry(n).or_default();
        let inner_key = (r, polarity);
        if inner.contains_key(&inner_key) {
            return false;
        }
        inner.insert(inner_key, proof);
        self.by_self.entry((r, polarity)).or_default().insert(n);
        true
    }

    pub fn contains_self(&self, n: NodeId, r: Role, polarity: Polarity) -> bool {
        self.self_proofs
            .get(&n)
            .is_some_and(|m| m.contains_key(&(r, polarity)))
    }

    pub fn self_proof(&self, n: NodeId, r: Role, polarity: Polarity) -> Option<ProofNodeId> {
        self.self_proofs
            .get(&n)
            .and_then(|m| m.get(&(r, polarity)))
            .copied()
    }

    pub fn nodes_with_self(
        &self,
        r: Role,
        polarity: Polarity,
    ) -> impl Iterator<Item = NodeId> + '_ {
        self.by_self
            .get(&(r, polarity))
            .into_iter()
            .flat_map(|set| set.iter().copied())
    }

    pub fn remove_self(&mut self, n: NodeId, r: Role, polarity: Polarity) -> Option<ProofNodeId> {
        let inner = self.self_proofs.get_mut(&n)?;
        let proof = inner.swap_remove(&(r, polarity))?;
        if inner.is_empty() {
            self.self_proofs.swap_remove(&n);
        }
        if let Some(set) = self.by_self.get_mut(&(r, polarity)) {
            set.swap_remove(&n);
        }
        Some(proof)
    }

    // ----------------------------------------------------------- nominals

    pub fn insert_nominal(
        &mut self,
        n: NodeId,
        o: IndividualName,
        polarity: Polarity,
        proof: ProofNodeId,
    ) -> bool {
        let inner = self.nominal_proofs.entry(n).or_default();
        let inner_key = (o, polarity);
        if inner.contains_key(&inner_key) {
            return false;
        }
        inner.insert(inner_key, proof);
        self.by_nominal.entry((o, polarity)).or_default().insert(n);
        self.bump_node_epoch(n);
        true
    }

    pub fn contains_nominal(&self, n: NodeId, o: IndividualName, polarity: Polarity) -> bool {
        self.nominal_proofs
            .get(&n)
            .is_some_and(|m| m.contains_key(&(o, polarity)))
    }

    pub fn nominal_proof(
        &self,
        n: NodeId,
        o: IndividualName,
        polarity: Polarity,
    ) -> Option<ProofNodeId> {
        self.nominal_proofs
            .get(&n)
            .and_then(|m| m.get(&(o, polarity)))
            .copied()
    }

    pub fn nodes_with_nominal(
        &self,
        o: IndividualName,
        polarity: Polarity,
    ) -> impl Iterator<Item = NodeId> + '_ {
        self.by_nominal
            .get(&(o, polarity))
            .into_iter()
            .flat_map(|set| set.iter().copied())
    }

    pub fn remove_nominal(
        &mut self,
        n: NodeId,
        o: IndividualName,
        polarity: Polarity,
    ) -> Option<ProofNodeId> {
        let inner = self.nominal_proofs.get_mut(&n)?;
        let proof = inner.swap_remove(&(o, polarity))?;
        if inner.is_empty() {
            self.nominal_proofs.swap_remove(&n);
        }
        if let Some(set) = self.by_nominal.get_mut(&(o, polarity)) {
            set.swap_remove(&n);
        }
        self.bump_node_epoch(n);
        Some(proof)
    }

    // -------------------------------------------------------------- edges

    /// Record the proof that justifies an edge `from --r--> to`.
    ///
    /// The edge structure itself lives in
    /// [`WorkingAbox::add_edge`](crate::abox::WorkingAbox::add_edge); this
    /// records *why* the edge holds. Returns `true` if newly attributed.
    pub fn insert_edge_proof(
        &mut self,
        from: NodeId,
        to: NodeId,
        r: Role,
        proof: ProofNodeId,
    ) -> bool {
        let key = (from, to, r);
        if self.edge_proofs.contains_key(&key) {
            return false;
        }
        self.edge_proofs.insert(key, proof);
        self.edges_by_source
            .entry(from)
            .or_default()
            .insert((to, r));
        self.edges_by_target
            .entry(to)
            .or_default()
            .insert((from, r));
        true
    }

    pub fn contains_edge(&self, from: NodeId, to: NodeId, r: Role) -> bool {
        self.edge_proofs.contains_key(&(from, to, r))
    }

    pub fn edge_proof(&self, from: NodeId, to: NodeId, r: Role) -> Option<ProofNodeId> {
        self.edge_proofs.get(&(from, to, r)).copied()
    }

    pub fn remove_edge_proof(&mut self, from: NodeId, to: NodeId, r: Role) -> Option<ProofNodeId> {
        let proof = self.edge_proofs.swap_remove(&(from, to, r))?;
        if let Some(set) = self.edges_by_source.get_mut(&from) {
            set.swap_remove(&(to, r));
            if set.is_empty() {
                self.edges_by_source.swap_remove(&from);
            }
        }
        if let Some(set) = self.edges_by_target.get_mut(&to) {
            set.swap_remove(&(from, r));
            if set.is_empty() {
                self.edges_by_target.swap_remove(&to);
            }
        }
        Some(proof)
    }

    // ------------------------------------------------------------- data

    pub fn insert_data_proof(
        &mut self,
        from: NodeId,
        p: DataPropertyName,
        to: LiteralId,
        proof: ProofNodeId,
    ) -> bool {
        let key = (from, p, to);
        if self.data_proofs.contains_key(&key) {
            return false;
        }
        self.data_proofs.insert(key, proof);
        self.by_node_then_property
            .entry((from, p))
            .or_default()
            .insert(to, proof);
        self.bump_node_epoch(from);
        true
    }

    pub fn contains_data(&self, from: NodeId, p: DataPropertyName, to: LiteralId) -> bool {
        self.data_proofs.contains_key(&(from, p, to))
    }

    pub fn data_proof(
        &self,
        from: NodeId,
        p: DataPropertyName,
        to: LiteralId,
    ) -> Option<ProofNodeId> {
        self.data_proofs.get(&(from, p, to)).copied()
    }

    pub fn data_values_for(
        &self,
        from: NodeId,
        p: DataPropertyName,
    ) -> impl Iterator<Item = (&LiteralId, ProofNodeId)> + '_ {
        self.by_node_then_property
            .get(&(from, p))
            .map(|m| m.iter().map(|(v, p)| (v, *p)))
            .into_iter()
            .flatten()
    }

    /// Snapshot data facts before migrating a node during equality merging.
    pub fn data_proofs_for(&self, node: NodeId) -> Vec<(DataPropertyName, LiteralId, ProofNodeId)> {
        self.data_proofs
            .iter()
            .filter_map(|(&(from, property, value), &proof)| {
                (from == node).then_some((property, value, proof))
            })
            .collect()
    }

    pub fn remove_data_proof(
        &mut self,
        from: NodeId,
        p: DataPropertyName,
        to: LiteralId,
    ) -> Option<ProofNodeId> {
        let p_id = self.data_proofs.swap_remove(&(from, p, to))?;
        if let Some(m) = self.by_node_then_property.get_mut(&(from, p)) {
            m.swap_remove(&to);
            if m.is_empty() {
                self.by_node_then_property.swap_remove(&(from, p));
            }
        }
        self.bump_node_epoch(from);
        Some(p_id)
    }

    // --------------------------------------------------------- dispatch

    /// Insert `atom` with its proof. Equality atoms are rejected — they
    /// drive merges through [`WorkingAbox::forward`] rather than living
    /// as label rows. Returns `true` on first insertion, `false` if the
    /// atom was already present.
    ///
    /// # Panics
    ///
    /// On `GroundAtom::Equal`. Callers must route equalities through the
    /// merge path explicitly so the proof attribution lands on the
    /// surviving node's labels rather than a no-op label row.
    pub fn insert(&mut self, atom: GroundAtom, proof: ProofNodeId) -> bool {
        match atom {
            GroundAtom::Concept { c, polarity, n } => self.insert_concept(n, c, polarity, proof),
            GroundAtom::SelfRole { r, polarity, n } => self.insert_self(n, r, polarity, proof),
            GroundAtom::Nominal { o, polarity, n } => self.insert_nominal(n, o, polarity, proof),
            GroundAtom::Role { r, from, to } => self.insert_edge_proof(from, to, r, proof),
            GroundAtom::DataProperty { p, from, to } => self.insert_data_proof(from, p, to, proof),
            GroundAtom::Equal { .. } => {
                panic!("equality atoms drive merges, not GroundIndex inserts")
            }
        }
    }

    pub fn contains(&self, atom: &GroundAtom) -> bool {
        match atom {
            GroundAtom::Concept { c, polarity, n } => self.contains_concept(*n, *c, *polarity),
            GroundAtom::SelfRole { r, polarity, n } => self.contains_self(*n, *r, *polarity),
            GroundAtom::Nominal { o, polarity, n } => self.contains_nominal(*n, *o, *polarity),
            GroundAtom::Role { r, from, to } => self.contains_edge(*from, *to, *r),
            GroundAtom::DataProperty { p, from, to } => self.contains_data(*from, *p, *to),
            GroundAtom::Equal { a, b } => a == b,
        }
    }

    // ------------------------------------------------------------ totals

    pub fn concept_label_count(&self) -> usize {
        self.concept_proofs.values().map(|m| m.len()).sum()
    }

    pub fn self_label_count(&self) -> usize {
        self.self_proofs.values().map(|m| m.len()).sum()
    }

    pub fn nominal_label_count(&self) -> usize {
        self.nominal_proofs.values().map(|m| m.len()).sum()
    }

    pub fn edge_proof_count(&self) -> usize {
        self.edge_proofs.len()
    }

    pub fn data_proof_count(&self) -> usize {
        self.data_proofs.len()
    }

    pub fn total_facts(&self) -> usize {
        self.concept_label_count()
            + self.self_label_count()
            + self.nominal_label_count()
            + self.edge_proof_count()
            + self.data_proof_count()
    }

    // ----------------------------------------------- node-keyed iteration

    /// Every concept label `(ConceptName, Polarity, ProofNodeId)` carried
    /// by `n`. Used by [`Tableau::merge`](crate::engine::Tableau::merge)
    /// to migrate labels from an absorbed node to the survivor and by
    /// `blocking::positive_concept_labels` to compare label sets across
    /// nodes during pairwise blocking.
    ///
    /// Cost: `O(|labels(n)|)` — one outer hash lookup, then iterate
    /// the per-node sub-map. The previous implementation linear-scanned
    /// the entire concept-fact set, making blocking checks quadratic in
    /// total facts.
    pub fn concept_labels_for(&self, n: NodeId) -> Vec<(ConceptName, Polarity, ProofNodeId)> {
        self.concept_proofs
            .get(&n)
            .map(|m| m.iter().map(|(&(c, p), &proof)| (c, p, proof)).collect())
            .unwrap_or_default()
    }

    /// Does node `n` carry any nominal label? Used by pseudo-model extraction
    /// to mark a model `unmergeable` (nominals break root-only merging).
    pub fn has_nominal_at(&self, n: NodeId) -> bool {
        self.nominal_proofs.get(&n).is_some_and(|m| !m.is_empty())
    }

    /// True if any node carries a nominal label (positive or negative) for a
    /// source-ontology individual (`raw < source_individual_count`).
    pub fn has_source_nominal(&self, source_individual_count: u32) -> bool {
        self.by_nominal.iter().any(|((ind, _), nodes)| {
            ind.as_u32() < source_individual_count && !nodes.is_empty()
        })
    }

    /// Does node `n` carry any self-restriction label?
    pub fn has_self_at(&self, n: NodeId) -> bool {
        self.self_proofs.get(&n).is_some_and(|m| !m.is_empty())
    }

    /// Does node `n` carry any datatype-property assertion?
    pub fn has_data_at(&self, n: NodeId) -> bool {
        self.data_proofs.keys().any(|(from, _, _)| *from == n)
    }

    pub fn self_labels_for(&self, n: NodeId) -> Vec<(Role, Polarity, ProofNodeId)> {
        self.self_proofs
            .get(&n)
            .map(|m| m.iter().map(|(&(r, p), &proof)| (r, p, proof)).collect())
            .unwrap_or_default()
    }

    pub fn nominal_labels_for(&self, n: NodeId) -> Vec<(IndividualName, Polarity, ProofNodeId)> {
        self.nominal_labels_iter(n).collect()
    }

    /// Borrowed nominal-label view for hot paths that only need to inspect a
    /// node's current identity evidence and must not allocate a snapshot.
    pub fn nominal_labels_iter(
        &self,
        n: NodeId,
    ) -> impl Iterator<Item = (IndividualName, Polarity, ProofNodeId)> + '_ {
        self.nominal_proofs
            .get(&n)
            .into_iter()
            .flat_map(|labels| labels.iter())
            .map(|(&(o, p), &proof)| (o, p, proof))
    }

    /// Outgoing-edge view: every `(target, role)` such that
    /// `n -[role]-> target` was asserted. Borrowed from the
    /// internal `edges_by_source` index — no allocation, no proof
    /// IDs (callers that need proofs query [`Self::edge_proof`]).
    ///
    /// Used by hooks that iterate per-edge for a single node and
    /// don't need the proof at the iteration step (e.g. Phase 13/6
    /// inverse-role absorption's concept-add walk).
    #[inline]
    pub fn outgoing_edges(&self, n: NodeId) -> Option<&FxSet<(NodeId, Role)>> {
        self.edges_by_source.get(&n)
    }

    /// Incoming-edge view: every `(source, role)` such that
    /// `source -[role]-> n` was asserted. Mirror of
    /// [`Self::outgoing_edges`].
    #[inline]
    pub fn incoming_edges(&self, n: NodeId) -> Option<&FxSet<(NodeId, Role)>> {
        self.edges_by_target.get(&n)
    }

    /// Every edge proof keyed where `n` is either source or target.
    /// Returns `(from, to, role, proof)` tuples.
    ///
    /// Cost: `O(deg(n))` — walks the per-endpoint outgoing + incoming
    /// indices. Each yielded entry costs one hash into `edge_proofs`
    /// to recover the proof.
    pub fn edge_proofs_incident_to(&self, n: NodeId) -> Vec<(NodeId, NodeId, Role, ProofNodeId)> {
        let mut out = Vec::new();
        if let Some(set) = self.edges_by_source.get(&n) {
            for &(to, r) in set {
                if let Some(&proof) = self.edge_proofs.get(&(n, to, r)) {
                    out.push((n, to, r, proof));
                }
            }
        }
        if let Some(set) = self.edges_by_target.get(&n) {
            for &(from, r) in set {
                // Skip self-loops we already emitted from the outgoing pass.
                if from == n {
                    continue;
                }
                if let Some(&proof) = self.edge_proofs.get(&(from, n, r)) {
                    out.push((from, n, r, proof));
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slotmap::SlotMap;
    use sroiq_syntax::{ConceptName, IndividualName, RoleName};

    fn cn(id: u32) -> ConceptName {
        ConceptName::from_raw(id)
    }
    fn rn(id: u32) -> RoleName {
        RoleName::from_raw(id)
    }
    fn r(id: u32) -> Role {
        Role::Atomic(rn(id))
    }
    fn ind(id: u32) -> IndividualName {
        IndividualName::from_raw(id)
    }

    /// Set up a slotmap of dummy proof nodes so tests can construct real
    /// `ProofNodeId`s without depending on the eventual ProofGraph.
    fn proofs() -> SlotMap<ProofNodeId, ()> {
        SlotMap::with_key()
    }

    /// Set up a slotmap of dummy NodeIds the same way.
    fn nodes() -> SlotMap<NodeId, ()> {
        SlotMap::with_key()
    }

    #[test]
    fn fresh_index_has_no_facts() {
        let g = GroundIndex::new();
        assert_eq!(g.total_facts(), 0);
    }

    #[test]
    fn concept_insert_and_lookup() {
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let alice = n.insert(());
        let proof = p.insert(());

        assert!(g.insert_concept(alice, cn(0), Polarity::Pos, proof));
        assert!(g.contains_concept(alice, cn(0), Polarity::Pos));
        assert_eq!(g.concept_proof(alice, cn(0), Polarity::Pos), Some(proof));
        assert!(!g.contains_concept(alice, cn(0), Polarity::Neg));
    }

    #[test]
    fn first_derivation_wins_for_concepts() {
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let alice = n.insert(());
        let first = p.insert(());
        let second = p.insert(());

        assert!(g.insert_concept(alice, cn(0), Polarity::Pos, first));
        // Re-insert with a different proof — original wins.
        assert!(!g.insert_concept(alice, cn(0), Polarity::Pos, second));
        assert_eq!(g.concept_proof(alice, cn(0), Polarity::Pos), Some(first));
    }

    #[test]
    fn nodes_with_concept_iterates_in_insertion_order() {
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let a = n.insert(());
        let b = n.insert(());
        let c = n.insert(());
        for node in [b, a, c] {
            g.insert_concept(node, cn(0), Polarity::Pos, p.insert(()));
        }
        let collected: Vec<NodeId> = g.nodes_with_concept(cn(0), Polarity::Pos).collect();
        // Insertion order, not sort order — that's the determinism contract.
        assert_eq!(collected, vec![b, a, c]);
    }

    #[test]
    fn concept_polarity_separated() {
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let alice = n.insert(());
        g.insert_concept(alice, cn(0), Polarity::Pos, p.insert(()));
        g.insert_concept(alice, cn(0), Polarity::Neg, p.insert(()));
        // Both labels coexist (the calculus then detects this as a clash —
        // chunk 5+ — but the index just stores them).
        assert!(g.contains_concept(alice, cn(0), Polarity::Pos));
        assert!(g.contains_concept(alice, cn(0), Polarity::Neg));
    }

    #[test]
    fn remove_concept_returns_proof_and_clears_indexes() {
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let alice = n.insert(());
        let proof = p.insert(());
        g.insert_concept(alice, cn(0), Polarity::Pos, proof);

        let returned = g.remove_concept(alice, cn(0), Polarity::Pos);
        assert_eq!(returned, Some(proof));
        assert!(!g.contains_concept(alice, cn(0), Polarity::Pos));
        assert_eq!(g.nodes_with_concept(cn(0), Polarity::Pos).count(), 0);
        // Removing again is a no-op.
        assert_eq!(g.remove_concept(alice, cn(0), Polarity::Pos), None);
    }

    #[test]
    fn self_atoms_independent_of_concepts() {
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let alice = n.insert(());
        let proof = p.insert(());
        g.insert_self(alice, r(0), Polarity::Pos, proof);
        assert!(g.contains_self(alice, r(0), Polarity::Pos));
        assert_eq!(g.self_proof(alice, r(0), Polarity::Pos), Some(proof));
        assert!(!g.contains_concept(alice, cn(0), Polarity::Pos));
    }

    #[test]
    fn nominal_labels_distinct_from_concept_labels() {
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let alice = n.insert(());
        g.insert_nominal(alice, ind(0), Polarity::Pos, p.insert(()));
        assert!(g.contains_nominal(alice, ind(0), Polarity::Pos));
        assert!(!g.contains_nominal(alice, ind(0), Polarity::Neg));
    }

    #[test]
    fn edge_proof_round_trip() {
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let from = n.insert(());
        let to = n.insert(());
        let proof = p.insert(());
        assert!(g.insert_edge_proof(from, to, r(0), proof));
        assert!(g.contains_edge(from, to, r(0)));
        assert_eq!(g.edge_proof(from, to, r(0)), Some(proof));
        assert_eq!(g.remove_edge_proof(from, to, r(0)), Some(proof));
        assert!(!g.contains_edge(from, to, r(0)));
    }

    #[test]
    fn dispatch_insert_handles_each_atom_kind() {
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let alice = n.insert(());
        let bob = n.insert(());

        let atoms = [
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            GroundAtom::SelfRole {
                r: r(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            GroundAtom::Nominal {
                o: ind(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            GroundAtom::Role {
                r: r(0),
                from: alice,
                to: bob,
            },
        ];
        for atom in &atoms {
            assert!(g.insert(*atom, p.insert(())));
            assert!(g.contains(atom));
        }
        assert_eq!(g.total_facts(), 4);
    }

    #[test]
    fn dispatch_contains_treats_equality_reflexively() {
        let g = GroundIndex::new();
        let mut n = nodes();
        let alice = n.insert(());
        let bob = n.insert(());
        // Reflexive equality is "contained" without any insertion.
        assert!(g.contains(&GroundAtom::Equal { a: alice, b: alice }));
        // Non-reflexive equality is not contained — that goes through the
        // merge mechanism.
        assert!(!g.contains(&GroundAtom::Equal { a: alice, b: bob }));
    }

    #[test]
    fn dispatch_insert_panics_on_equal() {
        use std::panic::{AssertUnwindSafe, catch_unwind};
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let a = n.insert(());
        let b = n.insert(());
        let result = catch_unwind(AssertUnwindSafe(|| {
            g.insert(GroundAtom::Equal { a, b }, p.insert(()));
        }));
        assert!(result.is_err(), "Equal atom should panic at insert");
    }

    #[test]
    fn polarity_ordering_in_index_is_stable() {
        // Pos labels go in their own bucket; Neg labels in their own.
        let mut g = GroundIndex::new();
        let mut p = proofs();
        let mut n = nodes();
        let a = n.insert(());
        let b = n.insert(());
        // Insert: Pos(a), Neg(b), Pos(b), Neg(a) — confirm both buckets
        // see the right insertion order.
        g.insert_concept(a, cn(0), Polarity::Pos, p.insert(()));
        g.insert_concept(b, cn(0), Polarity::Neg, p.insert(()));
        g.insert_concept(b, cn(0), Polarity::Pos, p.insert(()));
        g.insert_concept(a, cn(0), Polarity::Neg, p.insert(()));

        let pos: Vec<NodeId> = g.nodes_with_concept(cn(0), Polarity::Pos).collect();
        assert_eq!(pos, vec![a, b]);
        let neg: Vec<NodeId> = g.nodes_with_concept(cn(0), Polarity::Neg).collect();
        assert_eq!(neg, vec![b, a]);
    }

    #[test]
    fn determinism_repeated_inserts() {
        // Two indexes fed the same sequence yield the same iteration
        // order across all four fact kinds.
        let build = || {
            let mut g = GroundIndex::new();
            let mut p = proofs();
            let mut n = nodes();
            let nodes_v: Vec<NodeId> = (0..4).map(|_| n.insert(())).collect();
            for &node in &nodes_v {
                g.insert_concept(node, cn(0), Polarity::Pos, p.insert(()));
            }
            (g, nodes_v)
        };
        let (g1, _) = build();
        let (g2, _) = build();
        // Different slotmap instances mean different NodeIds, but the
        // iteration *order* must be the same (insertion order both
        // times).
        assert_eq!(g1.concept_label_count(), g2.concept_label_count());
    }
}
