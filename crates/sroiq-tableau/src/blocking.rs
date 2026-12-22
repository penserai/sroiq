//! Anywhere pairwise blocking — BACK-FLOW-CHECKED SUBSET condition
//! (2026-06 evaluation follow-ups; see §2.5 of
//! `docs/design/sroiq-reasoner/EVALUATION_2026-06.md` and the
//! seventh-round bisection notes).
//!
//! A blockable node `n` with TREE parent `pred(n)` is blocked by an
//! earlier blockable node `m` with tree parent `pred(m)` iff:
//!
//! 1. `L⁺(n) ⊆ L⁺(m)` — positive concept labels;
//! 2. `L⁺(pred(n)) ⊆ L⁺(pred(m))`;
//! 3. `EdgeLabel(pred(n), n) = EdgeLabel(pred(m), m)` — the full role
//!    set on the predecessor edge, both directions;
//! 4. **the back-flow gate**: every `Q ∈ L⁺(m) \ L⁺(n)` whose
//!    precomputed [`BackflowRule`]s fire over this edge label has its
//!    predecessor-side consequence already present at `pred(n)` — or
//!    blocking is refused.
//!
//! ## Why this exact condition
//!
//! Unravelling maps `n`'s subtree to `m`'s, so the model hangs a copy
//! of `m` under `pred(n)`:
//!
//! - Everything `n` requires holds at the copy (condition 1: the
//!   copy's labels ⊇ `n`'s, and `m`'s subtree satisfies them).
//! - NEGATIVE labels need no comparison: hypertableau clause bodies
//!   are positive (negative heads are absorbed into bodies), so `¬A`
//!   drives no rule; a clash needs the positive `A`, and condition 1
//!   pins the positives. Extra negatives on the copy were consistent
//!   in `m`'s model.
//! - Constraints `pred(n)` pushes ACROSS the edge into the copy are
//!   covered by condition 2 (`m'` carried at least `n'`'s labels, so
//!   `m` already absorbed those consequences).
//! - The one remaining hole — the §2.5 unsoundness of plain subset
//!   blocking — is constraints the COPY pushes BACK across the edge
//!   onto `pred(n)`: a `∀`-definition over an inverse-steppable role,
//!   a role-absorption trigger (`∃R.A ⊑ B`: `A` at the copy ⇒ `B` at
//!   the pred), a `≤`-definition counting across the edge, or a
//!   generic clause whose body spans the edge with a head on the
//!   predecessor side. Those are precomputed per definitional concept
//!   into [`BlockingBackflow`] at compile time; condition 4 discharges
//!   them (the required predecessor-side literal already holds at
//!   `pred(n)`) or refuses.
//!
//! Full label-signature EQUALITY (the published Horrocks–Sattler
//! pairwise condition we shipped first) is also sound but essentially
//! never fires on GALEN-class definitional chains — probes became
//! non-terminating-within-budget (the seventh-round bisection). This
//! condition keeps subset's blocking power and closes exactly the
//! unsound back-flow.
//!
//! ## Earliness
//!
//! "Earlier" is `slotmap::Key`'s `data().as_ffi()` ordering — an
//! arbitrary strict total order over live keys; it only needs to be
//! acyclic so two blockable nodes can't block each other.

use crate::engine::Tableau;
use slotmap::Key;
use smallvec::SmallVec;
use sroiq_syntax::{ConceptName, FxMap, IndividualName, NodeId, Polarity, Role};
use std::collections::BTreeSet;

/// A branch-independent pairwise-blocking signature.
///
/// The ordinary blocking predicate is deliberately evaluated against the
/// current tableau because labels and edges can disappear on a backjump.  A
/// small subset of nodes, however, is entirely supported by unconditional
/// facts (all of the relevant proof dependencies are empty).  Their exact
/// local type, predecessor type and incoming edge label are stable across
/// disjunctive retries.  Caching that shape lets repeated existential chains
/// skip the inverted-index scan while preserving the full blocking predicate
/// as the source of truth on cache misses.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct TypeSignature {
    pub node_labels: Vec<(ConceptName, Polarity)>,
    pub predecessor_labels: Vec<(ConceptName, Polarity)>,
    pub edge_label: Vec<Role>,
}

/// Bounded cache of unconditional type shapes.
///
/// Entries are only installed when both the blockee signature and every fact
/// that justified the blocker are unconditional.  A stale or merged blocker
/// is discarded on lookup.  This makes the cache safe across trail rollback;
/// branch-local types simply bypass it.
#[derive(Clone, Debug)]
pub struct StableTypeCache {
    entries: FxMap<TypeSignature, CacheEntry>,
    max_entries: usize,
    lookups: u64,
    hits: u64,
    inserts: u64,
    stale: u64,
}

#[derive(Clone, Debug)]
struct CacheEntry {
    blocker: NodeId,
    blocker_signature: TypeSignature,
}

impl Default for StableTypeCache {
    fn default() -> Self {
        Self::new()
    }
}

impl StableTypeCache {
    const DEFAULT_MAX_ENTRIES: usize = 4_096;

    pub fn new() -> Self {
        Self {
            entries: FxMap::default(),
            max_entries: Self::DEFAULT_MAX_ENTRIES,
            lookups: 0,
            hits: 0,
            inserts: 0,
            stale: 0,
        }
    }

    fn lookup(&mut self, key: &TypeSignature) -> Option<CacheEntry> {
        self.lookups = self.lookups.saturating_add(1);
        self.entries.get(key).cloned()
    }

    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn record_hit(&mut self) {
        self.hits = self.hits.saturating_add(1);
    }

    fn discard(&mut self, key: &TypeSignature) {
        if self.entries.shift_remove(key).is_some() {
            self.stale = self.stale.saturating_add(1);
        }
    }

    fn insert(&mut self, key: TypeSignature, blocker: NodeId, blocker_signature: TypeSignature) {
        if self.entries.contains_key(&key) {
            return;
        }
        if self.entries.len() >= self.max_entries {
            // FIFO eviction keeps insertion order deterministic and bounds
            // memory in large classify sessions.
            self.entries.shift_remove_index(0);
        }
        self.entries.insert(
            key,
            CacheEntry {
                blocker,
                blocker_signature,
            },
        );
        self.inserts = self.inserts.saturating_add(1);
    }

    /// Return `(lookups, hits, inserts, stale_entries)` for diagnostics.
    pub fn stats(&self) -> (u64, u64, u64, u64) {
        (self.lookups, self.hits, self.inserts, self.stale)
    }

    /// Clear branch-independent entries while retaining counters.  Reused
    /// classify templates call this at a seed reset boundary when their
    /// persistent ABox contains no stable type facts worth carrying over.
    pub fn clear(&mut self) {
        self.entries.clear();
    }
}

/// `true` iff `node` is pairwise-blocked by an earlier blockable node.
pub fn is_blocked(t: &Tableau, node: NodeId) -> bool {
    blocked_by(t, node).is_some()
}

/// Mutable sibling of [`blocked_by`] that consults the bounded cache of
/// unconditional type shapes.  The full predicate remains authoritative:
/// cache entries are merely a fast path for an exact signature whose blocker
/// was proven using branch-free premises.
pub fn blocked_by_cached(t: &mut Tableau, node: NodeId) -> Option<NodeId> {
    // Avoid paying for signature materialisation on ontologies whose tableau
    // never produced a reusable unconditional type.  This is the common
    // path, and it keeps the cache's instrumentation effectively free until
    // its first useful entry is learned.
    if t.type_cache.is_empty() {
        let result = blocked_by(t, node);
        if let Some(blocker) = result
            && let Some((key, stable)) = type_signature(t, node)
            && stable
            && stable_blocker_facts(t, blocker)
            && let Some((blocker_signature, blocker_stable)) = type_signature(t, blocker)
            && blocker_stable
        {
            t.type_cache.insert(key, blocker, blocker_signature);
        }
        return result;
    }
    let Some((key, blockee_stable)) = type_signature(t, node) else {
        return blocked_by(t, node);
    };
    if blockee_stable && let Some(entry) = t.type_cache.lookup(&key) {
        let blocker = entry.blocker;
        let canonical_node = t.abox.canonical(node);
        let live = t.abox.get(blocker).is_some_and(|n| n.is_blockable())
            && t.abox.canonical(blocker) == blocker
            && blocker.data().as_ffi() < canonical_node.data().as_ffi()
            // A cached blocker can grow new labels or edge roles after the
            // entry was learned. Requiring the exact blocker signature to
            // remain unchanged keeps the back-flow diff authoritative.
            && type_signature(t, blocker)
                .is_some_and(|(signature, stable)| stable && signature == entry.blocker_signature)
            && stable_blocker_facts(t, blocker);
        if live {
            t.type_cache.record_hit();
            return Some(blocker);
        }
        t.type_cache.discard(&key);
    }

    let result = blocked_by(t, node);
    let blocker = result?;
    // The cache is deliberately conservative.  Both the blockee's signature
    // and all facts used by the blocker must be unconditional, otherwise a
    // branch retry could replay a result whose premises no longer hold.
    if blockee_stable
        && stable_blocker_facts(t, blocker)
        && let Some((blocker_signature, blocker_stable)) = type_signature(t, blocker)
        && blocker_stable
    {
        t.type_cache.insert(key, blocker, blocker_signature);
    }
    Some(blocker)
}

/// Returns the witness node that pairwise-blocks `node`, if any.
///
/// Returns `None` for:
/// - Nominal nodes (named individuals never block).
/// - Blockable nodes with no incoming edge (no predecessor → no
///   pairwise comparison possible).
/// - Blockable nodes whose label set is empty (uninteresting; the
///   ∃-rule's reuse path covers them).
pub fn blocked_by(t: &Tableau, node: NodeId) -> Option<NodeId> {
    let canonical = t.abox.canonical(node);
    let n_node = t.abox.get(canonical)?;
    if !n_node.is_blockable() {
        return None;
    }

    let n_edge = unique_predecessor_of(t, canonical)?;
    let n_pos = positive_concept_labels(t, canonical);
    if n_pos.is_empty() {
        return None;
    }
    // A continuation reaching a fixed nominal may block only after its local
    // fixed endpoints have been materialised, and only against a node with
    // the same nominal adjacency. This avoids copying a not-yet-expanded
    // fixed endpoint while allowing recurring, already-rooted SHOI types to
    // terminate.
    let nominal_sensitive = t
        .blocking_backflow
        .is_nominal_sensitive(t, canonical, &n_pos);
    let n_nominal_edges = nominal_sensitive.then(|| nominal_edge_signature(t, canonical));
    if n_nominal_edges.as_ref().is_some_and(BTreeSet::is_empty) {
        return None;
    }
    let n_pred_pos = positive_concept_labels(t, n_edge.pred);
    let n_order = canonical.data().as_ffi();

    // Inverted-index candidate enumeration: a blocker must carry every
    // positive label of `n`; seed by the rarest one.
    let seed_label = n_pos
        .iter()
        .copied()
        .min_by_key(|c| t.index.count_nodes_with_concept(*c, Polarity::Pos))?;
    let candidates: Vec<NodeId> = t
        .index
        .nodes_with_concept(seed_label, Polarity::Pos)
        .filter(|&m| m != canonical && m.data().as_ffi() < n_order)
        .collect();

    // Precompute the back-flow role sets ONCE for `n` instead of rebuilding
    // two `BTreeSet<Role>`s for every candidate `m` in the loop below.
    let backflow = &t.blocking_backflow;
    let backflow_sets: Option<(BTreeSet<Role>, BTreeSet<Role>)> = if backflow.entries.is_empty() {
        None
    } else {
        let direct: BTreeSet<Role> = n_edge
            .direct
            .iter()
            .map(|&r| backflow.eq.representative(r))
            .collect();
        let back: BTreeSet<Role> = n_edge
            .label
            .iter()
            .map(|&r| backflow.eq.representative(r.invert()))
            .collect();
        Some((direct, back))
    };

    'cand: for m in candidates {
        let Some(m_node) = t.abox.get(m) else {
            continue;
        };
        if !m_node.is_blockable() {
            continue;
        }
        // 1. L⁺(n) ⊆ L⁺(m) via cheap per-label probes.
        for &c in &n_pos {
            if c != seed_label && !t.index.contains_concept(m, c, Polarity::Pos) {
                continue 'cand;
            }
        }
        // Fast reject via `L⁺(pred n) ⊆ L⁺(pred m)` BEFORE scanning `m`'s
        // incoming/outgoing edges whenever `m` has a recorded tree parent.
        if !nominal_sensitive && let Some(m_parent) = m_node.tree_parent {
            let m_pred = t.abox.canonical(m_parent);
            if m_pred == m {
                continue;
            }
            for &c in &n_pred_pos {
                if !t.index.contains_concept(m_pred, c, Polarity::Pos) {
                    continue 'cand;
                }
            }
        }
        // 3. Identical predecessor-edge label (zero-alloc stack SmallVec).
        // Checking this before `nominal_edge_signature` avoids allocating a
        // `BTreeSet` for candidates whose predecessor role already disagrees.
        let Some(m_edge) = unique_predecessor_of(t, m) else {
            continue;
        };
        if m_edge.label != n_edge.label {
            continue;
        }
        // When `nominal_sensitive` holds, lines 309-313 already verified
        // `n_pos ⊆ L⁺(m)`, so `L⁺(m) == n_pos` iff `|L⁺(m)| == |n_pos|`.
        if nominal_sensitive && !has_exact_positive_concept_count(t, m, n_pos.len()) {
            continue;
        }
        if n_nominal_edges
            .as_ref()
            .is_some_and(|signature| nominal_edge_signature(t, m) != *signature)
        {
            continue;
        }
        // 2. Fallback L⁺(pred n) ⊆ L⁺(pred m) when `m` had no recorded `tree_parent`.
        if !nominal_sensitive && m_node.tree_parent.is_none() {
            for &c in &n_pred_pos {
                if !t.index.contains_concept(m_edge.pred, c, Polarity::Pos) {
                    continue 'cand;
                }
            }
        }
        // 4. Back-flow gate over the diff L⁺(m) \ L⁺(n).
        if let Some((ref direct, ref back)) = backflow_sets {
            for c in positive_concept_labels(t, m) {
                if n_pos.contains(&c) {
                    continue;
                }
                if !backflow_ok(t, backflow, c, direct, back, n_edge.pred) {
                    continue 'cand;
                }
            }
        }
        return Some(m);
    }
    None
}

/// Build an exact local type/predecessor/edge signature and report whether
/// all of the facts it contains have empty dependency sets.  The signature is
/// intentionally stronger than subset blocking: a cache hit can only skip
/// work when a previous node had the same complete local shape.
fn type_signature(t: &Tableau, node: NodeId) -> Option<(TypeSignature, bool)> {
    let canonical = t.abox.canonical(node);
    let n = t.abox.get(canonical)?;
    if !n.is_blockable() {
        return None;
    }
    let edge = unique_predecessor_of(t, canonical)?;
    let mut stable = true;
    let mut node_labels = Vec::new();
    for (c, polarity, proof) in t.index.concept_labels_for(canonical) {
        node_labels.push((c, polarity));
        stable &= t.proof.deps_of(proof).is_empty();
    }
    if node_labels.is_empty() {
        return None;
    }
    let mut predecessor_labels = Vec::new();
    for (c, polarity, proof) in t.index.concept_labels_for(edge.pred) {
        predecessor_labels.push((c, polarity));
        stable &= t.proof.deps_of(proof).is_empty();
    }
    node_labels.sort_unstable();
    node_labels.dedup();
    predecessor_labels.sort_unstable();
    predecessor_labels.dedup();
    // Rooted nominal adjacency is live tableau state not represented in this
    // compact cache key. Keep nominal-sensitive blocking on the authoritative
    // path until the signature includes those edges explicitly.
    if node_labels.iter().any(|(label, polarity)| {
        *polarity == Polarity::Pos && t.blocking_backflow.nominal_sensitive.contains(label)
    }) || t
        .blocking_backflow
        .nominal_sensitive_conjunctions
        .iter()
        .any(|conj| {
            conj.iter()
                .all(|label| t.index.contains_concept(canonical, *label, Polarity::Pos))
        })
    {
        return None;
    }
    let mut edge_label: Vec<Role> = edge.label.iter().copied().collect();
    edge_label.sort_unstable();
    edge_label.dedup();
    for role in &edge.direct {
        if let Some(proof) = t.index.edge_proof(edge.pred, canonical, *role) {
            stable &= t.proof.deps_of(proof).is_empty();
        } else {
            stable = false;
        }
    }
    for role in &edge.label {
        if edge.direct.contains(role) {
            continue;
        }
        let stored = role.invert();
        if let Some(proof) = t.index.edge_proof(canonical, edge.pred, stored) {
            stable &= t.proof.deps_of(proof).is_empty();
        } else {
            stable = false;
        }
    }

    Some((
        TypeSignature {
            node_labels,
            predecessor_labels,
            edge_label,
        },
        stable,
    ))
}

/// Verify that every concept label and every predecessor edge fact on a
/// cached blocker is unconditional.  The blocker may carry a superset of the
/// blockee's labels; checking the complete set avoids smuggling a branch-local
/// extra label into a later cache hit.
fn stable_blocker_facts(t: &Tableau, blocker: NodeId) -> bool {
    let canonical = t.abox.canonical(blocker);
    if canonical != blocker {
        return false;
    }
    let Some(edge) = unique_predecessor_of(t, canonical) else {
        return false;
    };
    for (_c, _polarity, proof) in t.index.concept_labels_for(canonical) {
        if !t.proof.deps_of(proof).is_empty() {
            return false;
        }
    }
    for (_c, _polarity, proof) in t.index.concept_labels_for(edge.pred) {
        if !t.proof.deps_of(proof).is_empty() {
            return false;
        }
    }
    for role in &edge.direct {
        let Some(proof) = t.index.edge_proof(edge.pred, canonical, *role) else {
            return false;
        };
        if !t.proof.deps_of(proof).is_empty() {
            return false;
        }
    }
    for role in &edge.label {
        if edge.direct.contains(role) {
            continue;
        }
        let Some(proof) = t.index.edge_proof(canonical, edge.pred, role.invert()) else {
            return false;
        };
        if !t.proof.deps_of(proof).is_empty() {
            return false;
        }
    }
    true
}

/// Evaluate the precomputed back-flow rules for diff member `q` over
/// the blockee's predecessor edge. `true` = every firing rule's
/// predecessor-side consequence already holds (or no rule fires).
fn backflow_ok(
    t: &Tableau,
    backflow: &BlockingBackflow,
    q: ConceptName,
    direct: &BTreeSet<Role>,
    back: &BTreeSet<Role>,
    pred: NodeId,
) -> bool {
    let Some(rules) = backflow.entries.get(&q) else {
        return true;
    };
    for rule in rules {
        let fires = match &rule.trigger {
            EdgeTrigger::Always => true,
            EdgeTrigger::DirectAny(rs) => rs.iter().any(|r| direct.contains(r)),
            EdgeTrigger::InverseAny(rs) => rs.iter().any(|r| back.contains(r)),
        };
        if !fires {
            continue;
        }
        match &rule.consequence {
            Consequence::Refuse => return false,
            Consequence::RequirePred { target, polarity } => {
                if !t.index.contains_concept(pred, *target, *polarity) {
                    return false;
                }
            }
        }
    }
    true
}

/// Compile-time classification of "what can a blocker-only concept fire
/// BACK across the predecessor edge?" — consulted by the blocking
/// condition's diff gate. Built once per [`CompiledOntology`] (an empty
/// map for ontologies with no back-firing constructs — pure subset
/// blocking then applies, which is sound for them).
#[derive(Debug, Default)]
pub struct BlockingBackflow {
    /// Rules per definitional/trigger concept.
    pub entries: sroiq_syntax::FxMap<ConceptName, Vec<BackflowRule>>,
    /// Role-equivalence table for canonicalising edge labels at check
    /// time (rule symbol sets are stored canonical).
    pub eq: sroiq_rbox::EquivalenceTable,
    /// Labels whose continuation can reach a fixed nominal through structural
    /// definitions or clauses. These nodes must expand locally; checking only
    /// literal nominal fillers misses finite bounds hidden behind named types.
    pub nominal_sensitive: sroiq_syntax::FxSet<ConceptName>,
    /// Multi-atom single-variable clause bodies that can derive a nominal or
    /// nominal-sensitive label only when every concept in the conjunction is
    /// present on the same node. Keeping these conjunctive prevents broad
    /// superclasses (e.g. `information-object`) from disabling blocking when
    /// their partner conjunct is absent.
    pub nominal_sensitive_conjunctions: Vec<Vec<ConceptName>>,
}

impl BlockingBackflow {
    pub fn has_nominal_sensitivity(&self) -> bool {
        !self.nominal_sensitive.is_empty() || !self.nominal_sensitive_conjunctions.is_empty()
    }

    pub fn is_nominal_sensitive(
        &self,
        t: &Tableau,
        canonical: NodeId,
        positive_labels: &BTreeSet<ConceptName>,
    ) -> bool {
        positive_labels
            .iter()
            .any(|label| self.nominal_sensitive.contains(label))
            || self.nominal_sensitive_conjunctions.iter().any(|conj| {
                conj.iter()
                    .all(|label| t.index.contains_concept(canonical, *label, Polarity::Pos))
            })
    }
}

/// One back-flow rule: when the trigger matches the predecessor edge,
/// the consequence applies.
#[derive(Debug, Clone)]
pub struct BackflowRule {
    pub trigger: EdgeTrigger,
    pub consequence: Consequence,
}

/// How a rule matches the predecessor edge between `pred(n)` and `n`.
#[derive(Debug, Clone)]
pub enum EdgeTrigger {
    /// Fires regardless of the edge label (e.g. `≤`-definitions —
    /// conservatively refused whenever in the diff).
    Always,
    /// Fires when any STORED `pred → n` edge role canonicalises into
    /// the set (role-absorption geometry: trigger at `n`, consequence
    /// at `pred` over the forward edge).
    DirectAny(Vec<Role>),
    /// Fires when the INVERSE of any semantic edge role canonicalises
    /// into the set (∀-walk geometry: the copy's automaton steps
    /// backwards over the edge).
    InverseAny(Vec<Role>),
}

/// What must hold for blocking to remain sound when the rule fires.
#[derive(Debug, Clone)]
pub enum Consequence {
    /// The literal must already be present at the blockee's
    /// predecessor.
    RequirePred {
        target: ConceptName,
        polarity: Polarity,
    },
    /// Not dischargeable by a predecessor-side literal — refuse.
    Refuse,
}

/// The blockee/blocker predecessor edge: the TREE parent plus the sorted,
/// deduplicated role sets on the connecting edges (stack-allocated for typical
/// 1–4 role labels, zero heap allocations in the blocking hot loop).
struct PredEdge {
    pred: NodeId,
    /// Sorted, deduplicated combined label (stored `pred→n` roles ∪ inverted
    /// stored `n→pred` roles) — compared directly for equality between blockee
    /// and blocker, and also used as the semantic `pred→n` label.
    label: SmallVec<[Role; 4]>,
    /// Sorted, deduplicated stored `pred→n` roles only.
    direct: SmallVec<[Role; 4]>,
}

/// The TREE parent recorded at ∃/≥-rule creation, plus the edge label
/// between it and `node`. Deriving the predecessor from incoming STORED
/// edges is wrong once inverse partner edges are materialised
/// (children's back-edges make every interior node look
/// multi-predecessor — the GALEN expansion blowup); the incoming-edge
/// heuristic remains only as a fallback for test-constructed nodes.
fn unique_predecessor_of(t: &Tableau, node: NodeId) -> Option<PredEdge> {
    let pred = match t.abox.get(node).and_then(|n| n.tree_parent) {
        Some(p) => t.abox.canonical(p),
        None => {
            let mut pred: Option<NodeId> = None;
            for (from, _) in t.abox.edges().incoming(node) {
                if from == node {
                    continue;
                }
                match pred {
                    None => pred = Some(from),
                    Some(p) if p == from => {}
                    Some(_) => return None,
                }
            }
            pred?
        }
    };
    if pred == node {
        return None;
    }
    let mut direct: SmallVec<[Role; 4]> = SmallVec::new();
    for (from, r) in t.abox.edges().incoming(node) {
        if from == pred {
            direct.push(r);
        }
    }
    direct.sort_unstable();
    direct.dedup();
    let mut label = direct.clone();
    for (r, to) in t.abox.edges().outgoing(node) {
        if to == pred {
            label.push(r.invert());
        }
    }
    if label.is_empty() {
        return None;
    }
    label.sort_unstable();
    label.dedup();
    Some(PredEdge {
        pred,
        label,
        direct,
    })
}

/// Sorted set of positive concept labels carried by `node`.
fn positive_concept_labels(t: &Tableau, node: NodeId) -> BTreeSet<ConceptName> {
    t.index
        .concept_labels_for(node)
        .into_iter()
        .filter_map(|(c, polarity, _)| {
            if polarity == Polarity::Pos {
                Some(c)
            } else {
                None
            }
        })
        .collect()
}

/// Count positive concept labels on `node` without allocating, returning
/// `false` as soon as the count exceeds `expected`. Combined with an
/// already-verified subset check `n_pos ⊆ L⁺(node)`, this decides
/// `L⁺(node) == n_pos` in zero allocations.
fn has_exact_positive_concept_count(t: &Tableau, node: NodeId, expected: usize) -> bool {
    let mut count = 0usize;
    for (_, polarity, _) in t.index.concept_labels_for(node) {
        if polarity == Polarity::Pos {
            count += 1;
            if count > expected {
                return false;
            }
        }
    }
    count == expected
}

fn nominal_edge_signature(t: &Tableau, node: NodeId) -> BTreeSet<(bool, Role, IndividualName)> {
    let node = t.abox.canonical(node);
    let mut signature = BTreeSet::new();
    for (role, target) in t.abox.edges().outgoing(node) {
        let target = t.abox.canonical(target);
        if let Some(name) = t.abox.get(target).and_then(|target| target.nominal_name()) {
            signature.insert((true, role, name));
        }
    }
    for (source, role) in t.abox.edges().incoming(node) {
        let source = t.abox.canonical(source);
        if let Some(name) = t.abox.get(source).and_then(|source| source.nominal_name()) {
            signature.insert((false, role, name));
        }
    }
    signature
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ground::GroundAtom;
    use crate::proof::Justification;
    use sroiq_syntax::{AxiomId, ConceptName, DependencySet, RoleName};

    fn cn(id: u32) -> ConceptName {
        ConceptName::from_raw(id)
    }
    fn r(id: u32) -> Role {
        Role::Atomic(RoleName::from_raw(id))
    }

    fn assert_concept(t: &mut Tableau, n: NodeId, c: ConceptName) {
        t.assert_ground(
            GroundAtom::Concept {
                c,
                polarity: Polarity::Pos,
                n,
            },
            DependencySet::empty(),
            Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
        );
    }

    fn add_role_edge(t: &mut Tableau, from: NodeId, role: Role, to: NodeId) {
        t.add_edge(from, role, to);
        t.assert_ground(
            GroundAtom::Role { r: role, from, to },
            DependencySet::empty(),
            Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
        );
    }

    #[test]
    fn empty_label_node_is_not_blocked() {
        let mut t = Tableau::new();
        let pred = t.create_blockable_node();
        let n = t.create_blockable_node();
        add_role_edge(&mut t, pred, r(0), n);
        assert!(!is_blocked(&t, n));
    }

    #[test]
    fn blockable_with_no_predecessor_is_not_blocked() {
        let mut t = Tableau::new();
        let n = t.create_blockable_node();
        assert_concept(&mut t, n, cn(0));
        assert!(!is_blocked(&t, n));
    }

    #[test]
    fn pairwise_block_on_matching_pair() {
        // Predecessors p1 and p2 with same labels, both R-edges to
        // m and n respectively, m and n both labelled {A}. n should be
        // pairwise-blocked by m.
        let mut t = Tableau::new();
        let p1 = t.create_blockable_node();
        let m = t.create_blockable_node();
        let p2 = t.create_blockable_node();
        let n = t.create_blockable_node();

        // Both predecessors carry label B.
        assert_concept(&mut t, p1, cn(1));
        assert_concept(&mut t, p2, cn(1));
        // Both successors carry label A.
        assert_concept(&mut t, m, cn(0));
        assert_concept(&mut t, n, cn(0));
        add_role_edge(&mut t, p1, r(0), m);
        add_role_edge(&mut t, p2, r(0), n);

        // m predates n (allocated first), so n is blocked by m.
        assert_eq!(blocked_by(&t, n), Some(m));
        assert!(!is_blocked(&t, m));
    }

    #[test]
    fn stable_type_cache_reuses_unconditional_blocking_shape() {
        let mut t = Tableau::new();
        let p1 = t.create_blockable_node();
        let m = t.create_blockable_node();
        let p2 = t.create_blockable_node();
        let n = t.create_blockable_node();
        let p3 = t.create_blockable_node();
        let n2 = t.create_blockable_node();

        for pred in [p1, p2, p3] {
            assert_concept(&mut t, pred, cn(1));
        }
        for child in [m, n, n2] {
            assert_concept(&mut t, child, cn(0));
        }
        for (pred, child) in [(p1, m), (p2, n), (p3, n2)] {
            add_role_edge(&mut t, pred, r(0), child);
        }

        assert_eq!(blocked_by_cached(&mut t, n), Some(m));
        assert_eq!(blocked_by_cached(&mut t, n2), Some(m));
        let (lookups, hits, inserts, stale) = t.type_cache.stats();
        assert_eq!((lookups, hits, inserts, stale), (1, 1, 1, 0));
    }

    #[test]
    fn stable_type_cache_invalidates_when_blocker_type_grows() {
        let mut t = Tableau::new();
        let p1 = t.create_blockable_node();
        let m = t.create_blockable_node();
        let p2 = t.create_blockable_node();
        let n = t.create_blockable_node();
        assert_concept(&mut t, p1, cn(1));
        assert_concept(&mut t, p2, cn(1));
        assert_concept(&mut t, m, cn(0));
        assert_concept(&mut t, n, cn(0));
        add_role_edge(&mut t, p1, r(0), m);
        add_role_edge(&mut t, p2, r(0), n);

        assert_eq!(blocked_by_cached(&mut t, n), Some(m));
        // The exact blocker shape is part of the cache validity contract.
        // Growing it must force a fresh authoritative check rather than
        // replaying a stale back-flow decision.
        assert_concept(&mut t, m, cn(9));
        assert_eq!(blocked_by_cached(&mut t, n), Some(m));
        assert_eq!(t.type_cache.stats(), (1, 0, 2, 1));
    }

    #[test]
    fn stable_type_cache_skips_branch_dependent_shapes() {
        let mut t = Tableau::new();
        let p1 = t.create_blockable_node();
        let m = t.create_blockable_node();
        let p2 = t.create_blockable_node();
        let n = t.create_blockable_node();
        assert_concept(&mut t, p1, cn(1));
        assert_concept(&mut t, m, cn(0));
        add_role_edge(&mut t, p1, r(0), m);
        let (branch, _) = t.push_branch();
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(1),
                polarity: Polarity::Pos,
                n: p2,
            },
            DependencySet::singleton(branch.as_u32()),
            Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
        );
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n,
            },
            DependencySet::singleton(branch.as_u32()),
            Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
        );
        add_role_edge(&mut t, p2, r(0), n);

        assert_eq!(blocked_by_cached(&mut t, n), Some(m));
        assert_eq!(t.type_cache.stats(), (0, 0, 0, 0));
    }

    /// Back-flow-checked subset: a strict-superset blocker is FINE as
    /// long as the diff carries no back-firing constraints (no
    /// `BlockingBackflow` entries) — that's the subset power this
    /// condition keeps.
    #[test]
    fn strict_subset_blocks_when_diff_has_no_backflow() {
        let mut t = Tableau::new();
        let p1 = t.create_blockable_node();
        let m = t.create_blockable_node();
        let p2 = t.create_blockable_node();
        let n = t.create_blockable_node();
        assert_concept(&mut t, p1, cn(1));
        assert_concept(&mut t, p2, cn(1));
        // m's labels {A, X} ⊃ n's labels {A}; X has no back-flow rules.
        assert_concept(&mut t, m, cn(0));
        assert_concept(&mut t, m, cn(7));
        assert_concept(&mut t, n, cn(0));
        add_role_edge(&mut t, p1, r(0), m);
        add_role_edge(&mut t, p2, r(0), n);
        assert!(
            is_blocked(&t, n),
            "diff without back-flow rules must not prevent subset blocking"
        );
    }

    /// EVALUATION_2026-06.md §2.5: the unsound part of plain subset
    /// blocking is a diff concept that fires BACK across the
    /// predecessor edge. With a `Refuse` back-flow rule on the diff
    /// member, blocking must be refused …
    #[test]
    fn backflow_refuse_on_diff_prevents_block() {
        let mut t = Tableau::new();
        let mut bf = BlockingBackflow::default();
        bf.entries.insert(
            cn(7),
            vec![BackflowRule {
                trigger: EdgeTrigger::InverseAny(vec![r(0).invert()]),
                consequence: Consequence::Refuse,
            }],
        );
        t.blocking_backflow = std::sync::Arc::new(bf);
        let p1 = t.create_blockable_node();
        let m = t.create_blockable_node();
        let p2 = t.create_blockable_node();
        let n = t.create_blockable_node();
        assert_concept(&mut t, p1, cn(1));
        assert_concept(&mut t, p2, cn(1));
        assert_concept(&mut t, m, cn(0));
        assert_concept(&mut t, m, cn(7)); // diff member with back-flow
        assert_concept(&mut t, n, cn(0));
        add_role_edge(&mut t, p1, r(0), m);
        add_role_edge(&mut t, p2, r(0), n);
        assert!(
            !is_blocked(&t, n),
            "a Refuse back-flow rule on the diff must prevent blocking"
        );
    }

    /// … while a `RequirePred` rule whose target already holds at the
    /// blockee's predecessor discharges the obligation and blocking
    /// proceeds.
    #[test]
    fn backflow_required_pred_label_discharges() {
        let mut t = Tableau::new();
        let mut bf = BlockingBackflow::default();
        bf.entries.insert(
            cn(7),
            vec![BackflowRule {
                trigger: EdgeTrigger::InverseAny(vec![r(0).invert()]),
                consequence: Consequence::RequirePred {
                    target: cn(9),
                    polarity: Polarity::Pos,
                },
            }],
        );
        t.blocking_backflow = std::sync::Arc::new(bf);
        let p1 = t.create_blockable_node();
        let m = t.create_blockable_node();
        let p2 = t.create_blockable_node();
        let n = t.create_blockable_node();
        assert_concept(&mut t, p1, cn(1));
        assert_concept(&mut t, p2, cn(1));
        assert_concept(&mut t, m, cn(0));
        assert_concept(&mut t, m, cn(7));
        assert_concept(&mut t, n, cn(0));
        add_role_edge(&mut t, p1, r(0), m);
        add_role_edge(&mut t, p2, r(0), n);
        // The blocker's own saturation always put the consequence at
        // ITS pred (that's the soundness story) — model that here so
        // the pred-subset condition stays satisfiable.
        assert_concept(&mut t, p1, cn(9));
        // Without the label at the BLOCKEE's pred: refused.
        assert!(!is_blocked(&t, n), "undischarged RequirePred must refuse");
        // Discharge it at the blockee's predecessor: blocked.
        assert_concept(&mut t, p2, cn(9));
        assert!(
            is_blocked(&t, n),
            "RequirePred discharged at pred(n) must allow blocking"
        );
    }

    #[test]
    fn distinct_predecessor_labels_prevent_pairwise_block() {
        // m and n have identical labels, but their predecessors do
        // NOT — pairwise blocking should refuse.
        let mut t = Tableau::new();
        let p1 = t.create_blockable_node();
        let m = t.create_blockable_node();
        let p2 = t.create_blockable_node();
        let n = t.create_blockable_node();

        // p1 has {B, C}; p2 has only {D}. Disjoint label sets.
        assert_concept(&mut t, p1, cn(1));
        assert_concept(&mut t, p1, cn(2));
        assert_concept(&mut t, p2, cn(3));
        assert_concept(&mut t, m, cn(0));
        assert_concept(&mut t, n, cn(0));
        add_role_edge(&mut t, p1, r(0), m);
        add_role_edge(&mut t, p2, r(0), n);

        // n is NOT blocked: its pred labels {D} are not a subset of
        // m's pred labels {B, C}.
        assert!(!is_blocked(&t, n));
    }

    #[test]
    fn distinct_edge_role_prevents_pairwise_block() {
        // Same labels both ends, but different edge roles.
        let mut t = Tableau::new();
        let p1 = t.create_blockable_node();
        let m = t.create_blockable_node();
        let p2 = t.create_blockable_node();
        let n = t.create_blockable_node();
        assert_concept(&mut t, p1, cn(1));
        assert_concept(&mut t, p2, cn(1));
        assert_concept(&mut t, m, cn(0));
        assert_concept(&mut t, n, cn(0));
        add_role_edge(&mut t, p1, r(0), m);
        // n reached via a different role.
        add_role_edge(&mut t, p2, r(1), n);
        assert!(!is_blocked(&t, n));
    }

    #[test]
    fn nominal_predecessor_still_supports_blocking() {
        // ∃-rule chain: nominal alice → bob (blockable) → carol
        // (blockable). bob has pred = alice (nominal). carol has pred =
        // bob. Labels propagate. carol should be blocked by bob.
        let mut t = Tableau::new();
        let alice = t.create_or_lookup_nominal(sroiq_syntax::IndividualName::from_raw(0));
        let bob = t.create_blockable_node();
        let carol = t.create_blockable_node();
        // alice carries A; bob and carol both carry A (mirroring an
        // ∃R.A propagation).
        assert_concept(&mut t, alice, cn(0));
        assert_concept(&mut t, bob, cn(0));
        assert_concept(&mut t, carol, cn(0));
        add_role_edge(&mut t, alice, r(0), bob);
        add_role_edge(&mut t, bob, r(0), carol);

        // bob's pred (alice) has labels {A}; carol's pred (bob) has
        // labels {A}. Subset trivially. carol is blocked by bob.
        assert_eq!(blocked_by(&t, carol), Some(bob));
    }

    #[test]
    fn nominal_nodes_never_block_or_get_blocked() {
        let mut t = Tableau::new();
        let alice = t.create_or_lookup_nominal(sroiq_syntax::IndividualName::from_raw(0));
        let bob_blockable = t.create_blockable_node();
        assert_concept(&mut t, alice, cn(0));
        assert_concept(&mut t, bob_blockable, cn(0));
        // bob has no predecessor; not blocked.
        assert!(!is_blocked(&t, bob_blockable));
        // alice is never blocked anyway.
        assert!(!is_blocked(&t, alice));
    }

    #[test]
    fn conjunctive_nominal_trigger_does_not_disable_unrelated_blocking() {
        use sroiq_syntax::{Axiom, Concept, Ontology, Role};

        let mut o = Ontology::new();
        let broad = o.interner_mut().intern_concept("Broad");
        let partner = o.interner_mut().intern_concept("Partner");
        let nominal_class = o.interner_mut().intern_concept("NominalClass");
        let cycle_a = o.interner_mut().intern_concept("CycleA");
        let cycle_b = o.interner_mut().intern_concept("CycleB");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        let p = o.interner_mut().intern_role("p");
        let spy = o.interner_mut().intern_individual("spy");
        let seed = o.interner_mut().intern_individual("seed");

        // Broad ∧ Partner ⊑ NominalClass ⊑ ∃p.{spy}
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(broad), Concept::named(partner)]),
            Concept::named(nominal_class),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(nominal_class),
            Concept::exists(Role::Atomic(p), Concept::Nominal(spy)),
        ));
        // Cyclic existentials carrying Broad (without Partner).
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cycle_a),
            Concept::named(broad),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cycle_a),
            Concept::exists(Role::Atomic(r), Concept::named(cycle_b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cycle_b),
            Concept::exists(Role::Atomic(s), Concept::named(cycle_a)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(cycle_a), seed));

        let compiled = crate::CompiledOntology::compile(o.clone()).expect("compile");
        assert!(
            !compiled
                .blocking_backflow
                .nominal_sensitive
                .contains(&broad),
            "Broad alone must not be tainted as unary nominal-sensitive"
        );
        assert!(
            !compiled
                .blocking_backflow
                .nominal_sensitive_conjunctions
                .is_empty(),
            "conjunctive nominal trigger must be preserved"
        );
        let session = crate::ReasonerSession::from_ontology(o).expect("session");
        assert_eq!(session.check_consistency(), crate::Consistency::Consistent);
    }

    #[test]
    fn atmost_backflow_triggers_only_on_matching_inverse_predecessor_role() {
        use sroiq_syntax::{Axiom, Concept, Ontology};

        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let u = o.interner_mut().intern_concept("U");
        let u1 = o.interner_mut().intern_concept("U1");
        let u2 = o.interner_mut().intern_concept("U2");
        let target = o.interner_mut().intern_concept("Target");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        let p = o.interner_mut().intern_role("p");
        let seed = o.interner_mut().intern_individual("seed");

        // Cyclic existentials A ->r B ->s A, with B ⊑ U and U ≡ U1 ⊔ U2,
        // where U1 carries an unrelated ≤1 p.Target restriction.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(s), Concept::named(a)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(u)));
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(u),
            Concept::or([Concept::named(u1), Concept::named(u2)]),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(u1),
            Concept::at_most(1, Role::Atomic(p), Concept::named(target)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), seed));

        let compiled = crate::CompiledOntology::compile(o.clone()).expect("compile");
        // Every AtMost backflow rule for `p` must use InverseAny(p), not Always.
        let p_rules: Vec<_> = compiled
            .blocking_backflow
            .entries
            .values()
            .flatten()
            .filter(|rule| matches!(rule.consequence, Consequence::Refuse))
            .collect();
        assert!(!p_rules.is_empty());
        for rule in p_rules {
            assert!(
                !matches!(rule.trigger, EdgeTrigger::Always),
                "non-top AtMost backflow must be scoped to InverseAny(subroles), got {rule:?}"
            );
        }

        // Under a tight node cap, blocking must terminate cleanly.
        let mut reasoner = crate::AlchReasoner::for_compiled(std::sync::Arc::new(compiled));
        let defaults = crate::ReasoningLimits::default();
        reasoner.set_reasoning_limits(crate::ReasoningLimits::new(
            40,
            defaults.max_saturation_iterations(),
            defaults.max_proof_nodes(),
            defaults.max_open_branches(),
            defaults.max_retained_firings(),
            defaults.max_forall_tokens(),
        ));
        assert_eq!(reasoner.check_consistency(), crate::Consistency::Consistent);
    }
}
