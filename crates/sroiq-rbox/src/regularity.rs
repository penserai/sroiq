//! Role-hierarchy regularity check.
//!
//! Implements the SROIQ regularity condition (Horrocks/Kutz/Sattler 2006,
//! "The Even More Irresistible SROIQ"): there must exist a strict partial
//! order ≺ on roles such that every role-inclusion axiom `w ⊑ R` is
//! ≺-regular for `R`.
//!
//! A string `w = R₁ ∘ ... ∘ Rₙ` is **≺-regular for `R`** iff `w` matches one
//! of:
//!
//! - `R` (n=1, identity)
//! - `R⁻` (n=1, symmetric/inverse inclusion)
//! - `R ∘ R` (n=2, transitivity)
//! - any chain in which every `Rᵢ ≠ R` and `Rᵢ ≺ R`
//! - `R ∘ S₁ ∘ ... ∘ Sₙ` where each `Sᵢ ≺ R`
//! - `S₁ ∘ ... ∘ Sₙ ∘ R` where each `Sᵢ ≺ R`
//!
//! Anything else (e.g. `R` appearing in the middle, or multiple non-endpoint
//! occurrences) is structurally non-regular and rejected up front.
//! Otherwise we build a digraph of `Sᵢ ≺ R` constraints and reject any
//! ontology whose graph has a non-trivial strongly-connected component.
//!
//! ## Scope (Phase 2 chunk 1)
//!
//! Currently processes `SubObjectPropertyOf` (single-role and chain forms)
//! and `TransitiveObjectProperty`. Equivalence, inverse, and symmetry
//! axioms are deferred to chunk 2 — they require equivalence-class
//! quotienting before the order is well-defined.

use crate::equivalence::EquivalenceTable;
use sroiq_syntax::{Axiom, AxiomId, FxMap, FxSet, Ontology, Role, SubRoleExpression};
use std::fmt;

/// Directed graph of role-precedence constraints.
///
/// `nodes` holds every role mentioned by any RIA. `out_edges[a]` is the set
/// of roles `b` such that `a ≺ b` is required for regularity.
///
/// Constraints are **inverse-closed** per the HKS regular-order condition
/// (`S ≺ R ⟺ S⁻ ≺ R`) combined with the implicit inverse mirror of every
/// RIA (`w ⊑ R` ⇒ `Inv(w) ⊑ R⁻`): each recorded `S ≺ R` also records
/// `S⁻ ≺ R`, `S ≺ R⁻`, and `S⁻ ≺ R⁻`. Without this closure, a cycle
/// mediated through inverses (e.g. `R∘S ⊑ T` plus `T⁻∘X ⊑ S`) goes
/// undetected and the per-role automata unfolding would not terminate.
#[derive(Default, Debug, Clone)]
pub struct RoleGraph {
    nodes: FxSet<Role>,
    out_edges: FxMap<Role, FxSet<Role>>,
}

impl RoleGraph {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_node(&mut self, r: Role) {
        self.nodes.insert(r);
        self.out_edges.entry(r).or_default();
    }

    /// Record `smaller ≺ larger`. No-op if `smaller == larger`.
    pub fn add_constraint(&mut self, smaller: Role, larger: Role) {
        if smaller == larger {
            return;
        }
        self.add_node(smaller);
        self.add_node(larger);
        self.out_edges.entry(smaller).or_default().insert(larger);
    }

    pub fn nodes(&self) -> impl Iterator<Item = Role> + '_ {
        self.nodes.iter().copied()
    }

    pub fn neighbors(&self, r: Role) -> impl Iterator<Item = Role> + '_ {
        self.out_edges
            .get(&r)
            .into_iter()
            .flat_map(|s| s.iter().copied())
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn edge_count(&self) -> usize {
        self.out_edges.values().map(|s| s.len()).sum()
    }

    /// Build the constraint graph from `ontology`'s RBox using `eq` to
    /// canonicalize equivalent roles down to their class representatives.
    ///
    /// Equivalence-class quotienting matters here: without it, the cycle
    /// implied by `R ≡ S` (which is `R ⊑ S, S ⊑ R`) would be flagged as
    /// non-regular even though the calculus permits it. Canonicalizing
    /// before adding constraints means cycles within an equivalence class
    /// vanish (constraints between identical reps are no-ops) while cycles
    /// across classes still produce the expected error.
    ///
    /// Returns [`RegularityError::NonRegularChain`] up front if any RIA's
    /// chain has a structurally non-regular shape *after* canonicalization.
    /// Cycle detection runs via [`check_regularity`] over the returned
    /// graph.
    pub fn from_ontology(
        ontology: &Ontology,
        eq: &EquivalenceTable,
    ) -> Result<Self, RegularityError> {
        Self::build(ontology.axioms(), eq)
    }

    /// Pre-filtered slice variant of [`Self::from_ontology`]. Same
    /// data shape; just iterates only the role-relevant subset.
    pub fn from_role_axioms(
        role_axioms: &[(AxiomId, &Axiom)],
        eq: &EquivalenceTable,
    ) -> Result<Self, RegularityError> {
        Self::build(role_axioms.iter().map(|(id, a)| (*id, *a)), eq)
    }

    fn build<'a>(
        axioms: impl Iterator<Item = (AxiomId, &'a Axiom)>,
        eq: &EquivalenceTable,
    ) -> Result<Self, RegularityError> {
        let mut graph = Self::new();
        for (id, axiom) in axioms {
            match axiom {
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) => {
                    let lhs = eq.representative(*lhs);
                    let rhs = eq.representative(*rhs);
                    graph.add_node(lhs);
                    graph.add_node(rhs);
                    apply_single_role_inclusion(lhs, rhs, eq, &mut graph);
                }
                Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs) => {
                    let canonical_chain: Vec<Role> =
                        chain.iter().map(|r| eq.representative(*r)).collect();
                    let canonical_rhs = eq.representative(*rhs);
                    for r in &canonical_chain {
                        graph.add_node(*r);
                    }
                    graph.add_node(canonical_rhs);
                    apply_chain_inclusion(&canonical_chain, canonical_rhs, id, eq, &mut graph)?;
                }
                Axiom::TransitiveObjectProperty(r) => {
                    graph.add_node(eq.representative(*r));
                }
                _ => {}
            }
        }
        Ok(graph)
    }
}

/// Record the inverse-closed constraint family for `smaller ≺ larger`:
/// the HKS regular-order condition (`S ≺ R ⟺ S⁻ ≺ R`) plus the implicit
/// mirrored RIA (`S⁻ ≺ R⁻`, hence also `S ≺ R⁻`). Self-edges are skipped
/// by [`RoleGraph::add_constraint`].
fn add_constraint_inverse_closed(
    smaller: Role,
    larger: Role,
    eq: &EquivalenceTable,
    graph: &mut RoleGraph,
) {
    let smaller_inv = eq.representative(smaller.invert());
    let larger_inv = eq.representative(larger.invert());
    for s in [smaller, smaller_inv] {
        for l in [larger, larger_inv] {
            graph.add_constraint(s, l);
        }
    }
}

fn apply_single_role_inclusion(lhs: Role, rhs: Role, eq: &EquivalenceTable, graph: &mut RoleGraph) {
    // [R] ⊑ [R]: trivial after canonicalization (covers both R ⊑ R and
    // R ⊑ S where R ≡ S).
    if lhs == rhs {
        return;
    }
    // [R] ⊑ [R⁻]: symmetry-style inclusion remains ≺-regular for the head.
    if lhs == eq.representative(rhs.invert()) {
        return;
    }
    add_constraint_inverse_closed(lhs, rhs, eq, graph);
}

fn apply_chain_inclusion(
    chain: &[Role],
    head: Role,
    axiom: AxiomId,
    eq: &EquivalenceTable,
    graph: &mut RoleGraph,
) -> Result<(), RegularityError> {
    let n = chain.len();

    // Single-role "chain" shouldn't occur (the loader uses
    // SubRoleExpression::Role for that), but handle it gracefully.
    if n == 1 {
        apply_single_role_inclusion(chain[0], head, eq, graph);
        return Ok(());
    }

    // Trans-style: [R] ∘ [R] ⊑ [R] (post-canonicalization).
    if n == 2 && chain[0] == head && chain[1] == head {
        return Ok(());
    }

    // Find every position at which `head` appears in the (canonicalized)
    // chain.
    let head_positions: Vec<usize> = chain
        .iter()
        .enumerate()
        .filter_map(|(i, r)| (*r == head).then_some(i))
        .collect();

    let constraint_indices: Vec<usize> = match head_positions.as_slice() {
        // No `head` in chain: every Rᵢ ≺ head.
        [] => (0..n).collect(),
        // `head` only at start: skip it; rest must be ≺ head.
        [0] => (1..n).collect(),
        // `head` only at end: skip it; rest must be ≺ head.
        [last] if *last == n - 1 => (0..n - 1).collect(),
        // Anything else (head in the middle, or multiple occurrences not
        // forming a Trans pattern) is structurally non-regular.
        _ => {
            return Err(RegularityError::NonRegularChain {
                axiom,
                chain: chain.to_vec(),
                head,
            });
        }
    };

    for i in constraint_indices {
        let inner = chain[i];
        // The shape rule promises chain[i] != head here when we've handled
        // R-prefix/-suffix above; assert defensively.
        debug_assert_ne!(
            inner, head,
            "chain entry equals head outside trans/prefix/suffix"
        );
        // NB: `inner == head⁻` is NOT special-cased — the inverse-closed
        // constraint family then contains `head ≺ head⁻` and `head⁻ ≺ head`,
        // a 2-cycle, so e.g. `R⁻ ∘ S ⊑ R` is correctly rejected by the SCC
        // check (an occurrence of the head's inverse in the body is
        // non-regular per HKS).
        add_constraint_inverse_closed(inner, head, eq, graph);
    }

    Ok(())
}

// -------------------------------------------------------------------- errors

/// Reasons an ontology's RBox fails the regularity check.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum RegularityError {
    /// A chain RIA has a structurally non-regular shape — `R` appears in
    /// the middle of its own chain, or there are multiple non-endpoint
    /// occurrences.
    NonRegularChain {
        axiom: AxiomId,
        chain: Vec<Role>,
        head: Role,
    },
    /// The constraint graph contains a strongly-connected component of more
    /// than one role, meaning no strict partial order ≺ can satisfy every
    /// `Sᵢ ≺ Rᵢ` constraint. The vector lists the roles in the cycle in a
    /// deterministic order (encounter order during Tarjan's algorithm).
    Cycle { roles: Vec<Role> },
}

impl fmt::Display for RegularityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonRegularChain { axiom, chain, head } => {
                write!(
                    f,
                    "non-regular chain in axiom {axiom:?}: head {head:?} appears in a non-endpoint position of chain {chain:?}"
                )
            }
            Self::Cycle { roles } => {
                write!(
                    f,
                    "role-hierarchy cycle: no strict partial order ≺ can satisfy the implied constraints among {roles:?}"
                )
            }
        }
    }
}

impl std::error::Error for RegularityError {}

// ----------------------------------------------------------------- SCC + check

/// Iterative Tarjan strongly-connected-components.
///
/// Recursion-free to avoid stack-overflow on pathological RBoxes (SNOMED's
/// 350k+ roles, for instance). Returns SCCs in reverse-topological order
/// of the condensation; nodes within each SCC are emitted in the order
/// Tarjan's stack pops them, which is deterministic given an `FxMap`-backed
/// graph.
pub(crate) fn tarjan_scc(graph: &RoleGraph) -> Vec<Vec<Role>> {
    #[derive(Copy, Clone)]
    struct NodeState {
        index: u32,
        lowlink: u32,
        on_stack: bool,
    }

    let mut state: FxMap<Role, NodeState> = FxMap::default();
    let mut stack: Vec<Role> = Vec::new();
    let mut sccs: Vec<Vec<Role>> = Vec::new();
    let mut next_index: u32 = 0;

    // (node, neighbour-iterator index): the iterative analogue of the
    // recursive `strongconnect(v)` body.
    enum Step {
        Visit(Role),
        Resume { v: Role, ni: usize },
    }

    // Materialize each adjacency list once. Rebuilding it for every resumed
    // neighbor would make a dense component quadratic in its edge count.
    let adjacency: FxMap<Role, Vec<Role>> = graph
        .nodes()
        .map(|role| (role, graph.neighbors(role).collect()))
        .collect();

    for start in graph.nodes() {
        if state.contains_key(&start) {
            continue;
        }

        let mut work: Vec<Step> = vec![Step::Visit(start)];

        while let Some(step) = work.pop() {
            match step {
                Step::Visit(v) => {
                    state.insert(
                        v,
                        NodeState {
                            index: next_index,
                            lowlink: next_index,
                            on_stack: true,
                        },
                    );
                    next_index += 1;
                    stack.push(v);
                    work.push(Step::Resume { v, ni: 0 });
                }
                Step::Resume { v, ni } => {
                    let neighbors = &adjacency[&v];
                    if ni < neighbors.len() {
                        let w = neighbors[ni];
                        // Schedule the next neighbour iteration first; that
                        // way when we pop later, we resume from ni + 1.
                        work.push(Step::Resume { v, ni: ni + 1 });
                        match state.get(&w).copied() {
                            None => {
                                work.push(Step::Visit(w));
                            }
                            Some(ws) => {
                                if ws.on_stack {
                                    let vs = state.get_mut(&v).unwrap();
                                    vs.lowlink = vs.lowlink.min(ws.index);
                                }
                                // else: already in a finished SCC; skip.
                            }
                        }
                    } else {
                        // All neighbours processed; before `Resume` was
                        // pushed back onto the work list, child visits
                        // finished and updated v's lowlink via a final
                        // post-visit propagation. We perform that
                        // propagation now using the children's recorded
                        // lowlinks.
                        let mut vlow = state[&v].lowlink;
                        for w in neighbors {
                            if let Some(ws) = state.get(w)
                                && ws.on_stack
                            {
                                vlow = vlow.min(ws.lowlink);
                            }
                        }
                        let vs = state.get_mut(&v).unwrap();
                        vs.lowlink = vlow;

                        if vs.lowlink == vs.index {
                            let mut scc = Vec::new();
                            loop {
                                let w = stack.pop().expect("non-empty SCC stack");
                                state.get_mut(&w).unwrap().on_stack = false;
                                scc.push(w);
                                if w == v {
                                    break;
                                }
                            }
                            sccs.push(scc);
                        }
                    }
                }
            }
        }
    }

    sccs
}

/// Run Tarjan's algorithm; return an error if any SCC contains more than
/// one role (a non-trivial cycle).
pub fn check_regularity(graph: &RoleGraph) -> Result<(), RegularityError> {
    for scc in tarjan_scc(graph) {
        if scc.len() > 1 {
            return Err(RegularityError::Cycle { roles: scc });
        }
    }
    Ok(())
}

// ----------------------------------------------------------------------- tests

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{RoleName, SubRoleExpression};

    fn r(name: RoleName) -> Role {
        Role::Atomic(name)
    }

    fn rinv(name: RoleName) -> Role {
        Role::Inverse(name)
    }

    fn intern_role(o: &mut Ontology, name: &str) -> RoleName {
        o.interner_mut().intern_role(name)
    }

    // -------------------------------------------------- shape-level checks

    #[test]
    fn empty_ontology_is_regular() {
        let o = Ontology::new();
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        check_regularity(&g).unwrap();
        assert_eq!(g.node_count(), 0);
        assert_eq!(g.edge_count(), 0);
    }

    #[test]
    fn single_inclusion_passes() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "R");
        let b = intern_role(&mut o, "S");
        // R ⊑ S
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        check_regularity(&g).unwrap();
        // Inverse-closed: R ≺ S, R⁻ ≺ S, R ≺ S⁻, R⁻ ≺ S⁻.
        assert_eq!(g.edge_count(), 4);
    }

    #[test]
    fn self_inclusion_adds_no_constraint() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "R");
        // R ⊑ R
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(a),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        assert_eq!(g.edge_count(), 0);
        check_regularity(&g).unwrap();
    }

    #[test]
    fn inverse_inclusion_adds_no_constraint() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "R");
        // R ⊑ R⁻ — symmetric-style; ≺-regular for the head.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            rinv(a),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        assert_eq!(g.edge_count(), 0);
        check_regularity(&g).unwrap();
    }

    #[test]
    fn transitivity_axiom_adds_no_constraint() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(a)));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        assert_eq!(g.edge_count(), 0);
        check_regularity(&g).unwrap();
    }

    #[test]
    fn trans_chain_form_adds_no_constraint() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "R");
        // R ∘ R ⊑ R explicitly via chain syntax.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(a)]),
            r(a),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        assert_eq!(g.edge_count(), 0);
        check_regularity(&g).unwrap();
    }

    #[test]
    fn valid_chain_with_no_head_recurrence() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "A");
        let b = intern_role(&mut o, "B");
        let c = intern_role(&mut o, "C");
        // A ∘ B ⊑ C
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(b)]),
            r(c),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        // Two inner roles x inverse-closed constraint families of 4.
        assert_eq!(g.edge_count(), 8);
        check_regularity(&g).unwrap();
    }

    #[test]
    fn valid_chain_with_head_prefix() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "A");
        let b = intern_role(&mut o, "B");
        // A ∘ B ⊑ A — head as prefix; only B is constrained.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(b)]),
            r(a),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        // Inverse-closed family for B ≺ A; never A ≺ A.
        assert_eq!(g.edge_count(), 4);
        assert!(g.neighbors(r(b)).any(|x| x == r(a)));
        check_regularity(&g).unwrap();
    }

    #[test]
    fn valid_chain_with_head_suffix() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "A");
        let b = intern_role(&mut o, "B");
        // B ∘ A ⊑ A — head as suffix.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(b), r(a)]),
            r(a),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        // Inverse-closed family for B ≺ A.
        assert_eq!(g.edge_count(), 4);
        check_regularity(&g).unwrap();
    }

    #[test]
    fn rejects_chain_with_head_in_middle() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "A");
        let b = intern_role(&mut o, "B");
        let c = intern_role(&mut o, "C");
        // B ∘ A ∘ C ⊑ A — A appears in middle position; non-regular shape.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(b), r(a), r(c)]),
            r(a),
        ));
        let err = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap_err();
        match err {
            RegularityError::NonRegularChain { head, .. } => assert_eq!(head, r(a)),
            other => panic!("wrong error: {other:?}"),
        }
    }

    #[test]
    fn rejects_chain_with_head_in_two_non_endpoint_spots() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "A");
        let b = intern_role(&mut o, "B");
        // B ∘ A ∘ B ∘ A ⊑ A — head in middle and at end.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(b), r(a), r(b), r(a)]),
            r(a),
        ));
        assert!(matches!(
            RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap_err(),
            RegularityError::NonRegularChain { .. }
        ));
    }

    // -------------------------------------------------- cycle detection

    #[test]
    fn unquotiented_strict_order_cycle_is_rejected() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "A");
        let b = intern_role(&mut o, "B");
        // A ⊑ B
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        // B ⊑ A — forms a cycle on the strict order.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(b)),
            r(a),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        let err = check_regularity(&g).unwrap_err();
        match err {
            RegularityError::Cycle { roles } => {
                // The inverse-closed constraints put the inverse twins in
                // the same SCC: {A, B, A⁻, B⁻}.
                assert_eq!(roles.len(), 4);
                let mut s: Vec<Role> = roles;
                s.sort();
                assert_eq!(s, vec![r(a), r(b), rinv(a), rinv(b)]);
            }
            other => panic!("wrong error: {other:?}"),
        }
    }

    #[test]
    fn rejects_three_role_cycle_through_chain() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "A");
        let b = intern_role(&mut o, "B");
        let c = intern_role(&mut o, "C");
        // A ⊑ B
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        // B ⊑ C
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(b)),
            r(c),
        ));
        // C ∘ X ⊑ A where X is some other role — forces C ≺ A and X ≺ A,
        // closing the cycle A ≺ B ≺ C ≺ A.
        let x = intern_role(&mut o, "X");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(c), r(x)]),
            r(a),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        let err = check_regularity(&g).unwrap_err();
        assert!(matches!(err, RegularityError::Cycle { .. }));
    }

    #[test]
    fn complex_regular_hierarchy_passes() {
        let mut o = Ontology::new();
        let has_parent = intern_role(&mut o, "hasParent");
        let has_ancestor = intern_role(&mut o, "hasAncestor");
        let has_grandparent = intern_role(&mut o, "hasGrandparent");
        // hasParent ⊑ hasAncestor
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(has_parent)),
            r(has_ancestor),
        ));
        // hasAncestor transitive
        o.add_axiom(Axiom::TransitiveObjectProperty(r(has_ancestor)));
        // hasParent ∘ hasParent ⊑ hasGrandparent
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(has_parent), r(has_parent)]),
            r(has_grandparent),
        ));
        let g = RoleGraph::from_ontology(&o, &EquivalenceTable::new()).unwrap();
        check_regularity(&g).unwrap();
        // hasParent ≺ hasAncestor (from inclusion) AND hasParent ≺ hasGrandparent (from chain).
        assert!(g.neighbors(r(has_parent)).any(|x| x == r(has_ancestor)));
        assert!(g.neighbors(r(has_parent)).any(|x| x == r(has_grandparent)));
    }

    #[test]
    fn determinism_repeats_yield_identical_graphs() {
        // Build the same ontology twice; the resulting graphs must compare
        // structurally equal (FxMap insertion order discipline).
        let build = || {
            let mut o = Ontology::new();
            let a = intern_role(&mut o, "A");
            let b = intern_role(&mut o, "B");
            let c = intern_role(&mut o, "C");
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(r(a)),
                r(b),
            ));
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![r(a), r(c)]),
                r(b),
            ));
            o.add_axiom(Axiom::TransitiveObjectProperty(r(b)));
            o
        };
        let eq = EquivalenceTable::new();
        let g1 = RoleGraph::from_ontology(&build(), &eq).unwrap();
        let g2 = RoleGraph::from_ontology(&build(), &eq).unwrap();
        let nodes1: Vec<Role> = g1.nodes().collect();
        let nodes2: Vec<Role> = g2.nodes().collect();
        assert_eq!(nodes1, nodes2);
        for n in nodes1 {
            let n1: Vec<Role> = g1.neighbors(n).collect();
            let n2: Vec<Role> = g2.neighbors(n).collect();
            assert_eq!(n1, n2, "neighbour order diverged for {n:?}");
        }
    }

    #[test]
    fn tarjan_handles_self_loop_silently() {
        // R ≺ R isn't representable (add_constraint dedupes), but if we
        // somehow had an explicit self-edge, Tarjan should report a
        // singleton SCC and check_regularity should accept it.
        let mut g = RoleGraph::new();
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "R");
        g.add_node(r(a));
        // Forcibly inject a self-edge — exercises the on_stack branch.
        g.out_edges.entry(r(a)).or_default().insert(r(a));
        // Tarjan would normally place R in a single-element SCC.
        // check_regularity rejects only SCCs of size > 1.
        check_regularity(&g).unwrap();
    }
}
