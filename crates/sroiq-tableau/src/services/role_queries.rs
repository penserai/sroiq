//! Fast-path object-property query acceleration (`object_property_values` and
//! `is_related`) via:
//! 1. Exact asserted RBox-DFA closure (100% sound positive acceptance in O(degree)),
//! 2. Single-run saturated base-tableau model non-entailment pruning (100% sound
//!    negative pruning via the compiled RBox minimal DFAs), and
//! 3. Session-level result caching (invalidated on every ontology mutation).

use super::*;
use crate::input_validation::validate_query_role;
use sroiq_rbox::{CompiledRBox, StateId};
use std::collections::VecDeque;

#[derive(Debug)]
struct RoleEdgeGraph {
    /// Canonicalized directed adjacency: `u -> [(rep(r), v), ...]`.
    /// Every asserted or model edge `(u, r, v)` also stores `(v, rep(r^-), u)`.
    edges: FxMap<u32, Vec<(Role, u32)>>,
    node_of_ind: FxMap<IndividualName, u32>,
    inds_of_node: FxMap<u32, Vec<IndividualName>>,
    /// Canonical representatives of roles declared `ReflexiveObjectProperty`
    /// (closed upward under `rbox.closure`).
    reflexive_roles: FxSet<Role>,
    /// Direct `ObjectHasSelf(r)` on specific nodes `(node, rep(r))`.
    self_loops: FxSet<(u32, Role)>,
}

impl RoleEdgeGraph {
    fn add_directed_pair(&mut self, u: u32, role: Role, v: u32, rbox: &CompiledRBox) {
        let r_rep = rbox.equivalence.representative(role);
        let r_inv_rep = rbox.equivalence.representative(role.invert());
        self.edges.entry(u).or_default().push((r_rep, v));
        self.edges.entry(v).or_default().push((r_inv_rep, u));
    }

    fn finalize(&mut self) {
        for adj in self.edges.values_mut() {
            adj.sort_unstable();
            adj.dedup();
        }
        for inds in self.inds_of_node.values_mut() {
            inds.sort_unstable();
            inds.dedup();
        }
    }

    /// Compute all public named individuals `o` reachable from `subject` via
    /// `role` under the exact compiled RBox DFA (including inverses, symmetric
    /// roles, sub-roles, transitivity, role chains, reflexive roles, and
    /// `owl:topObjectProperty`).
    fn reachable(
        &self,
        subject: IndividualName,
        role: Role,
        rbox: &CompiledRBox,
        interner: &sroiq_syntax::Interner,
        public_inds: &[IndividualName],
    ) -> BTreeSet<IndividualName> {
        if is_top_object_property(role, rbox, interner) {
            return public_inds.iter().copied().collect();
        }
        let Some(&start_node) = self.node_of_ind.get(&subject) else {
            return BTreeSet::new();
        };

        let q_rep = rbox.equivalence.representative(role);
        let mut reached_nodes: FxSet<u32> = FxSet::default();

        if self.reflexive_roles.contains(&q_rep) || self.self_loops.contains(&(start_node, q_rep)) {
            reached_nodes.insert(start_node);
        }

        if let Some(dfa) = rbox.dfas.for_role(q_rep, &rbox.equivalence)
            && let Some(init) = dfa.initial()
        {
            let mut visited: FxSet<(u32, StateId)> = FxSet::default();
            let mut queue: VecDeque<(u32, StateId)> = VecDeque::new();
            visited.insert((start_node, init));
            queue.push_back((start_node, init));
            if dfa.accepts_state(init) {
                reached_nodes.insert(start_node);
            }

            while let Some((node, state)) = queue.pop_front() {
                if let Some(adj) = self.edges.get(&node) {
                    for &(edge_role, next_node) in adj {
                        if let Some(next_state) = dfa.step(state, edge_role)
                            && visited.insert((next_node, next_state))
                        {
                            if dfa.accepts_state(next_state) {
                                reached_nodes.insert(next_node);
                            }
                            queue.push_back((next_node, next_state));
                        }
                    }
                }
                // Advance DFA via implicit reflexive / ObjectHasSelf loops on `node`.
                if let Some(trans) = dfa.transitions_from(state) {
                    for (&tr_role, &next_state) in trans {
                        if (self.reflexive_roles.contains(&tr_role)
                            || self.self_loops.contains(&(node, tr_role)))
                            && visited.insert((node, next_state))
                        {
                            if dfa.accepts_state(next_state) {
                                reached_nodes.insert(node);
                            }
                            queue.push_back((node, next_state));
                        }
                    }
                }
            }
        } else if let Some(adj) = self.edges.get(&start_node) {
            // Simple role with no RBox DFA entry: direct 1-hop match on canonical rep.
            for &(edge_role, next_node) in adj {
                if edge_role == q_rep {
                    reached_nodes.insert(next_node);
                }
            }
        }

        let mut out = BTreeSet::new();
        for node in reached_nodes {
            if let Some(inds) = self.inds_of_node.get(&node) {
                for &ind in inds {
                    if interner.is_named_individual(ind) {
                        out.insert(ind);
                    }
                }
            }
        }
        out
    }
}

/// Session-scoped index accelerating `object_property_values` and `is_related`.
#[derive(Debug)]
pub(super) struct RoleQueryIndex {
    public_inds: Vec<IndividualName>,
    asserted: RoleEdgeGraph,
    base_model: Option<RoleEdgeGraph>,
    /// True when the base saturated tableau contained at least one blocked
    /// anonymous node. When `true`, `base_model` is still 100% exact for all
    /// simple roles (named individuals are never blocked), and conservatively
    /// skipped for complex roles.
    base_model_has_blocked: bool,
    values_cache: std::sync::Mutex<FxMap<(IndividualName, Role), BTreeSet<IndividualName>>>,
}

impl RoleQueryIndex {
    fn base_model_for_role(&self, role: Role, rbox: &CompiledRBox) -> Option<&RoleEdgeGraph> {
        let model = self.base_model.as_ref()?;
        if !self.base_model_has_blocked || rbox.is_simple(role) {
            Some(model)
        } else {
            None
        }
    }
}

fn is_top_object_property(
    role: Role,
    rbox: &CompiledRBox,
    interner: &sroiq_syntax::Interner,
) -> bool {
    let rep = rbox.equivalence.representative(role);
    let check_name = |r: Role| {
        r.name()
            .is_some_and(|n| interner.resolve_role(n) == Some(crate::builtins::TOP))
    };
    role.is_universal()
        || rep.is_universal()
        || check_name(role)
        || check_name(rep)
}

fn collect_reflexive_roles(ontology: &Ontology, rbox: &CompiledRBox) -> FxSet<Role> {
    let mut reflexive: FxSet<Role> = FxSet::default();
    for (_, axiom) in ontology.axioms() {
        if let Axiom::ReflexiveObjectProperty(r) = axiom {
            let rep = rbox.equivalence.representative(*r);
            reflexive.insert(rep);
            reflexive.insert(rbox.equivalence.representative(r.invert()));
            for sup in rbox.closure.supers_of(rep, &rbox.equivalence) {
                reflexive.insert(sup);
                reflexive.insert(rbox.equivalence.representative(sup.invert()));
            }
        }
    }
    reflexive
}

fn build_asserted_role_graph(
    compiled: &CompiledOntology,
    public_inds: &[IndividualName],
) -> RoleEdgeGraph {
    let ontology = &compiled.source_ontology;
    let rbox = &compiled.rbox;

    // Union-Find for asserted SameIndividual axioms.
    let mut parent: FxMap<IndividualName, IndividualName> = FxMap::default();
    for &ind in public_inds {
        parent.insert(ind, ind);
    }
    fn find(
        parent: &mut FxMap<IndividualName, IndividualName>,
        x: IndividualName,
    ) -> IndividualName {
        let p = *parent.entry(x).or_insert(x);
        if p == x {
            return x;
        }
        let root = find(parent, p);
        parent.insert(x, root);
        root
    }
    for (_, axiom) in ontology.axioms() {
        if let Axiom::SameIndividual(inds) = axiom
            && let Some(&first) = inds.first()
        {
            let r0 = find(&mut parent, first);
            for &other in &inds[1..] {
                let r1 = find(&mut parent, other);
                if r0 != r1 {
                    parent.insert(r1, r0);
                }
            }
        }
    }

    let mut graph = RoleEdgeGraph {
        edges: FxMap::default(),
        node_of_ind: FxMap::default(),
        inds_of_node: FxMap::default(),
        reflexive_roles: collect_reflexive_roles(ontology, rbox),
        self_loops: FxSet::default(),
    };

    for &ind in public_inds {
        let root = find(&mut parent, ind).as_u32();
        graph.node_of_ind.insert(ind, root);
        graph.inds_of_node.entry(root).or_default().push(ind);
    }

    for (_, axiom) in ontology.axioms() {
        match axiom {
            Axiom::ObjectPropertyAssertion(role, s, o) => {
                let u = find(&mut parent, *s).as_u32();
                let v = find(&mut parent, *o).as_u32();
                graph.add_directed_pair(u, *role, v, rbox);
            }
            Axiom::ClassAssertion(Concept::HasSelf(role), ind) => {
                let u = find(&mut parent, *ind).as_u32();
                let rep = rbox.equivalence.representative(*role);
                graph.self_loops.insert((u, rep));
                graph
                    .self_loops
                    .insert((u, rbox.equivalence.representative(role.invert())));
            }
            _ => {}
        }
    }

    graph.finalize();
    graph
}

fn build_base_model_role_graph(
    session: &ReasonerSession,
    public_inds: &[IndividualName],
) -> (Option<RoleEdgeGraph>, bool) {
    let compiled = session.compiled();
    let rbox = &compiled.rbox;
    let Ok((base_reasoner, verdict)) = AlchReasoner::seeded_to_saturation_configured(
        Arc::clone(compiled),
        session.forall_mode,
        session.population_reasoning,
        session.reasoning_limits,
        Arc::clone(&session.process_admission),
        None,
    ) else {
        return (None, false);
    };

    let t = &base_reasoner.tableau;
    if verdict != Consistency::Consistent
        || t.had_datatype_choice
        || t.had_checker_error
        || t.had_incomplete_datatype_refutation
        || t.had_incomplete_role_provenance
    {
        return (None, false);
    }

    let mut has_blocked = false;
    let mut graph = RoleEdgeGraph {
        edges: FxMap::default(),
        node_of_ind: FxMap::default(),
        inds_of_node: FxMap::default(),
        reflexive_roles: collect_reflexive_roles(&compiled.source_ontology, rbox),
        self_loops: FxSet::default(),
    };

    let mut dense_node_id: FxMap<NodeId, u32> = FxMap::default();
    let mut intern_node = |n: NodeId| -> u32 {
        let next = dense_node_id.len() as u32;
        *dense_node_id.entry(n).or_insert(next)
    };

    for &ind in public_inds {
        if let Some(node) = t.abox.node_for_individual(ind) {
            let nid = intern_node(node);
            graph.node_of_ind.insert(ind, nid);
            graph.inds_of_node.entry(nid).or_default().push(ind);
        }
    }

    for (node_id, _node) in t.abox.nodes() {
        if crate::blocking::is_blocked(t, node_id) {
            has_blocked = true;
        }
        let u = intern_node(node_id);
        for (role, target_id) in t.abox.edges().outgoing(node_id) {
            let v = intern_node(target_id);
            graph.add_directed_pair(u, role, v, rbox);
        }
    }

    graph.finalize();
    (Some(graph), has_blocked)
}

impl ReasonerSession {
    pub(super) fn role_query_index(&self) -> &Arc<RoleQueryIndex> {
        self.cached_role_index.get_or_init(|| {
            let public_inds = self.public_named_individuals();
            let asserted = build_asserted_role_graph(self.compiled(), &public_inds);
            let (base_model, base_model_has_blocked) =
                build_base_model_role_graph(self, &public_inds);
            Arc::new(RoleQueryIndex {
                public_inds,
                asserted,
                base_model,
                base_model_has_blocked,
                values_cache: std::sync::Mutex::new(FxMap::default()),
            })
        })
    }

    /// Fast-path exact implementation of [`Self::is_related`].
    pub(super) fn fast_is_related(
        &self,
        subject: IndividualName,
        role: Role,
        object: IndividualName,
    ) -> Result<bool, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, subject, "is_related subject")?;
        validate_query_role(interner, role, "is_related role")?;
        validate_query_individual(interner, object, "is_related object")?;
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(true),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }

        let rbox = &self.compiled().rbox;
        if !is_top_object_property(role, rbox, interner)
            && let Some(rl) = self.rl_program_if_exact(None)?
        {
            let holds = match role {
                Role::Atomic(rn) => rl.has_role_assertion(rn, subject, object),
                Role::Inverse(rn) => rl.has_role_assertion(rn, object, subject),
                Role::Top => true,
            };
            return Ok(holds);
        }

        let index = self.role_query_index();
        if let Ok(cache) = index.values_cache.lock()
            && let Some(vals) = cache.get(&(subject, role))
        {
            return Ok(vals.contains(&object));
        }

        let sure = index
            .asserted
            .reachable(subject, role, rbox, interner, &index.public_inds);
        if sure.contains(&object) {
            return Ok(true);
        }
        if let Some(model) = index.base_model_for_role(role, rbox) {
            let in_model = model.reachable(subject, role, rbox, interner, &index.public_inds);
            if !in_model.contains(&object) {
                return Ok(false);
            }
        }
        self.is_instance_of(subject, &Concept::exists(role, Concept::nominal(object)))
    }

    /// Fast-path exact implementation of [`Self::object_property_values`].
    pub(super) fn fast_object_property_values(
        &self,
        subject: IndividualName,
        role: Role,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        let interner = self.compiled().source_ontology.interner();
        validate_query_individual(interner, subject, "object_property_values subject")?;
        validate_query_role(interner, role, "object_property_values role")?;
        match self.check_consistency() {
            Consistency::Inconsistent => {
                return Ok(self.public_named_individuals().into_iter().collect());
            }
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }

        let rbox = &self.compiled().rbox;
        if !is_top_object_property(role, rbox, interner)
            && let Some(rl) = self.rl_program_if_exact(None)?
        {
            let mut out = BTreeSet::new();
            rl.for_each_role_target(role, subject, |o| {
                if interner.is_named_individual(o) {
                    out.insert(o);
                }
            });
            return Ok(out);
        }

        let index = self.role_query_index();
        if let Ok(cache) = index.values_cache.lock()
            && let Some(cached) = cache.get(&(subject, role))
        {
            return Ok(cached.clone());
        }

        let mut out = index
            .asserted
            .reachable(subject, role, rbox, interner, &index.public_inds);

        let candidates: Vec<IndividualName> =
            if let Some(model) = index.base_model_for_role(role, rbox) {
                model
                    .reachable(subject, role, rbox, interner, &index.public_inds)
                    .into_iter()
                    .filter(|o| !out.contains(o))
                    .collect()
            } else {
                index
                    .public_inds
                    .iter()
                    .copied()
                    .filter(|o| !out.contains(o))
                    .collect()
            };

        for object in candidates {
            if self.is_instance_of(subject, &Concept::exists(role, Concept::nominal(object)))? {
                out.insert(object);
            }
        }

        if let Ok(mut cache) = index.values_cache.lock() {
            cache.insert((subject, role), out.clone());
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::precondition::AboxDelta;

    #[test]
    fn fast_object_property_values_preserves_disjunctive_non_entailment_and_functional_merges() {
        let mut ont = Ontology::new();
        let r = Role::Atomic(ont.interner_mut().intern_role("http://ex/r"));
        let f = Role::Atomic(ont.interner_mut().intern_role("http://ex/f"));
        let a = ont.interner_mut().intern_individual("http://ex/a");
        let b = ont.interner_mut().intern_individual("http://ex/b");
        let c = ont.interner_mut().intern_individual("http://ex/c");
        let d = ont.interner_mut().intern_individual("http://ex/d");

        // Disjunction: a ∈ (∃r.{b} ⊔ ∃r.{c}) — in any single base model either
        // r(a, b) or r(a, c) holds, yet NEITHER is entailed in all models!
        ont.add_axiom(Axiom::ClassAssertion(
            Concept::or(vec![
                Concept::exists(r, Concept::nominal(b)),
                Concept::exists(r, Concept::nominal(c)),
            ]),
            a,
        ));
        // Functional merge: f(a, b) ∧ f(a, d) ∧ Func(f) => b = d, and r(b, c) => r(d, c)!
        ont.add_axiom(Axiom::FunctionalObjectProperty(f));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(f, a, b));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(f, a, d));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(r, b, c));

        let session = ReasonerSession::from_ontology(ont).unwrap();

        // Neither b nor c is entailed as r-successor of a.
        assert!(session.object_property_values(a, r).unwrap().is_empty());
        assert!(!session.is_related(a, r, b).unwrap());
        assert!(!session.is_related(a, r, c).unwrap());

        // Functional merge entails r(d, c).
        let d_vals = session.object_property_values(d, r).unwrap();
        assert_eq!(d_vals, BTreeSet::from([c]));
        assert!(session.is_related(d, r, c).unwrap());
    }

    #[test]
    fn fast_object_property_values_invalidates_cache_on_abox_delta() {
        let mut ont = Ontology::new();
        let p = Role::Atomic(ont.interner_mut().intern_role("http://ex/p"));
        let a = ont.interner_mut().intern_individual("http://ex/a");
        let b = ont.interner_mut().intern_individual("http://ex/b");

        let mut session = ReasonerSession::from_ontology(ont).unwrap();
        assert!(session.object_property_values(a, p).unwrap().is_empty());

        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![Axiom::ObjectPropertyAssertion(p, a, b)],
                removes: vec![],
            })
            .unwrap();
        assert_eq!(
            session.object_property_values(a, p).unwrap(),
            BTreeSet::from([b])
        );

        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: vec![Axiom::ObjectPropertyAssertion(p, a, b)],
            })
            .unwrap();
        assert!(session.object_property_values(a, p).unwrap().is_empty());
    }
}
