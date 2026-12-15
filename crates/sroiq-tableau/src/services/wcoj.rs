//! Worst-Case Optimal Join (Leapfrog Triejoin, Veldhuizen 2014) over entailed
//! OWL 2 DL (`SROIQ(D)`) SPARQL-OWL conjunctive queries.
//!
//! For cyclic multi-way object-property conjunctive queries (such as triangles
//! `R(x, y) ∧ S(y, z) ∧ T(x, z)`, `LUBM-Q9`, or `k`-cliques), binary join
//! plans can materialize `O(N²)` intermediate pairs even when the output is
//! small. Leapfrog Triejoin binds one variable at a time by intersecting all
//! sorted unary class extensions and bound-neighbor role adjacency lists
//! simultaneously via galloping (exponential) `seek()`, matching the
//! Atserias–Grohe–Marx (AGM) worst-case optimal bound `O(N^{3/2} log N)` on
//! triangles with zero intermediate pair materialization.

use std::collections::{BTreeMap, BTreeSet};

use sroiq_syntax::{FxMap, FxSet, IndividualName, Role};

use super::ReasonerSession;
use super::cq::{IndividualTerm, QueryAtom, QueryValue, QueryVar};
use crate::cancel::CancellationToken;
use crate::reasoner::ReasonerError;

/// Sorted slice cursor supporting `O(log d)` galloping (exponential) `seek`.
struct SliceIter<'a> {
    data: &'a [IndividualName],
    pos: usize,
}

impl<'a> SliceIter<'a> {
    #[inline]
    fn new(data: &'a [IndividualName]) -> Self {
        Self { data, pos: 0 }
    }

    #[inline]
    fn at_end(&self) -> bool {
        self.pos >= self.data.len()
    }

    #[inline]
    fn key(&self) -> IndividualName {
        self.data[self.pos]
    }

    #[inline]
    fn next(&mut self) {
        self.pos += 1;
    }

    /// Advance `pos` to the first element `>= target` using exponential
    /// (galloping) search followed by binary search (`O(log(Δpos))`).
    #[inline]
    fn seek(&mut self, target: IndividualName) {
        if self.pos >= self.data.len() || self.data[self.pos] >= target {
            return;
        }
        let mut step = 1usize;
        let len = self.data.len();
        let mut lo = self.pos;
        while lo + step < len && self.data[lo + step] < target {
            lo += step;
            step <<= 1;
        }
        let hi = (lo + step).min(len);
        let rel = self.data[lo..hi].partition_point(|&x| x < target);
        self.pos = lo + rel;
    }
}

/// Multi-way Leapfrog intersection over `k >= 1` sorted `SliceIter`s.
/// Invokes `emit(ind)` for every `IndividualName` present in ALL iterators in
/// ascending order, aborting early if `emit` returns `Err` or `Ok(false)`.
fn leapfrog_intersect<F>(mut iters: Vec<SliceIter<'_>>, mut emit: F) -> Result<(), ReasonerError>
where
    F: FnMut(IndividualName) -> Result<bool, ReasonerError>,
{
    if iters.is_empty() || iters.iter().any(SliceIter::at_end) {
        return Ok(());
    }
    if iters.len() == 1 {
        let it = &iters[0];
        for &val in &it.data[it.pos..] {
            if !emit(val)? {
                break;
            }
        }
        return Ok(());
    }

    iters.sort_unstable_by_key(SliceIter::key);
    let k = iters.len();
    let mut p = 0usize;
    let mut max_key = iters[k - 1].key();

    loop {
        let cur_key = iters[p].key();
        if cur_key == max_key {
            if !emit(cur_key)? {
                return Ok(());
            }
            iters[p].next();
            if iters[p].at_end() {
                return Ok(());
            }
            max_key = iters[p].key();
            p = (p + 1) % k;
        } else {
            iters[p].seek(max_key);
            if iters[p].at_end() {
                return Ok(());
            }
            max_key = iters[p].key();
            p = (p + 1) % k;
        }
    }
}

/// Detect whether `atoms` is a pure individual-variable cyclic BGP eligible
/// for Worst-Case Optimal Leapfrog Triejoin (all `Class` / `ObjectProperty`
/// atoms, ≥ 3 individual variables, and at least one cycle in the variable
/// adjacency graph).
pub(super) fn is_cyclic_wcoj_eligible(atoms: &[QueryAtom]) -> bool {
    let mut vars: FxSet<QueryVar> = FxSet::default();
    let mut edges: BTreeSet<(QueryVar, QueryVar)> = BTreeSet::new();

    for atom in atoms {
        match atom {
            QueryAtom::Class(_, IndividualTerm::Var(v)) => {
                vars.insert(*v);
            }
            QueryAtom::Class(_, IndividualTerm::Constant(_)) => {}
            QueryAtom::ObjectProperty(_, s, o) => match (s, o) {
                (IndividualTerm::Var(u), IndividualTerm::Var(v)) => {
                    vars.insert(*u);
                    vars.insert(*v);
                    if u != v {
                        let pair = if u < v { (*u, *v) } else { (*v, *u) };
                        edges.insert(pair);
                    }
                }
                (IndividualTerm::Var(u), IndividualTerm::Constant(_))
                | (IndividualTerm::Constant(_), IndividualTerm::Var(u)) => {
                    vars.insert(*u);
                }
                _ => {}
            },
            _ => return false,
        }
    }

    if vars.len() < 3 || edges.len() < 3 {
        return false;
    }

    // Undirected graph has a cycle iff |E| > |V| - (# connected components).
    let mut adj: FxMap<QueryVar, Vec<QueryVar>> = FxMap::default();
    for &(u, v) in &edges {
        adj.entry(u).or_default().push(v);
        adj.entry(v).or_default().push(u);
    }
    let mut visited: FxSet<QueryVar> = FxSet::default();
    let mut components = 0usize;
    for &v in &vars {
        if visited.insert(v) {
            components += 1;
            let mut stack = vec![v];
            while let Some(cur) = stack.pop() {
                if let Some(nbs) = adj.get(&cur) {
                    for &nb in nbs {
                        if visited.insert(nb) {
                            stack.push(nb);
                        }
                    }
                }
            }
        }
    }
    edges.len() + components > vars.len()
}

/// Evaluate a cyclic pure-individual conjunctive query using Leapfrog Triejoin
/// over SROIQ's cached realization & `RoleQueryIndex`.
pub(super) fn evaluate_wcoj(
    session: &ReasonerSession,
    atoms: &[QueryAtom],
    distinguished: &[QueryVar],
    stop_after_first: bool,
    token: &CancellationToken,
) -> Result<BTreeSet<Vec<(QueryVar, QueryValue)>>, ReasonerError> {
    // 1. Evaluate ground atoms first.
    for atom in atoms {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        match atom {
            QueryAtom::Class(c, IndividualTerm::Constant(a)) => {
                if !session.is_instance_of(*a, c)? {
                    return Ok(BTreeSet::new());
                }
            }
            QueryAtom::ObjectProperty(
                r,
                IndividualTerm::Constant(s),
                IndividualTerm::Constant(o),
            ) => {
                if !session.is_related(*s, *r, *o)? {
                    return Ok(BTreeSet::new());
                }
            }
            _ => {}
        }
    }

    // 2. Collect unary sorted domains for every variable.
    let mut vars_set: BTreeSet<QueryVar> = BTreeSet::new();
    let mut unary_domains: BTreeMap<QueryVar, Vec<IndividualName>> = BTreeMap::new();
    let mut binary_edges: Vec<(Role, QueryVar, QueryVar)> = Vec::new();
    let mut self_loops: Vec<(Role, QueryVar)> = Vec::new();

    for atom in atoms {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        match atom {
            QueryAtom::Class(c, IndividualTerm::Var(v)) => {
                vars_set.insert(*v);
                let mut sorted: Vec<IndividualName> = session
                    .instances_of_with_cancel(c, token)?
                    .into_iter()
                    .collect();
                sorted.sort_unstable();
                intersect_domain_vec(&mut unary_domains, *v, sorted);
                if unary_domains.get(v).is_some_and(Vec::is_empty) {
                    return Ok(BTreeSet::new());
                }
            }
            QueryAtom::ObjectProperty(r, IndividualTerm::Constant(s), IndividualTerm::Var(v)) => {
                vars_set.insert(*v);
                let mut sorted: Vec<IndividualName> = session
                    .object_property_values(*s, *r)?
                    .into_iter()
                    .collect();
                sorted.sort_unstable();
                intersect_domain_vec(&mut unary_domains, *v, sorted);
                if unary_domains.get(v).is_some_and(Vec::is_empty) {
                    return Ok(BTreeSet::new());
                }
            }
            QueryAtom::ObjectProperty(r, IndividualTerm::Var(v), IndividualTerm::Constant(o)) => {
                vars_set.insert(*v);
                let mut sorted: Vec<IndividualName> = session
                    .object_property_values(*o, r.invert())?
                    .into_iter()
                    .collect();
                sorted.sort_unstable();
                intersect_domain_vec(&mut unary_domains, *v, sorted);
                if unary_domains.get(v).is_some_and(Vec::is_empty) {
                    return Ok(BTreeSet::new());
                }
            }
            QueryAtom::ObjectProperty(r, IndividualTerm::Var(u), IndividualTerm::Var(v)) => {
                vars_set.insert(*u);
                vars_set.insert(*v);
                if u == v {
                    self_loops.push((*r, *u));
                } else {
                    binary_edges.push((*r, *u, *v));
                }
            }
            _ => {}
        }
    }

    // Fill any unconstrained variable with all public named individuals.
    let mut all_inds: Option<Vec<IndividualName>> = None;
    for &v in &vars_set {
        unary_domains.entry(v).or_insert_with(|| {
            let inds = all_inds.get_or_insert_with(|| {
                let mut v = session.public_named_individuals();
                v.sort_unstable();
                v
            });
            inds.clone()
        });
    }

    // 3. Choose a cardinality-aware variable order (smallest unary domain
    //    first, preferring high-degree neighbors of already-ordered variables
    //    so leapfrog intersections close cycles as early as possible).
    let mut var_order: Vec<QueryVar> = Vec::with_capacity(vars_set.len());
    let mut remaining: BTreeSet<QueryVar> = vars_set;
    while !remaining.is_empty() {
        let next_v = *remaining
            .iter()
            .min_by_key(|&&v| {
                let bound_neighbors = binary_edges
                    .iter()
                    .filter(|&&(_, a, b)| {
                        (a == v && var_order.contains(&b)) || (b == v && var_order.contains(&a))
                    })
                    .count();
                let dom_len = unary_domains.get(&v).map_or(usize::MAX, Vec::len);
                // Prefer variables constrained by >=2 already-ordered variables
                // (closes a cycle via multi-way leapfrog!), then >=1, then smallest domain.
                (std::cmp::Reverse(bound_neighbors), dom_len, v)
            })
            .expect("non-empty remaining");
        remaining.remove(&next_v);
        var_order.push(next_v);
    }

    // Pre-index backward constraints for each level `depth` in `var_order`.
    // At level `depth` (binding `v = var_order[depth]`), every edge connecting
    // `v` to an earlier variable `u = var_order[prev_depth]` yields an
    // adjacency-list constraint `(prev_depth, oriented_role)`.
    let pos_of: FxMap<QueryVar, usize> = var_order
        .iter()
        .enumerate()
        .map(|(i, &v)| (v, i))
        .collect();
    let mut back_constraints: Vec<Vec<(usize, Role)>> = vec![Vec::new(); var_order.len()];
    for &(r, u, v) in &binary_edges {
        let pu = pos_of[&u];
        let pv = pos_of[&v];
        if pu < pv {
            back_constraints[pv].push((pu, r));
        } else {
            back_constraints[pu].push((pv, r.invert()));
        }
    }
    let mut loops_at: Vec<Vec<Role>> = vec![Vec::new(); var_order.len()];
    for &(r, v) in &self_loops {
        loops_at[pos_of[&v]].push(r);
    }

    // 4. Execute recursive Leapfrog Triejoin with cached sorted adjacency Vecs.
    let mut adj_cache: FxMap<(IndividualName, Role), Vec<IndividualName>> = FxMap::default();
    let mut binding: Vec<IndividualName> = vec![IndividualName::from_raw(0); var_order.len()];
    let mut results: BTreeSet<Vec<(QueryVar, QueryValue)>> = BTreeSet::new();

    struct WcojCtx<'a> {
        session: &'a ReasonerSession,
        token: &'a CancellationToken,
        var_order: &'a [QueryVar],
        pos_of: &'a FxMap<QueryVar, usize>,
        distinguished: &'a [QueryVar],
        unary_domains: &'a BTreeMap<QueryVar, Vec<IndividualName>>,
        back_constraints: &'a [Vec<(usize, Role)>],
        loops_at: &'a [Vec<Role>],
        stop_after_first: bool,
        adj_cache: &'a mut FxMap<(IndividualName, Role), Vec<IndividualName>>,
        results: &'a mut BTreeSet<Vec<(QueryVar, QueryValue)>>,
    }

    fn dfs(
        ctx: &mut WcojCtx<'_>,
        depth: usize,
        binding: &mut [IndividualName],
    ) -> Result<(), ReasonerError> {
        if ctx.token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        if ctx.stop_after_first && !ctx.results.is_empty() {
            return Ok(());
        }
        if depth == ctx.var_order.len() {
            let mut row: Vec<(QueryVar, QueryValue)> = ctx
                .distinguished
                .iter()
                .map(|&v| (v, QueryValue::Individual(binding[ctx.pos_of[&v]])))
                .collect();
            row.sort_by_key(|(v, _)| *v);
            ctx.results.insert(row);
            return Ok(());
        }

        let v = ctx.var_order[depth];
        // Pre-populate sorted adjacency lists for all bound neighbors of `v`.
        let constraints = &ctx.back_constraints[depth];
        for &(prev_depth, role) in constraints {
            let key = (binding[prev_depth], role);
            if !ctx.adj_cache.contains_key(&key) {
                let mut vals: Vec<IndividualName> = ctx
                    .session
                    .object_property_values(key.0, key.1)?
                    .into_iter()
                    .collect();
                vals.sort_unstable();
                ctx.adj_cache.insert(key, vals);
            }
        }

        // Collect all candidates for `v` via multi-way Leapfrog intersection
        // of `unary_domains[v]` AND every bound neighbor's sorted adjacency list.
        let mut matched: Vec<IndividualName> = Vec::new();
        {
            let mut iters: Vec<SliceIter<'_>> = Vec::with_capacity(1 + constraints.len());
            if let Some(dom) = ctx.unary_domains.get(&v) {
                iters.push(SliceIter::new(dom));
            }
            for &(prev_depth, role) in constraints {
                let slice = &ctx.adj_cache[&(binding[prev_depth], role)];
                iters.push(SliceIter::new(slice));
            }
            leapfrog_intersect(iters, |ind| {
                matched.push(ind);
                Ok(true)
            })?;
        }

        let self_roles = &ctx.loops_at[depth];
        for cand in matched {
            if !self_roles.is_empty() {
                let mut ok = true;
                for &r in self_roles {
                    if !ctx.session.is_related(cand, r, cand)? {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
            }
            binding[depth] = cand;
            dfs(ctx, depth + 1, binding)?;
            if ctx.stop_after_first && !ctx.results.is_empty() {
                break;
            }
        }
        Ok(())
    }

    let mut ctx = WcojCtx {
        session,
        token,
        var_order: &var_order,
        pos_of: &pos_of,
        distinguished,
        unary_domains: &unary_domains,
        back_constraints: &back_constraints,
        loops_at: &loops_at,
        stop_after_first,
        adj_cache: &mut adj_cache,
        results: &mut results,
    };
    dfs(&mut ctx, 0, &mut binding)?;
    Ok(results)
}

fn intersect_domain_vec(
    domains: &mut BTreeMap<QueryVar, Vec<IndividualName>>,
    var: QueryVar,
    incoming: Vec<IndividualName>,
) {
    match domains.get_mut(&var) {
        None => {
            domains.insert(var, incoming);
        }
        Some(existing) => {
            let mut out = Vec::with_capacity(existing.len().min(incoming.len()));
            let _ = leapfrog_intersect(
                vec![SliceIter::new(existing), SliceIter::new(&incoming)],
                |ind| {
                    out.push(ind);
                    Ok(true)
                },
            );
            *existing = out;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::services::cq::ConjunctiveQuery;
    use sroiq_syntax::{Axiom, Concept, Ontology};

    #[test]
    fn leapfrog_intersect_matches_exact_set_intersection() {
        let a: Vec<_> = [1, 3, 5, 7, 9, 11, 100]
            .into_iter()
            .map(IndividualName::from_raw)
            .collect();
        let b: Vec<_> = [2, 3, 7, 10, 100, 200]
            .into_iter()
            .map(IndividualName::from_raw)
            .collect();
        let c: Vec<_> = [0, 3, 6, 7, 8, 100]
            .into_iter()
            .map(IndividualName::from_raw)
            .collect();
        let mut out = Vec::new();
        leapfrog_intersect(
            vec![SliceIter::new(&a), SliceIter::new(&b), SliceIter::new(&c)],
            |x| {
                out.push(x.as_u32());
                Ok(true)
            },
        )
        .unwrap();
        assert_eq!(out, vec![3, 7, 100]);
    }

    #[test]
    fn wcoj_triangle_query_matches_exact_entailment() {
        let mut ont = Ontology::new();
        let node = ont.interner_mut().intern_concept("http://ex.org/Node");
        let r = Role::Atomic(ont.interner_mut().intern_role("http://ex.org/edge"));
        let s = Role::Atomic(ont.interner_mut().intern_role("http://ex.org/subEdge"));
        // subEdge ⊑ edge (tests entailed role closure inside WCOJ!)
        ont.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(s),
            r,
        ));
        let inds: Vec<_> = (0..12)
            .map(|i| {
                let ind = ont
                    .interner_mut()
                    .intern_individual(&format!("http://ex.org/v{i}"));
                ont.add_axiom(Axiom::ClassAssertion(Concept::named(node), ind));
                ind
            })
            .collect();
        // Create 2 triangles: (0,1,2) using subEdge on (0,2), and (3,4,5).
        ont.add_axiom(Axiom::ObjectPropertyAssertion(r, inds[0], inds[1]));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(r, inds[1], inds[2]));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(s, inds[0], inds[2]));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(r, inds[3], inds[4]));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(r, inds[4], inds[5]));
        ont.add_axiom(Axiom::ObjectPropertyAssertion(r, inds[3], inds[5]));
        // Add decoy hub edges (no triangles).
        for k in 6..12 {
            ont.add_axiom(Axiom::ObjectPropertyAssertion(r, inds[0], inds[k]));
        }

        let session = ReasonerSession::from_ontology(ont).unwrap();
        let vx = QueryVar(0);
        let vy = QueryVar(1);
        let vz = QueryVar(2);
        let atoms = vec![
            QueryAtom::Class(Concept::named(node), IndividualTerm::Var(vx)),
            QueryAtom::Class(Concept::named(node), IndividualTerm::Var(vy)),
            QueryAtom::Class(Concept::named(node), IndividualTerm::Var(vz)),
            QueryAtom::ObjectProperty(r, IndividualTerm::Var(vx), IndividualTerm::Var(vy)),
            QueryAtom::ObjectProperty(r, IndividualTerm::Var(vy), IndividualTerm::Var(vz)),
            QueryAtom::ObjectProperty(r, IndividualTerm::Var(vx), IndividualTerm::Var(vz)),
        ];
        assert!(is_cyclic_wcoj_eligible(&atoms));

        let token = CancellationToken::new();
        let wcoj_rows: BTreeSet<BTreeMap<_, _>> = evaluate_wcoj(&session, &atoms, &[vx, vy, vz], false, &token)
            .unwrap()
            .into_iter()
            .map(|r| r.into_iter().collect())
            .collect();
        assert_eq!(wcoj_rows.len(), 2);

        // Must match full ConjunctiveQuery evaluation byte-identically.
        let cq = ConjunctiveQuery::new(vec![vx, vy, vz], atoms);
        let cq_rows: BTreeSet<_> = session
            .answer_conjunctive_query(&cq)
            .unwrap()
            .into_iter()
            .collect();
        assert_eq!(wcoj_rows, cq_rows);
    }
}
