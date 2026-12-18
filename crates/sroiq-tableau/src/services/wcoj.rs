//! Worst-Case Optimal Join (Leapfrog Triejoin, Veldhuizen 2014) over entailed
//! OWL 2 DL (`SROIQ(D)`) and Phase 2 packed `u32` CSR OWL 2 RL knowledge graphs.
//!
//! For cyclic multi-way object-property conjunctive queries (such as triangles
//! `R(x, y) ∧ S(y, z) ∧ T(x, z)`, `LUBM-Q9`, or `k`-cliques), binary join
//! plans can materialize `O(N²)` intermediate pairs even when the output is
//! small. Leapfrog Triejoin binds one variable at a time by intersecting all
//! sorted unary class extensions and bound-neighbor role adjacency lists
//! simultaneously via galloping (exponential) `seek()`, matching the
//! Atserias–Grohe–Marx (AGM) worst-case optimal bound `O(N^{3/2} log N)` on
//! triangles with zero intermediate pair materialization.
//!
//! # Phase 3.3 Architecture
//!
//! 1. **Zero-Copy Phase 2 CSR Fast Path** (`evaluate_wcoj_csr`): When the
//!    session is backed by a saturated Phase 2 [`crate::rl::RlProgram`] with no
//!    active `owl:sameAs` merges, Leapfrog Triejoin operates directly on
//!    `Cow::Borrowed(&[u32])` slices from `CompactRoleStore` (`PSO`/`POS` CSR)
//!    and `CompactClassStore` (`PagedBitset`) with zero edge-table copying and
//!    zero per-lookup heap allocations.
//! 2. **Deterministic Parallel Rayon WCOJ**: When `!stop_after_first` and the
//!    root variable has `>= PAR_WCOJ_THRESHOLD` candidates on a multi-thread
//!    pool, root candidates are partitioned across Rayon workers; each worker
//!    collects local rows into a private `Vec`, and all partitions merge into a
//!    single canonical `BTreeSet` — guaranteeing byte-identical results across
//!    `threads ∈ {1, 2, 4, 8}`.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use rayon::prelude::*;
use sroiq_syntax::{Concept, FxMap, FxSet, IndividualName, Interner, Role};

use super::ReasonerSession;
use super::cq::{IndividualTerm, QueryAtom, QueryValue, QueryVar};
use crate::cancel::CancellationToken;
use crate::reasoner::ReasonerError;
use crate::rl::RlProgram;

/// Minimum root-variable candidates before fanning out Leapfrog DFS across Rayon.
const PAR_WCOJ_THRESHOLD: usize = 64;

type WcojRow = Vec<(QueryVar, QueryValue)>;

/// Sorted `u32` slice cursor supporting `O(log d)` galloping (exponential) `seek`.
struct U32SliceIter<'a> {
    data: &'a [u32],
    pos: usize,
}

impl<'a> U32SliceIter<'a> {
    #[inline]
    fn new(data: &'a [u32]) -> Self {
        Self { data, pos: 0 }
    }

    #[inline]
    fn at_end(&self) -> bool {
        self.pos >= self.data.len()
    }

    #[inline]
    fn key(&self) -> u32 {
        self.data[self.pos]
    }

    #[inline]
    fn next(&mut self) {
        self.pos += 1;
    }

    /// Advance `pos` to the first element `>= target` using exponential
    /// (galloping) search followed by binary search (`O(log(Δpos))`).
    #[inline]
    fn seek(&mut self, target: u32) {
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

/// Multi-way Leapfrog intersection over `k >= 1` sorted `&[u32]` slices (zero-copy
/// directly over Phase 2 packed `u32` CSR adjacency arrays!).
fn leapfrog_intersect_u32<F>(
    mut iters: Vec<U32SliceIter<'_>>,
    mut emit: F,
) -> Result<(), ReasonerError>
where
    F: FnMut(u32) -> Result<bool, ReasonerError>,
{
    if iters.is_empty() || iters.iter().any(U32SliceIter::at_end) {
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

    iters.sort_unstable_by_key(U32SliceIter::key);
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

/// Sorted `IndividualName` slice cursor supporting `O(log d)` galloping `seek`.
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

/// `true` iff `atoms` is a pure individual BGP eligible for the zero-copy
/// Phase 2 CSR join engine (`try_evaluate_rl_csr`), covering both acyclic
/// (star, chain, tree, single-atom) and cyclic (triangle, clique) BGPs over
/// named/`⊤`/`⊥` classes and non-universal object properties.
pub(super) fn is_rl_csr_eligible(atoms: &[QueryAtom]) -> bool {
    !atoms.is_empty()
        && atoms.iter().all(|a| match a {
            QueryAtom::Class(c, _) => matches!(c, Concept::Named(_) | Concept::Top | Concept::Bottom),
            QueryAtom::ObjectProperty(r, _, _) => !r.is_universal(),
            _ => false,
        })
}

/// Attempt zero-copy Phase 2 CSR evaluation directly over [`RlProgram`] for
/// any acyclic or cyclic pure-individual RL BGP (including active `owl:sameAs`
/// equivalence classes via canonical lookup + member expansion).
///
/// Returns `Ok(None)` when the session is not RL-exact or is inconsistent
/// (letting the caller route to general full-DL evaluation).
pub(super) type CsrBgpRows = BTreeSet<Vec<(QueryVar, QueryValue)>>;

pub(super) fn try_evaluate_rl_csr(
    session: &ReasonerSession,
    atoms: &[QueryAtom],
    distinguished: &[QueryVar],
    stop_after_first: bool,
    token: &CancellationToken,
) -> Result<Option<CsrBgpRows>, ReasonerError> {
    if !is_rl_csr_eligible(atoms) {
        return Ok(None);
    }
    let Some(rl) = session.rl_program_if_exact(Some(token))? else {
        return Ok(None);
    };
    if rl.is_inconsistent() {
        return Ok(None);
    }
    let rows = evaluate_wcoj_csr(
        rl,
        session.compiled().source_ontology.interner(),
        atoms,
        distinguished,
        stop_after_first,
        token,
    )?;
    Ok(Some(rows))
}

/// Evaluate a cyclic pure-individual conjunctive query using Leapfrog Triejoin.
///
/// Automatically dispatches to the **zero-copy Phase 2 CSR parallel fast path**
/// (`evaluate_wcoj_csr`) whenever the ontology is RL-exact with atomic/inverse
/// roles and named classes, falling back seamlessly to general full-DL WCOJ.
pub(super) fn evaluate_wcoj(
    session: &ReasonerSession,
    atoms: &[QueryAtom],
    distinguished: &[QueryVar],
    stop_after_first: bool,
    token: &CancellationToken,
) -> Result<BTreeSet<Vec<(QueryVar, QueryValue)>>, ReasonerError> {
    if let Some(rows) = try_evaluate_rl_csr(session, atoms, distinguished, stop_after_first, token)?
    {
        return Ok(rows);
    }

    evaluate_wcoj_general(session, atoms, distinguished, stop_after_first, token)
}

/// Zero-copy Phase 2 CSR Leapfrog Triejoin directly over `CompactClassStore`
/// (`PagedBitset`) and `CompactRoleStore` (`PSO`/`POS` `u32` CSR slices), with
/// deterministic Rayon parallelization over top-level bindings and exact
/// `owl:sameAs` equivalence-class expansion.
fn evaluate_wcoj_csr(
    rl: &RlProgram,
    interner: &Interner,
    atoms: &[QueryAtom],
    distinguished: &[QueryVar],
    stop_after_first: bool,
    token: &CancellationToken,
) -> Result<BTreeSet<Vec<(QueryVar, QueryValue)>>, ReasonerError> {
    let has_equiv = !rl.is_equiv_empty();
    let canon = |ind: IndividualName| -> u32 {
        if has_equiv {
            rl.canonical_individual(ind).as_u32()
        } else {
            ind.as_u32()
        }
    };
    let valid_rep = |raw: u32| -> bool {
        let ind = IndividualName::from_raw(raw);
        if has_equiv {
            rl.equiv_has_named(ind)
        } else {
            interner.is_named_individual(ind)
        }
    };

    // 1. Ground atoms check directly on CSR / PagedBitset.
    for atom in atoms {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        match atom {
            QueryAtom::Class(Concept::Top, IndividualTerm::Constant(_)) => {}
            QueryAtom::Class(Concept::Bottom, IndividualTerm::Constant(_)) => {
                return Ok(BTreeSet::new());
            }
            QueryAtom::Class(Concept::Named(c), IndividualTerm::Constant(a)) => {
                if !rl.has_class_membership(*c, *a) {
                    return Ok(BTreeSet::new());
                }
            }
            QueryAtom::ObjectProperty(
                r,
                IndividualTerm::Constant(s),
                IndividualTerm::Constant(o),
            ) => {
                let holds = match *r {
                    Role::Atomic(rn) => rl.has_role_assertion(rn, *s, *o),
                    Role::Inverse(rn) => rl.has_role_assertion(rn, *o, *s),
                    Role::Top => true,
                };
                if !holds {
                    return Ok(BTreeSet::new());
                }
            }
            _ => {}
        }
    }

    // 2. Collect sorted canonical `u32` unary domains directly from `PagedBitset` & CSR.
    let mut vars_set: BTreeSet<QueryVar> = BTreeSet::new();
    let mut unary_domains: BTreeMap<QueryVar, Vec<u32>> = BTreeMap::new();
    let mut binary_edges: Vec<(Role, QueryVar, QueryVar)> = Vec::new();
    let mut self_loops: Vec<(Role, QueryVar)> = Vec::new();

    for atom in atoms {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        match atom {
            QueryAtom::Class(Concept::Bottom, IndividualTerm::Var(_)) => {
                return Ok(BTreeSet::new());
            }
            QueryAtom::Class(Concept::Top, IndividualTerm::Var(v)) => {
                vars_set.insert(*v);
            }
            QueryAtom::Class(Concept::Named(c), IndividualTerm::Var(v)) => {
                vars_set.insert(*v);
                let sorted: Vec<u32> = rl
                    .class_store()
                    .concept_members(*c)
                    .map(|bs| bs.iter().filter(|&raw| valid_rep(raw)).collect())
                    .unwrap_or_default();
                intersect_domain_u32(&mut unary_domains, *v, sorted);
                if unary_domains.get(v).is_some_and(Vec::is_empty) {
                    return Ok(BTreeSet::new());
                }
            }
            QueryAtom::ObjectProperty(r, IndividualTerm::Constant(s), IndividualTerm::Var(v)) => {
                vars_set.insert(*v);
                let sorted: Vec<u32> = csr_neighbors_cow(rl, *r, canon(*s))
                    .iter()
                    .copied()
                    .filter(|&raw| valid_rep(raw))
                    .collect();
                intersect_domain_u32(&mut unary_domains, *v, sorted);
                if unary_domains.get(v).is_some_and(Vec::is_empty) {
                    return Ok(BTreeSet::new());
                }
            }
            QueryAtom::ObjectProperty(r, IndividualTerm::Var(v), IndividualTerm::Constant(o)) => {
                vars_set.insert(*v);
                let sorted: Vec<u32> = csr_neighbors_cow(rl, r.invert(), canon(*o))
                    .iter()
                    .copied()
                    .filter(|&raw| valid_rep(raw))
                    .collect();
                intersect_domain_u32(&mut unary_domains, *v, sorted);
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

    // 3. Cardinality- and cycle-aware variable order (constrained vars first,
    //    avoiding full-graph `all_named` scans whenever binary edges bind a var!).
    let (var_order, pos_of, back_constraints, loops_at) =
        plan_wcoj_order(&vars_set, &binary_edges, &self_loops, |v| {
            if let Some(dom) = unary_domains.get(&v) {
                dom.len()
            } else {
                // Estimate unconstrained variable domain from smallest incident role edge count.
                let mut best = usize::MAX - 1;
                for &(r, a, b) in &binary_edges {
                    if a == v || b == v {
                        if let Some(rn) = r.name() {
                            let edges = rl
                                .role_store()
                                .role(rn)
                                .map_or(0, |st| st.live_edge_count());
                            if edges < best {
                                best = edges;
                            }
                        }
                    }
                }
                for &(r, u) in &self_loops {
                    if u == v {
                        if let Some(rn) = r.name() {
                            let edges = rl
                                .role_store()
                                .role(rn)
                                .map_or(0, |st| st.live_edge_count());
                            if edges < best {
                                best = edges;
                            }
                        }
                    }
                }
                best
            }
        });

    if var_order.is_empty() {
        return Ok(BTreeSet::from([Vec::new()]));
    }

    // Populate domains ONLY for variables with `back_constraints[depth].is_empty()`
    // that lack a unary domain (unconstrained component roots). Tighten via incident
    // role active endpoints before ever scanning `all_named`!
    let mut all_named_reps: Option<Vec<u32>> = None;
    for (depth, &v) in var_order.iter().enumerate() {
        if unary_domains.contains_key(&v) || !back_constraints[depth].is_empty() {
            continue;
        }
        // Try tightening from the smallest incident role's live subjects/objects!
        let mut best_role: Option<(Role, bool, usize)> = None; // (role, take_source, edge_count)
        for &(r, a, b) in &binary_edges {
            if a == v || b == v {
                if let Some(rn) = r.name() {
                    let edges = rl
                        .role_store()
                        .role(rn)
                        .map_or(0, |st| st.live_edge_count());
                    let take_src = matches!(
                        (r, a == v),
                        (Role::Atomic(_), true) | (Role::Inverse(_), false)
                    );
                    if best_role.is_none_or(|(_, _, c)| edges < c) {
                        best_role = Some((r, take_src, edges));
                    }
                }
            }
        }
        for &(r, u) in &self_loops {
            if u == v {
                if let Some(rn) = r.name() {
                    let edges = rl
                        .role_store()
                        .role(rn)
                        .map_or(0, |st| st.live_edge_count());
                    if best_role.is_none_or(|(_, _, c)| edges < c) {
                        best_role = Some((r, true, edges));
                    }
                }
            }
        }
        let dom = if let Some((r, take_src, _)) = best_role {
            let mut vals: Vec<u32> = Vec::new();
            if let Some(rn) = r.name()
                && let Some(store) = rl.role_store().role(rn)
            {
                store.for_each_live_pair(|a, b| {
                    let raw = if take_src { a } else { b };
                    if valid_rep(raw) {
                        vals.push(raw);
                    }
                });
            }
            vals.sort_unstable();
            vals.dedup();
            vals
        } else {
            let reps = all_named_reps.get_or_insert_with(|| {
                let mut v: Vec<u32> = (0..interner.individual_count() as u32)
                    .filter(|&raw| interner.is_named_individual(IndividualName::from_raw(raw)))
                    .map(|raw| canon(IndividualName::from_raw(raw)))
                    .collect();
                if has_equiv {
                    v.sort_unstable();
                    v.dedup();
                }
                v
            });
            reps.clone()
        };
        if dom.is_empty() {
            return Ok(BTreeSet::new());
        }
        unary_domains.insert(v, dom);
    }

    let root_var = var_order[0];
    let root_cands = &unary_domains[&root_var];
    if root_cands.is_empty() {
        return Ok(BTreeSet::new());
    }

    let run_branch = |root_val: u32,
                      out_rows: &mut Vec<Vec<(QueryVar, QueryValue)>>|
     -> Result<(), ReasonerError> {
        // Check self-loops at depth 0.
        for &r in &loops_at[0] {
            let ok = match r {
                Role::Atomic(rn) | Role::Inverse(rn) => rl.has_role_assertion(
                    rn,
                    IndividualName::from_raw(root_val),
                    IndividualName::from_raw(root_val),
                ),
                Role::Top => true,
            };
            if !ok {
                return Ok(());
            }
        }
        let mut binding = vec![0u32; var_order.len()];
        binding[0] = root_val;
        csr_dfs(
            rl,
            interner,
            has_equiv,
            token,
            &var_order,
            &pos_of,
            distinguished,
            &unary_domains,
            &back_constraints,
            &loops_at,
            stop_after_first,
            1,
            &mut binding,
            out_rows,
        )
    };

    // 4. Deterministic parallel Rayon execution over root candidates!
    if !stop_after_first
        && root_cands.len() >= PAR_WCOJ_THRESHOLD
        && rayon::current_num_threads() > 1
    {
        let chunk_size = (root_cands.len() / (rayon::current_num_threads() * 4)).clamp(32, 512);
        let chunks: Result<Vec<Vec<WcojRow>>, ReasonerError> = root_cands
            .par_chunks(chunk_size)
            .map(|slice| {
                let mut local = Vec::new();
                for &root_val in slice {
                    run_branch(root_val, &mut local)?;
                }
                Ok(local)
            })
            .collect();
        let mut results = BTreeSet::new();
        for batch in chunks? {
            results.extend(batch);
        }
        return Ok(results);
    }

    let mut local = Vec::new();
    for &root_val in root_cands {
        run_branch(root_val, &mut local)?;
        if stop_after_first && !local.is_empty() {
            break;
        }
    }
    Ok(local.into_iter().collect())
}

#[inline]
fn csr_neighbors_cow(rl: &RlProgram, role: Role, node_raw: u32) -> Cow<'_, [u32]> {
    match role {
        Role::Atomic(rn) => rl
            .role_store()
            .role(rn)
            .map_or(Cow::Borrowed(&[]), |store| store.targets_cow(node_raw)),
        Role::Inverse(rn) => rl
            .role_store()
            .role(rn)
            .map_or(Cow::Borrowed(&[]), |store| store.sources_cow(node_raw)),
        Role::Top => Cow::Borrowed(&[]),
    }
}

fn emit_expanded_equiv_rows(
    rl: &RlProgram,
    distinguished: &[QueryVar],
    pos_of: &FxMap<QueryVar, usize>,
    binding: &[u32],
    stop_after_first: bool,
    out_rows: &mut Vec<WcojRow>,
) {
    let mut member_lists: Vec<(QueryVar, smallvec::SmallVec<[IndividualName; 2]>)> = distinguished
        .iter()
        .map(|&v| {
            let rep = IndividualName::from_raw(binding[pos_of[&v]]);
            (v, rl.equiv_named_members(rep))
        })
        .collect();
    member_lists.sort_by_key(|(v, _)| *v);
    if member_lists.iter().any(|(_, ms)| ms.is_empty()) {
        return;
    }

    fn recurse(
        lists: &[(QueryVar, smallvec::SmallVec<[IndividualName; 2]>)],
        idx: usize,
        cur: &mut Vec<(QueryVar, QueryValue)>,
        stop_after_first: bool,
        out_rows: &mut Vec<WcojRow>,
    ) {
        if stop_after_first && !out_rows.is_empty() {
            return;
        }
        if idx == lists.len() {
            out_rows.push(cur.clone());
            return;
        }
        let (v, ref members) = lists[idx];
        for &m in members {
            cur.push((v, QueryValue::Individual(m)));
            recurse(lists, idx + 1, cur, stop_after_first, out_rows);
            cur.pop();
            if stop_after_first && !out_rows.is_empty() {
                return;
            }
        }
    }

    let mut cur = Vec::with_capacity(member_lists.len());
    recurse(&member_lists, 0, &mut cur, stop_after_first, out_rows);
}

#[allow(clippy::too_many_arguments)]
fn csr_dfs(
    rl: &RlProgram,
    interner: &Interner,
    has_equiv: bool,
    token: &CancellationToken,
    var_order: &[QueryVar],
    pos_of: &FxMap<QueryVar, usize>,
    distinguished: &[QueryVar],
    unary_domains: &BTreeMap<QueryVar, Vec<u32>>,
    back_constraints: &[Vec<(usize, Role)>],
    loops_at: &[Vec<Role>],
    stop_after_first: bool,
    depth: usize,
    binding: &mut [u32],
    out_rows: &mut Vec<Vec<(QueryVar, QueryValue)>>,
) -> Result<(), ReasonerError> {
    if token.is_cancelled() {
        return Err(ReasonerError::Cancelled);
    }
    if stop_after_first && !out_rows.is_empty() {
        return Ok(());
    }
    if depth == var_order.len() {
        if has_equiv {
            emit_expanded_equiv_rows(rl, distinguished, pos_of, binding, stop_after_first, out_rows);
        } else {
            let mut row: Vec<(QueryVar, QueryValue)> = distinguished
                .iter()
                .map(|&v| {
                    (
                        v,
                        QueryValue::Individual(IndividualName::from_raw(binding[pos_of[&v]])),
                    )
                })
                .collect();
            row.sort_by_key(|(v, _)| *v);
            out_rows.push(row);
        }
        return Ok(());
    }

    let v = var_order[depth];
    let constraints = &back_constraints[depth];

    // Borrow zero-copy `PSO`/`POS` CSR slices for every bound neighbor of `v`!
    let mut cow_slices: Vec<Cow<'_, [u32]>> = Vec::with_capacity(constraints.len());
    for &(prev_depth, role) in constraints {
        let slice = csr_neighbors_cow(rl, role, binding[prev_depth]);
        if slice.is_empty() {
            return Ok(());
        }
        cow_slices.push(slice);
    }

    let mut matched: Vec<u32> = Vec::new();
    {
        let mut iters: Vec<U32SliceIter<'_>> = Vec::with_capacity(1 + cow_slices.len());
        if let Some(dom) = unary_domains.get(&v) {
            iters.push(U32SliceIter::new(dom));
        }
        for s in &cow_slices {
            iters.push(U32SliceIter::new(s));
        }
        leapfrog_intersect_u32(iters, |raw| {
            let ind = IndividualName::from_raw(raw);
            let ok = if has_equiv {
                rl.equiv_has_named(ind)
            } else {
                interner.is_named_individual(ind)
            };
            if ok {
                matched.push(raw);
            }
            Ok(true)
        })?;
    }

    let self_roles = &loops_at[depth];
    for cand in matched {
        if !self_roles.is_empty() {
            let ind = IndividualName::from_raw(cand);
            let mut ok = true;
            for &r in self_roles {
                let holds = match r {
                    Role::Atomic(rn) | Role::Inverse(rn) => rl.has_role_assertion(rn, ind, ind),
                    Role::Top => true,
                };
                if !holds {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
        }
        binding[depth] = cand;
        csr_dfs(
            rl,
            interner,
            has_equiv,
            token,
            var_order,
            pos_of,
            distinguished,
            unary_domains,
            back_constraints,
            loops_at,
            stop_after_first,
            depth + 1,
            binding,
            out_rows,
        )?;
        if stop_after_first && !out_rows.is_empty() {
            break;
        }
    }
    Ok(())
}

/// General OWL 2 DL Leapfrog Triejoin over [`ReasonerSession`] (with deterministic
/// Rayon parallelization over root candidates).
fn evaluate_wcoj_general(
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

    let (var_order, pos_of, back_constraints, loops_at) =
        plan_wcoj_order(&vars_set, &binary_edges, &self_loops, |v| {
            unary_domains.get(&v).map_or(usize::MAX, Vec::len)
        });

    if var_order.is_empty() {
        return Ok(BTreeSet::from([Vec::new()]));
    }

    let root_cands = &unary_domains[&var_order[0]];
    if root_cands.is_empty() {
        return Ok(BTreeSet::new());
    }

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
        adj_cache: FxMap<(IndividualName, Role), Vec<IndividualName>>,
        results: Vec<Vec<(QueryVar, QueryValue)>>,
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
            ctx.results.push(row);
            return Ok(());
        }

        let v = ctx.var_order[depth];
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

    if !stop_after_first
        && root_cands.len() >= PAR_WCOJ_THRESHOLD
        && rayon::current_num_threads() > 1
    {
        let chunk_size = (root_cands.len() / (rayon::current_num_threads() * 4)).clamp(32, 512);
        let chunks: Result<Vec<Vec<WcojRow>>, ReasonerError> = root_cands
            .par_chunks(chunk_size)
            .map(|slice| {
                let mut ctx = WcojCtx {
                    session,
                    token,
                    var_order: &var_order,
                    pos_of: &pos_of,
                    distinguished,
                    unary_domains: &unary_domains,
                    back_constraints: &back_constraints,
                    loops_at: &loops_at,
                    stop_after_first: false,
                    adj_cache: FxMap::default(),
                    results: Vec::new(),
                };
                let mut binding = vec![IndividualName::from_raw(0); var_order.len()];
                for &root_val in slice {
                    let mut ok = true;
                    for &r in &loops_at[0] {
                        if !session.is_related(root_val, r, root_val)? {
                            ok = false;
                            break;
                        }
                    }
                    if !ok {
                        continue;
                    }
                    binding[0] = root_val;
                    dfs(&mut ctx, 1, &mut binding)?;
                }
                Ok(ctx.results)
            })
            .collect();
        let mut results = BTreeSet::new();
        for batch in chunks? {
            results.extend(batch);
        }
        return Ok(results);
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
        adj_cache: FxMap::default(),
        results: Vec::new(),
    };
    let mut binding = vec![IndividualName::from_raw(0); var_order.len()];
    dfs(&mut ctx, 0, &mut binding)?;
    Ok(ctx.results.into_iter().collect())
}

#[allow(clippy::type_complexity)]
fn plan_wcoj_order(
    vars_set: &BTreeSet<QueryVar>,
    binary_edges: &[(Role, QueryVar, QueryVar)],
    self_loops: &[(Role, QueryVar)],
    domain_len: impl Fn(QueryVar) -> usize,
) -> (
    Vec<QueryVar>,
    FxMap<QueryVar, usize>,
    Vec<Vec<(usize, Role)>>,
    Vec<Vec<Role>>,
) {
    let mut var_order: Vec<QueryVar> = Vec::with_capacity(vars_set.len());
    let mut remaining: BTreeSet<QueryVar> = vars_set.clone();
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
                (std::cmp::Reverse(bound_neighbors), domain_len(v), v)
            })
            .expect("non-empty remaining");
        remaining.remove(&next_v);
        var_order.push(next_v);
    }

    let pos_of: FxMap<QueryVar, usize> = var_order
        .iter()
        .enumerate()
        .map(|(i, &v)| (v, i))
        .collect();
    let mut back_constraints: Vec<Vec<(usize, Role)>> = vec![Vec::new(); var_order.len()];
    for &(r, u, v) in binary_edges {
        let pu = pos_of[&u];
        let pv = pos_of[&v];
        if pu < pv {
            back_constraints[pv].push((pu, r));
        } else {
            back_constraints[pu].push((pv, r.invert()));
        }
    }
    let mut loops_at: Vec<Vec<Role>> = vec![Vec::new(); var_order.len()];
    for &(r, v) in self_loops {
        loops_at[pos_of[&v]].push(r);
    }
    (var_order, pos_of, back_constraints, loops_at)
}

fn intersect_domain_u32(
    domains: &mut BTreeMap<QueryVar, Vec<u32>>,
    var: QueryVar,
    incoming: Vec<u32>,
) {
    match domains.get_mut(&var) {
        None => {
            domains.insert(var, incoming);
        }
        Some(existing) => {
            let mut out = Vec::with_capacity(existing.len().min(incoming.len()));
            let _ = leapfrog_intersect_u32(
                vec![U32SliceIter::new(existing), U32SliceIter::new(&incoming)],
                |raw| {
                    out.push(raw);
                    Ok(true)
                },
            );
            *existing = out;
        }
    }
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
    fn wcoj_csr_parallel_triangles_byte_identical_across_thread_counts() {
        let mut ont = Ontology::new();
        let node = ont.interner_mut().intern_concept("http://ex.org/Node");
        let r = Role::Atomic(ont.interner_mut().intern_role("http://ex.org/edge"));
        let s = Role::Atomic(ont.interner_mut().intern_role("http://ex.org/subEdge"));
        ont.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(s),
            r,
        ));
        // 150 nodes (> PAR_WCOJ_THRESHOLD = 64 so Rayon parallel path executes!).
        let inds: Vec<_> = (0..150)
            .map(|i| {
                let ind = ont
                    .interner_mut()
                    .intern_individual(&format!("http://ex.org/v{i}"));
                ont.add_axiom(Axiom::ClassAssertion(Concept::named(node), ind));
                ind
            })
            .collect();
        // 30 disjoint triangles (v_{3k}, v_{3k+1}, v_{3k+2}), mixing `edge` and `subEdge`.
        for k in 0..30 {
            let a = inds[3 * k];
            let b = inds[3 * k + 1];
            let c = inds[3 * k + 2];
            ont.add_axiom(Axiom::ObjectPropertyAssertion(r, a, b));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(r, b, c));
            ont.add_axiom(Axiom::ObjectPropertyAssertion(s, a, c));
        }
        // Decoy hub edges (no triangles).
        for &target in &inds[90..150] {
            ont.add_axiom(Axiom::ObjectPropertyAssertion(r, inds[0], target));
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
        let baseline = evaluate_wcoj(&session, &atoms, &[vx, vy, vz], false, &token).unwrap();
        assert_eq!(baseline.len(), 30);

        // Must match general (non-CSR) WCOJ and full ConjunctiveQuery byte-identically.
        let general =
            evaluate_wcoj_general(&session, &atoms, &[vx, vy, vz], false, &token).unwrap();
        assert_eq!(baseline, general);

        // Byte-identical across threads ∈ {1, 2, 4, 8}.
        for threads in [1usize, 2, 4, 8] {
            let pool = rayon::ThreadPoolBuilder::new()
                .num_threads(threads)
                .build()
                .unwrap();
            let got = pool
                .install(|| evaluate_wcoj(&session, &atoms, &[vx, vy, vz], false, &token))
                .unwrap();
            assert_eq!(got, baseline, "thread count {threads} differed from baseline");
        }

        let cq = ConjunctiveQuery::new(vec![vx, vy, vz], atoms);
        let cq_rows: BTreeSet<_> = session
            .answer_conjunctive_query(&cq)
            .unwrap()
            .into_iter()
            .collect();
        let baseline_maps: BTreeSet<BTreeMap<_, _>> = baseline
            .into_iter()
            .map(|r| r.into_iter().collect())
            .collect();
        assert_eq!(baseline_maps, cq_rows);
    }
}
