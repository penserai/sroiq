//! Solve independent constrained components separately. Complete disequality
//! components are all-different constraints: a covering bipartite matching is
//! necessary and sufficient on the degree-bounded candidate sets. This detects
//! Hall obstructions without exploring permutations. Non-cliques retain the
//! exhaustive graph search. Large-domain vertices are added greedily afterward.
//!
//! The candidate truncation theorem in `joint` is essential: matching failure
//! proves emptiness of the original integer network, not merely of a sample.
//! Matching is a model construction, never an entailment/forcedness certificate.

use super::*;

pub(super) fn solve_core(
    candidates: &[Vec<DataCandidate>],
    neighbours: &[BTreeSet<usize>],
    core: &[bool],
    assignment: &mut [Option<usize>],
    remaining: &mut SearchBudget<'_>,
) -> Result<bool, JointIntegerUnknown> {
    remaining.checkpoint()?;
    let mut seen = vec![false; core.len()];
    for start in 0..core.len() {
        if !core[start] || seen[start] {
            continue;
        }
        let mut component = vec![start];
        seen[start] = true;
        let mut next = 0;
        while next < component.len() {
            let v = component[next];
            next += 1;
            for &other in &neighbours[v] {
                charge(remaining)?;
                if core[other] && !seen[other] {
                    seen[other] = true;
                    component.push(other);
                }
            }
        }
        component.sort_unstable();
        let clique = component.iter().all(|&v| {
            neighbours[v].iter().filter(|&&other| core[other]).count() + 1 == component.len()
        });
        if clique {
            if !cover(&component, candidates, assignment, remaining)? {
                return Ok(false);
            }
        } else {
            let mut active = vec![false; core.len()];
            for &v in &component {
                active[v] = true;
            }
            if !search(candidates, neighbours, &active, assignment, remaining)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn cover(
    component: &[usize],
    candidates: &[Vec<DataCandidate>],
    assignment: &mut [Option<usize>],
    remaining: &mut SearchBudget<'_>,
) -> Result<bool, JointIntegerUnknown> {
    remaining.checkpoint()?;
    // Every candidate carries an exact reduced numeric identity. Decimal,
    // rational and real aliases therefore share a matching vertex.
    let mut value_ids = BTreeMap::new();
    let mut edges = Vec::with_capacity(component.len());
    for &v in component {
        let mut row = Vec::with_capacity(candidates[v].len());
        for value in &candidates[v] {
            charge(remaining)?;
            let next = value_ids.len();
            let id = *value_ids.entry(value.key.clone()).or_insert(next);
            row.push(id);
        }
        edges.push(row);
    }
    if value_ids.len() < component.len() {
        return Ok(false);
    }
    let mut owner = vec![None; value_ids.len()];
    let mut chosen = vec![None; component.len()];
    let mut order: Vec<_> = (0..component.len()).collect();
    order.sort_by_key(|&v| (edges[v].len(), component[v]));
    for v in order {
        let mut seen = vec![false; owner.len()];
        if !augment(v, &edges, &mut owner, &mut chosen, &mut seen, remaining)? {
            return Ok(false);
        }
    }
    for (local, &v) in component.iter().enumerate() {
        assignment[v] = chosen[local];
    }
    Ok(true)
}

fn augment(
    v: usize,
    edges: &[Vec<usize>],
    owner: &mut [Option<usize>],
    chosen: &mut [Option<usize>],
    seen: &mut [bool],
    remaining: &mut SearchBudget<'_>,
) -> Result<bool, JointIntegerUnknown> {
    remaining.checkpoint()?;
    // Prefer an unmatched value before rerouting an existing augmenting path.
    for (candidate, &value) in edges[v].iter().enumerate() {
        charge(remaining)?;
        if !seen[value] && owner[value].is_none() {
            seen[value] = true;
            owner[value] = Some(v);
            chosen[v] = Some(candidate);
            return Ok(true);
        }
    }
    for (candidate, &value) in edges[v].iter().enumerate() {
        charge(remaining)?;
        if seen[value] {
            continue;
        }
        seen[value] = true;
        if let Some(other) = owner[value]
            && augment(other, edges, owner, chosen, seen, remaining)?
        {
            owner[value] = Some(v);
            chosen[v] = Some(candidate);
            return Ok(true);
        }
    }
    Ok(false)
}
