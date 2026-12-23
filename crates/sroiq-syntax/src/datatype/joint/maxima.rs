//! Qualified maxima reduce to symbolic membership choices and equalities.
//! A qualified set with more than k equality classes must either lose an
//! undecided member or equate two of any k+1 definitely qualified classes.
//! Carrier-specific domain splitting makes those alternatives exhaustive
//! without sampling either discrete or dense value spaces.

use super::*;

const MAX_BRANCH_DEPTH: usize = 256;

/// At most `bound` distinct values among the listed variables whose values
/// belong to `range`. The historic name remains for source compatibility;
/// the constraint now supports every exact numeric carrier.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct QualifiedIntegerMaximum {
    pub variables: Vec<usize>,
    pub range: DataRange,
    pub bound: u32,
}

pub(super) struct PreparedMaximum {
    pub(super) variables: Vec<usize>,
    pub(super) range: DataRange,
    bound: usize,
}

pub(super) fn prepare(maxima: &[QualifiedIntegerMaximum]) -> Vec<PreparedMaximum> {
    maxima
        .iter()
        .map(|maximum| PreparedMaximum {
            variables: maximum
                .variables
                .iter()
                .copied()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            range: maximum.range.clone(),
            bound: maximum.bound as usize,
        })
        .collect()
}

pub(super) fn solve(
    state: DataState,
    maxima: &[PreparedMaximum],
    disequalities: &[(usize, usize)],
    registry: &CheckerRegistry,
    limits: JointNumericLimits,
    remaining: &mut SearchBudget<'_>,
    depth: usize,
) -> Result<Option<JointNumericSolution>, JointNumericUnknown> {
    remaining.checkpoint()?;
    if depth > MAX_BRANCH_DEPTH {
        return Err(JointIntegerUnknown::BranchDepthLimit);
    }
    if maxima.is_empty() {
        return solve_graph(&state, disequalities, registry, limits, remaining);
    }
    charge(remaining)?;
    let roots: Vec<_> = (0..state.domains.len())
        .map(|i| root(&state.parents, i))
        .collect();
    for &r in &roots {
        if state.domains[r].is_empty()? {
            return Ok(None);
        }
    }
    let mut unequal = BTreeSet::new();
    for &(a, b) in disequalities {
        charge(remaining)?;
        let (a, b) = (roots[a], roots[b]);
        if a == b {
            return Ok(None);
        }
        unequal.insert((a.min(b), a.max(b)));
    }
    for maximum in maxima {
        charge(remaining)?;
        let members: BTreeSet<_> = maximum.variables.iter().map(|&i| roots[i]).collect();
        if members.len() <= maximum.bound {
            continue;
        }
        let mut known = Vec::new();
        let mut undecided = Vec::new();
        for member in members {
            charge(remaining)?;
            let (inside, outside) = state.domains[member].split(&maximum.range, registry)?;
            if inside.is_empty()? {
                continue;
            }
            if outside.is_empty()? {
                known.push(member);
            } else {
                undecided.push((member, inside, outside));
            }
        }
        if known.len() > maximum.bound {
            // Every interpretation of these k+1 qualified variables equates
            // at least one pair. Try every compatible pair under one budget.
            for (i, &a) in known[..=maximum.bound].iter().enumerate() {
                for &b in &known[i + 1..=maximum.bound] {
                    charge(remaining)?;
                    if unequal.contains(&(a.min(b), a.max(b))) {
                        continue;
                    }
                    let domain = state.domains[a].intersection(&state.domains[b])?;
                    if domain.is_empty()? {
                        continue;
                    }
                    let mut next = state.clone();
                    next.parents[a.max(b)] = a.min(b);
                    next.domains[a.min(b)] = domain;
                    if let Some(solution) = solve(
                        next,
                        maxima,
                        disequalities,
                        registry,
                        limits,
                        remaining,
                        depth + 1,
                    )? {
                        return Ok(Some(solution));
                    }
                }
            }
            return Ok(None);
        }
        if known.len() + undecided.len() > maximum.bound {
            let (member, inside, outside) = undecided.pop().expect("a member is undecided");
            // Membership and its carrier-relative complement are exhaustive.
            for domain in [outside, inside] {
                charge(remaining)?;
                let mut next = state.clone();
                next.domains[member] = domain;
                if let Some(solution) = solve(
                    next,
                    maxima,
                    disequalities,
                    registry,
                    limits,
                    remaining,
                    depth + 1,
                )? {
                    return Ok(Some(solution));
                }
            }
            return Ok(None);
        }
    }
    solve_graph(&state, disequalities, registry, limits, remaining)
}
