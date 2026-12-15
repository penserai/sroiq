//! Collapse signed variables only when binary clauses imply both directions.
//! This preserves every model (including primary cells used by later queries).
use super::{Budget, CandidateMiss};

fn node(literal: i32) -> usize {
    2 * literal.unsigned_abs() as usize + usize::from(literal < 0)
}

fn literal(node: u32) -> i32 {
    let variable = (node / 2) as i32;
    if node & 1 == 0 { variable } else { -variable }
}

/// Return the least-variable signed representative of each positive variable.
/// Kosaraju's two traversals are iterative, so deep implication chains consume
/// bounded heap storage rather than the call stack. The implication graph of
/// binary clauses is closed under contraposition: the reverse successors of x
/// are the negations of the forward successors of !x. No transpose is stored.
pub(super) fn representatives(
    flat: &[i32],
    variables: usize,
    budget: &Budget<'_>,
) -> Result<Vec<i32>, CandidateMiss> {
    let nodes = variables
        .checked_add(1)
        .and_then(|n| n.checked_mul(2))
        .filter(|&n| n < u32::MAX as usize)
        .ok_or(CandidateMiss::Budget)?;
    // offsets, insertion cursors, visited, finish order, DFS stack, component
    // IDs, component representatives, and the returned variable mapping.
    budget.allocate(
        nodes
            .checked_mul(31)
            .and_then(|n| n.checked_add(4))
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut offsets = vec![0u32; nodes + 1];
    for clause in flat.split_inclusive(|&l| l == 0) {
        budget.charge(clause.len())?;
        if clause.last() != Some(&0)
            || clause[..clause.len() - 1]
                .iter()
                .any(|&l| l == 0 || l == i32::MIN || l.unsigned_abs() as usize > variables)
        {
            return Err(CandidateMiss::Rejected);
        }
        if clause.len() == 3 {
            for source in [node(-clause[0]), node(-clause[1])] {
                offsets[source + 1] = offsets[source + 1]
                    .checked_add(1)
                    .ok_or(CandidateMiss::Budget)?;
            }
        }
    }
    for index in 1..offsets.len() {
        budget.tick()?;
        offsets[index] = offsets[index]
            .checked_add(offsets[index - 1])
            .ok_or(CandidateMiss::Budget)?;
    }
    let edges = offsets[nodes] as usize;
    budget.allocate(edges.checked_mul(4).ok_or(CandidateMiss::Budget)?)?;
    let mut successors = vec![0u32; edges];
    let mut cursor = offsets[..nodes].to_vec();
    for clause in flat.split_inclusive(|&l| l == 0) {
        budget.tick()?;
        if clause.len() == 3 {
            for (source, target) in [
                (node(-clause[0]), node(clause[1])),
                (node(-clause[1]), node(clause[0])),
            ] {
                successors[cursor[source] as usize] = target as u32;
                cursor[source] += 1;
            }
        }
    }
    let mut visited = vec![false; nodes];
    let mut order = Vec::with_capacity(nodes);
    let mut stack = Vec::with_capacity(nodes);
    for start in 2..nodes {
        budget.tick()?;
        if visited[start] {
            continue;
        }
        visited[start] = true;
        stack.push((start as u32, offsets[start]));
        while let Some((current, next)) = stack.last_mut() {
            budget.tick()?;
            if *next == offsets[*current as usize + 1] {
                order.push(*current);
                stack.pop();
            } else {
                let target = successors[*next as usize] as usize;
                *next += 1;
                if !visited[target] {
                    visited[target] = true;
                    stack.push((target as u32, offsets[target]));
                }
            }
        }
    }
    let mut component = vec![u32::MAX; nodes];
    let mut minimum = vec![u32::MAX; nodes];
    for &start in order.iter().rev() {
        budget.tick()?;
        if component[start as usize] != u32::MAX {
            continue;
        }
        component[start as usize] = start;
        stack.push((start, 0));
        while let Some((current, _)) = stack.pop() {
            budget.tick()?;
            minimum[start as usize] = minimum[start as usize].min(current);
            let inverse = (current ^ 1) as usize;
            for &target in &successors[offsets[inverse] as usize..offsets[inverse + 1] as usize] {
                budget.tick()?;
                let target = target ^ 1;
                if component[target as usize] == u32::MAX {
                    component[target as usize] = start;
                    stack.push((target, 0));
                }
            }
        }
    }
    let mut result = Vec::with_capacity(variables + 1);
    result.push(0);
    for variable in 1..=variables {
        budget.tick()?;
        let positive = component[2 * variable];
        if positive == component[2 * variable + 1] {
            return Err(CandidateMiss::BoundedUnsat);
        }
        result.push(literal(minimum[positive as usize]));
    }
    budget.check()?;
    Ok(result)
}

/// Rewrite in place, retaining literal order while removing duplicates and
/// tautologies. No clause is lengthened and no extra literal buffer is needed.
pub(super) fn rewrite(
    flat: &mut Vec<i32>,
    aliases: &[i32],
    budget: &Budget<'_>,
) -> Result<(), CandidateMiss> {
    let mut write = 0;
    let mut start = 0;
    let mut tautology = false;
    for read in 0..flat.len() {
        budget.tick()?;
        let original = flat[read];
        if original == 0 {
            if tautology {
                write = start;
            } else {
                flat[write] = 0;
                write += 1;
            }
            start = write;
            tautology = false;
            continue;
        }
        if tautology {
            continue;
        }
        let alias = aliases[original.unsigned_abs() as usize];
        let value = if original > 0 { alias } else { -alias };
        let mut duplicate = false;
        for &previous in &flat[start..write] {
            budget.tick()?;
            if previous == value {
                duplicate = true;
                break;
            }
            if previous == -value {
                tautology = true;
                break;
            }
        }
        if !duplicate && !tautology {
            flat[write] = value;
            write += 1;
        }
    }
    flat.truncate(write);
    budget.check()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::CancellationToken;
    use crate::finite_model::CandidateLimits;

    fn truth(literal: i32, bits: usize) -> bool {
        ((bits >> (literal.unsigned_abs() - 1)) & 1 != 0) == (literal > 0)
    }

    fn satisfies(flat: &[i32], bits: usize) -> bool {
        flat.split_inclusive(|&l| l == 0)
            .all(|clause| clause[..clause.len() - 1].iter().any(|&l| truth(l, bits)))
    }

    #[test]
    fn cycles_collapse_with_sign_and_one_way_implications_stay_distinct() {
        let limits = CandidateLimits::default();
        // 2 -> !3 -> 4 -> 2, plus 4 -> 5. Both signs of each
        // equivalence must agree, but the one-way successor must stay free.
        let mapping = representatives(
            &[-2, -3, 0, 3, 4, 0, -4, 2, 0, -4, 5, 0],
            5,
            &Budget::new(&limits, None),
        )
        .unwrap();
        assert_eq!(mapping, [0, 1, 2, -2, 2, 5]);
    }

    #[test]
    fn exhaustive_assignments_verify_generated_signed_equivalences() {
        let limits = CandidateLimits::default();
        let mut seed = 0x1949_338bu32;
        for _ in 0..512 {
            let mut flat = vec![1, 0];
            for _ in 0..12 {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                let length = 1 + (seed >> 16) % 3;
                for _ in 0..length {
                    seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                    let value = 1 + ((seed >> 16) % 5) as i32;
                    flat.push(if seed & 1 == 0 { value } else { -value });
                }
                flat.push(0);
            }
            let mapping = representatives(&flat, 5, &Budget::new(&limits, None));
            match mapping {
                Err(CandidateMiss::BoundedUnsat) => {
                    assert!((0..32).all(|bits| !satisfies(&flat, bits)));
                }
                Ok(mapping) => {
                    let mut compacted = flat.clone();
                    rewrite(&mut compacted, &mapping, &Budget::new(&limits, None)).unwrap();
                    for bits in 0..32 {
                        let reconstructed = (1..=5).fold(0usize, |result, v| {
                            result | (usize::from(truth(mapping[v], bits)) << (v - 1))
                        });
                        let rewritten = flat
                            .iter()
                            .map(|&l| match l.cmp(&0) {
                                std::cmp::Ordering::Equal => 0,
                                std::cmp::Ordering::Greater => mapping[l as usize],
                                std::cmp::Ordering::Less => -mapping[l.unsigned_abs() as usize],
                            })
                            .collect::<Vec<_>>();
                        assert_eq!(satisfies(&rewritten, bits), satisfies(&flat, reconstructed));
                        assert_eq!(satisfies(&compacted, bits), satisfies(&rewritten, bits));
                        if satisfies(&flat, bits) {
                            assert_eq!(bits, reconstructed, "mapping must preserve every model");
                        }
                    }
                }
                other => panic!("unexpected reduction result: {other:?}"),
            }
        }
    }

    #[test]
    fn deep_cycles_are_iterative_and_budgets_remain_enforced() {
        let limits = CandidateLimits::default();
        let size = 20_000;
        let mut flat = Vec::new();
        for variable in 1..size {
            flat.extend([-variable, variable + 1, 0]);
        }
        flat.extend([-size, 1, 0]);
        let mapping = representatives(&flat, size as usize, &Budget::new(&limits, None)).unwrap();
        assert!(mapping[1..].iter().all(|&l| l == 1));
        let small = CandidateLimits {
            rust_bytes: 1,
            ..limits.clone()
        };
        assert_eq!(
            representatives(&flat, size as usize, &Budget::new(&small, None)),
            Err(CandidateMiss::Budget)
        );
        let token = CancellationToken::after_checks(4);
        assert_eq!(
            representatives(&flat, size as usize, &Budget::new(&limits, Some(&token))),
            Err(CandidateMiss::Cancelled)
        );
        assert!(representatives(&flat, size as usize, &Budget::new(&limits, None)).is_ok());
    }
}
