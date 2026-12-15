//! Exact borrowed relations for the independent original-AST checker.
//! No role matrix, cache, solver representation, or transferable certificate.
use super::super::{Budget, CandidateMiss};
use sroiq_syntax::Concept;
use std::collections::BTreeSet;

pub(super) fn relation(
    edges: &BTreeSet<(usize, usize)>,
    inverse: bool,
    budget: &Budget<'_>,
) -> Result<BTreeSet<(usize, usize)>, CandidateMiss> {
    budget.check()?;
    let mut result = BTreeSet::new();
    for &(x, y) in edges {
        budget.tick()?;
        result.insert(if inverse { (y, x) } else { (x, y) });
    }
    budget.check()?;
    Ok(result)
}

// Keep bounded counters out of the recursive expression evaluator's stack frame.
#[inline(never)]
pub(super) fn restriction(
    edges: &BTreeSet<(usize, usize)>,
    inverse: bool,
    concept: &Concept,
    filler: &[bool],
    budget: &Budget<'_>,
) -> Result<Vec<bool>, CandidateMiss> {
    budget.check()?;
    if filler.len() > 256 {
        return Err(CandidateMiss::Budget);
    }
    // Shape/endpoints were checked before this helper can run. A set has at
    // most 256 distinct successors per object, so u16 counts cannot overflow.
    let mut counts = [0u16; 256];
    let mut row = vec![true; filler.len()];
    for &(a, b) in edges {
        budget.tick()?;
        let (x, y) = if inverse { (b, a) } else { (a, b) };
        let member = filler[y];
        counts[x] += u16::from(member);
        row[x] &= member;
    }
    for (x, value) in row.iter_mut().enumerate() {
        budget.tick()?;
        *value = match concept {
            Concept::Exists(..) => counts[x] > 0,
            Concept::Forall(..) => *value,
            Concept::AtLeast(k, ..) => u32::from(counts[x]) >= *k,
            Concept::AtMost(k, ..) => u32::from(counts[x]) <= *k,
            _ => unreachable!("only object restrictions reach the borrowed relation fold"),
        };
    }
    budget.check()?;
    Ok(row)
}

#[cfg(test)]
#[path = "validation_roles_tests.rs"]
mod tests;
