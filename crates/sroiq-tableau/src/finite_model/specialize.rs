//! Immutable candidate specialization under one validated interpretation.
//!
//! Fixed cells are model choices, not source consequences. Only independently
//! validated SAT models/witnesses may leave this module; UNSAT is always a miss.
use super::{Budget, CandidateMiss, Interpretation, cnf::BaseCnf, program::ProgramData};

fn assign(fixed: &mut [i8], literal: i32, truth: bool) -> Result<(), CandidateMiss> {
    if literal == 0 || literal == i32::MIN {
        return Err(CandidateMiss::Rejected);
    }
    let value = if truth == (literal > 0) { 1 } else { -1 };
    let cell = fixed
        .get_mut(literal.unsigned_abs() as usize)
        .ok_or(CandidateMiss::Rejected)?;
    if *cell != 0 && *cell != value {
        return Err(CandidateMiss::BoundedUnsat);
    }
    *cell = value;
    Ok(())
}

/// Indexed unit propagation under immutable model choices. Clause state and a
/// compact occurrence index make each assignment visit its affected clauses
/// once. There are no repeated whole-CNF copies or solver assumptions to retain.
fn simplify(
    base: &BaseCnf,
    fixed: &mut [i8],
    budget: &Budget<'_>,
) -> Result<Vec<i32>, CandidateMiss> {
    if base.variables + 1 != fixed.len()
        || base.flat.last() != Some(&0)
        || base.clauses >= i32::MAX as usize
        || base.variables >= i32::MAX as usize
    {
        return Err(CandidateMiss::Rejected);
    }
    let vars = fixed.len();
    budget.allocate(
        base.clauses
            .checked_mul(9)
            .and_then(|n| vars.checked_mul(8).and_then(|v| n.checked_add(v)))
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut remaining = Vec::new();
    let mut xor = Vec::new();
    let mut satisfied = Vec::new();
    remaining
        .try_reserve_exact(base.clauses)
        .map_err(|_| CandidateMiss::Budget)?;
    xor.try_reserve_exact(base.clauses)
        .map_err(|_| CandidateMiss::Budget)?;
    satisfied
        .try_reserve_exact(base.clauses)
        .map_err(|_| CandidateMiss::Budget)?;
    let mut counts = vec![0u32; vars];
    let mut offsets = vec![0u32; vars];
    let mut occurrences = 0u32;
    for clause in base.flat.split_inclusive(|&l| l == 0) {
        budget.tick()?;
        let mut count = 0u32;
        let mut last = 0i32;
        let mut sat = false;
        for &literal in &clause[..clause.len() - 1] {
            budget.tick()?;
            if literal == 0 || literal == i32::MIN || literal.unsigned_abs() as usize >= vars {
                return Err(CandidateMiss::Rejected);
            }
            let value = fixed[literal.unsigned_abs() as usize];
            if value != 0 && (value > 0) == (literal > 0) {
                sat = true;
            }
            if value == 0 {
                count = count.checked_add(1).ok_or(CandidateMiss::Budget)?;
                last ^= literal;
            }
        }
        if !sat && count == 0 {
            return Err(CandidateMiss::BoundedUnsat);
        }
        if remaining.len() >= base.clauses {
            return Err(CandidateMiss::Rejected);
        }
        remaining.push(count);
        xor.push(last);
        satisfied.push(sat);
        if !sat {
            for &literal in &clause[..clause.len() - 1] {
                budget.tick()?;
                let id = literal.unsigned_abs() as usize;
                if fixed[id] == 0 {
                    counts[id] = counts[id].checked_add(1).ok_or(CandidateMiss::Budget)?;
                    occurrences = occurrences.checked_add(1).ok_or(CandidateMiss::Budget)?;
                }
            }
        }
    }
    if remaining.len() != base.clauses {
        return Err(CandidateMiss::Rejected);
    }
    let mut total = 0u32;
    for (offset, count) in offsets.iter_mut().zip(&counts) {
        budget.tick()?;
        *offset = total;
        total = total.checked_add(*count).ok_or(CandidateMiss::Budget)?;
    }
    if total != occurrences {
        return Err(CandidateMiss::Rejected);
    }
    budget.allocate(
        (occurrences as usize)
            .checked_mul(4)
            .and_then(|n| vars.checked_mul(4).and_then(|v| n.checked_add(v)))
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut index = vec![0i32; occurrences as usize];
    // Reuse the count buffer as each variable's next write cursor.
    budget.charge(vars)?;
    counts.copy_from_slice(&offsets);
    for (clause_id, clause) in base.flat.split_inclusive(|&l| l == 0).enumerate() {
        budget.tick()?;
        if satisfied[clause_id] {
            continue;
        }
        for &literal in &clause[..clause.len() - 1] {
            budget.tick()?;
            let id = literal.unsigned_abs() as usize;
            if fixed[id] != 0 {
                continue;
            }
            let entry = (clause_id + 1) as i32;
            index[counts[id] as usize] = if literal > 0 { entry } else { -entry };
            counts[id] += 1;
        }
    }
    let mut queue = Vec::new();
    queue
        .try_reserve_exact(vars)
        .map_err(|_| CandidateMiss::Budget)?;
    for clause_id in 0..remaining.len() {
        budget.tick()?;
        if !satisfied[clause_id] && remaining[clause_id] == 1 {
            let literal = xor[clause_id];
            let id = literal.unsigned_abs() as usize;
            let new = fixed.get(id).copied() == Some(0);
            assign(fixed, literal, true)?;
            if new {
                queue.push(id);
            }
        }
    }
    let mut head = 0;
    while head < queue.len() {
        budget.tick()?;
        let id = queue[head];
        head += 1;
        for &entry in &index[offsets[id] as usize..counts[id] as usize] {
            budget.tick()?;
            let clause_id = entry.unsigned_abs() as usize - 1;
            if satisfied[clause_id] {
                continue;
            }
            if (entry > 0) == (fixed[id] > 0) {
                satisfied[clause_id] = true;
                continue;
            }
            remaining[clause_id] = remaining[clause_id]
                .checked_sub(1)
                .ok_or(CandidateMiss::Rejected)?;
            xor[clause_id] ^= if entry > 0 { id as i32 } else { -(id as i32) };
            if remaining[clause_id] == 0 {
                return Err(CandidateMiss::BoundedUnsat);
            }
            if remaining[clause_id] == 1 {
                let literal = xor[clause_id];
                let next = literal.unsigned_abs() as usize;
                let new = fixed.get(next).copied() == Some(0);
                assign(fixed, literal, true)?;
                if new {
                    queue.push(next);
                }
            }
        }
    }
    budget.charge(remaining.len())?;
    let planned = remaining
        .iter()
        .zip(&satisfied)
        .filter(|(_, sat)| !**sat)
        .try_fold(0usize, |sum, (&n, _)| sum.checked_add(n as usize + 1))
        .ok_or(CandidateMiss::Budget)?;
    budget.allocate(planned.checked_mul(4).ok_or(CandidateMiss::Budget)?)?;
    let mut out = Vec::new();
    out.try_reserve_exact(planned)
        .map_err(|_| CandidateMiss::Budget)?;
    for (clause_id, clause) in base.flat.split_inclusive(|&l| l == 0).enumerate() {
        budget.tick()?;
        if satisfied[clause_id] {
            continue;
        }
        for &literal in &clause[..clause.len() - 1] {
            budget.tick()?;
            if fixed[literal.unsigned_abs() as usize] == 0 {
                out.push(literal);
            }
        }
        out.push(0);
    }
    budget.check()?;
    Ok(out)
}

pub(super) fn prefix(
    d: &ProgramData,
    m: &Interpretation,
    budget: &Budget<'_>,
) -> Result<ProgramData, CandidateMiss> {
    budget.check()?;
    if m.objects.checked_add(1) != Some(d.objects)
        || d.individuals != m.individuals
        || d.classes.len() != m.classes.len()
        || m.classes.iter().any(|row| row.len() != m.objects)
    {
        return Err(CandidateMiss::Unsupported);
    }
    let vars = d
        .cnf
        .variables
        .checked_add(1)
        .ok_or(CandidateMiss::Budget)?;
    budget.allocate(vars.checked_mul(5).ok_or(CandidateMiss::Budget)?)?;
    let mut fixed = vec![0i8; vars];
    assign(&mut fixed, 1, true)?;
    for (literals, values) in d.classes.iter().zip(&m.classes) {
        for (object, &value) in values.iter().enumerate() {
            budget.tick()?;
            assign(&mut fixed, literals[object], value)?;
        }
    }
    for &(role, x, y, literal) in &d.edges {
        budget.tick()?;
        if x < m.objects && y < m.objects {
            let row = m
                .roles
                .get(role.as_u32() as usize)
                .ok_or(CandidateMiss::Rejected)?;
            assign(&mut fixed, literal, row.contains(&(x, y)))?;
        }
    }
    compact(d, fixed, budget, false)
}

/// Preserve every completion of the unrestricted candidate space: the only
/// initial assignment is its distinguished true literal.
pub(super) fn reduce(d: &ProgramData, budget: &Budget<'_>) -> Result<ProgramData, CandidateMiss> {
    let vars = d
        .cnf
        .variables
        .checked_add(1)
        .ok_or(CandidateMiss::Budget)?;
    budget.allocate(vars.checked_mul(5).ok_or(CandidateMiss::Budget)?)?;
    let mut fixed = vec![0i8; vars];
    assign(&mut fixed, 1, true)?;
    compact(d, fixed, budget, false)
}

/// Preserve every completion while additionally quotienting signed variables
/// proved equivalent by the binary-clause implication graph. This is a search
/// representation only: decoded candidates still cross the original-source
/// validator before they can answer a query.
pub(super) fn reduce_equivalences(
    d: &ProgramData,
    budget: &Budget<'_>,
) -> Result<ProgramData, CandidateMiss> {
    let vars = d
        .cnf
        .variables
        .checked_add(1)
        .ok_or(CandidateMiss::Budget)?;
    budget.allocate(vars.checked_mul(5).ok_or(CandidateMiss::Budget)?)?;
    let mut fixed = vec![0i8; vars];
    assign(&mut fixed, 1, true)?;
    compact(d, fixed, budget, true)
}

fn compact(
    d: &ProgramData,
    mut fixed: Vec<i8>,
    budget: &Budget<'_>,
    equivalences: bool,
) -> Result<ProgramData, CandidateMiss> {
    let mut flat = simplify(&d.cnf, &mut fixed, budget)?;
    let aliases = if equivalences {
        let aliases = super::equivalence::representatives(&flat, d.cnf.variables, budget)?;
        // Equivalent literals can turn a former disjunction into a unit
        // clause. Normalize those clauses before propagating the exposed units.
        super::equivalence::rewrite(&mut flat, &aliases, budget)?;
        if !flat.is_empty() {
            let base = BaseCnf {
                variables: d.cnf.variables,
                clauses: flat.iter().filter(|&&literal| literal == 0).count(),
                flat,
            };
            flat = simplify(&base, &mut fixed, budget)?;
        }
        Some(aliases)
    } else {
        None
    };
    let mut mapping = vec![0i32; fixed.len()];
    mapping[1] = 1;
    let mut variables = 1usize;
    let mut remap = |literal: i32| -> Result<i32, CandidateMiss> {
        if literal == 0 || literal == i32::MIN {
            return Err(CandidateMiss::Rejected);
        }
        let id = literal.unsigned_abs() as usize;
        if id >= fixed.len() {
            return Err(CandidateMiss::Rejected);
        }
        let literal = if let Some(aliases) = &aliases {
            if literal > 0 {
                aliases[id]
            } else {
                -aliases[id]
            }
        } else {
            literal
        };
        let id = literal.unsigned_abs() as usize;
        if fixed[id] != 0 {
            return Ok(if (fixed[id] > 0) == (literal > 0) {
                1
            } else {
                -1
            });
        }
        if mapping[id] == 0 {
            variables = variables.checked_add(1).ok_or(CandidateMiss::Budget)?;
            if variables > budget.limits.variables {
                return Err(CandidateMiss::Budget);
            }
            mapping[id] = variables as i32;
        }
        Ok(if literal > 0 {
            mapping[id]
        } else {
            -mapping[id]
        })
    };
    budget.allocate(
        flat.len()
            .checked_add(2)
            .and_then(|n| n.checked_mul(4))
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut compact = Vec::new();
    compact
        .try_reserve_exact(flat.len() + 2)
        .map_err(|_| CandidateMiss::Budget)?;
    compact.extend([1, 0]);
    for literal in flat {
        budget.tick()?;
        compact.push(if literal == 0 { 0 } else { remap(literal)? });
    }
    // Reconstruction and query gates use the same remapping, including
    // unconstrained primary cells absent from the simplified clauses.
    let class_cells = d
        .classes
        .iter()
        .try_fold(0usize, |n, row| n.checked_add(row.len()))
        .ok_or(CandidateMiss::Budget)?;
    budget.allocate(
        class_cells
            .checked_mul(4)
            .and_then(|n| {
                d.classes
                    .len()
                    .checked_mul(std::mem::size_of::<Vec<i32>>())
                    .and_then(|headers| n.checked_add(headers))
            })
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut classes = Vec::new();
    classes
        .try_reserve_exact(d.classes.len())
        .map_err(|_| CandidateMiss::Budget)?;
    for row in &d.classes {
        let mut out = Vec::new();
        out.try_reserve_exact(row.len())
            .map_err(|_| CandidateMiss::Budget)?;
        for &literal in row {
            budget.tick()?;
            out.push(remap(literal)?);
        }
        classes.push(out);
    }
    budget.allocate(
        d.edges
            .len()
            .checked_mul(std::mem::size_of::<(
                sroiq_syntax::RoleName,
                usize,
                usize,
                i32,
            )>())
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut edges = Vec::new();
    edges
        .try_reserve_exact(d.edges.len())
        .map_err(|_| CandidateMiss::Budget)?;
    for &(role, x, y, literal) in &d.edges {
        budget.tick()?;
        edges.push((role, x, y, remap(literal)?));
    }
    let clauses = compact.iter().filter(|&&l| l == 0).count();
    budget.allocate(
        d.individuals
            .len()
            .saturating_mul(std::mem::size_of::<usize>())
            .saturating_add(
                d.data
                    .iter()
                    .map(std::collections::BTreeSet::len)
                    .sum::<usize>()
                    .saturating_mul(128),
            ),
    )?;
    budget.check()?;
    let mut stats = d.stats.clone();
    stats.variables = variables;
    stats.clauses = clauses;
    tracing::debug!(target: "sroiq::finite_model", original_variables = d.cnf.variables,
        variables, clauses, equivalences, "reduced finite candidate");
    Ok(ProgramData {
        objects: d.objects,
        individuals: d.individuals.clone(),
        classes,
        edges,
        data: d.data.clone(),
        cnf: BaseCnf {
            variables,
            clauses,
            flat: compact,
        },
        stats,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::finite_model::CandidateLimits;
    fn satisfied(flat: &[i32], values: &[i8]) -> bool {
        flat.split_inclusive(|&l| l == 0).all(|c| {
            c[..c.len() - 1]
                .iter()
                .any(|&l| (values[l.unsigned_abs() as usize] > 0) == (l > 0))
        })
    }
    #[test]
    fn unit_simplification_preserves_all_completions_of_tiny_fixed_assignments() {
        // Includes cascading implications, disjunction, tautology, signed
        // choices, and a contradictory prefix. Compare independent truth
        // tables against unit propagation, not a second copy of the algorithm.
        let mut cases = vec![
            vec![1, 0, 2, 3, 0, -2, 4, 0, -4, 3, 0],
            vec![1, 0, 2, 0, -2, 3, 0, -3, 0],
            vec![1, 0, 2, -2, 0, -3, 4, 0],
        ];
        // Deterministic generated formulas include repeated/signed literals and
        // empty clauses. Each is checked against every tiny total assignment.
        let mut seed = 0x44a19c27u32;
        for _ in 0..256 {
            let mut flat = vec![1, 0];
            for _ in 0..6 {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                let length = (seed >> 16) % 5;
                for _ in 0..length {
                    seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                    let literal = 1 + ((seed >> 16) % 4) as i32;
                    flat.push(if seed & 1 == 0 { literal } else { -literal });
                }
                flat.push(0);
            }
            cases.push(flat);
        }
        for flat in cases {
            let base = BaseCnf {
                variables: 4,
                clauses: flat.iter().filter(|&&l| l == 0).count(),
                flat,
            };
            for prefix in 0..27 {
                let mut fixed = vec![0i8; 5];
                fixed[1] = 1;
                fixed[2] = (prefix % 3) as i8 - 1;
                fixed[3] = ((prefix / 3) % 3) as i8 - 1;
                fixed[4] = (prefix / 9) as i8 - 1;
                let original = fixed.clone();
                let limits = CandidateLimits::default();
                let budget = Budget::new(&limits, None);
                let result = simplify(&base, &mut fixed, &budget);
                let mut models = 0;
                for bits in 0..8 {
                    let values = vec![
                        0,
                        1,
                        if bits & 1 == 0 { -1 } else { 1 },
                        if bits & 2 == 0 { -1 } else { 1 },
                        if bits & 4 == 0 { -1 } else { 1 },
                    ];
                    if original
                        .iter()
                        .zip(&values)
                        .any(|(&a, &b)| a != 0 && a != b)
                    {
                        continue;
                    }
                    let before = satisfied(&base.flat, &values);
                    if before {
                        models += 1;
                    }
                    let after = match &result {
                        Ok(flat) => {
                            fixed.iter().zip(&values).all(|(&a, &b)| a == 0 || a == b)
                                && satisfied(flat, &values)
                        }
                        Err(CandidateMiss::BoundedUnsat) => false,
                        _ => panic!("unexpected miss"),
                    };
                    assert_eq!(before, after);
                }
                if matches!(result, Err(CandidateMiss::BoundedUnsat)) {
                    assert_eq!(models, 0);
                }
            }
        }
    }
}
