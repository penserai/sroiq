//! Exact finite refuter for unary named-class constraints.
//!
//! A large and useful OWL fragment is propositional once a named individual
//! is fixed: named class assertions are Boolean variables, a named-class GCI
//! with a union on the right is a clause, and named disjointness is a binary
//! negative clause. General tableau branching can revisit equivalent partial
//! assignments many times. This module projects only those exact consequences
//! and decides the resulting CNF directly with bounded DPLL.
//!
//! An inconsistent projection is a proof that the source ontology is
//! inconsistent. A satisfiable or resource-bounded projection says nothing
//! about the rest of SROIQ and therefore falls through to the tableau.

use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, FxMap, FxSet, IndividualName, Ontology};

use crate::cancel::{CancellationToken, Cancelled};

const MAX_VARIABLES: usize = 1_024;
const MAX_CLAUSES: usize = 16_384;
// Absolute optimizer ceiling. Each request further caps recursive search with
// the same allowance that bounds its projection scratch.
const MAX_SEARCH_STEPS: usize = 16_384;
const MAX_ASSERTION_NODES: usize = 65_536;
// Source clauses remain live while each compact problem is encoded, and DPLL
// retains one assignment per branch depth. A miss is conservative: the full
// tableau remains the complete authority for the request.
const MAX_PROJECTION_RECORDS: usize = 2_097_152;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ProjectionError {
    Budget,
    Cancelled,
}

impl From<Cancelled> for ProjectionError {
    fn from(_: Cancelled) -> Self {
        Self::Cancelled
    }
}

struct ProjectionBudget<'a> {
    records: usize,
    limit: usize,
    cancel: Option<&'a CancellationToken>,
}

impl<'a> ProjectionBudget<'a> {
    #[cfg(test)]
    fn new(cancel: Option<&'a CancellationToken>) -> Result<Self, ProjectionError> {
        Self::with_limit(cancel, MAX_PROJECTION_RECORDS)
    }

    fn with_limit(
        cancel: Option<&'a CancellationToken>,
        record_limit: usize,
    ) -> Result<Self, ProjectionError> {
        let budget = Self {
            records: 0,
            limit: record_limit.min(MAX_PROJECTION_RECORDS),
            cancel,
        };
        budget.checkpoint()?;
        Ok(budget)
    }

    fn checkpoint(&self) -> Result<(), ProjectionError> {
        if self.cancel.is_some_and(CancellationToken::is_cancelled) {
            Err(ProjectionError::Cancelled)
        } else {
            Ok(())
        }
    }

    fn ensure_temporary(&self, additional: usize) -> Result<(), ProjectionError> {
        if self
            .records
            .checked_add(additional)
            .is_none_or(|projected| projected > self.limit)
        {
            Err(ProjectionError::Budget)
        } else {
            Ok(())
        }
    }

    fn admit(&mut self, additional: usize) -> Result<(), ProjectionError> {
        self.ensure_temporary(additional)?;
        self.records += additional;
        Ok(())
    }

    fn search_step_limit(&self) -> usize {
        self.limit.min(MAX_SEARCH_STEPS)
    }

    fn search_work_limit(&self) -> usize {
        self.limit
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Literal {
    variable: usize,
    positive: bool,
}

struct SourceClause {
    literals: Vec<(ConceptName, bool)>,
    source: AxiomId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Search {
    Satisfiable,
    Inconsistent,
    Budget,
    Cancelled,
}

/// Monotonic CPU-work ledger for one optional finite solve. A rejected charge
/// checks cancellation before reporting an ordinary optimizer budget miss.
struct SearchWork<'a> {
    records: usize,
    limit: usize,
    cancel: Option<&'a CancellationToken>,
}

impl SearchWork<'_> {
    fn charge(&mut self, additional: usize) -> Result<(), Search> {
        let over_limit = self
            .records
            .checked_add(additional)
            .is_none_or(|projected| projected > self.limit);
        if over_limit {
            return if self.cancel.is_some_and(CancellationToken::is_cancelled) {
                Err(Search::Cancelled)
            } else {
                Err(Search::Budget)
            };
        }
        self.records += additional;
        Ok(())
    }
}

struct Problem<'a> {
    clauses: Vec<Vec<Literal>>,
    steps: usize,
    step_limit: usize,
    work: SearchWork<'a>,
}

impl Problem<'_> {
    fn search(&mut self, mut assignment: Vec<Option<bool>>) -> Search {
        if self
            .work
            .cancel
            .is_some_and(CancellationToken::is_cancelled)
        {
            return Search::Cancelled;
        }
        self.steps += 1;
        if self.steps > self.step_limit {
            return Search::Budget;
        }

        loop {
            let mut unit = None;
            let mut branch = None;
            let mut best_width = usize::MAX;

            for (clause_index, clause) in self.clauses.iter().enumerate() {
                if clause_index & 63 == 0
                    && self
                        .work
                        .cancel
                        .is_some_and(CancellationToken::is_cancelled)
                {
                    return Search::Cancelled;
                }
                if let Err(stop) = self.work.charge(1) {
                    return stop;
                }
                let mut satisfied = false;
                let mut unassigned = 0;
                let mut candidate = None;
                for (literal_index, &literal) in clause.iter().enumerate() {
                    if literal_index & 255 == 0
                        && self
                            .work
                            .cancel
                            .is_some_and(CancellationToken::is_cancelled)
                    {
                        return Search::Cancelled;
                    }
                    if let Err(stop) = self.work.charge(1) {
                        return stop;
                    }
                    match assignment[literal.variable] {
                        Some(value) if value == literal.positive => {
                            satisfied = true;
                            break;
                        }
                        Some(_) => {}
                        None => {
                            unassigned += 1;
                            candidate = Some(literal);
                        }
                    }
                }
                if satisfied {
                    continue;
                }
                if unassigned == 0 {
                    return Search::Inconsistent;
                }
                if unassigned == 1 {
                    unit = candidate;
                    break;
                }
                if unassigned < best_width {
                    best_width = unassigned;
                    branch = candidate;
                }
            }

            if let Some(literal) = unit {
                match assignment[literal.variable] {
                    Some(value) if value != literal.positive => return Search::Inconsistent,
                    Some(_) => {}
                    None => assignment[literal.variable] = Some(literal.positive),
                }
                continue;
            }

            let Some(literal) = branch else {
                return Search::Satisfiable;
            };
            let mut saw_budget = false;
            // Try the clause's satisfying polarity first. This is deterministic
            // and usually closes positive OWL union obligations immediately.
            for value in [literal.positive, !literal.positive] {
                if let Err(stop) = self.work.charge(assignment.len()) {
                    return stop;
                }
                let mut child = assignment.clone();
                child[literal.variable] = Some(value);
                match self.search(child) {
                    Search::Satisfiable => return Search::Satisfiable,
                    Search::Inconsistent => {}
                    Search::Budget => saw_budget = true,
                    Search::Cancelled => return Search::Cancelled,
                }
            }
            return if saw_budget {
                Search::Budget
            } else {
                Search::Inconsistent
            };
        }
    }
}

fn named_literal(concept: &Concept) -> Option<(ConceptName, bool)> {
    match concept {
        Concept::Named(class) => Some((*class, true)),
        Concept::Not(inner) => match inner.as_ref() {
            Concept::Named(class) => Some((*class, false)),
            _ => None,
        },
        _ => None,
    }
}

fn disjunction_width(
    concept: &Concept,
    budget: &ProjectionBudget<'_>,
) -> Result<Option<usize>, ProjectionError> {
    match concept {
        Concept::Bottom => Ok(Some(0)),
        Concept::Or(parts) => {
            if parts.len() > MAX_VARIABLES {
                return Err(ProjectionError::Budget);
            }
            for (index, part) in parts.iter().enumerate() {
                if index & 63 == 0 {
                    budget.checkpoint()?;
                }
                if named_literal(part).is_none() {
                    return Ok(None);
                }
            }
            Ok(Some(parts.len()))
        }
        _ => Ok(named_literal(concept).map(|_| 1)),
    }
}

fn append_disjunction(
    output: &mut Vec<(ConceptName, bool)>,
    concept: &Concept,
    budget: &ProjectionBudget<'_>,
) -> Result<(), ProjectionError> {
    match concept {
        Concept::Bottom => {}
        Concept::Or(parts) => {
            for (index, part) in parts.iter().enumerate() {
                if index & 63 == 0 {
                    budget.checkpoint()?;
                }
                output.push(named_literal(part).expect("the disjunction was validated"));
            }
        }
        _ => {
            output.push(named_literal(concept).expect("the unary literal was validated"));
        }
    }
    Ok(())
}

fn project_clause(
    concept: &Concept,
    extra: Option<(ConceptName, bool)>,
    source: AxiomId,
    current_clause_count: usize,
    budget: &mut ProjectionBudget<'_>,
) -> Result<Option<SourceClause>, ProjectionError> {
    let Some(width) = disjunction_width(concept, budget)? else {
        return Ok(None);
    };
    let Some(width) = width.checked_add(usize::from(extra.is_some())) else {
        return Err(ProjectionError::Budget);
    };
    if current_clause_count >= MAX_CLAUSES || width > MAX_VARIABLES {
        return Err(ProjectionError::Budget);
    }
    // SourceClause, its owned literal vector, and every literal cell.
    budget.admit(2usize.saturating_add(width))?;
    let mut literals = Vec::with_capacity(width);
    append_disjunction(&mut literals, concept, budget)?;
    if let Some(extra) = extra {
        literals.push(extra);
    }
    Ok(Some(SourceClause { literals, source }))
}

fn project_assertion<'a>(
    concept: &'a Concept,
    source: AxiomId,
    budget: &mut ProjectionBudget<'_>,
) -> Result<Option<Vec<SourceClause>>, ProjectionError> {
    // Validate the whole conjunction before retaining any clauses. This keeps
    // unsupported assertions atomic and replaces recursive descent with a
    // bounded iterative walk.
    budget.ensure_temporary(2)?;
    let mut stack = Vec::with_capacity(1);
    let mut leaves = Vec::<(&'a Concept, usize)>::new();
    stack.push(concept);
    let mut visited = 0usize;
    while let Some(current) = stack.pop() {
        visited = visited.checked_add(1).ok_or(ProjectionError::Budget)?;
        if visited > MAX_ASSERTION_NODES {
            return Err(ProjectionError::Budget);
        }
        match current {
            Concept::Top => {}
            Concept::And(parts) => {
                let projected_nodes = visited
                    .checked_add(stack.len())
                    .and_then(|nodes| nodes.checked_add(parts.len()))
                    .ok_or(ProjectionError::Budget)?;
                if projected_nodes > MAX_ASSERTION_NODES {
                    return Err(ProjectionError::Budget);
                }
                for part in parts.iter().rev() {
                    budget.checkpoint()?;
                    budget.ensure_temporary(
                        stack.len().saturating_add(leaves.len()).saturating_add(3),
                    )?;
                    stack.push(part);
                }
            }
            _ => {
                let Some(width) = disjunction_width(current, budget)? else {
                    return Ok(None);
                };
                if leaves.len() >= MAX_CLAUSES {
                    return Err(ProjectionError::Budget);
                }
                budget
                    .ensure_temporary(stack.len().saturating_add(leaves.len()).saturating_add(3))?;
                leaves.push((current, width));
            }
        }
    }

    let records = leaves.iter().try_fold(0usize, |records, (_, width)| {
        records
            .checked_add(2usize.saturating_add(*width))
            .ok_or(ProjectionError::Budget)
    })?;
    // The leaf-reference vector remains live while retained clauses are built.
    budget.ensure_temporary(
        records
            .checked_add(leaves.len())
            .and_then(|records| records.checked_add(1))
            .ok_or(ProjectionError::Budget)?,
    )?;
    budget.admit(records)?;

    let mut clauses = Vec::with_capacity(leaves.len());
    for (index, (leaf, width)) in leaves.into_iter().enumerate() {
        if index & 63 == 63 {
            budget.checkpoint()?;
        }
        let mut literals = Vec::with_capacity(width);
        append_disjunction(&mut literals, leaf, budget)?;
        clauses.push(SourceClause { literals, source });
    }
    Ok(Some(clauses))
}

fn admit_fixed_clauses(
    current_clause_count: usize,
    clause_count: usize,
    width: usize,
    budget: &mut ProjectionBudget<'_>,
) -> Result<(), ProjectionError> {
    if current_clause_count
        .checked_add(clause_count)
        .is_none_or(|count| count > MAX_CLAUSES)
        || width > MAX_VARIABLES
    {
        return Err(ProjectionError::Budget);
    }
    let records_per_clause = 2usize.saturating_add(width);
    let Some(records) = clause_count.checked_mul(records_per_clause) else {
        return Err(ProjectionError::Budget);
    };
    budget.admit(records)
}

fn decide(
    universal: &[SourceClause],
    local: &[SourceClause],
    budget: &ProjectionBudget<'_>,
) -> Result<Option<bool>, ProjectionError> {
    budget.checkpoint()?;
    let Some(clause_count) = universal.len().checked_add(local.len()) else {
        return Err(ProjectionError::Budget);
    };
    if clause_count > MAX_CLAUSES {
        return Err(ProjectionError::Budget);
    }
    let mut variables = FxMap::<ConceptName, usize>::default();
    let mut literal_count = 0usize;
    for clause in universal.iter().chain(local) {
        budget.checkpoint()?;
        literal_count = literal_count
            .checked_add(clause.literals.len())
            .ok_or(ProjectionError::Budget)?;
        for (index, &(class, _)) in clause.literals.iter().enumerate() {
            if index & 255 == 0 {
                budget.checkpoint()?;
            }
            if !variables.contains_key(&class) {
                if variables.len() >= MAX_VARIABLES {
                    return Err(ProjectionError::Budget);
                }
                budget.ensure_temporary(2usize.saturating_add(variables.len()))?;
                variables.insert(class, variables.len());
            }
        }
    }

    let encoded_records = 1usize
        .checked_add(clause_count)
        .and_then(|records| records.checked_add(literal_count))
        .ok_or(ProjectionError::Budget)?;
    let search_records = variables
        .len()
        .checked_add(1)
        .and_then(|width| width.checked_mul(width))
        .ok_or(ProjectionError::Budget)?;
    let temporary_records = 1usize
        .checked_add(variables.len())
        .and_then(|records| records.checked_add(encoded_records))
        .and_then(|records| records.checked_add(search_records))
        .ok_or(ProjectionError::Budget)?;
    budget.ensure_temporary(temporary_records)?;

    let mut encoded = Vec::with_capacity(clause_count);
    for clause in universal.iter().chain(local) {
        budget.checkpoint()?;
        let mut literals = Vec::with_capacity(clause.literals.len());
        for (index, &(class, positive)) in clause.literals.iter().enumerate() {
            if index & 255 == 0 {
                budget.checkpoint()?;
            }
            literals.push(Literal {
                variable: variables[&class],
                positive,
            });
        }
        encoded.push(literals);
    }
    let mut problem = Problem {
        clauses: encoded,
        steps: 0,
        step_limit: budget.search_step_limit(),
        work: SearchWork {
            records: 0,
            limit: budget.search_work_limit(),
            cancel: budget.cancel,
        },
    };
    Ok(match problem.search(vec![None; variables.len()]) {
        Search::Satisfiable => Some(false),
        Search::Inconsistent => Some(true),
        Search::Budget => None,
        Search::Cancelled => return Err(ProjectionError::Cancelled),
    })
}

fn source_axioms(
    universal: &[SourceClause],
    local: &[SourceClause],
    budget: &ProjectionBudget<'_>,
) -> Result<Vec<AxiomId>, ProjectionError> {
    let clause_count = universal.len().saturating_add(local.len());
    budget.ensure_temporary(2usize.saturating_add(clause_count.saturating_mul(2)))?;
    let mut seen = FxSet::default();
    let mut sources = Vec::new();
    for (index, clause) in universal.iter().chain(local).enumerate() {
        if index & 255 == 255 {
            budget.checkpoint()?;
        }
        if seen.insert(clause.source) {
            sources.push(clause.source);
        }
    }
    Ok(sources)
}

fn has_branching_clause(
    universal: &[SourceClause],
    local: &[SourceClause],
    budget: &ProjectionBudget<'_>,
) -> Result<bool, ProjectionError> {
    // The tableau already gives compact, more detailed derivation proofs for
    // Horn and direct assertion contradictions. Reserve this specialized
    // solver for actual finite disjunction search.
    for (index, clause) in universal.iter().chain(local).enumerate() {
        if index & 255 == 255 {
            budget.checkpoint()?;
        }
        if clause.literals.len() >= 3 {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Return a sound source-axiom refutation for an inconsistent unary projection.
pub(super) fn inconsistent(
    ontology: &Ontology,
    cancel: Option<&CancellationToken>,
    record_limit: usize,
) -> Result<Option<Vec<AxiomId>>, Cancelled> {
    match inconsistent_bounded(ontology, cancel, record_limit) {
        Ok(result) => Ok(result),
        Err(ProjectionError::Budget) => Ok(None),
        Err(ProjectionError::Cancelled) => Err(Cancelled),
    }
}

fn inconsistent_bounded(
    ontology: &Ontology,
    cancel: Option<&CancellationToken>,
    record_limit: usize,
) -> Result<Option<Vec<AxiomId>>, ProjectionError> {
    let mut budget = ProjectionBudget::with_limit(cancel, record_limit)?;
    // The universal vector and assertion map remain live through every solve.
    budget.admit(2)?;
    let mut universal = Vec::<SourceClause>::new();
    let mut assertions = FxMap::<IndividualName, Vec<SourceClause>>::default();

    for (source, axiom) in ontology.axioms() {
        budget.checkpoint()?;
        match axiom {
            Axiom::SubClassOf(Concept::Named(left), right) => {
                if let Some(clause) = project_clause(
                    right,
                    Some((*left, false)),
                    source,
                    universal.len(),
                    &mut budget,
                )? {
                    universal.push(clause);
                }
            }
            Axiom::SubClassOf(Concept::Top, right) => {
                if let Some(clause) =
                    project_clause(right, None, source, universal.len(), &mut budget)?
                {
                    universal.push(clause);
                }
            }
            Axiom::EquivalentClasses(parts) => {
                let mut all_named = true;
                for (index, part) in parts.iter().enumerate() {
                    if index & 255 == 255 {
                        budget.checkpoint()?;
                    }
                    if !matches!(part, Concept::Named(_)) {
                        all_named = false;
                        break;
                    }
                }
                if !all_named {
                    continue;
                }
                let pair_count = parts
                    .len()
                    .checked_mul(parts.len().saturating_sub(1))
                    .map(|count| count / 2)
                    .ok_or(ProjectionError::Budget)?;
                let clause_count = pair_count.checked_mul(2).ok_or(ProjectionError::Budget)?;
                admit_fixed_clauses(universal.len(), clause_count, 2, &mut budget)?;
                for i in 0..parts.len() {
                    budget.checkpoint()?;
                    let Concept::Named(left) = parts[i] else {
                        unreachable!()
                    };
                    for right in parts.iter().skip(i + 1) {
                        budget.checkpoint()?;
                        let Concept::Named(right) = right else {
                            unreachable!()
                        };
                        universal.push(SourceClause {
                            literals: vec![(left, false), (*right, true)],
                            source,
                        });
                        universal.push(SourceClause {
                            literals: vec![(*right, false), (left, true)],
                            source,
                        });
                    }
                }
            }
            Axiom::DisjointClasses(parts) => {
                let mut all_named = true;
                for (index, part) in parts.iter().enumerate() {
                    if index & 255 == 255 {
                        budget.checkpoint()?;
                    }
                    if !matches!(part, Concept::Named(_)) {
                        all_named = false;
                        break;
                    }
                }
                if !all_named {
                    continue;
                }
                let clause_count = parts
                    .len()
                    .checked_mul(parts.len().saturating_sub(1))
                    .map(|count| count / 2)
                    .ok_or(ProjectionError::Budget)?;
                admit_fixed_clauses(universal.len(), clause_count, 2, &mut budget)?;
                for i in 0..parts.len() {
                    budget.checkpoint()?;
                    let Concept::Named(left) = parts[i] else {
                        unreachable!()
                    };
                    for right in parts.iter().skip(i + 1) {
                        budget.checkpoint()?;
                        let Concept::Named(right) = right else {
                            unreachable!()
                        };
                        universal.push(SourceClause {
                            literals: vec![(left, false), (*right, false)],
                            source,
                        });
                    }
                }
            }
            Axiom::ClassAssertion(concept, individual) => {
                // Unsupported expressions remain the tableau's responsibility,
                // but this individual must still receive all universal clauses.
                let Some(projected) = project_assertion(concept, source, &mut budget)? else {
                    continue;
                };
                if projected.is_empty() {
                    continue;
                }
                let current = assertions.get(individual).map_or(0, Vec::len);
                if current
                    .checked_add(projected.len())
                    .is_none_or(|count| count > MAX_CLAUSES)
                {
                    return Err(ProjectionError::Budget);
                }
                if !assertions.contains_key(individual) {
                    // One map entry and its owned clause vector.
                    budget.admit(2)?;
                }
                assertions.entry(*individual).or_default().extend(projected);
            }
            _ => {}
        }
    }

    // OWL interpretations have a non-empty domain, so universal Top clauses
    // alone may refute an ontology even when it has no named individuals.
    if has_branching_clause(&universal, &[], &budget)?
        && decide(&universal, &[], &budget)? == Some(true)
    {
        return Ok(Some(source_axioms(&universal, &[], &budget)?));
    }
    let mut seen_local_signatures: FxSet<Vec<Vec<(ConceptName, bool)>>> = FxSet::default();
    for local in assertions.values() {
        budget.checkpoint()?;
        let mut sig: Vec<Vec<(ConceptName, bool)>> = local
            .iter()
            .map(|clause| {
                let mut lits = clause.literals.clone();
                lits.sort_unstable();
                lits.dedup();
                lits
            })
            .collect();
        sig.sort_unstable();
        sig.dedup();
        if !seen_local_signatures.insert(sig) {
            continue;
        }
        if universal
            .len()
            .checked_add(local.len())
            .is_none_or(|count| count > MAX_CLAUSES)
        {
            return Err(ProjectionError::Budget);
        }
        if has_branching_clause(&universal, local, &budget)?
            && decide(&universal, local, &budget)? == Some(true)
        {
            return Ok(Some(source_axioms(&universal, local, &budget)?));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dpll_matches_all_three_variable_assignments() {
        let classes = [
            ConceptName::from_raw(0),
            ConceptName::from_raw(1),
            ConceptName::from_raw(2),
        ];
        let clause_shapes = [
            vec![(classes[0], true), (classes[1], false)],
            vec![(classes[1], true), (classes[2], true)],
            vec![(classes[0], false), (classes[2], false)],
            vec![(classes[0], true)],
            vec![(classes[2], false)],
        ];
        for mask in 0_u32..(1 << clause_shapes.len()) {
            let clauses: Vec<_> = clause_shapes
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .map(|(index, literals)| SourceClause {
                    literals: literals.clone(),
                    source: AxiomId::from_raw(index as u32),
                })
                .collect();
            let brute_sat = (0_u8..8).any(|assignment| {
                clauses.iter().all(|clause| {
                    clause.literals.iter().any(|&(class, positive)| {
                        let value = assignment & (1 << class.as_u32()) != 0;
                        value == positive
                    })
                })
            });
            let budget = ProjectionBudget::new(None).unwrap();
            assert_eq!(
                decide(&clauses, &[], &budget),
                Ok(Some(!brute_sat)),
                "mask={mask:05b}"
            );
        }
    }

    #[test]
    fn bounded_projection_preserves_a_unary_refutation() {
        let mut ontology = Ontology::new();
        let root = ontology.interner_mut().intern_concept("Root");
        let a = ontology.interner_mut().intern_concept("A");
        let b = ontology.interner_mut().intern_concept("B");
        let individual = ontology.interner_mut().intern_individual("i");
        let membership =
            ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(root), individual));
        let obligation = ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(root),
            Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
        ));
        let deny_a = ontology.add_axiom(Axiom::ClassAssertion(
            Concept::Not(Box::new(Concept::Named(a))),
            individual,
        ));
        let deny_b = ontology.add_axiom(Axiom::ClassAssertion(
            Concept::Not(Box::new(Concept::Named(b))),
            individual,
        ));

        let sources = inconsistent_bounded(&ontology, None, MAX_PROJECTION_RECORDS)
            .expect("the tiny projection is admitted")
            .expect("both alternatives are denied");

        assert_eq!(sources, vec![obligation, membership, deny_a, deny_b]);
    }

    #[test]
    fn request_record_limit_rejects_unary_projection_before_owners() {
        let ontology = Ontology::new();

        assert_eq!(
            ProjectionBudget::with_limit(None, 17)
                .unwrap()
                .search_step_limit(),
            17,
            "the request allowance must also bound recursive search"
        );

        assert_eq!(
            inconsistent_bounded(&ontology, None, 0),
            Err(ProjectionError::Budget),
            "the top-level owners must be admitted against the request limit first"
        );
        assert_eq!(
            inconsistent(&ontology, None, 0).expect("a budget miss is not cancellation"),
            None,
            "a request-budget miss must remain an ordinary tableau fallback"
        );
    }

    #[test]
    fn oversized_equivalence_group_declines_before_quadratic_expansion() {
        let mut ontology = Ontology::new();
        let mut classes = Vec::new();
        // 130 classes induce 16,770 directed clauses, beyond MAX_CLAUSES.
        for index in 0..130 {
            let class = ontology
                .interner_mut()
                .intern_concept(&format!("class-{index}"));
            classes.push(Concept::Named(class));
        }
        ontology.add_axiom(Axiom::EquivalentClasses(classes));

        assert_eq!(
            inconsistent_bounded(&ontology, None, MAX_PROJECTION_RECORDS),
            Err(ProjectionError::Budget)
        );
        assert_eq!(
            inconsistent(&ontology, None, MAX_PROJECTION_RECORDS)
                .expect("a budget miss is not cancellation"),
            None,
            "the complete tableau must receive an optimization miss"
        );
    }

    #[test]
    fn wide_unary_disjunction_declines_before_collecting_literals() {
        let mut ontology = Ontology::new();
        let mut parts = Vec::with_capacity(MAX_VARIABLES + 1);
        for index in 0..=MAX_VARIABLES {
            let class = ontology
                .interner_mut()
                .intern_concept(&format!("class-{index}"));
            parts.push(Concept::Named(class));
        }
        ontology.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Or(parts)));

        assert_eq!(
            inconsistent_bounded(&ontology, None, MAX_PROJECTION_RECORDS),
            Err(ProjectionError::Budget)
        );
    }

    #[test]
    fn oversized_assertion_walk_declines_without_recursive_descent() {
        let concept = Concept::And(vec![Concept::Top; MAX_ASSERTION_NODES + 1]);
        let mut budget = ProjectionBudget::new(None).unwrap();

        assert!(matches!(
            project_assertion(&concept, AxiomId::from_raw(0), &mut budget),
            Err(ProjectionError::Budget)
        ));
        assert_eq!(budget.records, 0, "the wide stack is rejected first");
    }

    #[test]
    fn cancellation_interrupts_assertion_validation_before_clause_allocation() {
        let concept = Concept::And(vec![Concept::Bottom; 8]);
        let token = CancellationToken::after_checks(2);
        let mut budget = ProjectionBudget::new(Some(&token)).unwrap();

        assert!(matches!(
            project_assertion(&concept, AxiomId::from_raw(0), &mut budget),
            Err(ProjectionError::Cancelled)
        ));
        assert!(token.is_cancelled());
        assert_eq!(budget.records, 0, "cancelled validation retains no clauses");
    }

    #[test]
    fn cancellation_interrupts_recursive_unary_search() {
        let token = CancellationToken::after_checks(3);
        let mut problem = Problem {
            clauses: vec![vec![
                Literal {
                    variable: 0,
                    positive: true,
                },
                Literal {
                    variable: 1,
                    positive: true,
                },
            ]],
            steps: 0,
            step_limit: MAX_SEARCH_STEPS,
            work: SearchWork {
                records: 0,
                limit: MAX_PROJECTION_RECORDS,
                cancel: Some(&token),
            },
        };

        assert!(matches!(
            problem.search(vec![None, None]),
            Search::Cancelled
        ));
        assert!(token.is_cancelled());
        assert_eq!(problem.steps, 1, "the child search must not start");
    }

    #[test]
    fn request_limit_bounds_recursive_unary_search_steps() {
        let mut problem = Problem {
            clauses: vec![vec![
                Literal {
                    variable: 0,
                    positive: true,
                },
                Literal {
                    variable: 1,
                    positive: true,
                },
            ]],
            steps: 0,
            step_limit: 1,
            work: SearchWork {
                records: 0,
                limit: MAX_PROJECTION_RECORDS,
                cancel: None,
            },
        };

        assert!(matches!(problem.search(vec![None, None]), Search::Budget));
        assert_eq!(problem.steps, 3, "both bounded polarities are observed");
    }

    #[test]
    fn request_limit_bounds_unary_scan_work_inside_one_step() {
        let mut problem = Problem {
            clauses: vec![vec![
                Literal {
                    variable: 0,
                    positive: true,
                },
                Literal {
                    variable: 1,
                    positive: true,
                },
            ]],
            steps: 0,
            step_limit: MAX_SEARCH_STEPS,
            work: SearchWork {
                records: 0,
                limit: 1,
                cancel: None,
            },
        };

        assert!(matches!(problem.search(vec![None, None]), Search::Budget));
        assert_eq!(problem.steps, 1, "the scan is bounded before recursion");
        assert_eq!(problem.work.records, 1, "the request limit is exact");
    }

    #[test]
    fn cancellation_precedes_unary_scan_work_exhaustion() {
        let token = CancellationToken::after_checks(0);
        let mut work = SearchWork {
            records: 0,
            limit: 0,
            cancel: Some(&token),
        };

        assert!(matches!(work.charge(1), Err(Search::Cancelled)));
        assert!(token.is_cancelled());
        assert_eq!(work.records, 0);
    }

    #[test]
    fn cancelled_unary_preflight_never_returns_a_refutation() {
        let token = CancellationToken::after_checks(0);
        assert!(matches!(
            inconsistent(&Ontology::new(), Some(&token), MAX_PROJECTION_RECORDS),
            Err(Cancelled)
        ));
    }
}
