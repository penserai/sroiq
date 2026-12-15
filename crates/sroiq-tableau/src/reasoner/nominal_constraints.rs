//! Exact finite solver for the equality clauses induced by nominals.
//!
//! OWL `oneOf` SAT encodings are a poor fit for general tableau search: every
//! Boolean choice is represented by a merge, so recreating the same partition
//! through many merge orders dominates the search. This module projects the
//! sound nominal-only consequences of an ontology into disjunctions of
//! equalities and decides inconsistency with a rollback-free union-find DPLL.
//! A satisfiable projection proves nothing about the full ontology; an
//! inconsistent projection is already an inconsistency of the full ontology.

use std::collections::BTreeSet;

use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, FxMap, IndividualName, Ontology};

use crate::cancel::{CancellationToken, Cancelled};

const MAX_NOMINALS: usize = 256;
const MAX_CLAUSES: usize = 8_192;
// Absolute optimizer ceiling. Each request further caps recursive search with
// the same allowance that bounds its projection scratch.
const MAX_SEARCH_STEPS: usize = 1_000_000;
// Original and mapped clauses coexist until the compact problem is ready;
// recursive search also retains one partition and one best-clause vector per
// merge depth. Keep all of that optimizer-only scratch under one fixed cap.
// Exceeding it is an optimization miss: the complete tableau remains the
// authority for the request.
const MAX_PROJECTION_RECORDS: usize = 1_048_576;

type Equality = (usize, usize);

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

    fn admit(&mut self, additional: usize) -> Result<(), ProjectionError> {
        let Some(projected) = self.records.checked_add(additional) else {
            return Err(ProjectionError::Budget);
        };
        if projected > self.limit {
            return Err(ProjectionError::Budget);
        }
        self.records = projected;
        Ok(())
    }

    fn search_step_limit(&self) -> usize {
        self.limit.min(MAX_SEARCH_STEPS)
    }

    fn search_work_limit(&self) -> usize {
        self.limit
    }
}

#[derive(Clone)]
struct Partition {
    parent: Vec<usize>,
    rank: Vec<u8>,
}

impl Partition {
    fn new(len: usize) -> Self {
        Self {
            parent: (0..len).collect(),
            rank: vec![0; len],
        }
    }

    fn root(&self, mut value: usize) -> usize {
        while self.parent[value] != value {
            value = self.parent[value];
        }
        value
    }

    fn merge(&mut self, a: usize, b: usize) {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a == b {
            return;
        }
        if self.rank[a] < self.rank[b] {
            std::mem::swap(&mut a, &mut b);
        }
        self.parent[b] = a;
        if self.rank[a] == self.rank[b] {
            self.rank[a] += 1;
        }
    }

    fn retained_record_count(&self) -> usize {
        self.parent.len().saturating_add(self.rank.len())
    }
}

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
    clauses: Vec<Vec<Equality>>,
    different: Vec<Equality>,
    steps: usize,
    step_limit: usize,
    work: SearchWork<'a>,
}

impl Problem<'_> {
    fn is_cancelled(&self) -> bool {
        self.work
            .cancel
            .is_some_and(CancellationToken::is_cancelled)
    }

    fn violates_difference(&mut self, partition: &Partition) -> Result<bool, Search> {
        for (index, &(a, b)) in self.different.iter().enumerate() {
            if index & 1023 == 0 && self.is_cancelled() {
                return Err(Search::Cancelled);
            }
            self.work.charge(1)?;
            if partition.root(a) == partition.root(b) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn search(&mut self, mut partition: Partition) -> Search {
        if self.is_cancelled() {
            return Search::Cancelled;
        }
        self.steps += 1;
        if self.steps > self.step_limit {
            return Search::Budget;
        }

        loop {
            let violates_difference = match self.violates_difference(&partition) {
                Ok(violates) => violates,
                Err(stop) => return stop,
            };
            if violates_difference {
                return Search::Inconsistent;
            }
            let mut unit = None;
            let mut best: Option<Vec<Equality>> = None;
            for (clause_index, clause) in self.clauses.iter().enumerate() {
                if clause_index & 63 == 0 && self.is_cancelled() {
                    return Search::Cancelled;
                }
                if let Err(stop) = self.work.charge(1) {
                    return stop;
                }
                let mut satisfied = false;
                for (equality_index, &(a, b)) in clause.iter().enumerate() {
                    if equality_index & 63 == 0 && self.is_cancelled() {
                        return Search::Cancelled;
                    }
                    if let Err(stop) = self.work.charge(1) {
                        return stop;
                    }
                    if partition.root(a) == partition.root(b) {
                        satisfied = true;
                        break;
                    }
                }
                if satisfied {
                    continue;
                }
                let mut viable = Vec::new();
                for (equality_index, &(a, b)) in clause.iter().enumerate() {
                    if equality_index & 63 == 0 && self.is_cancelled() {
                        return Search::Cancelled;
                    }
                    if let Err(stop) = self.work.charge(1) {
                        return stop;
                    }
                    let (a, b) = (partition.root(a), partition.root(b));
                    let mut forbidden = false;
                    for (different_index, &(x, y)) in self.different.iter().enumerate() {
                        if different_index & 1023 == 0 && self.is_cancelled() {
                            return Search::Cancelled;
                        }
                        if let Err(stop) = self.work.charge(1) {
                            return stop;
                        }
                        let (x, y) = (partition.root(x), partition.root(y));
                        if (a == x && b == y) || (a == y && b == x) {
                            forbidden = true;
                            break;
                        }
                    }
                    if !forbidden {
                        viable.push((a, b));
                    }
                }
                if viable.is_empty() {
                    return Search::Inconsistent;
                }
                if viable.len() == 1 {
                    unit = viable.first().copied();
                    break;
                }
                if best.as_ref().is_none_or(|old| viable.len() < old.len()) {
                    best = Some(viable);
                }
            }
            if let Some((a, b)) = unit {
                partition.merge(a, b);
                continue;
            }
            let Some(alternatives) = best else {
                return Search::Satisfiable;
            };
            let mut saw_budget = false;
            for (a, b) in alternatives {
                if let Err(stop) = self.work.charge(partition.retained_record_count()) {
                    return stop;
                }
                let mut branch = partition.clone();
                branch.merge(a, b);
                match self.search(branch) {
                    Search::Satisfiable => return Search::Satisfiable,
                    Search::Budget => saw_budget = true,
                    Search::Inconsistent => {}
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

fn nominal_set(
    concept: &Concept,
    budget: &mut ProjectionBudget<'_>,
) -> Result<Option<Vec<IndividualName>>, ProjectionError> {
    match concept {
        Concept::Bottom => {
            budget.admit(1)?;
            Ok(Some(Vec::new()))
        }
        Concept::Nominal(individual) => {
            budget.admit(2)?;
            Ok(Some(vec![*individual]))
        }
        Concept::Or(parts) => {
            if parts.len() > MAX_NOMINALS {
                return Err(ProjectionError::Budget);
            }
            for part in parts {
                budget.checkpoint()?;
                if !matches!(part, Concept::Nominal(_)) {
                    return Ok(None);
                }
            }
            budget.admit(1usize.saturating_add(parts.len()))?;
            let mut set = Vec::with_capacity(parts.len());
            for part in parts {
                budget.checkpoint()?;
                let Concept::Nominal(individual) = part else {
                    unreachable!("the nominal disjunction was validated before allocation");
                };
                set.push(*individual);
            }
            Ok(Some(set))
        }
        _ => Ok(None),
    }
}

fn admit_clause(
    current_clause_count: usize,
    equality_count: usize,
    budget: &mut ProjectionBudget<'_>,
) -> Result<(), ProjectionError> {
    if current_clause_count >= MAX_CLAUSES || equality_count > MAX_NOMINALS {
        return Err(ProjectionError::Budget);
    }
    budget.admit(1usize.saturating_add(equality_count))
}

fn add_set_equality(
    clauses: &mut Vec<Vec<(IndividualName, IndividualName)>>,
    left: &[IndividualName],
    right: &[IndividualName],
    budget: &mut ProjectionBudget<'_>,
) -> Result<(), ProjectionError> {
    let clause_count = left.len().saturating_add(right.len());
    let Some(projected_clause_count) = clauses.len().checked_add(clause_count) else {
        return Err(ProjectionError::Budget);
    };
    if projected_clause_count > MAX_CLAUSES {
        return Err(ProjectionError::Budget);
    }
    let Some(equality_count) = left
        .len()
        .checked_mul(right.len())
        .and_then(|count| count.checked_mul(2))
    else {
        return Err(ProjectionError::Budget);
    };
    budget.admit(clause_count.saturating_add(equality_count))?;
    for &member in left {
        budget.checkpoint()?;
        let mut clause = Vec::with_capacity(right.len());
        for &other in right {
            budget.checkpoint()?;
            clause.push((member, other));
        }
        clauses.push(clause);
    }
    for &member in right {
        budget.checkpoint()?;
        let mut clause = Vec::with_capacity(left.len());
        for &other in left {
            budget.checkpoint()?;
            clause.push((member, other));
        }
        clauses.push(clause);
    }
    Ok(())
}

fn cite(
    sources: &mut BTreeSet<AxiomId>,
    id: AxiomId,
    budget: &mut ProjectionBudget<'_>,
) -> Result<(), ProjectionError> {
    if !sources.contains(&id) {
        budget.admit(1)?;
        sources.insert(id);
    }
    Ok(())
}

fn intern_name(
    names: &mut FxMap<IndividualName, usize>,
    individual: IndividualName,
    budget: &mut ProjectionBudget<'_>,
) -> Result<(), ProjectionError> {
    if names.contains_key(&individual) {
        return Ok(());
    }
    if names.len() >= MAX_NOMINALS {
        return Err(ProjectionError::Budget);
    }
    budget.admit(1)?;
    names.insert(individual, names.len());
    Ok(())
}

/// Return the source axioms of a verified nominal-constraint refutation.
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
    // Top-level map/set/vector owners remain live through compilation.
    budget.admit(7)?;
    let mut names = FxMap::<IndividualName, usize>::default();
    let mut clauses = Vec::<Vec<(IndividualName, IndividualName)>>::new();
    let mut different = Vec::<(IndividualName, IndividualName)>::new();
    let mut forced = Vec::<(IndividualName, IndividualName)>::new();
    let mut definitions = FxMap::<ConceptName, Vec<(Vec<IndividualName>, AxiomId)>>::default();
    let mut named_assertions = Vec::<(ConceptName, IndividualName, AxiomId)>::new();
    let mut sources = BTreeSet::new();

    for (id, axiom) in ontology.axioms() {
        budget.checkpoint()?;
        match axiom {
            Axiom::SameIndividual(individuals) => {
                if individuals.len() > MAX_NOMINALS {
                    return Err(ProjectionError::Budget);
                }
                if let Some((&first, rest)) = individuals.split_first() {
                    budget.admit(rest.len())?;
                    for &other in rest {
                        budget.checkpoint()?;
                        forced.push((first, other));
                    }
                    cite(&mut sources, id, &mut budget)?;
                }
            }
            Axiom::DifferentIndividuals(individuals) => {
                if individuals.len() > MAX_NOMINALS {
                    return Err(ProjectionError::Budget);
                }
                let Some(pair_count) = individuals
                    .len()
                    .checked_mul(individuals.len().saturating_sub(1))
                    .map(|count| count / 2)
                else {
                    return Err(ProjectionError::Budget);
                };
                budget.admit(pair_count)?;
                for i in 0..individuals.len() {
                    budget.checkpoint()?;
                    for j in i + 1..individuals.len() {
                        budget.checkpoint()?;
                        different.push((individuals[i], individuals[j]));
                    }
                }
                cite(&mut sources, id, &mut budget)?;
            }
            Axiom::ClassAssertion(concept, subject) => {
                if let Some(set) = nominal_set(concept, &mut budget)? {
                    admit_clause(clauses.len(), set.len(), &mut budget)?;
                    let mut clause = Vec::with_capacity(set.len());
                    for member in set {
                        budget.checkpoint()?;
                        clause.push((*subject, member));
                    }
                    clauses.push(clause);
                    cite(&mut sources, id, &mut budget)?;
                } else if let Concept::Named(class) = concept {
                    budget.admit(1)?;
                    named_assertions.push((*class, *subject, id));
                }
            }
            Axiom::EquivalentClasses(concepts) => {
                budget.admit(1)?;
                let mut sets = Vec::new();
                for concept in concepts {
                    if let Some(set) = nominal_set(concept, &mut budget)? {
                        budget.admit(1)?;
                        sets.push(set);
                    }
                }
                for pair in sets.windows(2) {
                    add_set_equality(&mut clauses, &pair[0], &pair[1], &mut budget)?;
                    cite(&mut sources, id, &mut budget)?;
                }
                for concept in concepts {
                    if let Concept::Named(class) = concept {
                        if !definitions.contains_key(class) {
                            // One map entry and its owned definition vector.
                            budget.admit(2)?;
                        }
                        for set in &sets {
                            budget.checkpoint()?;
                            budget.admit(1usize.saturating_add(set.len()))?;
                            definitions
                                .entry(*class)
                                .or_default()
                                .push((set.clone(), id));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    for definitions_for_class in definitions.values() {
        budget.checkpoint()?;
        for pair in definitions_for_class.windows(2) {
            add_set_equality(&mut clauses, &pair[0].0, &pair[1].0, &mut budget)?;
            cite(&mut sources, pair[0].1, &mut budget)?;
            cite(&mut sources, pair[1].1, &mut budget)?;
        }
    }
    for (class, subject, assertion) in named_assertions {
        budget.checkpoint()?;
        if let Some(defs) = definitions.get(&class) {
            for (set, definition) in defs {
                budget.checkpoint()?;
                admit_clause(clauses.len(), set.len(), &mut budget)?;
                let mut clause = Vec::with_capacity(set.len());
                for &member in set {
                    budget.checkpoint()?;
                    clause.push((subject, member));
                }
                clauses.push(clause);
                cite(&mut sources, assertion, &mut budget)?;
                cite(&mut sources, *definition, &mut budget)?;
            }
        }
    }

    if clauses.is_empty() {
        return Ok(None);
    }
    for &(a, b) in forced.iter().chain(&different) {
        budget.checkpoint()?;
        intern_name(&mut names, a, &mut budget)?;
        intern_name(&mut names, b, &mut budget)?;
    }
    for clause in &clauses {
        budget.checkpoint()?;
        for &(a, b) in clause {
            budget.checkpoint()?;
            intern_name(&mut names, a, &mut budget)?;
            intern_name(&mut names, b, &mut budget)?;
        }
    }
    let map_pair = |&(a, b): &(IndividualName, IndividualName)| (names[&a], names[&b]);
    budget.admit(2usize.saturating_add(names.len().saturating_mul(2)))?;
    let mut partition = Partition::new(names.len());
    for pair in &forced {
        budget.checkpoint()?;
        let (a, b) = map_pair(pair);
        partition.merge(a, b);
    }
    budget.admit(1)?;
    let mut mapped_clauses = Vec::with_capacity(clauses.len());
    for clause in &clauses {
        budget.checkpoint()?;
        budget.admit(1usize.saturating_add(clause.len()))?;
        let mut mapped = Vec::with_capacity(clause.len());
        for pair in clause {
            budget.checkpoint()?;
            mapped.push(map_pair(pair));
        }
        mapped_clauses.push(mapped);
    }
    budget.admit(1usize.saturating_add(different.len()))?;
    let mut mapped_different = Vec::with_capacity(different.len());
    for pair in &different {
        budget.checkpoint()?;
        mapped_different.push(map_pair(pair));
    }
    let Some(search_reserve) = names
        .len()
        .checked_mul(names.len())
        .and_then(|records| records.checked_mul(4))
    else {
        return Err(ProjectionError::Budget);
    };
    budget.admit(search_reserve)?;
    let mut problem = Problem {
        clauses: mapped_clauses,
        different: mapped_different,
        steps: 0,
        step_limit: budget.search_step_limit(),
        work: SearchWork {
            records: 0,
            limit: budget.search_work_limit(),
            cancel,
        },
    };
    match problem.search(partition) {
        Search::Inconsistent => {
            budget.admit(1usize.saturating_add(sources.len()))?;
            Ok(Some(sources.into_iter().collect()))
        }
        Search::Satisfiable | Search::Budget => Ok(None),
        Search::Cancelled => Err(ProjectionError::Cancelled),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_projection_preserves_a_nominal_refutation() {
        let mut ontology = Ontology::new();
        let a = ontology.interner_mut().intern_individual("a");
        let b = ontology.interner_mut().intern_individual("b");
        let membership = ontology.add_axiom(Axiom::ClassAssertion(Concept::Nominal(a), b));
        let difference = ontology.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));

        let sources = inconsistent_bounded(&ontology, None, MAX_PROJECTION_RECORDS)
            .expect("the tiny projection is admitted")
            .expect("the nominal equality contradicts asserted difference");

        assert_eq!(sources, vec![membership, difference]);
    }

    #[test]
    fn request_record_limit_rejects_nominal_projection_before_owners() {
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
    fn oversized_different_group_declines_before_quadratic_expansion() {
        let mut ontology = Ontology::new();
        let mut individuals = Vec::with_capacity(MAX_NOMINALS + 1);
        for index in 0..=MAX_NOMINALS {
            individuals.push(
                ontology
                    .interner_mut()
                    .intern_individual(&format!("i-{index}")),
            );
        }
        ontology.add_axiom(Axiom::DifferentIndividuals(individuals));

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
    fn wide_nominal_disjunction_declines_before_collecting_members() {
        let mut ontology = Ontology::new();
        let mut parts = Vec::with_capacity(MAX_NOMINALS + 1);
        for index in 0..=MAX_NOMINALS {
            let individual = ontology
                .interner_mut()
                .intern_individual(&format!("member-{index}"));
            parts.push(Concept::Nominal(individual));
        }
        let mut budget = ProjectionBudget::new(None).unwrap();

        assert_eq!(
            nominal_set(&Concept::Or(parts), &mut budget),
            Err(ProjectionError::Budget)
        );
        assert_eq!(budget.records, 0, "no set storage is admitted first");
    }

    #[test]
    fn cancellation_interrupts_nominal_set_validation_before_allocation() {
        let mut ontology = Ontology::new();
        let parts: Vec<_> = (0..8)
            .map(|index| {
                Concept::Nominal(
                    ontology
                        .interner_mut()
                        .intern_individual(&format!("member-{index}")),
                )
            })
            .collect();
        let token = CancellationToken::after_checks(2);
        let mut budget = ProjectionBudget::new(Some(&token)).unwrap();

        assert_eq!(
            nominal_set(&Concept::Or(parts), &mut budget),
            Err(ProjectionError::Cancelled)
        );
        assert!(token.is_cancelled());
        assert_eq!(budget.records, 0, "cancelled validation admits no set");
    }

    #[test]
    fn cancellation_interrupts_recursive_nominal_search() {
        let token = CancellationToken::after_checks(3);
        let mut problem = Problem {
            clauses: vec![vec![(0, 1), (0, 2)]],
            different: Vec::new(),
            steps: 0,
            step_limit: MAX_SEARCH_STEPS,
            work: SearchWork {
                records: 0,
                limit: MAX_PROJECTION_RECORDS,
                cancel: Some(&token),
            },
        };

        assert!(matches!(
            problem.search(Partition::new(3)),
            Search::Cancelled
        ));
        assert!(token.is_cancelled());
        assert_eq!(problem.steps, 1, "the child search must not start");
    }

    #[test]
    fn request_limit_bounds_recursive_nominal_search_steps() {
        let mut problem = Problem {
            clauses: vec![vec![(0, 1), (0, 2)]],
            different: Vec::new(),
            steps: 0,
            step_limit: 1,
            work: SearchWork {
                records: 0,
                limit: MAX_PROJECTION_RECORDS,
                cancel: None,
            },
        };

        assert!(matches!(problem.search(Partition::new(3)), Search::Budget));
        assert_eq!(problem.steps, 3, "both bounded alternatives are observed");
    }

    #[test]
    fn request_limit_bounds_nominal_scan_work_inside_one_step() {
        let mut problem = Problem {
            clauses: vec![vec![(0, 1), (0, 2)]],
            different: Vec::new(),
            steps: 0,
            step_limit: MAX_SEARCH_STEPS,
            work: SearchWork {
                records: 0,
                limit: 1,
                cancel: None,
            },
        };

        assert!(matches!(problem.search(Partition::new(3)), Search::Budget));
        assert_eq!(problem.steps, 1, "the scan is bounded before recursion");
        assert_eq!(problem.work.records, 1, "the request limit is exact");
    }

    #[test]
    fn cancellation_precedes_nominal_scan_work_exhaustion() {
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
    fn cancelled_nominal_preflight_never_returns_a_refutation() {
        let token = CancellationToken::after_checks(0);
        assert!(matches!(
            inconsistent(&Ontology::new(), Some(&token), MAX_PROJECTION_RECORDS),
            Err(Cancelled)
        ));
    }
}
