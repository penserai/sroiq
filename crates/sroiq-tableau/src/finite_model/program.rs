//! Immutable source encodings and bounded private named-query overlays.
//! Finite UNSAT is always a miss. The independent original-AST validator and
//! query evaluator, not these clauses, are the acceptance boundary.
use super::{
    Budget, CandidateLimits, CandidateMiss, CandidateStats, Interpretation, ModelQuery,
    ModelRejection, ModelWitness, OwnedValidatedModel, Phase, UncheckedModel, candidate,
    cnf::{BaseCnf, Cnf},
    sat, validate,
};
use crate::CancellationToken;
use sroiq_syntax::{Concept, IndividualName, Ontology, RoleName, expr::OwnedExprArena};
use std::collections::BTreeSet;
use std::sync::Arc;
use std::time::Instant;

#[derive(Debug)]
pub(super) struct ProgramData {
    pub objects: usize,
    pub individuals: Vec<usize>,
    pub classes: Vec<Vec<i32>>,
    pub edges: Vec<(RoleName, usize, usize, i32)>,
    pub data: Vec<BTreeSet<(usize, i128)>>,
    pub cnf: BaseCnf,
    pub stats: CandidateStats,
}

/// Retains one exact original source and immutable clauses, never a live solver.
/// Direct public queries use fresh solver state. The service may exclusively
/// lease a separate native owner keyed to this exact immutable program Arc.
#[derive(Debug)]
pub struct PreparedCandidate {
    arena: Arc<OwnedExprArena>,
    data: ProgramData,
    specialized: bool,
    reduced: bool,
    // Sealed by specialize_prefix, never inferred from a policy boolean.
    free_cell: Option<usize>,
}

fn rejection(error: ModelRejection) -> CandidateMiss {
    match error {
        ModelRejection::Resource(miss) => miss,
        _ => CandidateMiss::Rejected,
    }
}

impl PreparedCandidate {
    pub fn prepare(
        source: Arc<Ontology>,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Self, CandidateMiss> {
        Self::prepare_with_budget(source, &Budget::new(limits, token))
    }

    pub(crate) fn prepare_with_budget(
        source: Arc<Ontology>,
        budget: &Budget<'_>,
    ) -> Result<Self, CandidateMiss> {
        Self::prepare_extended_with_budget(source, 0, budget)
    }

    /// Extend only the finite carrier. A bigger bounded space is still
    /// incomplete and supplies no proof when it is UNSAT.
    pub fn prepare_with_fresh_objects(
        source: Arc<Ontology>,
        additional_objects: usize,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Self, CandidateMiss> {
        Self::prepare_extended_with_budget(source, additional_objects, &Budget::new(limits, token))
    }

    pub(crate) fn prepare_extended_with_budget(
        source: Arc<Ontology>,
        additional_objects: usize,
        budget: &Budget<'_>,
    ) -> Result<Self, CandidateMiss> {
        let _phase = budget.phase(Phase::Program);
        let (data, arena) = candidate::prepare(&source, budget, additional_objects)?;
        let arena = arena
            .into_owned(Arc::clone(&source))
            .map_err(|_| CandidateMiss::Rejected)?;
        budget.check()?;
        Ok(Self {
            arena: Arc::new(arena),
            data,
            specialized: false,
            reduced: false,
            free_cell: None,
        })
    }

    /// Build an ephemeral candidate over an explicit untrusted mapping from
    /// source individual IDs to a bounded named carrier. The mapping is never
    /// installed as a retained fixed-prefix program, and every decoded model
    /// still crosses the complete original-source validator.
    pub fn prepare_with_mapping(
        source: Arc<Ontology>,
        individuals: &[usize],
        named_objects: usize,
        additional_objects: usize,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Self, CandidateMiss> {
        Self::prepare_mapped_with_budget(
            source,
            individuals,
            named_objects,
            additional_objects,
            &Budget::new(limits, token),
        )
    }

    pub(crate) fn prepare_mapped_with_budget(
        source: Arc<Ontology>,
        individuals: &[usize],
        named_objects: usize,
        additional_objects: usize,
        budget: &Budget<'_>,
    ) -> Result<Self, CandidateMiss> {
        let _phase = budget.phase(Phase::Program);
        let (data, arena) = candidate::prepare_mapped(
            &source,
            budget,
            individuals,
            named_objects,
            additional_objects,
        )?;
        let arena = arena
            .into_owned(Arc::clone(&source))
            .map_err(|_| CandidateMiss::Rejected)?;
        budget.check()?;
        Ok(Self {
            arena: Arc::new(arena),
            data,
            specialized: false,
            reduced: false,
            free_cell: None,
        })
    }

    /// Restrict old carrier cells to one checked interpretation; leave one
    /// anonymous object free. Model choices are never entailment premises.
    pub fn specialize_prefix(
        &self,
        prefix: &OwnedValidatedModel,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Self, CandidateMiss> {
        self.specialize_prefix_with_budget(prefix, &Budget::new(limits, token))
    }
    pub(crate) fn specialize_prefix_with_budget(
        &self,
        prefix: &OwnedValidatedModel,
        budget: &Budget<'_>,
    ) -> Result<Self, CandidateMiss> {
        budget.check()?;
        if self.specialized || !Arc::ptr_eq(prefix.source(), self.source()) {
            return Err(CandidateMiss::Rejected);
        }
        let _phase = budget.phase(Phase::Program);
        let interpretation = prefix.expanded_with_budget(budget)?;
        let data = super::specialize::prefix(&self.data, &interpretation, budget)?;
        Ok(Self {
            arena: Arc::clone(&self.arena),
            data,
            specialized: true,
            reduced: true,
            free_cell: Some(interpretation.objects),
        })
    }

    pub(crate) fn prepare_prefix_with_budget(
        source: Arc<Ontology>,
        prefix: &OwnedValidatedModel,
        additional_objects: usize,
        budget: &Budget<'_>,
    ) -> Result<Self, CandidateMiss> {
        budget.check()?;
        if !Arc::ptr_eq(prefix.source(), &source) || additional_objects == 0 {
            return Err(CandidateMiss::Rejected);
        }
        let _phase = budget.phase(Phase::Program);
        let interpretation = prefix.expanded_with_budget(budget)?;
        let (data, arena) =
            candidate::prepare_prefix(&source, &interpretation, additional_objects, budget)?;
        let data = super::specialize::reduce(&data, budget)?;
        let arena = arena
            .into_owned(Arc::clone(&source))
            .map_err(|_| CandidateMiss::Rejected)?;
        budget.check()?;
        Ok(Self {
            arena: Arc::new(arena),
            data,
            specialized: true,
            reduced: true,
            free_cell: Some(interpretation.objects),
        })
    }
    /// Remove only clause-forced values and compact the remaining variables.
    /// Every completion of the candidate space is preserved. This is not an
    /// ontology entailment certificate; all outputs still need source validation.
    pub fn reduce_clauses(
        &self,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Self, CandidateMiss> {
        self.reduce_clauses_with_budget(&Budget::new(limits, token))
    }
    pub(crate) fn reduce_clauses_with_budget(
        &self,
        budget: &Budget<'_>,
    ) -> Result<Self, CandidateMiss> {
        budget.check()?;
        let _phase = budget.phase(Phase::Program);
        let data = super::specialize::reduce(&self.data, budget)?;
        Ok(Self {
            arena: Arc::clone(&self.arena),
            data,
            specialized: self.specialized,
            reduced: true,
            free_cell: self.free_cell,
        })
    }
    /// Build an alternate, model-preserving representation that also
    /// quotients signed variables proved equivalent by binary clauses.
    /// It is deliberately separate from ordinary unit reduction so a search
    /// portfolio can retain both representations.
    pub(crate) fn reduce_equivalences_with_budget(
        &self,
        budget: &Budget<'_>,
    ) -> Result<Self, CandidateMiss> {
        budget.check()?;
        let _phase = budget.phase(Phase::Program);
        let data = super::specialize::reduce_equivalences(&self.data, budget)?;
        Ok(Self {
            arena: Arc::clone(&self.arena),
            data,
            specialized: self.specialized,
            reduced: true,
            free_cell: self.free_cell,
        })
    }
    pub(super) fn cell_assumptions(
        &self,
        query: ModelQuery<'_>,
    ) -> Result<([i32; 2], usize), CandidateMiss> {
        let cell = self
            .free_cell
            .filter(|&w| w < self.data.objects && !self.data.individuals.contains(&w))
            .ok_or(CandidateMiss::Unsupported)?;
        match query {
            ModelQuery::Satisfiable(a) => Ok(([self.data.named(a, cell)?, 1], 1)),
            ModelQuery::NotSubsumed(a, b) => {
                Ok(([self.data.named(a, cell)?, -self.data.named(b, cell)?], 2))
            }
            ModelQuery::NotInstance(..) => Err(CandidateMiss::Unsupported),
        }
    }

    pub(super) fn native_query_supported(
        &self,
        query: ModelQuery<'_>,
    ) -> Result<(), CandidateMiss> {
        match query {
            ModelQuery::Satisfiable(a) => {
                self.data.named(a, 0)?;
            }
            ModelQuery::NotSubsumed(a, b) => {
                self.data.named(a, 0)?;
                self.data.named(b, 0)?;
            }
            _ => return Err(CandidateMiss::Unsupported),
        }
        Ok(())
    }
    pub(crate) fn base_shape(&self) -> (usize, usize, usize) {
        (
            self.data.cnf.variables,
            self.data.cnf.clauses,
            self.data.cnf.flat.len(),
        )
    }
    pub(super) fn base_clauses(&self) -> &[i32] {
        &self.data.cnf.flat
    }
    pub(super) fn guarded_overlay(
        &self,
        variables: usize,
        clauses: usize,
        literals: usize,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<GuardedOverlay, CandidateMiss> {
        let _phase = budget.phase(Phase::Overlay);
        if !matches!(
            query,
            ModelQuery::Satisfiable(_) | ModelQuery::NotSubsumed(..)
        ) {
            return Err(CandidateMiss::Unsupported);
        }
        let mut cnf = Cnf::private_overlay(variables, clauses, literals, budget)?;
        let literal = self.data.query_literal(&mut cnf, query, budget)?;
        let guard = cnf.fresh()?;
        cnf.add(vec![-guard, literal])?;
        let total_literals = literals
            .checked_add(cnf.flat.len())
            .ok_or(CandidateMiss::Budget)?;
        Ok(GuardedOverlay {
            guard,
            variables: cnf.variables,
            clauses: cnf.clauses,
            literals: total_literals,
            flat: cnf.flat,
        })
    }
    pub(super) fn check_native_request(
        &self,
        source: &Arc<Ontology>,
        budget: &Budget<'_>,
    ) -> Result<(), CandidateMiss> {
        budget.check()?;
        if !Arc::ptr_eq(self.source(), source) {
            return Err(CandidateMiss::Rejected);
        }
        let d = &self.data;
        if d.objects > budget.limits.objects
            || source.len() > budget.limits.axioms
            || d.stats.expression_nodes > budget.limits.source_nodes
            || d.classes
                .len()
                .checked_mul(d.objects)
                .ok_or(CandidateMiss::Budget)?
                > budget.limits.expression_cells
            || d.edges.len() > budget.limits.edges
            || d.cnf.variables > budget.limits.variables
            || d.cnf.clauses > budget.limits.clauses
            || d.cnf.flat.len() > budget.limits.cnf_literals
        {
            return Err(CandidateMiss::Budget);
        }
        Ok(())
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) fn accept_native_assignment(
        &self,
        source: &Arc<Ontology>,
        query: ModelQuery<'_>,
        assignment: &[i8],
        variables: usize,
        clauses: usize,
        solving: std::time::Duration,
        budget: &Budget<'_>,
    ) -> Result<ModelWitness, CandidateMiss> {
        self.check_native_request(source, budget)?;
        if variables < self.data.cnf.variables || variables.checked_add(1) != Some(assignment.len())
        {
            return Err(CandidateMiss::Rejected);
        }
        let candidate = self
            .data
            .decode(source, assignment, variables, clauses, solving, budget)?;
        let checked = validate::validate(source, candidate, budget).map_err(rejection)?;
        let model = Arc::new(checked.into_owned(Arc::clone(source)).map_err(rejection)?);
        model
            .witness_with_budget(source, query, budget)
            .map_err(rejection)?
            .ok_or(CandidateMiss::Rejected)
    }
    #[cfg(test)]
    pub(super) fn retained_witness(
        &self,
        solver: &mut sat::RetainedSolver,
        source: &Arc<Ontology>,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<ModelWitness, CandidateMiss> {
        budget.check()?;
        if !Arc::ptr_eq(self.source(), source) {
            return Err(CandidateMiss::Rejected);
        }
        let d = &self.data;
        if d.objects > budget.limits.objects
            || source.len() > budget.limits.axioms
            || d.stats.expression_nodes > budget.limits.source_nodes
            || d.classes
                .len()
                .checked_mul(d.objects)
                .ok_or(CandidateMiss::Budget)?
                > budget.limits.expression_cells
            || d.edges.len() > budget.limits.edges
            || d.cnf.variables > budget.limits.variables
            || d.cnf.clauses > budget.limits.clauses
            || d.cnf.flat.len() > budget.limits.cnf_literals
        {
            return Err(CandidateMiss::Budget);
        }
        let (assumptions, n) = self.cell_assumptions(query)?;
        let solving = Instant::now();
        let assignment = solver.solve(&d.cnf.flat, d.cnf.variables, &assumptions[..n], budget)?;
        let candidate = d.decode(
            source,
            &assignment,
            d.cnf.variables,
            d.cnf.clauses,
            solving.elapsed(),
            budget,
        )?;
        let checked = validate::validate(source, candidate, budget).map_err(rejection)?;
        let model = Arc::new(checked.into_owned(Arc::clone(source)).map_err(rejection)?);
        model
            .witness_with_budget(source, query, budget)
            .map_err(rejection)?
            .ok_or(CandidateMiss::Rejected)
    }

    pub fn is_clause_reduced(&self) -> bool {
        self.reduced
    }
    pub fn is_prefix_specialized(&self) -> bool {
        self.specialized
    }
    pub fn source(&self) -> &Arc<Ontology> {
        self.arena.source()
    }
    pub fn stats(&self) -> &CandidateStats {
        &self.data.stats
    }
    pub fn cnf_bytes(&self) -> usize {
        self.data
            .cnf
            .flat
            .len()
            .saturating_mul(std::mem::size_of::<i32>())
    }
    /// Conservative retained storage estimate, excluding the shared source.
    pub fn estimated_bytes(&self) -> usize {
        let d = &self.data;
        std::mem::size_of::<Self>()
            .saturating_add(self.arena.estimated_bytes())
            .saturating_add(d.cnf.flat.capacity().saturating_mul(4))
            .saturating_add(
                d.individuals
                    .capacity()
                    .saturating_mul(std::mem::size_of::<usize>()),
            )
            .saturating_add(
                d.classes
                    .capacity()
                    .saturating_mul(std::mem::size_of::<Vec<i32>>()),
            )
            .saturating_add(
                d.classes
                    .iter()
                    .map(|r| r.capacity().saturating_mul(4))
                    .fold(0, usize::saturating_add),
            )
            .saturating_add(d.edges.capacity().saturating_mul(std::mem::size_of::<(
                RoleName,
                usize,
                usize,
                i32,
            )>()))
            .saturating_add(
                d.data
                    .capacity()
                    .saturating_mul(std::mem::size_of::<BTreeSet<(usize, i128)>>()),
            )
            .saturating_add(
                d.data
                    .iter()
                    .map(|r| r.len().saturating_mul(128))
                    .fold(0, usize::saturating_add),
            )
    }

    pub fn find_model(
        &self,
        source: &Arc<Ontology>,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
        self.model_with_budget(source, None, &Budget::new(limits, token))
    }

    pub fn find_witness(
        &self,
        source: &Arc<Ontology>,
        query: ModelQuery<'_>,
        limits: &CandidateLimits,
        token: Option<&CancellationToken>,
    ) -> Result<ModelWitness, CandidateMiss> {
        self.witness_with_budget(source, query, &Budget::new(limits, token))
    }

    pub(crate) fn witness_with_budget(
        &self,
        source: &Arc<Ontology>,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<ModelWitness, CandidateMiss> {
        let model = self.model_with_budget(source, Some(query), budget)?;
        model
            .witness_with_budget(source, query, budget)
            .map_err(rejection)?
            .ok_or(CandidateMiss::Rejected)
    }

    pub(crate) fn model_with_budget(
        &self,
        source: &Arc<Ontology>,
        query: Option<ModelQuery<'_>>,
        budget: &Budget<'_>,
    ) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
        budget.check()?;
        if !Arc::ptr_eq(self.source(), source) {
            return Err(CandidateMiss::Rejected);
        }
        let candidate = self.data.propose(source, query, budget)?;
        let model = validate::validate(source, candidate, budget).map_err(rejection)?;
        let model = model.into_owned(Arc::clone(source)).map_err(rejection)?;
        budget.check()?;
        Ok(Arc::new(model))
    }

    /// A conjunction is useful only when the original source and EVERY denial
    /// independently hold in the same interpretation. Finite UNSAT decides no
    /// constituent query. This entry never constructs an entailment verdict.
    pub(crate) fn batch_model_with_budget(
        &self,
        source: &Arc<Ontology>,
        denials: &[(IndividualName, Concept)],
        budget: &Budget<'_>,
    ) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
        budget.check()?;
        if denials.is_empty() || denials.len() > super::MAX_INSTANCE_DENIALS {
            return Err(CandidateMiss::Unsupported);
        }
        let model = self.checked_model_with_overlays(
            source,
            denials.iter().map(|(i, c)| ModelQuery::NotInstance(*i, c)),
            budget,
        )?;
        check_denials(model, source, denials, budget)
    }

    /// Joint existential counterexamples. Each target may use a different object.
    /// Every source and query is checked independently after extraction.
    pub(crate) fn classification_model_with_budget(
        &self,
        source: &Arc<Ontology>,
        targets: &[(Concept, Concept)],
        budget: &Budget<'_>,
    ) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
        budget.check()?;
        if !Arc::ptr_eq(self.source(), source) {
            return Err(CandidateMiss::Rejected);
        }
        if targets.is_empty() || targets.len() > MAX_CLASSIFICATION_TARGETS {
            return Err(CandidateMiss::Unsupported);
        }
        // Conservative upper admission, before copying the base. Constants and
        // shared gates may need less; each actual allocation is still charged.
        let n = self.data.objects;
        let vars = n
            .checked_add(1)
            .and_then(|v| v.checked_mul(targets.len()))
            .ok_or(CandidateMiss::Budget)?;
        let clauses = n
            .checked_mul(4)
            .and_then(|v| v.checked_add(2))
            .and_then(|v| v.checked_mul(targets.len()))
            .ok_or(CandidateMiss::Budget)?;
        let flat = n
            .checked_mul(14)
            .and_then(|v| v.checked_add(4))
            .and_then(|v| v.checked_mul(targets.len()))
            .ok_or(CandidateMiss::Budget)?;
        // The base copy is unavoidable; additional buffers are charged by Cnf.
        // Do not reject an exact measured allowance using an uncharged estimate.
        let bytes = self
            .data
            .cnf
            .flat
            .len()
            .checked_mul(std::mem::size_of::<i32>())
            .ok_or(CandidateMiss::Budget)?;
        if vars > MAX_CLASSIFICATION_PRIVATE_VARIABLES
            || self
                .data
                .cnf
                .variables
                .checked_add(vars)
                .ok_or(CandidateMiss::Budget)?
                > budget.limits.variables
            || self
                .data
                .cnf
                .clauses
                .checked_add(clauses)
                .ok_or(CandidateMiss::Budget)?
                > budget.limits.clauses
            || self
                .data
                .cnf
                .flat
                .len()
                .checked_add(flat)
                .ok_or(CandidateMiss::Budget)?
                > budget.limits.cnf_literals
            || budget
                .bytes
                .get()
                .checked_add(bytes)
                .ok_or(CandidateMiss::Budget)?
                > budget.limits.rust_bytes
        {
            return Err(CandidateMiss::Budget);
        }
        for (a, b) in targets {
            budget.tick()?;
            self.data.named(a, 0)?;
            self.data.named(b, 0)?;
        }
        let model = self.checked_model_with_overlays(
            source,
            targets.iter().map(|(a, b)| ModelQuery::NotSubsumed(a, b)),
            budget,
        )?;
        check_classification_targets(model, source, targets, budget)
    }

    /// Find one source model witnessing at least `required` targets. A failed
    /// bounded coverage request says nothing about any individual subsumption.
    pub(crate) fn covering_classification_model_with_budget(
        &self,
        source: &Arc<Ontology>,
        targets: &[(Concept, Concept)],
        required: usize,
        budget: &Budget<'_>,
    ) -> Result<(Arc<OwnedValidatedModel>, usize), CandidateMiss> {
        budget.check()?;
        if !Arc::ptr_eq(self.source(), source) {
            return Err(CandidateMiss::Rejected);
        }
        if targets.is_empty()
            || targets.len() > MAX_CLASSIFICATION_TARGETS
            || required == 0
            || required > targets.len()
        {
            return Err(CandidateMiss::Unsupported);
        }
        // Upper bound every private object gate and cardinality gate. The CNF
        // allocator also enforces the actual clauses, literals and byte quotas.
        // The sequential cardinality recurrence has no gates in unreachable
        // columns (j > processed inputs). Count its triangular frontier instead
        // of charging a full rectangle. k=1 and k=n use one direct gate.
        let cardinality = if required == 1 || required == targets.len() {
            1
        } else {
            targets
                .len()
                .checked_mul(required)
                .and_then(|n| {
                    required
                        .checked_mul(required - 1)
                        .map(|triangle| n - triangle / 2)
                })
                .and_then(|n| n.checked_mul(2))
                .ok_or(CandidateMiss::Budget)?
        };
        let private = targets
            .len()
            .checked_mul(
                self.data
                    .objects
                    .checked_add(1)
                    .ok_or(CandidateMiss::Budget)?,
            )
            .and_then(|n| n.checked_add(cardinality))
            .ok_or(CandidateMiss::Budget)?;
        if private > MAX_CLASSIFICATION_PRIVATE_VARIABLES {
            return Err(CandidateMiss::Budget);
        }
        for (a, b) in targets {
            budget.tick()?;
            self.data.named(a, 0)?;
            self.data.named(b, 0)?;
        }
        let candidate = self.data.propose_with_overlay(source, budget, |cnf| {
            budget.allocate(
                targets
                    .len()
                    .checked_mul(std::mem::size_of::<i32>())
                    .ok_or(CandidateMiss::Budget)?,
            )?;
            let mut literals = Vec::new();
            literals
                .try_reserve_exact(targets.len())
                .map_err(|_| CandidateMiss::Budget)?;
            for (a, b) in targets {
                literals.push(self.data.query_literal(
                    cnf,
                    ModelQuery::NotSubsumed(a, b),
                    budget,
                )?);
            }
            let quota = cnf.at_least(required as u64, literals)?;
            cnf.add(vec![quota])
        })?;
        let model = validate::validate(source, candidate, budget).map_err(rejection)?;
        let model = Arc::new(model.into_owned(Arc::clone(source)).map_err(rejection)?);
        let mut covered = 0;
        // Re-evaluate EVERY target in the original vocabulary, independently of
        // SAT gates and the requested quota. No uncovered target gets a verdict.
        for (a, b) in targets {
            budget.tick()?;
            if model
                .witness_with_budget(source, ModelQuery::NotSubsumed(a, b), budget)
                .map_err(rejection)?
                .is_some()
            {
                covered += 1;
            }
        }
        budget.check()?;
        if covered < required {
            return Err(CandidateMiss::Rejected);
        }
        Ok((model, covered))
    }

    fn checked_model_with_overlays<'q>(
        &self,
        source: &Arc<Ontology>,
        queries: impl IntoIterator<Item = ModelQuery<'q>>,
        budget: &Budget<'_>,
    ) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
        budget.check()?;
        if !Arc::ptr_eq(self.source(), source) {
            return Err(CandidateMiss::Rejected);
        }
        let candidate = self.data.propose_queries(source, queries, budget)?;
        let model = validate::validate(source, candidate, budget).map_err(rejection)?;
        let model = model.into_owned(Arc::clone(source)).map_err(rejection)?;
        budget.check()?;
        Ok(Arc::new(model))
    }
}

pub(super) struct GuardedOverlay {
    pub guard: i32,
    pub variables: usize,
    pub clauses: usize,
    pub literals: usize,
    pub flat: Vec<i32>,
}

pub(crate) const MAX_CLASSIFICATION_TARGETS: usize = 64;
const MAX_CLASSIFICATION_PRIVATE_VARIABLES: usize = 16_384;

fn check_classification_targets(
    model: Arc<OwnedValidatedModel>,
    source: &Arc<Ontology>,
    targets: &[(Concept, Concept)],
    budget: &Budget<'_>,
) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
    for (a, b) in targets {
        budget.tick()?;
        if model
            .witness_with_budget(source, ModelQuery::NotSubsumed(a, b), budget)
            .map_err(rejection)?
            .is_none()
        {
            return Err(CandidateMiss::Rejected);
        }
    }
    budget.check()?;
    Ok(model)
}

fn check_denials(
    model: Arc<OwnedValidatedModel>,
    source: &Arc<Ontology>,
    denials: &[(IndividualName, Concept)],
    budget: &Budget<'_>,
) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
    for (individual, concept) in denials {
        budget.tick()?;
        if model
            .witness_with_budget(
                source,
                ModelQuery::NotInstance(*individual, concept),
                budget,
            )
            .map_err(rejection)?
            .is_none()
        {
            return Err(CandidateMiss::Rejected);
        }
    }
    budget.check()?;
    Ok(model)
}

impl ProgramData {
    fn named(&self, c: &Concept, x: usize) -> Result<i32, CandidateMiss> {
        match c {
            Concept::Top => Ok(1),
            Concept::Bottom => Ok(-1),
            Concept::Named(n) => self
                .classes
                .get(n.as_u32() as usize)
                .and_then(|row| row.get(x))
                .copied()
                .ok_or(CandidateMiss::Unsupported),
            _ => Err(CandidateMiss::Unsupported),
        }
    }
    fn overlay(
        &self,
        cnf: &mut Cnf<'_>,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<(), CandidateMiss> {
        let literal = self.query_literal(cnf, query, budget)?;
        cnf.add(vec![literal])
    }

    fn query_literal(
        &self,
        cnf: &mut Cnf<'_>,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<i32, CandidateMiss> {
        // Validate all syntax even when a constant could absorb a query.
        match query {
            ModelQuery::Satisfiable(c) => {
                self.named(c, 0)?;
            }
            ModelQuery::NotSubsumed(a, b) => {
                self.named(a, 0)?;
                self.named(b, 0)?;
            }
            ModelQuery::NotInstance(i, c) => {
                self.named(c, 0)?;
                if i.as_u32() as usize >= self.individuals.len() {
                    return Err(CandidateMiss::Unsupported);
                }
            }
        }
        let literal = match query {
            ModelQuery::Satisfiable(c) => {
                budget.allocate(self.objects.checked_mul(4).ok_or(CandidateMiss::Budget)?)?;
                cnf.either(
                    (0..self.objects)
                        .map(|x| self.named(c, x))
                        .collect::<Result<_, _>>()?,
                )?
            }
            ModelQuery::NotSubsumed(a, b) => {
                budget.allocate(self.objects.checked_mul(4).ok_or(CandidateMiss::Budget)?)?;
                let mut cells = Vec::new();
                cells
                    .try_reserve_exact(self.objects)
                    .map_err(|_| CandidateMiss::Budget)?;
                for x in 0..self.objects {
                    cells.push(cnf.both(vec![self.named(a, x)?, -self.named(b, x)?])?);
                }
                cnf.either(cells)?
            }
            ModelQuery::NotInstance(i, c) => {
                -self.named(c, self.individuals[i.as_u32() as usize])?
            }
        };
        Ok(literal)
    }

    pub(super) fn propose<'a>(
        &self,
        source: &'a Ontology,
        query: Option<ModelQuery<'_>>,
        budget: &Budget<'_>,
    ) -> Result<UncheckedModel<'a>, CandidateMiss> {
        self.propose_with_overlay(source, budget, |cnf| {
            if let Some(query) = query {
                self.overlay_single(cnf, query, budget)?;
            }
            Ok(())
        })
    }

    /// A single existential query over an individual-free source may pin its
    /// witness to object zero: every finite interpretation can be relabelled
    /// to put the witnessing object there. Multi-query overlays deliberately
    /// keep independent object choices for each denial.
    fn overlay_single(
        &self,
        cnf: &mut Cnf<'_>,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<(), CandidateMiss> {
        if self.individuals.is_empty() {
            match query {
                ModelQuery::Satisfiable(c) => {
                    return cnf.add(vec![self.named(c, 0)?]);
                }
                ModelQuery::NotSubsumed(a, b) => {
                    cnf.add(vec![self.named(a, 0)?])?;
                    return cnf.add(vec![-self.named(b, 0)?]);
                }
                ModelQuery::NotInstance(..) => {}
            }
        }
        self.overlay(cnf, query, budget)
    }

    fn propose_queries<'a, 'q>(
        &self,
        source: &'a Ontology,
        queries: impl IntoIterator<Item = ModelQuery<'q>>,
        budget: &Budget<'_>,
    ) -> Result<UncheckedModel<'a>, CandidateMiss> {
        self.propose_with_overlay(source, budget, |cnf| {
            for query in queries {
                self.overlay(cnf, query, budget)?;
            }
            Ok(())
        })
    }

    fn propose_with_overlay<'a>(
        &self,
        source: &'a Ontology,
        budget: &Budget<'_>,
        overlay: impl FnOnce(&mut Cnf<'_>) -> Result<(), CandidateMiss>,
    ) -> Result<UncheckedModel<'a>, CandidateMiss> {
        budget.check()?;
        if self.objects > budget.limits.objects
            || source.len() > budget.limits.axioms
            || self.stats.expression_nodes > budget.limits.source_nodes
            || self
                .classes
                .len()
                .checked_mul(self.objects)
                .ok_or(CandidateMiss::Budget)?
                > budget.limits.expression_cells
            || self.edges.len() > budget.limits.edges
        {
            return Err(CandidateMiss::Budget);
        }
        let cnf = {
            let _phase = budget.phase(Phase::Overlay);
            let mut cnf = Cnf::private_overlay(
                self.cnf.variables,
                self.cnf.clauses,
                self.cnf.flat.len(),
                budget,
            )?;
            overlay(&mut cnf)?;
            cnf
        };
        let solving = Instant::now();
        // Keep the immutable source clauses and the query overlay separate.
        // A fresh native owner still gives every direct call independent SAT
        // state, while avoiding a request-sized Rust copy of the base CNF.
        let assignment = if cnf.flat.is_empty() {
            sat::solve(&self.cnf.flat, self.cnf.variables, budget)?
        } else {
            sat::solve_overlay_once(
                &self.cnf.flat,
                self.cnf.variables,
                &cnf.flat,
                cnf.variables,
                budget,
            )?
        };
        self.decode(
            source,
            &assignment,
            cnf.variables,
            cnf.clauses,
            solving.elapsed(),
            budget,
        )
    }

    fn decode<'a>(
        &self,
        source: &'a Ontology,
        assignment: &[i8],
        variables: usize,
        clauses: usize,
        solving: std::time::Duration,
        budget: &Budget<'_>,
    ) -> Result<UncheckedModel<'a>, CandidateMiss> {
        let _phase = budget.phase(Phase::ModelExtract);
        let mut stats = self.stats.clone();
        stats.solving = solving;
        stats.variables = variables;
        stats.clauses = clauses;
        stats.copied_cnf_bytes = budget.copied_cnf_bytes.get();
        let cells = self
            .classes
            .len()
            .checked_mul(self.objects)
            .ok_or(CandidateMiss::Budget)?;
        let bytes = cells
            .checked_add(
                self.individuals
                    .len()
                    .checked_mul(std::mem::size_of::<usize>())
                    .ok_or(CandidateMiss::Budget)?,
            )
            .and_then(|n| n.checked_add(self.edges.len().checked_mul(128)?))
            .and_then(|n| {
                n.checked_add(
                    self.data
                        .iter()
                        .map(BTreeSet::len)
                        .sum::<usize>()
                        .checked_mul(128)?,
                )
            })
            .ok_or(CandidateMiss::Budget)?;
        budget.allocate(bytes)?;
        let truth = |v: i32| {
            if v < 0 {
                assignment[v.unsigned_abs() as usize] <= 0
            } else {
                assignment[v as usize] > 0
            }
        };
        let mut interpretation = Interpretation {
            objects: self.objects,
            individuals: self.individuals.clone(),
            classes: Vec::new(),
            roles: vec![BTreeSet::new(); source.interner().role_count()],
            data: self.data.clone(),
        };
        for row in &self.classes {
            budget.charge(row.len())?;
            interpretation
                .classes
                .push(row.iter().map(|&v| truth(v)).collect());
        }
        for &(r, x, y, v) in &self.edges {
            budget.tick()?;
            if truth(v) {
                interpretation.roles[r.as_u32() as usize].insert((x, y));
            }
        }
        for (k, row) in interpretation.roles.iter_mut().enumerate() {
            if source.interner().resolve_role(RoleName::from_raw(k as u32))
                == Some("http://www.w3.org/2002/07/owl#topObjectProperty")
            {
                let pairs = self
                    .objects
                    .checked_mul(self.objects)
                    .ok_or(CandidateMiss::Budget)?;
                budget.allocate(pairs.checked_mul(128).ok_or(CandidateMiss::Budget)?)?;
                for x in 0..self.objects {
                    for y in 0..self.objects {
                        budget.tick()?;
                        row.insert((x, y));
                    }
                }
            }
        }
        stats.operations = budget.work.get();
        budget.check()?;
        Ok(UncheckedModel {
            source,
            interpretation,
            stats,
        })
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod batch_tests;

#[cfg(test)]
mod classification_tests;

#[cfg(test)]
mod retained_tests;

#[cfg(test)]
mod guarded_tests;
