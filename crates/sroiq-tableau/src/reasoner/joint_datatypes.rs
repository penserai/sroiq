//! Compile a bounded carrier-neutral data constraint network from the current branch.
//! The reusable `SymbolicDataNetwork` snapshot survives a witness branch's
//! tableau backjump, while source `Problem` construction remains branch-local.
//! Existing finite-only searches retain their exhaustive ground alternatives.
//! New joint witnesses are committed one at a time, allowing deterministic
//! propagation between them.

use super::*;
use sroiq_syntax::DataPropertyName;
#[cfg(test)]
use sroiq_syntax::datatype::Datatype;
use sroiq_syntax::datatype::constraints::{
    DEFAULT_FINITE_DOMAIN_LIMIT, finite_value_eq, solve_finite_range,
};
use sroiq_syntax::datatype::joint::{
    JointNumericLimits, JointNumericOutcome, JointNumericUnknown, QualifiedNumericMaximum,
    solve_data_constraints_with_maxima_and_cancel,
};
use sroiq_syntax::datatype::{
    DataRange, DataVarId, Literal, SymbolicDataNetwork, SymbolicDataOutcome, SymbolicDataUnknown,
    SymbolicReasonId,
};
use std::collections::{BTreeMap, BTreeSet};

const PROPERTY_LIMIT: usize = 256;
const PREPARATION_CANCELLATION_POLL_CHARGES: u16 = 256;
// A bounded model search, never an exhaustive cover of an infinite domain.
const INTEGER_WITNESS_CANDIDATES: usize = 8;
// The witness-branch constructor always installs its joint-data source proof
// at this local reason id.  Object-side rejected values allocate subsequent
// ids in `DataWitnessBranch`, keeping conflict provenance entirely local to a
// retained network clone.
const SYMBOLIC_WITNESS_SOURCE_REASON: SymbolicReasonId = SymbolicReasonId::from_raw(0);

/// Amortise cancellation loads while building a branch-local datatype
/// problem. These scans can be proportional to the whole compiled ontology,
/// and key/separation preparation can be quadratic in source axioms.
pub(super) struct PreparationBudget {
    token: Option<crate::CancellationToken>,
    charges_until_poll: u16,
    cancelled: bool,
}

impl PreparationBudget {
    pub(super) fn new(token: Option<crate::CancellationToken>) -> Self {
        Self {
            token,
            charges_until_poll: PREPARATION_CANCELLATION_POLL_CHARGES,
            cancelled: false,
        }
    }

    pub(super) fn checkpoint(&mut self) -> bool {
        if self.cancelled {
            return false;
        }
        if self
            .token
            .as_ref()
            .is_some_and(crate::CancellationToken::is_cancelled)
        {
            self.cancelled = true;
            false
        } else {
            true
        }
    }

    pub(super) fn charge(&mut self) -> bool {
        if self.cancelled {
            return false;
        }
        if self.charges_until_poll == 0 {
            if !self.checkpoint() {
                return false;
            }
            self.charges_until_poll = PREPARATION_CANCELLATION_POLL_CHARGES;
        }
        self.charges_until_poll -= 1;
        true
    }

    pub(super) const fn was_cancelled(&self) -> bool {
        self.cancelled
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum IntegerPass {
    /// Refute the certified subset before any finite concrete choice.
    RefuteOnly,
    /// Complete remaining nonfinite requirements after exhaustive finite work.
    Complete,
}

pub(super) enum SymbolicKeyPropertyOutcome {
    Forced(ProofNodeId),
    NotForced,
    Unknown,
}

struct Slot {
    property: DataPropertyName,
    supers: BTreeSet<DataPropertyName>,
    range: DataRange,
    emit: bool,
    requirement: Option<usize>,
}

struct Requirement {
    concept: ConceptName,
    k: u32,
    property: DataPropertyName,
    range: DataRange,
}

/// One qualified maximum compiled from a data-cardinality concept. Slot
/// indices are translated to stable network-local variables when the retained
/// witness network is constructed, while `proof` keeps the original maximum
/// available for later late-value strengthening.
#[derive(Clone)]
struct MaximumSpec {
    property: DataPropertyName,
    variables: Vec<usize>,
    range: DataRange,
    bound: u32,
    proof: ProofNodeId,
}

impl MaximumSpec {
    fn as_constraint(&self) -> QualifiedNumericMaximum {
        QualifiedNumericMaximum {
            variables: self.variables.clone(),
            range: self.range.clone(),
            bound: self.bound,
        }
    }
}

/// One source-level negative data assertion that applies to a symbolic
/// data variable at the current canonical named subject.
struct StaticNegativeDataGuard {
    property: DataPropertyName,
    variable: DataVarId,
    value: Literal,
    source_axiom: AxiomId,
    scope_proof: ProofNodeId,
}

/// Stable symbolic state compiled from a complete data problem before its
/// selected variable becomes a branch-local concrete witness.
struct SymbolicNetworkSeed {
    network: SymbolicDataNetwork,
    variables: Vec<DataVarId>,
    bindings: Vec<SymbolicDataBinding>,
    maxima: Vec<DataWitnessMaximum>,
}

#[derive(Default)]
struct Problem {
    slots: Vec<Slot>,
    fixed_contradiction: bool,
    requirements: Vec<Requirement>,
    equalities: Vec<(usize, usize)>,
    disequalities: Vec<(usize, usize)>,
    maxima: Vec<MaximumSpec>,
    premises: SmallVec<[ProofNodeId; 4]>,
    axioms: BTreeSet<AxiomId>,
}

impl Problem {
    fn justification(&self, model_choice: bool) -> Justification {
        Justification::JointDataConstraints {
            source_axioms: self.axioms.iter().copied().collect(),
            premises: self.premises.clone(),
            model_choice,
        }
    }
}

impl AlchReasoner {
    /// A contradiction in the certified subset refutes the branch even when
    /// every domain is finite. A model of that subset does not publish a
    /// witness during this preflight pass.
    pub(super) fn refute_joint_integer_requirements(&mut self) -> bool {
        self.run_joint_integer_pass(IntegerPass::RefuteOnly)
    }

    pub(super) fn complete_joint_integer_requirements(&mut self) -> bool {
        self.run_joint_integer_pass(IntegerPass::Complete)
    }

    fn symbolic_key_product_limit_exceeded(
        &mut self,
        parent_temporary_records: usize,
        network: &SymbolicDataNetwork,
        auxiliary_records: usize,
        operation: &'static str,
    ) -> bool {
        self.retained_work_limit_exceeded(
            self.retained_search_item_count()
                .saturating_add(parent_temporary_records)
                .saturating_add(network.retained_record_count())
                .saturating_add(auxiliary_records),
            operation,
        )
    }

    /// Prove that two named subjects necessarily share at least one value for
    /// a key property. The negation is a finite conjunction of cross-subject
    /// disequalities. If adding every such disequality makes the retained
    /// product unsatisfiable, shared-value existence follows without choosing
    /// any concrete value. Omitting same-subject cross-network consumers is
    /// a relaxation, so refuting this product remains sound.
    pub(super) fn prove_symbolic_key_property_shared(
        &mut self,
        a: NodeId,
        b: NodeId,
        property: DataPropertyName,
        left: &[DataWitnessBranch],
        right: &[DataWitnessBranch],
        parent_temporary_records: usize,
        preparation: &mut PreparationBudget,
    ) -> SymbolicKeyPropertyOutcome {
        self.search_profile.symbolic_key_checks =
            self.search_profile.symbolic_key_checks.saturating_add(1);
        let state_reference_records = left.len().saturating_add(right.len());
        let mut network = SymbolicDataNetwork::new();
        if self.symbolic_key_product_limit_exceeded(
            parent_temporary_records,
            &network,
            state_reference_records,
            "symbolic key product input snapshot",
        ) {
            self.search_profile.symbolic_key_unknowns =
                self.search_profile.symbolic_key_unknowns.saturating_add(1);
            return SymbolicKeyPropertyOutcome::Unknown;
        }
        let mut states = Vec::with_capacity(state_reference_records);
        for state in left.iter().chain(right) {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                return SymbolicKeyPropertyOutcome::Unknown;
            }
            states.push(state);
        }
        let mut source_axioms = BTreeSet::new();
        for state in &states {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                return SymbolicKeyPropertyOutcome::Unknown;
            }
            for &axiom in &state.source_axioms {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    self.search_profile.symbolic_key_unknowns =
                        self.search_profile.symbolic_key_unknowns.saturating_add(1);
                    return SymbolicKeyPropertyOutcome::Unknown;
                }
                if !source_axioms.contains(&axiom)
                    && self.symbolic_key_product_limit_exceeded(
                        parent_temporary_records,
                        &network,
                        state_reference_records
                            .saturating_add(source_axioms.len())
                            .saturating_add(1),
                        "symbolic key source-axiom staging",
                    )
                {
                    self.search_profile.symbolic_key_unknowns =
                        self.search_profile.symbolic_key_unknowns.saturating_add(1);
                    return SymbolicKeyPropertyOutcome::Unknown;
                }
                source_axioms.insert(axiom);
            }
        }

        let limits = JointNumericLimits::default();
        let mut variable_count = 0usize;
        for state in &states {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                return SymbolicKeyPropertyOutcome::Unknown;
            }
            let Some(next) = variable_count.checked_add(state.network.variable_count()) else {
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                return SymbolicKeyPropertyOutcome::Unknown;
            };
            variable_count = next;
        }
        if variable_count > limits.variables {
            self.search_profile.symbolic_key_unknowns =
                self.search_profile.symbolic_key_unknowns.saturating_add(1);
            return SymbolicKeyPropertyOutcome::Unknown;
        }
        let mut variables = BTreeMap::new();
        for state in &states {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                return SymbolicKeyPropertyOutcome::Unknown;
            }
            let imported_variables = state.network.variable_count();
            let projected_import_records = state_reference_records
                .saturating_add(source_axioms.len())
                .saturating_add(variables.len())
                .saturating_add(state.network.retained_record_count())
                // `append_from` returns a source/target vector while the
                // imported-variable map is populated from that same vector.
                .saturating_add(imported_variables.saturating_mul(2));
            if self.symbolic_key_product_limit_exceeded(
                parent_temporary_records,
                &network,
                projected_import_records,
                "symbolic key network import",
            ) {
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                return SymbolicKeyPropertyOutcome::Unknown;
            }
            for _ in 0..state.network.retained_record_count() {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    self.search_profile.symbolic_key_unknowns =
                        self.search_profile.symbolic_key_unknowns.saturating_add(1);
                    return SymbolicKeyPropertyOutcome::Unknown;
                }
            }
            let Ok(copied) = network.append_from(&state.network, |_| None) else {
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                return SymbolicKeyPropertyOutcome::Unknown;
            };
            for (source, target) in copied.into_iter().enumerate() {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    self.search_profile.symbolic_key_unknowns =
                        self.search_profile.symbolic_key_unknowns.saturating_add(1);
                    return SymbolicKeyPropertyOutcome::Unknown;
                }
                variables.insert(
                    (state.network_id, DataVarId::from_raw(source as u32)),
                    target,
                );
            }
            if self.symbolic_key_product_limit_exceeded(
                parent_temporary_records,
                &network,
                state_reference_records
                    .saturating_add(source_axioms.len())
                    .saturating_add(variables.len()),
                "symbolic key network import",
            ) {
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                return SymbolicKeyPropertyOutcome::Unknown;
            }
        }
        let mut key_variables = |states: &[DataWitnessBranch],
                                 retained_key_records: usize,
                                 preparation: &mut PreparationBudget|
         -> Option<Vec<DataVarId>> {
            let mut result = Vec::new();
            for state in states {
                if !preparation.charge() {
                    return None;
                }
                for binding in &state.bindings {
                    if !preparation.charge() {
                        return None;
                    }
                    if !self
                        .data_supers_with_budget(binding.property, preparation)?
                        .contains(&property)
                    {
                        continue;
                    }
                    let variable = *variables.get(&(state.network_id, binding.variable))?;
                    if !result.contains(&variable) {
                        if self.symbolic_key_product_limit_exceeded(
                            parent_temporary_records,
                            &network,
                            state_reference_records
                                .saturating_add(source_axioms.len())
                                .saturating_add(variables.len())
                                .saturating_add(retained_key_records)
                                .saturating_add(result.len())
                                .saturating_add(1),
                            "symbolic key variable staging",
                        ) {
                            return None;
                        }
                        result.push(variable);
                    }
                }
            }
            Some(result)
        };
        let Some(left_variables) = key_variables(left, 0, preparation) else {
            if preparation.was_cancelled() {
                self.bulk_rule_cancelled = true;
            }
            self.search_profile.symbolic_key_unknowns =
                self.search_profile.symbolic_key_unknowns.saturating_add(1);
            return SymbolicKeyPropertyOutcome::Unknown;
        };
        let Some(right_variables) = key_variables(right, left_variables.len(), preparation) else {
            if preparation.was_cancelled() {
                self.bulk_rule_cancelled = true;
            }
            self.search_profile.symbolic_key_unknowns =
                self.search_profile.symbolic_key_unknowns.saturating_add(1);
            return SymbolicKeyPropertyOutcome::Unknown;
        };
        if left_variables.is_empty() || right_variables.is_empty() {
            return SymbolicKeyPropertyOutcome::NotForced;
        }
        for &left_variable in &left_variables {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                return SymbolicKeyPropertyOutcome::Unknown;
            }
            for &right_variable in &right_variables {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    self.search_profile.symbolic_key_unknowns =
                        self.search_profile.symbolic_key_unknowns.saturating_add(1);
                    return SymbolicKeyPropertyOutcome::Unknown;
                }
                // One symbolic disequality owns the relation, active
                // constraint, reversible trail entry, and up to two dirty
                // variable records.
                if self.symbolic_key_product_limit_exceeded(
                    parent_temporary_records,
                    &network,
                    state_reference_records
                        .saturating_add(source_axioms.len())
                        .saturating_add(variables.len())
                        .saturating_add(left_variables.len())
                        .saturating_add(right_variables.len())
                        .saturating_add(5),
                    "symbolic key disequality product",
                ) {
                    self.search_profile.symbolic_key_unknowns =
                        self.search_profile.symbolic_key_unknowns.saturating_add(1);
                    return SymbolicKeyPropertyOutcome::Unknown;
                }
                if network
                    .add_disequality(left_variable, right_variable, None)
                    .is_err()
                {
                    self.search_profile.symbolic_key_unknowns =
                        self.search_profile.symbolic_key_unknowns.saturating_add(1);
                    return SymbolicKeyPropertyOutcome::Unknown;
                }
            }
        }
        let token = self.active_cancel_token.clone();
        let mut cancelled = || {
            token
                .as_ref()
                .is_some_and(crate::CancellationToken::is_cancelled)
        };
        match network.solve_with_cancel(&self.compiled.registry, limits, &mut cancelled) {
            SymbolicDataOutcome::Unsatisfiable(_) => {
                let premise_capacity = states.iter().fold(0usize, |count, state| {
                    count
                        .saturating_add(state.reason_proofs.len())
                        .saturating_add(state.maxima.len())
                });
                if self.symbolic_key_product_limit_exceeded(
                    parent_temporary_records,
                    &network,
                    state_reference_records
                        .saturating_add(source_axioms.len())
                        .saturating_add(variables.len())
                        .saturating_add(left_variables.len())
                        .saturating_add(right_variables.len())
                        .saturating_add(premise_capacity),
                    "symbolic key proof premise staging",
                ) {
                    self.search_profile.symbolic_key_unknowns =
                        self.search_profile.symbolic_key_unknowns.saturating_add(1);
                    return SymbolicKeyPropertyOutcome::Unknown;
                }
                let mut premises = SmallVec::<[ProofNodeId; 4]>::new();
                for state in states {
                    if !preparation.charge() {
                        self.bulk_rule_cancelled = true;
                        self.search_profile.symbolic_key_unknowns =
                            self.search_profile.symbolic_key_unknowns.saturating_add(1);
                        return SymbolicKeyPropertyOutcome::Unknown;
                    }
                    for proof in state
                        .reason_proofs
                        .iter()
                        .copied()
                        .chain(state.maxima.iter().map(|maximum| maximum.proof))
                    {
                        if !preparation.charge() {
                            self.bulk_rule_cancelled = true;
                            self.search_profile.symbolic_key_unknowns =
                                self.search_profile.symbolic_key_unknowns.saturating_add(1);
                            return SymbolicKeyPropertyOutcome::Unknown;
                        }
                        if !premises.contains(&proof) {
                            premises.push(proof);
                        }
                    }
                }
                if premises.is_empty() {
                    return SymbolicKeyPropertyOutcome::NotForced;
                }
                if self.symbolic_key_product_limit_exceeded(
                    parent_temporary_records,
                    &network,
                    state_reference_records
                        .saturating_add(source_axioms.len())
                        .saturating_add(variables.len())
                        .saturating_add(left_variables.len())
                        .saturating_add(right_variables.len())
                        .saturating_add(premises.len().saturating_mul(2))
                        .saturating_add(1),
                    "symbolic key proof publication",
                ) {
                    self.search_profile.symbolic_key_unknowns =
                        self.search_profile.symbolic_key_unknowns.saturating_add(1);
                    return SymbolicKeyPropertyOutcome::Unknown;
                }
                let proof =
                    self.symbolic_key_witness_proof(a, b, property, source_axioms, premises);
                self.search_profile.symbolic_key_forced_witnesses = self
                    .search_profile
                    .symbolic_key_forced_witnesses
                    .saturating_add(1);
                SymbolicKeyPropertyOutcome::Forced(proof)
            }
            SymbolicDataOutcome::Satisfiable(_) => SymbolicKeyPropertyOutcome::NotForced,
            SymbolicDataOutcome::Unknown(SymbolicDataUnknown::Integer(
                JointNumericUnknown::Cancelled,
            )) => {
                self.bulk_rule_cancelled = true;
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                SymbolicKeyPropertyOutcome::Unknown
            }
            SymbolicDataOutcome::Unknown(_) => {
                self.search_profile.symbolic_key_unknowns =
                    self.search_profile.symbolic_key_unknowns.saturating_add(1);
                SymbolicKeyPropertyOutcome::Unknown
            }
        }
    }

    fn symbolic_key_witness_proof(
        &mut self,
        a: NodeId,
        b: NodeId,
        property: DataPropertyName,
        source_axioms: BTreeSet<AxiomId>,
        premises: SmallVec<[ProofNodeId; 4]>,
    ) -> ProofNodeId {
        self.tableau.proof.add(ProofNode {
            conclusion: ProofConclusion::SymbolicKeyWitness { a, b, p: property },
            justification: Justification::JointDataConstraints {
                source_axioms: source_axioms.into_iter().collect(),
                premises: premises.clone(),
                model_choice: false,
            },
            deps: self.deps_of_premises(&premises),
            depth: self.tableau.depth,
        })
    }

    /// Refute a certified product of retained data witness networks that
    /// now share an object identity. The product is temporary: a satisfying
    /// model never commits values or changes retry behavior, while an exact
    /// conflict becomes an ordinary tableau clash with all participating
    /// witness premises. This is the first safe consumer of symbolic edges
    /// after object equality migrates them onto one canonical subject.
    pub(super) fn refute_merged_symbolic_witnesses(&mut self) -> bool {
        let mut preparation = PreparationBudget::new(self.active_cancel_token.clone());
        let mut symbolic_branch_count = 0usize;
        for branch in &self.branches {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return true;
            }
            if branch.data_witness.is_some() {
                symbolic_branch_count = symbolic_branch_count.saturating_add(1);
            }
        }
        if symbolic_branch_count < 2 {
            return false;
        }
        if !preparation.checkpoint() {
            self.bulk_rule_cancelled = true;
            return true;
        }

        // Discover actual products from borrowed branch state. A retained
        // network is cloned only after at least two distinct networks are
        // known to share one canonical subject.
        let mut by_subject: BTreeMap<NodeId, BTreeMap<SymbolicNetworkId, usize>> = BTreeMap::new();
        let mut subject_index_records = 0usize;
        for branch_index in 0..self.branches.len() {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return true;
            }
            let Some(network_id) = self.branches[branch_index]
                .data_witness
                .as_ref()
                .map(|state| state.network_id)
            else {
                continue;
            };
            let mut state_subjects = BTreeSet::new();
            let mut rejected_projection = None;
            for edge in self
                .tableau
                .symbolic_data_edges()
                .edges_for_network_iter(network_id)
            {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return true;
                }
                let subject = self.tableau.abox.canonical(edge.subject);
                if state_subjects.insert(subject) {
                    let projected = self
                        .retained_search_item_count()
                        .saturating_add(subject_index_records)
                        .saturating_add(state_subjects.len());
                    if projected > self.reasoning_limits.max_retained_firings() {
                        rejected_projection = Some(projected);
                        break;
                    }
                }
            }
            if let Some(projected) = rejected_projection {
                self.retained_work_limit_exceeded(projected, "merged symbolic subject discovery");
                return false;
            }
            for subject in state_subjects.iter().copied() {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return true;
                }
                let new_subject = !by_subject.contains_key(&subject);
                let new_network = by_subject
                    .get(&subject)
                    .is_none_or(|networks| !networks.contains_key(&network_id));
                let additional_records =
                    usize::from(new_subject).saturating_add(usize::from(new_network));
                let projected = self
                    .retained_search_item_count()
                    .saturating_add(subject_index_records)
                    .saturating_add(state_subjects.len())
                    .saturating_add(additional_records);
                if self.retained_work_limit_exceeded(projected, "merged symbolic subject index") {
                    return false;
                }
                by_subject
                    .entry(subject)
                    .or_default()
                    .entry(network_id)
                    .or_insert(branch_index);
                subject_index_records = subject_index_records.saturating_add(additional_records);
            }
        }

        for (subject, networks) in by_subject {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return true;
            }
            if networks.len() < 2 {
                continue;
            }
            let mut states = Vec::with_capacity(networks.len());
            let mut temporary_symbolic_records = 0usize;
            for &branch_index in networks.values() {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return true;
                }
                let records = self.branches[branch_index].retained_symbolic_records;
                let projected = self
                    .retained_search_item_count()
                    .saturating_add(subject_index_records)
                    .saturating_add(temporary_symbolic_records)
                    .saturating_add(records);
                if self.retained_work_limit_exceeded(projected, "merged symbolic state clone") {
                    return false;
                }
                // Clone work is proportional to the retained symbolic state.
                // Charge that work before entering `Clone`'s atomic allocation
                // so a large network cannot become one unchecked unit.
                for _ in 0..records {
                    if !preparation.charge() {
                        self.bulk_rule_cancelled = true;
                        return true;
                    }
                }
                let state = self.branches[branch_index]
                    .data_witness
                    .clone()
                    .expect("the indexed symbolic branch remains live");
                temporary_symbolic_records = temporary_symbolic_records.saturating_add(records);
                states.push(state);
            }
            if !preparation.checkpoint() {
                self.bulk_rule_cancelled = true;
                return true;
            }
            self.search_profile.symbolic_merged_product_checks = self
                .search_profile
                .symbolic_merged_product_checks
                .saturating_add(1);
            let mut imported = 0u64;
            for state in &states {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return true;
                }
                imported = imported.saturating_add(state.bindings.len() as u64);
            }
            self.search_profile.symbolic_merged_product_variables = self
                .search_profile
                .symbolic_merged_product_variables
                .saturating_add(imported);
            let source_axioms = self.merged_symbolic_witness_refutation_with_budget(
                &states,
                temporary_symbolic_records.saturating_add(subject_index_records),
                &mut preparation,
            );
            if self.last_resource_halt == Some(ResourceLimitKind::RetainedFirings) {
                return false;
            }
            if !preparation.checkpoint() {
                self.bulk_rule_cancelled = true;
                return true;
            }
            let Some(source_axioms) = source_axioms else {
                if self.bulk_rule_cancelled {
                    return true;
                }
                continue;
            };
            self.search_profile.symbolic_merged_product_conflicts = self
                .search_profile
                .symbolic_merged_product_conflicts
                .saturating_add(1);
            let premise_capacity = states.iter().fold(0usize, |count, state| {
                count
                    .saturating_add(state.reason_proofs.len())
                    .saturating_add(state.maxima.len())
            });
            if self.retained_work_limit_exceeded(
                self.retained_search_item_count()
                    .saturating_add(temporary_symbolic_records)
                    .saturating_add(subject_index_records)
                    .saturating_add(source_axioms.len())
                    .saturating_add(premise_capacity),
                "merged symbolic clash premise staging",
            ) {
                return false;
            }
            let mut premises = SmallVec::<[ProofNodeId; 4]>::new();
            for state in &states {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return true;
                }
                for proof in state
                    .reason_proofs
                    .iter()
                    .copied()
                    .chain(state.maxima.iter().map(|maximum| maximum.proof))
                {
                    if !preparation.charge() {
                        self.bulk_rule_cancelled = true;
                        return true;
                    }
                    if !premises.contains(&proof) {
                        premises.push(proof);
                    }
                }
            }
            // An imported product without replayable source evidence cannot
            // refute the tableau, even if its arithmetic snapshot is empty.
            if premises.is_empty() {
                continue;
            }
            // Symbolic edges keep their source proof during migration; the
            // identity component carries the conditional equality cause.
            let deps = self
                .deps_of_premises(&premises)
                .union(self.tableau.identity_dependencies_for(subject));
            if self.retained_work_limit_exceeded(
                self.retained_search_item_count()
                    .saturating_add(temporary_symbolic_records)
                    .saturating_add(subject_index_records)
                    .saturating_add(source_axioms.len())
                    .saturating_add(premises.len().saturating_mul(2))
                    .saturating_add(deps.len()),
                "merged symbolic clash publication",
            ) {
                return false;
            }
            let witnesses = premises.iter().copied().collect();
            let published = self.publish_request_clash(
                ClashKind::Other("merged symbolic data constraints are unsatisfiable".into()),
                witnesses,
                deps,
                Justification::JointDataConstraints {
                    source_axioms: source_axioms.into_iter().collect(),
                    premises,
                    model_choice: false,
                },
                "merged symbolic data clash publication",
                &mut preparation,
            );
            return published || self.bulk_rule_cancelled;
        }
        false
    }

    /// Build the temporary product used by
    /// [`Self::refute_merged_symbolic_witnesses`]. Per-network constraints are
    /// imported unchanged, then each qualified maximum is re-applied to every
    /// matching binding at the merged subject.
    /// Return the original static axioms needed by an exact merged-product
    /// refutation. `None` includes both satisfiable and unsupported products;
    /// either outcome is observational and cannot refute the tableau.
    fn merged_symbolic_product_limit_exceeded(
        &mut self,
        parent_temporary_records: usize,
        network: &SymbolicDataNetwork,
        auxiliary_records: usize,
    ) -> bool {
        self.retained_work_limit_exceeded(
            self.retained_search_item_count()
                .saturating_add(parent_temporary_records)
                .saturating_add(network.retained_record_count())
                .saturating_add(auxiliary_records),
            "merged symbolic product construction",
        )
    }

    /// Publish one solver-forced value and all of its reactive consequences as
    /// a request transaction. The assertion can trigger domains, ranges,
    /// keys, equality migration, datatype rules, and new branch work; a token
    /// or resource halt observed anywhere in that walk must therefore restore
    /// more than the value's own trail entry.
    fn publish_forced_joint_value(
        &mut self,
        node: NodeId,
        property: DataPropertyName,
        value: &Literal,
        deps: DependencySet,
        justification: Justification,
        preparation: &mut PreparationBudget,
    ) -> bool {
        if !preparation.checkpoint() {
            self.bulk_rule_cancelled = true;
            return false;
        }
        if !self.proof_publication_fits(1, "forced joint data value publication") {
            return false;
        }

        self.reconcile_agenda_accounting();
        // Forced-value publication stays inside one synchronous completion
        // event. Reactive consequences can append agenda work and mutate live
        // symbolic witnesses, but cannot consume the agenda prefix or replace
        // retained branch frames before this transaction returns.
        let branch_len_checkpoint = self.branches.len();
        let branch_symbolic_records_checkpoint = self.retained_branch_symbolic_records;
        let branch_snapshot_slots = if branch_symbolic_records_checkpoint == 0 {
            0
        } else {
            branch_len_checkpoint
        };
        let rollback_records =
            branch_symbolic_records_checkpoint.saturating_add(branch_snapshot_slots);
        if self.retained_work_limit_exceeded(
            self.retained_search_item_count()
                .saturating_add(rollback_records),
            "forced joint data value rollback snapshot",
        ) {
            return false;
        }

        let agenda_len_checkpoint = self.tableau.work_queue.len();
        let agenda_firings_checkpoint = self.retained_agenda_firings;
        let agenda_records_checkpoint = self.retained_agenda_records;
        let branch_firings_snapshot = self.retained_branch_firings;
        let branch_alternatives_snapshot = self.retained_branch_alternatives;
        let branch_proof_records_snapshot = self.retained_branch_proof_records;
        let branch_symbolic_snapshot = if branch_symbolic_records_checkpoint == 0 {
            Vec::new()
        } else {
            self.branches
                .iter()
                .map(|branch| {
                    (
                        branch.data_witness.clone(),
                        branch.retained_symbolic_records,
                    )
                })
                .collect()
        };
        let trail_checkpoint = self.tableau.trail.len();
        let proof_checkpoint = self.tableau.proof.checkpoint();
        let literal_checkpoint = self.tableau.interner.literal_count();
        let ni_checkpoint = self.tableau.ni_state.checkpoint();
        let depth_checkpoint = self.tableau.depth;
        let had_atom_removal_checkpoint = self.tableau.had_atom_removal;
        let had_checker_error_checkpoint = self.tableau.had_checker_error;
        let had_datatype_choice_checkpoint = self.tableau.had_datatype_choice;
        let had_incomplete_datatype_refutation_checkpoint =
            self.tableau.had_incomplete_datatype_refutation;
        let had_incomplete_role_provenance_checkpoint = self.tableau.had_incomplete_role_provenance;
        let witness_clash_checkpoint = self.witness_clash;
        let scratch_checkpoint = self.retained_rule_scratch_records;
        let pending_alternative_checkpoint = self.pending_alternative_publication;
        if !preparation.checkpoint() {
            self.bulk_rule_cancelled = true;
            return false;
        }

        self.retain_rule_scratch(rollback_records);
        let literal = self.tableau.interner.intern_data_value(value);
        self.assert_and_propagate_ground(
            GroundAtom::DataProperty {
                p: property,
                from: node,
                to: literal,
            },
            deps,
            justification,
        );
        let cancelled = self.bulk_rule_cancelled || !preparation.checkpoint();
        let resource_rejected = !cancelled && self.last_resource_halt.is_some();
        if !cancelled && !resource_rejected {
            self.release_rule_scratch(rollback_records);
            return true;
        }

        self.tableau.backjump_to(trail_checkpoint);
        self.tableau.reclaim_proofs_to(proof_checkpoint);
        self.tableau.interner.truncate_literals(literal_checkpoint);
        self.rollback_appended_agenda(
            agenda_len_checkpoint,
            agenda_firings_checkpoint,
            agenda_records_checkpoint,
        );
        assert_eq!(self.branches.len(), branch_len_checkpoint);
        assert_eq!(self.retained_branch_firings, branch_firings_snapshot);
        assert_eq!(
            self.retained_branch_alternatives,
            branch_alternatives_snapshot
        );
        assert_eq!(
            self.retained_branch_proof_records,
            branch_proof_records_snapshot
        );
        self.rollback_branch_symbolic_state(
            branch_symbolic_snapshot,
            branch_symbolic_records_checkpoint,
        );
        self.tableau.ni_state.reset_to(ni_checkpoint);
        self.tableau.depth = depth_checkpoint;
        self.tableau.had_atom_removal = had_atom_removal_checkpoint;
        self.tableau.had_checker_error = had_checker_error_checkpoint;
        self.tableau.had_datatype_choice = had_datatype_choice_checkpoint;
        self.tableau.had_incomplete_datatype_refutation =
            had_incomplete_datatype_refutation_checkpoint;
        self.tableau.had_incomplete_role_provenance = had_incomplete_role_provenance_checkpoint;
        self.witness_clash = witness_clash_checkpoint;
        self.retained_rule_scratch_records = scratch_checkpoint;
        self.pending_alternative_publication = pending_alternative_checkpoint;
        self.tableau.type_cache.clear();
        self.search_profile.joint_data_value_publication_rollbacks = self
            .search_profile
            .joint_data_value_publication_rollbacks
            .saturating_add(1);
        if cancelled {
            self.bulk_rule_cancelled = true;
        }
        false
    }

    #[cfg(test)]
    pub(super) fn merged_symbolic_witness_refutation(
        &mut self,
        states: &[DataWitnessBranch],
    ) -> Option<BTreeSet<AxiomId>> {
        let mut preparation = PreparationBudget::new(self.active_cancel_token.clone());
        if !preparation.checkpoint() {
            self.bulk_rule_cancelled = true;
            return None;
        }
        let temporary_symbolic_records = states.iter().fold(0usize, |count, state| {
            count.saturating_add(state.retained_record_count())
        });
        let result = self.merged_symbolic_witness_refutation_with_budget(
            states,
            temporary_symbolic_records,
            &mut preparation,
        );
        if preparation.was_cancelled() {
            self.bulk_rule_cancelled = true;
        }
        result
    }

    fn merged_symbolic_witness_refutation_with_budget(
        &mut self,
        states: &[DataWitnessBranch],
        parent_temporary_records: usize,
        preparation: &mut PreparationBudget,
    ) -> Option<BTreeSet<AxiomId>> {
        let mut network = SymbolicDataNetwork::new();
        let mut variables = BTreeMap::new();
        let mut source_axioms = BTreeSet::new();
        if self.merged_symbolic_product_limit_exceeded(parent_temporary_records, &network, 0) {
            return None;
        }
        for state in states {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            let projected_import_records = variables
                .len()
                .saturating_add(source_axioms.len())
                .saturating_add(state.source_axioms.len())
                // `append_from` temporarily returns one source/target pair
                // for every imported variable before the map owns it.
                .saturating_add(state.network.variable_count());
            if self.retained_work_limit_exceeded(
                self.retained_search_item_count()
                    .saturating_add(parent_temporary_records)
                    .saturating_add(network.retained_record_count())
                    .saturating_add(state.network.retained_record_count())
                    .saturating_add(projected_import_records),
                "merged symbolic network import",
            ) {
                return None;
            }
            for &axiom in &state.source_axioms {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return None;
                }
                source_axioms.insert(axiom);
            }
            let auxiliary_records = variables.len().saturating_add(source_axioms.len());
            if self.retained_work_limit_exceeded(
                self.retained_search_item_count()
                    .saturating_add(parent_temporary_records)
                    .saturating_add(network.retained_record_count())
                    .saturating_add(state.network.retained_record_count())
                    .saturating_add(auxiliary_records),
                "merged symbolic network import",
            ) {
                return None;
            }
            let Ok(copied) = network.append_from(&state.network, |_| None) else {
                return None;
            };
            for (source, target) in copied.into_iter().enumerate() {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return None;
                }
                variables.insert(
                    (state.network_id, DataVarId::from_raw(source as u32)),
                    target,
                );
            }
            if self.merged_symbolic_product_limit_exceeded(
                parent_temporary_records,
                &network,
                variables.len().saturating_add(source_axioms.len()),
            ) {
                return None;
            }
        }

        // Rebuild the complete property view for every imported variable.
        // Local networks already contain their own ranges and relations; this
        // view installs constraints that become applicable only because the
        // object subjects were identified.
        let mut bindings: Vec<(SymbolicNetworkId, DataVarId, BTreeSet<DataPropertyName>)> =
            Vec::new();
        for state in states {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            for binding in &state.bindings {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return None;
                }
                let &target = variables.get(&(state.network_id, binding.variable))?;
                let supers = self.data_supers_with_budget(binding.property, preparation)?;
                let binding_records = bindings.iter().fold(bindings.len(), |count, entry| {
                    count.saturating_add(entry.2.len())
                });
                if self.merged_symbolic_product_limit_exceeded(
                    parent_temporary_records,
                    &network,
                    variables
                        .len()
                        .saturating_add(source_axioms.len())
                        .saturating_add(binding_records)
                        .saturating_add(1)
                        .saturating_add(supers.len()),
                ) {
                    return None;
                }
                bindings.push((state.network_id, target, supers));
                let binding_records = bindings.iter().fold(bindings.len(), |count, entry| {
                    count.saturating_add(entry.2.len())
                });
                if self.merged_symbolic_product_limit_exceeded(
                    parent_temporary_records,
                    &network,
                    variables
                        .len()
                        .saturating_add(source_axioms.len())
                        .saturating_add(binding_records),
                ) {
                    return None;
                }
            }
        }
        let limits = JointNumericLimits::default();
        if bindings.len() > limits.variables {
            return None;
        }
        let binding_records = bindings
            .iter()
            .fold(bindings.len(), |count, (_, _, supers)| {
                count.saturating_add(supers.len())
            });

        let mut guards: Vec<(DataPropertyName, DataRange)> = Vec::new();
        for state in states {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            for guard in &state.guards {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return None;
                }
                let mut known = false;
                for (property, range) in &guards {
                    if !preparation.charge() {
                        self.bulk_rule_cancelled = true;
                        return None;
                    }
                    if *property == guard.property && *range == guard.range {
                        known = true;
                        break;
                    }
                }
                if !known {
                    guards.push((guard.property, guard.range.clone()));
                    if self.merged_symbolic_product_limit_exceeded(
                        parent_temporary_records,
                        &network,
                        variables
                            .len()
                            .saturating_add(source_axioms.len())
                            .saturating_add(binding_records)
                            .saturating_add(guards.len()),
                    ) {
                        return None;
                    }
                }
            }
        }
        let guard_records = guards.len();
        for (property, range) in guards {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            for (_, variable, supers) in &bindings {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return None;
                }
                if supers.contains(&property)
                    && network
                        .restrict_domain(*variable, range.clone(), None)
                        .is_err()
                {
                    return None;
                }
                if self.merged_symbolic_product_limit_exceeded(
                    parent_temporary_records,
                    &network,
                    variables
                        .len()
                        .saturating_add(source_axioms.len())
                        .saturating_add(binding_records)
                        .saturating_add(guard_records),
                ) {
                    return None;
                }
            }
        }

        // Functionality and disjointness are global property constraints.
        // They must connect variables from components that were independent
        // before the subject merge.
        let disjoint_pair_count = self.compiled.absorption.disjoint_data_pairs().count();
        if self.merged_symbolic_product_limit_exceeded(
            parent_temporary_records,
            &network,
            variables
                .len()
                .saturating_add(source_axioms.len())
                .saturating_add(binding_records)
                .saturating_add(disjoint_pair_count),
        ) {
            return None;
        }
        let mut disjoint_pairs = Vec::with_capacity(disjoint_pair_count);
        for pair in self.compiled.absorption.disjoint_data_pairs() {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            disjoint_pairs.push(pair);
        }
        for left in 0..bindings.len() {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            for right in left + 1..bindings.len() {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return None;
                }
                let (left_network, left_variable, left_supers) = &bindings[left];
                let (right_network, right_variable, right_supers) = &bindings[right];
                if left_network == right_network {
                    continue;
                }
                let mut functional = None;
                for &property in left_supers {
                    if !preparation.charge() {
                        self.bulk_rule_cancelled = true;
                        return None;
                    }
                    if right_supers.contains(&property)
                        && self.compiled.absorption.is_functional_data(property)
                    {
                        functional = Some(property);
                        break;
                    }
                }
                if let Some(property) = functional {
                    let axiom = match self.functional_data_axiom_prepared(property, preparation) {
                        Ok(Some(axiom)) => axiom,
                        Ok(None) => return None,
                        Err(crate::cancel::Cancelled) => {
                            self.bulk_rule_cancelled = true;
                            return None;
                        }
                    };
                    source_axioms.insert(axiom);
                    network
                        .add_equality(*left_variable, *right_variable, None)
                        .ok()?;
                    if self.merged_symbolic_product_limit_exceeded(
                        parent_temporary_records,
                        &network,
                        variables
                            .len()
                            .saturating_add(source_axioms.len())
                            .saturating_add(binding_records)
                            .saturating_add(disjoint_pairs.len()),
                    ) {
                        return None;
                    }
                }
                let mut disjoint = None;
                for &(first, second) in &disjoint_pairs {
                    if !preparation.charge() {
                        self.bulk_rule_cancelled = true;
                        return None;
                    }
                    if (left_supers.contains(&first) && right_supers.contains(&second))
                        || (left_supers.contains(&second) && right_supers.contains(&first))
                    {
                        disjoint = Some((first, second));
                        break;
                    }
                }
                if let Some((first, second)) = disjoint {
                    let axiom = match self.disjoint_data_axiom_prepared(first, second, preparation)
                    {
                        Ok(Some(axiom)) => axiom,
                        Ok(None) => return None,
                        Err(crate::cancel::Cancelled) => {
                            self.bulk_rule_cancelled = true;
                            return None;
                        }
                    };
                    source_axioms.insert(axiom);
                    network
                        .add_disequality(*left_variable, *right_variable, None)
                        .ok()?;
                    if self.merged_symbolic_product_limit_exceeded(
                        parent_temporary_records,
                        &network,
                        variables
                            .len()
                            .saturating_add(source_axioms.len())
                            .saturating_add(binding_records)
                            .saturating_add(disjoint_pairs.len()),
                    ) {
                        return None;
                    }
                }
            }
        }

        let mut maxima: Vec<(DataPropertyName, DataRange, u32)> = Vec::new();
        for state in states {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            for maximum in &state.maxima {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return None;
                }
                let mut known = false;
                for (property, range, existing_bound) in &maxima {
                    if !preparation.charge() {
                        self.bulk_rule_cancelled = true;
                        return None;
                    }
                    if *property == maximum.property
                        && *range == maximum.range
                        && *existing_bound == maximum.bound
                    {
                        known = true;
                        break;
                    }
                }
                if !known {
                    maxima.push((maximum.property, maximum.range.clone(), maximum.bound));
                    if self.merged_symbolic_product_limit_exceeded(
                        parent_temporary_records,
                        &network,
                        variables
                            .len()
                            .saturating_add(source_axioms.len())
                            .saturating_add(binding_records)
                            .saturating_add(disjoint_pairs.len())
                            .saturating_add(maxima.len()),
                    ) {
                        return None;
                    }
                }
            }
        }

        let maximum_records = maxima.len();
        for (property, range, bound) in maxima {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            if self.merged_symbolic_product_limit_exceeded(
                parent_temporary_records,
                &network,
                variables
                    .len()
                    .saturating_add(source_axioms.len())
                    .saturating_add(binding_records)
                    .saturating_add(disjoint_pairs.len())
                    .saturating_add(maximum_records)
                    .saturating_add(bindings.len()),
            ) {
                return None;
            }
            let mut members = Vec::new();
            for (_, variable, supers) in &bindings {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return None;
                }
                if supers.contains(&property) {
                    members.push(*variable);
                }
            }
            members.sort_unstable();
            members.dedup();
            if !preparation.checkpoint() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            if network.add_maximum(members, range, bound, None).is_err() {
                return None;
            }
            if self.merged_symbolic_product_limit_exceeded(
                parent_temporary_records,
                &network,
                variables
                    .len()
                    .saturating_add(source_axioms.len())
                    .saturating_add(binding_records)
                    .saturating_add(disjoint_pairs.len())
                    .saturating_add(maximum_records),
            ) {
                return None;
            }
        }

        let token = self.active_cancel_token.clone();
        let mut cancelled = || {
            token
                .as_ref()
                .is_some_and(crate::CancellationToken::is_cancelled)
        };
        match network.solve_with_cancel(&self.compiled.registry, limits, &mut cancelled) {
            SymbolicDataOutcome::Unsatisfiable(_) => Some(source_axioms),
            SymbolicDataOutcome::Unknown(SymbolicDataUnknown::Integer(
                JointNumericUnknown::Cancelled,
            )) => {
                self.bulk_rule_cancelled = true;
                None
            }
            SymbolicDataOutcome::Satisfiable(_) | SymbolicDataOutcome::Unknown(_) => None,
        }
    }

    fn run_joint_integer_pass(&mut self, pass: IntegerPass) -> bool {
        let mut preparation = PreparationBudget::new(self.active_cancel_token.clone());
        let mut has_joint_definition = false;
        let mut nodes = BTreeSet::new();
        for (&name, definition) in &self.compiled.definitions {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return true;
            }
            if matches!(
                definition,
                Definition::DataExists(..) | Definition::DataAtLeast(..)
            ) {
                if !has_joint_definition {
                    has_joint_definition = true;
                    if !preparation.checkpoint() {
                        self.bulk_rule_cancelled = true;
                        return true;
                    }
                }
                for node in self.tableau.index.nodes_with_concept(name, Polarity::Pos) {
                    if !preparation.charge() {
                        self.bulk_rule_cancelled = true;
                        return true;
                    }
                    nodes.insert(self.tableau.abox.canonical(node));
                }
            }
        }
        if !has_joint_definition {
            return false;
        }
        let can_cache_clean = self.compiled.data_axiom_index().has_keys.is_empty();
        let is_model_pass = matches!(pass, IntegerPass::Complete);
        for node in nodes {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return true;
            }
            let node_epoch = if can_cache_clean {
                let ep = self.tableau.index.node_epoch(node);
                if self
                    .joint_data_clean_epoch
                    .get(&(node, is_model_pass))
                    .copied()
                    == Some(ep)
                {
                    continue;
                }
                ep
            } else {
                0
            };
            let Some(problem) = self.integer_problem(node, pass, &mut preparation) else {
                if preparation.cancelled {
                    self.bulk_rule_cancelled = true;
                    return true;
                }
                if can_cache_clean {
                    self.joint_data_clean_epoch
                        .insert((node, is_model_pass), node_epoch);
                }
                continue;
            };
            let mut ranges = Vec::with_capacity(problem.slots.len());
            for slot in &problem.slots {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return true;
                }
                ranges.push(slot.range.clone());
            }
            let mut maxima = Vec::with_capacity(problem.maxima.len());
            for maximum in &problem.maxima {
                if !preparation.charge() {
                    self.bulk_rule_cancelled = true;
                    return true;
                }
                maxima.push(maximum.as_constraint());
            }
            self.search_profile.joint_data_checks =
                self.search_profile.joint_data_checks.saturating_add(1);
            let outcome = if problem.fixed_contradiction {
                JointNumericOutcome::Unsatisfiable
            } else {
                let token = self.active_cancel_token.clone();
                let mut cancelled = || {
                    token
                        .as_ref()
                        .is_some_and(crate::CancellationToken::is_cancelled)
                };
                solve_data_constraints_with_maxima_and_cancel(
                    &ranges,
                    &problem.equalities,
                    &problem.disequalities,
                    &maxima,
                    &self.compiled.registry,
                    JointNumericLimits::default(),
                    &mut cancelled,
                )
            };
            match &outcome {
                JointNumericOutcome::Satisfiable(_) => {
                    self.search_profile.joint_data_models =
                        self.search_profile.joint_data_models.saturating_add(1);
                }
                JointNumericOutcome::Unsatisfiable => {
                    self.search_profile.joint_data_conflicts =
                        self.search_profile.joint_data_conflicts.saturating_add(1);
                }
                JointNumericOutcome::Unknown(_) => {
                    self.search_profile.joint_data_unknowns =
                        self.search_profile.joint_data_unknowns.saturating_add(1);
                }
            }
            // The solver can finish at the same time another thread trips the
            // token. Treat this observation as the result linearization
            // boundary: no conflict, proof, witness or branch may escape after
            // cancellation is visible here.
            if !preparation.checkpoint() {
                self.bulk_rule_cancelled = true;
                return true;
            }
            match outcome {
                JointNumericOutcome::Unknown(JointNumericUnknown::Cancelled) => {
                    self.bulk_rule_cancelled = true;
                    return true;
                }
                JointNumericOutcome::Unknown(_) => continue, // Existing conservative fallback remains available.
                JointNumericOutcome::Unsatisfiable => {
                    let mut source_axioms = Vec::with_capacity(problem.axioms.len());
                    for &axiom in &problem.axioms {
                        if !preparation.charge() {
                            self.bulk_rule_cancelled = true;
                            return true;
                        }
                        source_axioms.push(axiom);
                    }
                    let mut premises = SmallVec::<[ProofNodeId; 4]>::new();
                    for &premise in &problem.premises {
                        if !preparation.charge() {
                            self.bulk_rule_cancelled = true;
                            return true;
                        }
                        premises.push(premise);
                    }
                    let deps = self.deps_of_premises(&premises);
                    // Dependency and certificate materialisation are read-only,
                    // but may outlive the solver call. Recheck immediately
                    // before the first irreversible tableau publication.
                    self.search_profile.joint_data_publication_attempts = self
                        .search_profile
                        .joint_data_publication_attempts
                        .saturating_add(1);
                    let witnesses = premises.iter().copied().collect();
                    let published = self.publish_request_clash(
                        ClashKind::Other("joint data constraints are unsatisfiable".into()),
                        witnesses,
                        deps,
                        Justification::JointDataConstraints {
                            source_axioms,
                            premises,
                            model_choice: false,
                        },
                        "joint data clash publication",
                        &mut preparation,
                    );
                    if published {
                        self.search_profile.joint_data_publications = self
                            .search_profile
                            .joint_data_publications
                            .saturating_add(1);
                    }
                    return published || self.bulk_rule_cancelled;
                }
                JointNumericOutcome::Satisfiable(solution) => {
                    if pass == IntegerPass::RefuteOnly {
                        continue;
                    }
                    // Finite values remain exhaustive outer choices. A joint
                    // model must not replace their retry logic when a key or
                    // another constraint outside this network rejects a value.
                    let mut finite_slot = None;
                    for (index, slot) in problem.slots.iter().enumerate() {
                        if !preparation.charge() {
                            self.bulk_rule_cancelled = true;
                            return true;
                        }
                        if slot.emit
                            && !solution.forced[index]
                            && solve_finite_range(
                                &slot.range,
                                &self.compiled.registry,
                                DEFAULT_FINITE_DOMAIN_LIMIT,
                            )
                            .is_ok()
                        {
                            finite_slot = Some(slot);
                            break;
                        }
                    }
                    if let Some(slot) = finite_slot {
                        let requirement = &problem.requirements
                            [slot.requirement.expect("emitted slot has a requirement")];
                        let justification = problem.justification(false);
                        let deps = self.deps_of_premises(&problem.premises);
                        self.search_profile.joint_data_publication_attempts = self
                            .search_profile
                            .joint_data_publication_attempts
                            .saturating_add(1);
                        if !preparation.checkpoint() {
                            self.bulk_rule_cancelled = true;
                            return true;
                        }
                        let proof_checkpoint = self.tableau.proof.checkpoint();
                        let proof = self.tableau.proof.add(crate::proof::ProofNode {
                            conclusion: crate::proof::ProofConclusion::Concept {
                                c: requirement.concept,
                                polarity: Polarity::Pos,
                                n: node,
                            },
                            justification,
                            deps,
                            depth: self.tableau.depth,
                        });
                        match self.complete_finite_data_requirement(
                            node,
                            requirement.k,
                            requirement.property,
                            &requirement.range,
                            proof,
                            &mut preparation,
                        ) {
                            FiniteDataCompletion::Changed => {
                                self.search_profile.joint_data_publications = self
                                    .search_profile
                                    .joint_data_publications
                                    .saturating_add(1);
                                return true;
                            }
                            FiniteDataCompletion::Cancelled => {
                                self.tableau.reclaim_proofs_to(proof_checkpoint);
                                self.bulk_rule_cancelled = true;
                                return true;
                            }
                            FiniteDataCompletion::NotFinite | FiniteDataCompletion::Unchanged => {}
                        }
                        continue;
                    }
                    // Independently check membership through the ordinary
                    // datatype interface before publishing any model value.
                    let mut valid_model = true;
                    for (slot, value) in problem.slots.iter().zip(&solution.values) {
                        if !preparation.charge() {
                            self.bulk_rule_cancelled = true;
                            return true;
                        }
                        if slot.range.satisfies(value, &self.compiled.registry) != Ok(true) {
                            valid_model = false;
                            break;
                        }
                    }
                    if !valid_model {
                        continue;
                    }
                    for (index, (slot, value)) in
                        problem.slots.iter().zip(solution.values).enumerate()
                    {
                        if !preparation.charge() {
                            self.bulk_rule_cancelled = true;
                            return true;
                        }
                        if !slot.emit {
                            continue;
                        }
                        let mut present = false;
                        for (known, _) in self.tableau.index.data_values_for(node, slot.property) {
                            if !preparation.charge() {
                                self.bulk_rule_cancelled = true;
                                return true;
                            }
                            let Some(known) = self.tableau.interner.resolve_literal(*known) else {
                                continue;
                            };
                            if finite_value_eq(known, &value, &self.compiled.registry) == Ok(true) {
                                present = true;
                                break;
                            }
                        }
                        if present {
                            continue;
                        }
                        let choice = !solution.forced[index];
                        if choice {
                            let proof_checkpoint = self.tableau.proof.checkpoint();
                            let literal_checkpoint = self.tableau.interner.literal_count();
                            let had_datatype_choice = self.tableau.had_datatype_choice;
                            let rollback_choice = |reasoner: &mut AlchReasoner| {
                                reasoner.tableau.reclaim_proofs_to(proof_checkpoint);
                                reasoner
                                    .tableau
                                    .interner
                                    .truncate_literals(literal_checkpoint);
                                reasoner.tableau.had_datatype_choice = had_datatype_choice;
                            };
                            let justification = problem.justification(true);
                            let deps = self.deps_of_premises(&problem.premises);
                            if !preparation.checkpoint() {
                                self.bulk_rule_cancelled = true;
                                return true;
                            }
                            self.tableau.had_datatype_choice = true;
                            let requirement = &problem.requirements
                                [slot.requirement.expect("emitted slot has a requirement")];
                            let proof = self.tableau.proof.add(crate::proof::ProofNode {
                                conclusion: crate::proof::ProofConclusion::Concept {
                                    c: requirement.concept,
                                    polarity: Polarity::Pos,
                                    n: node,
                                },
                                justification,
                                deps,
                                depth: self.tableau.depth,
                            });
                            let Some(SymbolicNetworkSeed {
                                mut network,
                                variables: variable_ids,
                                bindings,
                                maxima,
                            }) = self.symbolic_network_for_problem(&problem, &mut preparation)
                            else {
                                rollback_choice(self);
                                if preparation.was_cancelled() {
                                    self.bulk_rule_cancelled = true;
                                    return true;
                                }
                                continue;
                            };
                            let variable = variable_ids[index];
                            let Some((reason_proofs, guards, negative_axioms)) = self
                                .seed_static_negative_data_guards(
                                    node,
                                    &bindings,
                                    &mut network,
                                    proof,
                                )
                            else {
                                rollback_choice(self);
                                if self.bulk_rule_cancelled {
                                    return true;
                                }
                                continue;
                            };
                            let mut symbolic_source_axioms = BTreeSet::new();
                            for &axiom in &problem.axioms {
                                if !preparation.charge() {
                                    rollback_choice(self);
                                    self.bulk_rule_cancelled = true;
                                    return true;
                                }
                                symbolic_source_axioms.insert(axiom);
                            }
                            symbolic_source_axioms.extend(negative_axioms.iter().copied());
                            let first = match self.solve_symbolic_data(&mut network, variable) {
                                SymbolicDataOutcome::Satisfiable(model) => {
                                    if !preparation.checkpoint() {
                                        rollback_choice(self);
                                        self.bulk_rule_cancelled = true;
                                        return true;
                                    }
                                    let Some(value) = model.value(variable).cloned() else {
                                        rollback_choice(self);
                                        continue;
                                    };
                                    value
                                }
                                SymbolicDataOutcome::Unsatisfiable(conflict) => {
                                    let mut witnesses = SmallVec::<[ProofNodeId; 2]>::new();
                                    for reason in conflict.reasons() {
                                        if !preparation.charge() {
                                            rollback_choice(self);
                                            self.bulk_rule_cancelled = true;
                                            return true;
                                        }
                                        let Some(proof) =
                                            reason_proofs.get(reason.as_u32() as usize).copied()
                                        else {
                                            continue;
                                        };
                                        if !witnesses.contains(&proof) {
                                            witnesses.push(proof);
                                        }
                                    }
                                    if witnesses.is_empty() {
                                        witnesses.push(proof);
                                    }
                                    let source_axioms =
                                        symbolic_source_axioms.iter().copied().collect();
                                    let deps = self.deps_of_premises(&witnesses);
                                    let premises = witnesses.iter().copied().collect();
                                    self.search_profile.joint_data_publication_attempts = self
                                        .search_profile
                                        .joint_data_publication_attempts
                                        .saturating_add(1);
                                    let published = self.publish_request_clash(
                                        ClashKind::Other(
                                            "joint data constraints are unsatisfiable".into(),
                                        ),
                                        witnesses,
                                        deps,
                                        Justification::JointDataConstraints {
                                            source_axioms,
                                            premises,
                                            model_choice: false,
                                        },
                                        "symbolic joint data clash publication",
                                        &mut preparation,
                                    );
                                    if published {
                                        self.search_profile.joint_data_publications = self
                                            .search_profile
                                            .joint_data_publications
                                            .saturating_add(1);
                                        return true;
                                    }
                                    rollback_choice(self);
                                    return self.bulk_rule_cancelled;
                                }
                                SymbolicDataOutcome::Unknown(_) => {
                                    rollback_choice(self);
                                    if self.bulk_rule_cancelled {
                                        return true;
                                    }
                                    continue;
                                }
                            };
                            let Some(alternatives) = self.integer_witness_alternatives(
                                node,
                                &problem,
                                index,
                                first,
                                network.clone(),
                                variable,
                            ) else {
                                rollback_choice(self);
                                return true;
                            };
                            self.search_profile.joint_data_publication_attempts = self
                                .search_profile
                                .joint_data_publication_attempts
                                .saturating_add(1);
                            if !preparation.checkpoint() {
                                rollback_choice(self);
                                self.bulk_rule_cancelled = true;
                                return true;
                            }
                            // The monotone choice flag above is essential:
                            // exhausting this shortlist proves only Unknown.
                            let published = match self.branch_on_data_witness_disjunction(
                                Firing::Clause {
                                    clause_id: NI_CLAUSE_SENTINEL,
                                    substitution: Substitution::EMPTY,
                                    premises: smallvec::smallvec![proof],
                                },
                                alternatives,
                                DependencySet::empty(),
                                DataWitnessSeed {
                                    node,
                                    property: slot.property,
                                    network,
                                    bindings,
                                    variable,
                                    reason_proofs,
                                    guards,
                                    maxima,
                                    source_axioms: symbolic_source_axioms,
                                },
                            ) {
                                Ok(published) => published,
                                Err(_) => {
                                    rollback_choice(self);
                                    return true;
                                }
                            };
                            if !published {
                                // A resource guard declined the retained
                                // branch before publication. Reclaim the
                                // staged choice proof/literals and let the
                                // saturation boundary return structured
                                // Unknown instead of spinning this completion
                                // pass or poisoning a same-instance retry.
                                rollback_choice(self);
                                return false;
                            }
                            self.search_profile.joint_data_publications = self
                                .search_profile
                                .joint_data_publications
                                .saturating_add(1);
                            return true;
                        }
                        let deps = self.deps_of_premises(&problem.premises);
                        let justification = problem.justification(choice);
                        self.search_profile.joint_data_publication_attempts = self
                            .search_profile
                            .joint_data_publication_attempts
                            .saturating_add(1);
                        let published = self.publish_forced_joint_value(
                            node,
                            slot.property,
                            &value,
                            deps,
                            justification,
                            &mut preparation,
                        );
                        if published {
                            self.search_profile.joint_data_publications = self
                                .search_profile
                                .joint_data_publications
                                .saturating_add(1);
                        }
                        return published || self.bulk_rule_cancelled;
                    }
                }
            }
        }
        false
    }

    /// Obtain different values for one emitted slot, each supported by a
    /// complete model of the current data network. Other slots are not
    /// committed: saturation and network rebuilding run after every choice.
    fn integer_witness_alternatives(
        &mut self,
        node: NodeId,
        problem: &Problem,
        index: usize,
        first: Literal,
        mut network: SymbolicDataNetwork,
        variable: DataVarId,
    ) -> Option<SmallVec<[GroundAtom; 1]>> {
        let mut values = vec![first];
        let _ = network.exclude_value(
            variable,
            values[0].clone(),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        while values.len() < INTEGER_WITNESS_CANDIDATES {
            let SymbolicDataOutcome::Satisfiable(solution) =
                self.solve_symbolic_data(&mut network, variable)
            else {
                if self.bulk_rule_cancelled {
                    return None;
                }
                break;
            };
            let Some(value) = solution.value(variable).cloned() else {
                break;
            };
            if values.iter().any(|known| {
                finite_value_eq(known, &value, &self.compiled.registry).unwrap_or(false)
            }) {
                break;
            }
            values.push(value.clone());
            if network
                .exclude_value(variable, value, Some(SYMBOLIC_WITNESS_SOURCE_REASON))
                .is_err()
            {
                break;
            }
        }
        Some(
            values
                .into_iter()
                .map(|value| GroundAtom::DataProperty {
                    p: problem.slots[index].property,
                    from: node,
                    to: self.tableau.interner.intern_data_value(&value),
                })
                .collect(),
        )
    }

    /// Build a stable-id network from one complete data problem. The
    /// returned ids are in slot order, so callers can retain the network over
    /// branch retries while the tableau itself backjumps.
    fn symbolic_network_for_problem(
        &self,
        problem: &Problem,
        preparation: &mut PreparationBudget,
    ) -> Option<SymbolicNetworkSeed> {
        let mut network = SymbolicDataNetwork::new();
        let mut variables = Vec::with_capacity(problem.slots.len());
        let mut bindings = Vec::with_capacity(problem.slots.len());
        for slot in &problem.slots {
            if !preparation.charge() {
                return None;
            }
            let variable =
                network.add_variable(slot.range.clone(), Some(SYMBOLIC_WITNESS_SOURCE_REASON));
            variables.push(variable);
            bindings.push(SymbolicDataBinding {
                property: slot.property,
                variable,
            });
        }
        for &(left, right) in &problem.equalities {
            if !preparation.charge() {
                return None;
            }
            network
                .add_equality(
                    variables.get(left).copied()?,
                    variables.get(right).copied()?,
                    Some(SYMBOLIC_WITNESS_SOURCE_REASON),
                )
                .ok()?;
        }
        for &(left, right) in &problem.disequalities {
            if !preparation.charge() {
                return None;
            }
            network
                .add_disequality(
                    variables.get(left).copied()?,
                    variables.get(right).copied()?,
                    Some(SYMBOLIC_WITNESS_SOURCE_REASON),
                )
                .ok()?;
        }
        let mut maxima = Vec::with_capacity(problem.maxima.len());
        for maximum in &problem.maxima {
            if !preparation.charge() {
                return None;
            }
            let mut members = Vec::with_capacity(maximum.variables.len());
            for &index in &maximum.variables {
                if !preparation.charge() {
                    return None;
                }
                members.push(variables.get(index).copied()?);
            }
            network
                .add_maximum(
                    members.clone(),
                    maximum.range.clone(),
                    maximum.bound,
                    Some(SYMBOLIC_WITNESS_SOURCE_REASON),
                )
                .ok()?;
            maxima.push(DataWitnessMaximum {
                property: maximum.property,
                variables: members,
                range: maximum.range.clone(),
                bound: maximum.bound,
                proof: maximum.proof,
            });
        }
        Some(SymbolicNetworkSeed {
            network,
            variables,
            bindings,
            maxima,
        })
    }

    /// Consume at most the configured shortlist from a network. Every value
    /// returned is excluded immediately, so the next invocation on the same
    /// network is a true continuation rather than a repeated sample.
    pub(super) fn symbolic_integer_witness_batch(
        &mut self,
        network: &mut SymbolicDataNetwork,
        variable: DataVarId,
        enumeration_reason: Option<SymbolicReasonId>,
    ) -> Option<Vec<Literal>> {
        // Enumeration exclusions are a transaction: a cancelled or otherwise
        // unknown solve returns no values, so it must not consume any values
        // from the caller's retained network.
        let mut staged = network.clone();
        let mut values = Vec::with_capacity(INTEGER_WITNESS_CANDIDATES);
        while values.len() < INTEGER_WITNESS_CANDIDATES {
            let outcome = self.solve_symbolic_data(&mut staged, variable);
            let SymbolicDataOutcome::Satisfiable(model) = outcome else {
                return match outcome {
                    SymbolicDataOutcome::Unsatisfiable(_) => {
                        *network = staged;
                        Some(values)
                    }
                    SymbolicDataOutcome::Unknown(_) => None,
                    SymbolicDataOutcome::Satisfiable(_) => unreachable!(),
                };
            };
            let value = model.value(variable)?.clone();
            if values.iter().any(|known| {
                finite_value_eq(known, &value, &self.compiled.registry).unwrap_or(false)
            }) {
                *network = staged;
                return Some(values);
            }
            staged
                .exclude_value(variable, value.clone(), enumeration_reason)
                .ok()?;
            values.push(value);
        }
        *network = staged;
        Some(values)
    }

    pub(super) fn solve_symbolic_data(
        &mut self,
        network: &mut SymbolicDataNetwork,
        variable: DataVarId,
    ) -> SymbolicDataOutcome {
        let rebuilds_before = network.component_rebuilds();
        let token = self.active_cancel_token.clone();
        let mut cancelled = || {
            token
                .as_ref()
                .is_some_and(crate::CancellationToken::is_cancelled)
        };
        let outcome = network
            .solve_variable_with_cancel(
                variable,
                &self.compiled.registry,
                JointNumericLimits::default(),
                &mut cancelled,
            )
            .unwrap_or(SymbolicDataOutcome::Unknown(
                sroiq_syntax::datatype::SymbolicDataUnknown::ModelValidation,
            ));
        let rebuilds_after = network.component_rebuilds();
        if matches!(
            outcome,
            SymbolicDataOutcome::Unknown(SymbolicDataUnknown::Integer(
                JointNumericUnknown::Cancelled
            ))
        ) {
            self.bulk_rule_cancelled = true;
        }
        self.search_profile.symbolic_data_solves =
            self.search_profile.symbolic_data_solves.saturating_add(1);
        self.search_profile.symbolic_component_rebuilds = self
            .search_profile
            .symbolic_component_rebuilds
            .saturating_add(rebuilds_after.saturating_sub(rebuilds_before));
        self.search_profile.symbolic_component_solves = self
            .search_profile
            .symbolic_component_solves
            .saturating_add(1);
        if let Some(component) = network.component_of(variable)
            && let Some(variables) = network.component_variables(component)
        {
            self.search_profile.symbolic_component_variables = self
                .search_profile
                .symbolic_component_variables
                .saturating_add(variables.len() as u64);
        }
        match &outcome {
            SymbolicDataOutcome::Satisfiable(_) => {
                self.search_profile.symbolic_data_models =
                    self.search_profile.symbolic_data_models.saturating_add(1);
            }
            SymbolicDataOutcome::Unsatisfiable(_) => {
                self.search_profile.symbolic_data_conflicts = self
                    .search_profile
                    .symbolic_data_conflicts
                    .saturating_add(1);
            }
            SymbolicDataOutcome::Unknown(_) => {
                self.search_profile.symbolic_data_unknowns =
                    self.search_profile.symbolic_data_unknowns.saturating_add(1);
            }
        }
        outcome
    }

    pub(super) fn data_supers(
        &self,
        property: DataPropertyName,
    ) -> Option<BTreeSet<DataPropertyName>> {
        self.data_supers_with_budget(property, &mut PreparationBudget::new(None))
    }

    fn data_supers_with_budget(
        &self,
        property: DataPropertyName,
        preparation: &mut PreparationBudget,
    ) -> Option<BTreeSet<DataPropertyName>> {
        let mut result = BTreeSet::from([property]);
        let mut pending = vec![property];
        while let Some(property) = pending.pop() {
            if !preparation.charge() {
                return None;
            }
            for sup in self.compiled.absorption.data_property_supers_of(property) {
                if !preparation.charge() {
                    return None;
                }
                if result.insert(sup) {
                    if result.len() > PROPERTY_LIMIT {
                        return None;
                    }
                    pending.push(sup);
                }
            }
        }
        Some(result)
    }

    /// Return every source negative data assertion that constrains one of the
    /// retained variables at `node`.  A negative assertion on a superproperty
    /// excludes the value from a subproperty witness as well.
    fn static_negative_data_guards(
        &self,
        node: NodeId,
        bindings: &[SymbolicDataBinding],
        preparation: &mut PreparationBudget,
    ) -> Option<Vec<StaticNegativeDataGuard>> {
        let neg_by_ind = &self.compiled.data_axiom_index().neg_data_assertions_by_ind;
        if neg_by_ind.is_empty() {
            return Some(Vec::new());
        }
        let node = self.tableau.abox.canonical(node);
        let mut guards = Vec::new();
        for (&individual, entries) in neg_by_ind {
            if !preparation.charge() {
                return None;
            }
            if !self
                .compiled
                .clausifier_state
                .interner
                .is_named_individual(individual)
            {
                continue;
            }
            let Some(owner) = self.tableau.abox.node_for_individual(individual) else {
                continue;
            };
            if self.tableau.abox.canonical(owner) != node {
                continue;
            }
            let Some(scope_proof) = self
                .tableau
                .index
                .nominal_proof(node, individual, Polarity::Pos)
            else {
                continue;
            };
            for (source_axiom, property, value) in entries {
                if !preparation.charge() {
                    return None;
                }
                let source_axiom = *source_axiom;
                let value = self.compiled.registry.canonicalize_value(value);
                if finite_value_eq(&value, &value, &self.compiled.registry).is_err() {
                    continue;
                }
                let singleton = DataRange::Intersection(vec![
                    DataRange::Datatype(value.datatype.clone()),
                    DataRange::OneOf(vec![value.clone()]),
                ]);
                let token = preparation.token.clone();
                let mut cancelled = || {
                    token
                        .as_ref()
                        .is_some_and(crate::CancellationToken::is_cancelled)
                };
                match solve_data_constraints_with_maxima_and_cancel(
                    std::slice::from_ref(&singleton),
                    &[],
                    &[],
                    &[],
                    &self.compiled.registry,
                    JointNumericLimits::default(),
                    &mut cancelled,
                ) {
                    JointNumericOutcome::Satisfiable(_) => {}
                    JointNumericOutcome::Unknown(JointNumericUnknown::Cancelled) => {
                        preparation.cancelled = true;
                        return None;
                    }
                    JointNumericOutcome::Unsatisfiable | JointNumericOutcome::Unknown(_) => continue,
                }
                for binding in bindings {
                    if !preparation.charge() {
                        return None;
                    }
                    let Some(supers) = self.data_supers_with_budget(binding.property, preparation)
                    else {
                        if preparation.cancelled {
                            return None;
                        }
                        continue;
                    };
                    if !supers.contains(property)
                        || guards.iter().any(|known: &StaticNegativeDataGuard| {
                            known.source_axiom == source_axiom
                                && known.variable == binding.variable
                        })
                    {
                        continue;
                    }
                    guards.push(StaticNegativeDataGuard {
                        property: *property,
                        variable: binding.variable,
                        value: value.clone(),
                        source_axiom,
                        scope_proof,
                    });
                }
            }
        }
        Some(guards)
    }

    /// Install source negative assertions before a symbolic witness produces
    /// its first candidate.  The guard ledger is carried into the branch so a
    /// late fixed singleton receives the same exclusion on a later retry.
    fn seed_static_negative_data_guards(
        &mut self,
        node: NodeId,
        bindings: &[SymbolicDataBinding],
        network: &mut SymbolicDataNetwork,
        source_proof: ProofNodeId,
    ) -> Option<(Vec<ProofNodeId>, Vec<DataWitnessGuard>, BTreeSet<AxiomId>)> {
        let mut preparation = PreparationBudget::new(self.active_cancel_token.clone());
        if !preparation.checkpoint() {
            self.bulk_rule_cancelled = true;
            return None;
        }
        let Some(specifications) =
            self.static_negative_data_guards(node, bindings, &mut preparation)
        else {
            if preparation.cancelled {
                self.bulk_rule_cancelled = true;
            }
            return None;
        };
        if preparation.cancelled {
            self.bulk_rule_cancelled = true;
            return None;
        }
        let mut reasons = vec![source_proof];
        let mut guards = Vec::new();
        let mut axioms = BTreeSet::new();
        for specification in specifications {
            if !preparation.charge() {
                self.bulk_rule_cancelled = true;
                return None;
            }
            let proof = self.tableau.proof.add(ProofNode {
                conclusion: ProofConclusion::SymbolicDataConstraint {
                    from: node,
                    p: specification.property,
                    value: Some(specification.value.clone()),
                },
                justification: Justification::JointDataConstraints {
                    source_axioms: vec![specification.source_axiom],
                    premises: smallvec::smallvec![specification.scope_proof],
                    model_choice: false,
                },
                deps: self.tableau.proof.deps_of(specification.scope_proof),
                depth: self.tableau.depth,
            });
            let raw_reason = match u32::try_from(reasons.len()) {
                Ok(raw) => SymbolicReasonId::from_raw(raw),
                Err(_) => continue,
            };
            let range = DataRange::Complement(Box::new(DataRange::OneOf(vec![
                specification.value.clone(),
            ])));
            if network
                .restrict_domain(specification.variable, range.clone(), Some(raw_reason))
                .is_err()
            {
                continue;
            }
            reasons.push(proof);
            guards.push(DataWitnessGuard {
                property: specification.property,
                variable: specification.variable,
                range,
                proof,
            });
            axioms.insert(specification.source_axiom);
        }
        Some((reasons, guards, axioms))
    }

    fn constrained_data_slot(
        &self,
        node: NodeId,
        property: DataPropertyName,
        range: DataRange,
        emit: bool,
        problem: &mut Problem,
        preparation: &mut PreparationBudget,
    ) -> Option<Slot> {
        let supers = self.data_supers_with_budget(property, preparation)?;
        let mut ranges = vec![range];
        for &sup in &supers {
            if !preparation.charge() {
                return None;
            }
            ranges.extend(self.compiled.absorption.range_of_data(sup).iter().cloned());
        }
        for (name, p, range) in &self.compiled.data_axiom_index().data_slot_constraint_defs {
            if !preparation.charge() {
                return None;
            }
            if !supers.contains(p) {
                continue;
            }
            let Some(proof) = self.tableau.index.concept_proof(node, *name, Polarity::Pos) else {
                continue;
            };
            ranges.push(range.clone());
            problem.premises.push(proof);
        }
        // Read the actual augmented clauses, not just the base ontology.
        // Nominal membership supplies any equality/merge dependency needed
        // to apply a named negative assertion at this canonical node.
        for &(p, individual, value, source_axiom) in self.compiled.negative_data_clauses() {
            if !preparation.charge() {
                return None;
            }
            if !supers.contains(&p)
                || self.tableau.abox.node_for_individual(individual) != Some(node)
            {
                continue;
            }
            let Some(proof) = self
                .tableau
                .index
                .nominal_proof(node, individual, Polarity::Pos)
            else {
                continue;
            };
            ranges.push(DataRange::Complement(Box::new(DataRange::OneOf(vec![
                self.tableau.interner.resolve_literal(value)?.clone(),
            ]))));
            problem.premises.push(proof);
            problem.axioms.insert(source_axiom);
        }
        // A candidate completes a key only when both named individuals are
        // class members and ALL other key components already have shared
        // witnesses. Keep the separation, identities and witness proofs:
        // any of them may depend on a branch that is later retracted.
        let data_index = self.compiled.data_axiom_index();
        for (key_axiom, class, roles, key_properties) in &data_index.has_keys {
            if !preparation.charge() {
                return None;
            }
            for &target in key_properties.iter().filter(|p| supers.contains(p)) {
                if !preparation.charge() {
                    return None;
                }
                let other_properties: Vec<_> = key_properties
                    .iter()
                    .copied()
                    .filter(|&p| p != target)
                    .collect();
                for (separation_axiom, names) in &data_index.different_individuals {
                    if !preparation.charge() {
                        return None;
                    }
                    for &current in names {
                        if !preparation.charge() {
                            return None;
                        }
                        if self.tableau.abox.node_for_individual(current) != Some(node) {
                            continue;
                        }
                        let Some(current_proof) =
                            self.tableau
                                .index
                                .nominal_proof(node, current, Polarity::Pos)
                        else {
                            continue;
                        };
                        for &peer in names {
                            if !preparation.charge() {
                                return None;
                            }
                            let Some(peer_node) = self.tableau.abox.node_for_individual(peer)
                            else {
                                continue;
                            };
                            if peer_node == node {
                                continue;
                            }
                            let Some(peer_proof) =
                                self.tableau
                                    .index
                                    .nominal_proof(peer_node, peer, Polarity::Pos)
                            else {
                                continue;
                            };
                            if !preparation.checkpoint() {
                                return None;
                            }
                            let key_premises = match self.key_witness_premises_prepared(
                                node,
                                peer_node,
                                *class,
                                roles,
                                &other_properties,
                                preparation,
                            ) {
                                Ok(Some(premises)) => premises,
                                Ok(None) => continue,
                                Err(crate::cancel::Cancelled) => return None,
                            };
                            for (value, value_proof) in
                                self.tableau.index.data_values_for(peer_node, target)
                            {
                                if !preparation.charge() {
                                    return None;
                                }
                                ranges.push(DataRange::Complement(Box::new(DataRange::OneOf(
                                    vec![self.tableau.interner.resolve_literal(*value)?.clone()],
                                ))));
                                problem.premises.extend(key_premises.iter().copied());
                                problem
                                    .premises
                                    .extend([current_proof, peer_proof, value_proof]);
                                problem.axioms.extend([*key_axiom, *separation_axiom]);
                            }
                        }
                    }
                }
            }
        }
        let range = DataRange::Intersection(ranges);
        let token = preparation.token.clone();
        let mut cancelled = || {
            token
                .as_ref()
                .is_some_and(crate::CancellationToken::is_cancelled)
        };
        match solve_data_constraints_with_maxima_and_cancel(
            std::slice::from_ref(&range),
            &[],
            &[],
            &[],
            &self.compiled.registry,
            JointNumericLimits::default(),
            &mut cancelled,
        ) {
            JointNumericOutcome::Unknown(JointNumericUnknown::Cancelled) => {
                preparation.cancelled = true;
                return None;
            }
            JointNumericOutcome::Unknown(_) => return None,
            JointNumericOutcome::Satisfiable(_) | JointNumericOutcome::Unsatisfiable => {}
        }
        Some(Slot {
            property,
            supers,
            range,
            emit,
            requirement: None,
        })
    }

    fn integer_problem(
        &self,
        node: NodeId,
        pass: IntegerPass,
        preparation: &mut PreparationBudget,
    ) -> Option<Problem> {
        let limits = JointNumericLimits::default();
        let mut problem = Problem::default();
        let mut needs_joint = false;
        let mut scope = BTreeSet::new();
        let mut requirements = Vec::new();
        for (&name, definition) in &self.compiled.definitions {
            if !preparation.charge() {
                return None;
            }
            let (k, property, range) = match definition {
                Definition::DataExists(p, range) => (1, *p, range),
                Definition::DataAtLeast(k, p, range) if *k > 0 => (*k, *p, range),
                _ => continue,
            };
            if let Some(proof) = self.tableau.index.concept_proof(node, name, Polarity::Pos) {
                requirements.push((name, k, property, range, proof));
            }
        }
        requirements.sort_by_key(|(name, ..)| *name);
        for (concept, k, property, range, proof) in requirements {
            if !preparation.charge() {
                return None;
            }
            // Admit each requirement only when the carrier-neutral backend can
            // represent it exactly. A contradiction refutes the branch, while
            // a solution remains a model choice subject to every omitted
            // unsupported requirement.
            let mut evidence = Problem::default();
            let Some(slot) = self.constrained_data_slot(
                node,
                property,
                range.clone(),
                true,
                &mut evidence,
                preparation,
            ) else {
                if preparation.cancelled {
                    return None;
                }
                continue;
            };
            if k as usize > limits.variables.saturating_sub(problem.slots.len()) {
                return None;
            }
            problem.premises.push(proof);
            problem.premises.extend(evidence.premises);
            problem.axioms.extend(evidence.axioms);
            scope.extend(slot.supers.iter().copied());
            if scope.len() > PROPERTY_LIMIT {
                return None;
            }
            let mut existing: Vec<(Literal, ProofNodeId)> = Vec::new();
            for (examined, (value, proof)) in self
                .tableau
                .index
                .data_values_for(node, property)
                .enumerate()
            {
                if !preparation.charge() {
                    return None;
                }
                if examined >= limits.variables {
                    return None;
                }
                let value = self.tableau.interner.resolve_literal(*value)?;
                if !slot.range.satisfies(value, &self.compiled.registry).ok()? {
                    continue;
                }
                let mut duplicate = false;
                for (old, _) in &existing {
                    if !preparation.charge() {
                        return None;
                    }
                    duplicate |= finite_value_eq(old, value, &self.compiled.registry).ok()?;
                }
                if !duplicate {
                    existing.push((value.clone(), proof));
                }
            }
            let start = problem.slots.len();
            let requirement = problem.requirements.len();
            problem.requirements.push(Requirement {
                concept,
                k,
                property,
                range: slot.range.clone(),
            });
            for i in 0..k as usize {
                if !preparation.charge() {
                    return None;
                }
                let range = if let Some((value, proof)) = existing.get(i) {
                    problem.premises.push(*proof);
                    DataRange::Intersection(vec![
                        slot.range.clone(),
                        DataRange::OneOf(vec![value.clone()]),
                    ])
                } else {
                    needs_joint |= solve_finite_range(
                        &slot.range,
                        &self.compiled.registry,
                        DEFAULT_FINITE_DOMAIN_LIMIT,
                    )
                    .is_err();
                    slot.range.clone()
                };
                for other in start..problem.slots.len() {
                    if !preparation.charge() {
                        return None;
                    }
                    problem.disequalities.push((other, problem.slots.len()));
                }
                problem.slots.push(Slot {
                    property,
                    supers: slot.supers.clone(),
                    range,
                    emit: true,
                    requirement: Some(requirement),
                });
            }
        }
        if problem.slots.is_empty() || (!needs_joint && pass == IntegerPass::Complete) {
            return None;
        }
        // Include existing values on superproperties and disjoint partners,
        // even if those properties have no existential of their own.
        let mut existing_scope = scope.clone();
        let mut disjoint_pairs = Vec::new();
        for (p, q) in self.compiled.absorption.disjoint_data_pairs() {
            if !preparation.charge() {
                return None;
            }
            disjoint_pairs.push((p, q));
            if scope.contains(&p) {
                existing_scope.insert(q);
            }
            if scope.contains(&q) {
                existing_scope.insert(p);
            }
        }
        if existing_scope.len() > PROPERTY_LIMIT {
            return None;
        }
        // Every certified built-in value is a singleton variable in the same
        // retained component. Unsupported values leave this exact pass
        // undecided and remain on the conservative concrete completion path.
        for property in existing_scope {
            if !preparation.charge() {
                return None;
            }
            for (value, proof) in self.tableau.index.data_values_for(node, property) {
                if !preparation.charge() {
                    return None;
                }
                if problem.slots.len() >= limits.variables {
                    return None;
                }
                let value = self.tableau.interner.resolve_literal(*value)?.clone();
                problem.premises.push(proof);
                // Certify validity and value identity before admitting the
                // singleton to the relational network.
                finite_value_eq(&value, &value, &self.compiled.registry).ok()?;
                let singleton = DataRange::Intersection(vec![
                    DataRange::Datatype(value.datatype.clone()),
                    DataRange::OneOf(vec![value]),
                ]);
                let slot = self.constrained_data_slot(
                    node,
                    property,
                    singleton,
                    false,
                    &mut problem,
                    preparation,
                )?;
                scope.extend(slot.supers.iter().copied());
                if scope.len() > PROPERTY_LIMIT {
                    return None;
                }
                problem.slots.push(slot);
            }
        }
        // Qualified maxima apply to every slot whose property closure is
        // contained in the qualified property's extension. Keep them as
        // explicit symbolic constraints so bounds above one are handled by
        // the same branch-local solver as maximum-one restrictions.
        for (&name, definition) in &self.compiled.definitions {
            if !preparation.charge() {
                return None;
            }
            let Definition::DataAtMost(bound, property, range) = definition else {
                continue;
            };
            if !scope.contains(property) {
                continue;
            }
            let Some(proof) = self.tableau.index.concept_proof(node, name, Polarity::Pos) else {
                continue;
            };
            problem.premises.push(proof);
            let variables = problem
                .slots
                .iter()
                .enumerate()
                .filter_map(|(index, slot)| slot.supers.contains(property).then_some(index))
                .collect();
            problem.maxima.push(MaximumSpec {
                property: *property,
                variables,
                range: range.clone(),
                bound: *bound,
                proof,
            });
        }
        let functional: BTreeSet<_> = scope
            .iter()
            .copied()
            .filter(|&p| self.compiled.absorption.is_functional_data(p))
            .collect();
        // Only unqualified functionality forces every pair to share a value.
        // Qualified maximum-one restrictions stay in the maximum solver,
        // which partitions each carrier by actual qualifier membership.
        for a in 0..problem.slots.len() {
            if !preparation.charge() {
                return None;
            }
            for b in a..problem.slots.len() {
                if !preparation.charge() {
                    return None;
                }
                let (left, right) = (&problem.slots[a].supers, &problem.slots[b].supers);
                if a != b && left.intersection(right).any(|p| functional.contains(p)) {
                    problem.equalities.push((a, b));
                }
                let mut disjoint = false;
                for &(p, q) in &disjoint_pairs {
                    if !preparation.charge() {
                        return None;
                    }
                    if (left.contains(&p) && right.contains(&q))
                        || (left.contains(&q) && right.contains(&p))
                    {
                        disjoint = true;
                        break;
                    }
                }
                if disjoint {
                    problem.disequalities.push((a, b));
                }
            }
        }
        // Absorption's property constraints are immutable in this compiled
        // snapshot. Retain their source axioms along with dynamic premises
        // using the lazily built data-property axiom index instead of scanning
        // the full source ontology per node.
        let data_idx = self.compiled.data_axiom_index();
        for &(id, p) in &data_idx.func_or_range_data_props {
            if !preparation.charge() {
                return None;
            }
            if scope.contains(&p) {
                problem.axioms.insert(id);
            }
        }
        for &(id, p, q) in &data_idx.sub_data_props {
            if !preparation.charge() {
                return None;
            }
            if scope.contains(&p) && scope.contains(&q) {
                problem.axioms.insert(id);
            }
        }
        for (id, properties) in &data_idx.equiv_data_props {
            if !preparation.charge() {
                return None;
            }
            if properties.iter().filter(|p| scope.contains(p)).count() >= 2 {
                problem.axioms.insert(*id);
            }
        }
        for (id, properties) in &data_idx.disjoint_data_props {
            if !preparation.charge() {
                return None;
            }
            if properties.iter().filter(|p| scope.contains(p)).count() >= 2 {
                problem.axioms.insert(*id);
            }
        }
        problem.premises.sort_unstable();
        problem.premises.dedup();
        problem.equalities.sort_unstable();
        problem.equalities.dedup();
        problem.disequalities.sort_unstable();
        problem.disequalities.dedup();
        Some(problem)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exact_joint_conflict_reasoner() -> AlchReasoner {
        let mut ontology = Ontology::new();
        let required = ontology.interner_mut().intern_concept("Required");
        let bounded = ontology.interner_mut().intern_concept("Bounded");
        let property = ontology.interner_mut().intern_data_property("p");
        let individual = ontology.interner_mut().intern_individual("a");
        let integers = DataRange::Datatype(Datatype::Integer);
        let minimum_axiom = ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(required),
            Concept::data_at_least(2, property, integers.clone()),
        ]));
        let maximum_axiom = ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(bounded),
            Concept::data_at_most(1, property, integers),
        ]));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(required), individual));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(bounded), individual));

        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        let minimum = reasoner
            .compiled
            .definitions
            .iter()
            .find_map(|(&name, definition)| {
                matches!(definition, Definition::DataAtLeast(2, p, _) if *p == property)
                    .then_some(name)
            })
            .expect("the minimum must have a compiled definition");
        let maximum = reasoner
            .compiled
            .definitions
            .iter()
            .find_map(|(&name, definition)| {
                matches!(definition, Definition::DataAtMost(1, p, _) if *p == property)
                    .then_some(name)
            })
            .expect("the maximum must have a compiled definition");
        reasoner.seed_nominals();
        let node = reasoner
            .tableau
            .abox
            .node_for_individual(individual)
            .unwrap();
        for (concept, axiom) in [(minimum, minimum_axiom), (maximum, maximum_axiom)] {
            reasoner.assert_and_propagate_ground(
                GroundAtom::Concept {
                    c: concept,
                    polarity: Polarity::Pos,
                    n: node,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom },
            );
        }
        assert!(
            reasoner
                .tableau
                .index
                .concept_proof(node, minimum, Polarity::Pos)
                .is_some()
        );
        assert!(
            reasoner
                .tableau
                .index
                .concept_proof(node, maximum, Polarity::Pos)
                .is_some()
        );
        reasoner
    }

    fn exact_joint_model_reasoner() -> AlchReasoner {
        let mut ontology = Ontology::new();
        let required = ontology.interner_mut().intern_concept("Required");
        let property = ontology.interner_mut().intern_data_property("p");
        let individual = ontology.interner_mut().intern_individual("a");
        let minimum_axiom = ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(required),
            Concept::data_at_least(1, property, DataRange::Datatype(Datatype::Integer)),
        ]));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(required), individual));

        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        let minimum = reasoner
            .compiled
            .definitions
            .iter()
            .find_map(|(&name, definition)| {
                matches!(definition, Definition::DataAtLeast(1, p, _) if *p == property)
                    .then_some(name)
            })
            .expect("the minimum must have a compiled definition");
        reasoner.seed_nominals();
        let node = reasoner
            .tableau
            .abox
            .node_for_individual(individual)
            .unwrap();
        reasoner.assert_and_propagate_ground(
            GroundAtom::Concept {
                c: minimum,
                polarity: Polarity::Pos,
                n: node,
            },
            DependencySet::empty(),
            Justification::Asserted {
                axiom: minimum_axiom,
            },
        );
        reasoner
    }

    fn forced_joint_value_reasoner() -> (AlchReasoner, NodeId, DataPropertyName) {
        let mut ontology = Ontology::new();
        let required = ontology.interner_mut().intern_concept("Required");
        let property = ontology.interner_mut().intern_data_property("p");
        let asserted = ontology.interner_mut().intern_data_property("q");
        let functional = ontology.interner_mut().intern_data_property("functional");
        let observed = ontology.interner_mut().intern_data_property("observed");
        let individual = ontology.interner_mut().intern_individual("a");
        ontology.add_axiom(Axiom::SubDataPropertyOf(property, functional));
        ontology.add_axiom(Axiom::SubDataPropertyOf(property, observed));
        ontology.add_axiom(Axiom::SubDataPropertyOf(asserted, functional));
        ontology.add_axiom(Axiom::FunctionalDataProperty(functional));
        let minimum_axiom = ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(required),
            Concept::data_exists(property, DataRange::Datatype(Datatype::Integer)),
        ]));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(required), individual));
        let value_axiom = ontology.add_axiom(Axiom::DataPropertyAssertion(
            asserted,
            individual,
            Literal::int_literal("7"),
        ));

        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        let minimum = reasoner
            .compiled
            .definitions
            .iter()
            .find_map(|(&name, definition)| {
                matches!(definition, Definition::DataExists(p, _) if *p == property).then_some(name)
            })
            .expect("the existential must have a compiled definition");
        reasoner.seed_nominals();
        let node = reasoner
            .tableau
            .abox
            .node_for_individual(individual)
            .unwrap();
        reasoner.assert_and_propagate_ground(
            GroundAtom::Concept {
                c: minimum,
                polarity: Polarity::Pos,
                n: node,
            },
            DependencySet::empty(),
            Justification::Asserted {
                axiom: minimum_axiom,
            },
        );
        let value = reasoner
            .tableau
            .interner
            .intern_data_value(&Literal::int_literal("7"));
        reasoner.assert_and_propagate_ground(
            GroundAtom::DataProperty {
                p: asserted,
                from: node,
                to: value,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: value_axiom },
        );
        assert_eq!(
            reasoner
                .tableau
                .index
                .data_values_for(node, functional)
                .count(),
            1
        );
        assert_eq!(
            reasoner
                .tableau
                .index
                .data_values_for(node, property)
                .count(),
            0
        );
        (reasoner, node, property)
    }

    #[test]
    fn cancelled_joint_conflict_is_not_published_and_same_reasoner_retries() {
        let mut reasoner = exact_joint_conflict_reasoner();
        let proof_checkpoint = reasoner.tableau.proof.checkpoint();
        let clash_checkpoint = reasoner.tableau.clashes.len();
        let mut cancelled_after_refutation = false;

        for cut in 0..512 {
            let conflicts_before = reasoner.search_profile.joint_data_conflicts;
            let rollbacks_before = reasoner.search_profile.clash_publication_rollbacks;
            reasoner.active_cancel_token = Some(crate::CancellationToken::after_checks(cut));
            reasoner.bulk_rule_cancelled = false;

            assert!(
                reasoner.run_joint_integer_pass(IntegerPass::RefuteOnly),
                "cut {cut} returned no work: {:#?}",
                reasoner.search_profile
            );
            assert!(reasoner.bulk_rule_cancelled);
            assert_eq!(reasoner.tableau.proof.len(), proof_checkpoint);
            assert_eq!(reasoner.tableau.clashes.len(), clash_checkpoint);
            assert!(!reasoner.tableau.is_inconsistent());
            if reasoner.search_profile.joint_data_conflicts > conflicts_before
                && reasoner.search_profile.clash_publication_rollbacks > rollbacks_before
            {
                cancelled_after_refutation = true;
                break;
            }
        }
        assert!(
            cancelled_after_refutation,
            "fault injection must reach the post-publication rollback boundary"
        );

        reasoner.active_cancel_token = None;
        reasoner.bulk_rule_cancelled = false;
        let conflicts_before = reasoner.search_profile.joint_data_conflicts;
        assert!(reasoner.run_joint_integer_pass(IntegerPass::RefuteOnly));
        assert!(!reasoner.bulk_rule_cancelled);
        assert!(reasoner.tableau.is_inconsistent());
        assert_eq!(
            reasoner.search_profile.joint_data_conflicts,
            conflicts_before + 1
        );
        let clash = reasoner.tableau.clashes.last().copied().unwrap();
        assert!(matches!(
            reasoner
                .tableau
                .proof
                .get(clash)
                .map(|node| &node.justification),
            Some(Justification::JointDataConstraints {
                model_choice: false,
                ..
            })
        ));
    }

    #[test]
    fn joint_conflict_publication_reserves_its_proof_slot() {
        let mut reasoner = exact_joint_conflict_reasoner();
        let trail_checkpoint = reasoner.tableau.trail.len();
        let proof_checkpoint = reasoner.tableau.proof.checkpoint();
        let clash_checkpoint = reasoner.tableau.clashes.len();
        let defaults = ReasoningLimits::default();
        let limits = |proofs| {
            ReasoningLimits::new(
                defaults.max_tableau_nodes(),
                defaults.max_saturation_iterations(),
                proofs,
                defaults.max_open_branches(),
                defaults.max_retained_firings(),
                defaults.max_forall_tokens(),
            )
        };
        reasoner.set_reasoning_limits(limits(proof_checkpoint));

        assert!(!reasoner.run_joint_integer_pass(IntegerPass::RefuteOnly));
        assert!(!reasoner.bulk_rule_cancelled);
        assert_eq!(reasoner.tableau.trail.len(), trail_checkpoint);
        assert_eq!(reasoner.tableau.proof.checkpoint(), proof_checkpoint);
        assert_eq!(reasoner.tableau.clashes.len(), clash_checkpoint);
        assert_eq!(
            reasoner.last_resource_halt,
            Some(ResourceLimitKind::ProofNodes)
        );
        assert_eq!(reasoner.search_profile.joint_data_publication_attempts, 1);
        assert_eq!(reasoner.search_profile.joint_data_publications, 0);

        reasoner.last_resource_halt = None;
        reasoner.set_reasoning_limits(limits(proof_checkpoint.saturating_add(1)));
        assert!(reasoner.run_joint_integer_pass(IntegerPass::RefuteOnly));
        assert!(reasoner.tableau.is_inconsistent());
        assert_eq!(reasoner.tableau.proof.checkpoint(), proof_checkpoint + 1);
        assert_eq!(reasoner.tableau.clashes.len(), clash_checkpoint + 1);
        assert_eq!(reasoner.search_profile.joint_data_publication_attempts, 2);
        assert_eq!(reasoner.search_profile.joint_data_publications, 1);
    }

    #[test]
    fn cancelled_joint_model_does_not_publish_a_branch_and_same_reasoner_retries() {
        let mut reasoner = exact_joint_model_reasoner();
        let proof_checkpoint = reasoner.tableau.proof.checkpoint();
        let literal_checkpoint = reasoner.tableau.interner.literal_count();
        let trail_checkpoint = reasoner.tableau.trail.len();
        let branch_checkpoint = reasoner.branches.len();
        let mut cancelled_before_branch_publication = false;

        for cut in 0..2_048 {
            let models_before = reasoner.search_profile.symbolic_data_models;
            let attempts_before = reasoner.search_profile.joint_data_publication_attempts;
            let publications_before = reasoner.search_profile.joint_data_publications;
            reasoner.active_cancel_token = Some(crate::CancellationToken::after_checks(cut));
            reasoner.bulk_rule_cancelled = false;

            assert!(
                reasoner.run_joint_integer_pass(IntegerPass::Complete),
                "cut {cut} returned no work: {:#?}",
                reasoner.search_profile
            );
            assert!(reasoner.bulk_rule_cancelled);
            assert_eq!(reasoner.tableau.proof.len(), proof_checkpoint);
            assert_eq!(
                reasoner.tableau.interner.literal_count(),
                literal_checkpoint
            );
            assert_eq!(reasoner.tableau.trail.len(), trail_checkpoint);
            assert_eq!(reasoner.branches.len(), branch_checkpoint);
            assert!(!reasoner.tableau.had_datatype_choice);
            assert!(!reasoner.tableau.is_inconsistent());
            assert_eq!(
                reasoner.search_profile.joint_data_publications,
                publications_before
            );
            if reasoner.search_profile.joint_data_publication_attempts > attempts_before
                && reasoner
                    .search_profile
                    .symbolic_data_models
                    .saturating_sub(models_before)
                    >= INTEGER_WITNESS_CANDIDATES as u64
            {
                cancelled_before_branch_publication = true;
                break;
            }
        }
        assert!(
            cancelled_before_branch_publication,
            "fault injection must reach the boundary after witness enumeration"
        );

        reasoner.active_cancel_token = None;
        reasoner.bulk_rule_cancelled = false;
        let models_before = reasoner.search_profile.symbolic_data_models;
        let publications_before = reasoner.search_profile.joint_data_publications;
        assert!(reasoner.run_joint_integer_pass(IntegerPass::Complete));
        assert!(!reasoner.bulk_rule_cancelled);
        assert!(reasoner.tableau.had_datatype_choice);
        assert_eq!(reasoner.branches.len(), branch_checkpoint + 1);
        assert_eq!(
            reasoner.search_profile.joint_data_publications,
            publications_before + 1
        );
        assert!(
            reasoner
                .branches
                .last()
                .and_then(|branch| branch.data_witness.as_ref())
                .is_some()
        );
        assert_eq!(
            reasoner
                .search_profile
                .symbolic_data_models
                .saturating_sub(models_before),
            INTEGER_WITNESS_CANDIDATES as u64
        );
    }

    #[test]
    fn cancelled_forced_joint_value_is_not_published_and_same_reasoner_retries() {
        let (mut reasoner, node, property) = forced_joint_value_reasoner();
        let proof_checkpoint = reasoner.tableau.proof.checkpoint();
        let literal_checkpoint = reasoner.tableau.interner.literal_count();
        let trail_checkpoint = reasoner.tableau.trail.len();
        let branch_checkpoint = reasoner.branches.len();
        let agenda_checkpoint = reasoner.tableau.work_queue.len();
        let retained_agenda_checkpoint = reasoner.retained_agenda_records;
        let mut cancelled_after_value_publication = false;

        for cut in 0..1_024 {
            let attempts_before = reasoner.search_profile.joint_data_publication_attempts;
            let publications_before = reasoner.search_profile.joint_data_publications;
            let rollbacks_before = reasoner
                .search_profile
                .joint_data_value_publication_rollbacks;
            reasoner.active_cancel_token = Some(crate::CancellationToken::after_checks(cut));
            reasoner.bulk_rule_cancelled = false;

            assert!(reasoner.run_joint_integer_pass(IntegerPass::Complete));
            assert!(reasoner.bulk_rule_cancelled);
            assert_eq!(reasoner.tableau.proof.len(), proof_checkpoint);
            assert_eq!(
                reasoner.tableau.interner.literal_count(),
                literal_checkpoint
            );
            assert_eq!(reasoner.tableau.trail.len(), trail_checkpoint);
            assert_eq!(reasoner.branches.len(), branch_checkpoint);
            assert_eq!(reasoner.tableau.work_queue.len(), agenda_checkpoint);
            assert_eq!(reasoner.retained_agenda_records, retained_agenda_checkpoint);
            assert_eq!(
                reasoner
                    .tableau
                    .index
                    .data_values_for(node, property)
                    .count(),
                0
            );
            assert_eq!(
                reasoner.search_profile.joint_data_publications,
                publications_before
            );
            if reasoner.search_profile.joint_data_publication_attempts > attempts_before
                && reasoner
                    .search_profile
                    .joint_data_value_publication_rollbacks
                    > rollbacks_before
            {
                cancelled_after_value_publication = true;
                break;
            }
        }
        assert!(
            cancelled_after_value_publication,
            "fault injection must reach the post-publication rollback boundary"
        );

        reasoner.active_cancel_token = None;
        reasoner.bulk_rule_cancelled = false;
        let publications_before = reasoner.search_profile.joint_data_publications;
        let rollbacks_before = reasoner
            .search_profile
            .joint_data_value_publication_rollbacks;
        assert!(reasoner.run_joint_integer_pass(IntegerPass::Complete));
        assert!(!reasoner.bulk_rule_cancelled);
        assert_eq!(reasoner.branches.len(), branch_checkpoint);
        assert!(!reasoner.tableau.had_datatype_choice);
        assert_eq!(
            reasoner
                .tableau
                .index
                .data_values_for(node, property)
                .count(),
            1
        );
        assert_eq!(
            reasoner.search_profile.joint_data_publications,
            publications_before + 1
        );
        assert_eq!(
            reasoner
                .search_profile
                .joint_data_value_publication_rollbacks,
            rollbacks_before
        );
    }

    #[test]
    fn resource_halt_during_forced_joint_value_publication_rolls_back_and_retries() {
        let (mut reasoner, node, property) = forced_joint_value_reasoner();
        let proof_checkpoint = reasoner.tableau.proof.checkpoint();
        let literal_checkpoint = reasoner.tableau.interner.literal_count();
        let trail_checkpoint = reasoner.tableau.trail.len();
        let branch_checkpoint = reasoner.branches.len();
        let agenda_checkpoint = reasoner.tableau.work_queue.len();
        let retained_agenda_checkpoint = reasoner.retained_agenda_records;
        let defaults = ReasoningLimits::default();
        let limits = |proofs| {
            ReasoningLimits::new(
                defaults.max_tableau_nodes(),
                defaults.max_saturation_iterations(),
                proofs,
                defaults.max_open_branches(),
                defaults.max_retained_firings(),
                defaults.max_forall_tokens(),
            )
        };
        reasoner.set_reasoning_limits(limits(proof_checkpoint.saturating_add(1)));

        assert!(!reasoner.run_joint_integer_pass(IntegerPass::Complete));
        assert!(!reasoner.bulk_rule_cancelled);
        assert_eq!(
            reasoner.last_resource_halt,
            Some(ResourceLimitKind::ProofNodes)
        );
        assert_eq!(reasoner.tableau.proof.checkpoint(), proof_checkpoint);
        assert_eq!(
            reasoner.tableau.interner.literal_count(),
            literal_checkpoint
        );
        assert_eq!(reasoner.tableau.trail.len(), trail_checkpoint);
        assert_eq!(reasoner.branches.len(), branch_checkpoint);
        assert_eq!(reasoner.tableau.work_queue.len(), agenda_checkpoint);
        assert_eq!(reasoner.retained_agenda_records, retained_agenda_checkpoint);
        assert_eq!(
            reasoner
                .tableau
                .index
                .data_values_for(node, property)
                .count(),
            0
        );
        assert_eq!(
            reasoner
                .search_profile
                .joint_data_value_publication_rollbacks,
            1
        );
        assert_eq!(reasoner.search_profile.joint_data_publications, 0);

        reasoner.last_resource_halt = None;
        reasoner.set_reasoning_limits(limits(proof_checkpoint.saturating_add(2)));
        assert!(reasoner.run_joint_integer_pass(IntegerPass::Complete));
        assert!(!reasoner.bulk_rule_cancelled);
        assert_eq!(
            reasoner
                .tableau
                .index
                .data_values_for(node, property)
                .count(),
            1
        );
        assert_eq!(reasoner.tableau.proof.checkpoint(), proof_checkpoint + 2);
        assert_eq!(
            reasoner
                .search_profile
                .joint_data_value_publication_rollbacks,
            1
        );
        assert_eq!(reasoner.search_profile.joint_data_publications, 1);
    }

    #[test]
    fn forced_joint_value_does_not_charge_immutable_agenda_prefix_as_rollback_work() {
        let (mut reasoner, node, property) = forced_joint_value_reasoner();
        for _ in 0..256 {
            reasoner.tableau.work_queue.push_back(Firing::Clause {
                clause_id: NI_CLAUSE_SENTINEL,
                substitution: Substitution::EMPTY,
                premises: SmallVec::new(),
            });
        }
        reasoner.reconcile_agenda_accounting();
        let retained = reasoner.retained_search_item_count();
        // The forced value and its property-inclusion consequence need only
        // constant headroom. This deliberately cannot cover the former
        // 256-firing agenda clone charged as rollback work.
        let publication_headroom = 16usize;
        let defaults = ReasoningLimits::default();
        reasoner.set_reasoning_limits(ReasoningLimits::new(
            defaults.max_tableau_nodes(),
            defaults.max_saturation_iterations(),
            defaults.max_proof_nodes(),
            defaults.max_open_branches(),
            retained.saturating_add(publication_headroom),
            defaults.max_forall_tokens(),
        ));

        assert!(reasoner.run_joint_integer_pass(IntegerPass::Complete));

        assert_eq!(reasoner.last_resource_halt, None);
        assert_eq!(
            reasoner
                .tableau
                .index
                .data_values_for(node, property)
                .count(),
            1
        );
        assert!(reasoner.tableau.work_queue.len() >= 256);
        assert!(reasoner.tableau.work_queue.iter().take(256).all(|firing| {
            matches!(
                firing,
                Firing::Clause {
                    clause_id: NI_CLAUSE_SENTINEL,
                    ..
                }
            )
        }));
        assert_eq!(
            reasoner.retained_agenda_firings,
            reasoner.tableau.work_queue.len()
        );
        assert_eq!(
            reasoner.retained_agenda_records,
            AlchReasoner::exact_agenda_retained_record_count(&reasoner.tableau.work_queue)
        );
        assert!(
            reasoner.retained_search_item_count() <= retained.saturating_add(publication_headroom)
        );
        assert_eq!(reasoner.retained_rule_scratch_records, 0);
    }

    #[test]
    fn cancelled_symbolic_solve_is_terminal_and_same_network_is_retryable() {
        let mut reasoner = AlchReasoner::new(Ontology::new()).unwrap();
        let mut network = SymbolicDataNetwork::new();
        let variable = network.add_variable(
            DataRange::Datatype(Datatype::Integer),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        reasoner.active_cancel_token = Some(crate::CancellationToken::after_checks(0));

        assert!(matches!(
            reasoner.solve_symbolic_data(&mut network, variable),
            SymbolicDataOutcome::Unknown(SymbolicDataUnknown::Integer(
                JointNumericUnknown::Cancelled
            ))
        ));
        assert!(reasoner.bulk_rule_cancelled);
        assert_eq!(
            reasoner.run_to_saturation(None),
            Err(crate::cancel::Cancelled)
        );

        reasoner.active_cancel_token = None;
        reasoner.bulk_rule_cancelled = false;
        assert!(matches!(
            reasoner.solve_symbolic_data(&mut network, variable),
            SymbolicDataOutcome::Satisfiable(_)
        ));
        assert!(!reasoner.bulk_rule_cancelled);
    }

    #[test]
    fn cancelled_symbolic_batch_discards_partial_enumeration() {
        let mut reasoner = AlchReasoner::new(Ontology::new()).unwrap();
        let mut network = SymbolicDataNetwork::new();
        let variable = network.add_variable(
            DataRange::one_of([
                Literal::int_literal("0"),
                Literal::int_literal("1"),
                Literal::int_literal("2"),
            ]),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        let baseline = match network
            .clone()
            .solve(&reasoner.compiled.registry, JointNumericLimits::default())
        {
            SymbolicDataOutcome::Satisfiable(model) => model.value(variable).cloned().unwrap(),
            outcome => panic!("expected a finite baseline model, got {outcome:?}"),
        };
        // A one-variable finite solve reaches six cooperative checkpoints.
        // Permit exactly the first model, then cancel the continuation.
        reasoner.active_cancel_token = Some(crate::CancellationToken::after_checks(6));

        assert_eq!(
            reasoner.symbolic_integer_witness_batch(
                &mut network,
                variable,
                Some(SYMBOLIC_WITNESS_SOURCE_REASON),
            ),
            None
        );
        assert!(reasoner.bulk_rule_cancelled);
        assert_eq!(reasoner.search_profile.symbolic_data_models, 1);
        assert_eq!(reasoner.search_profile.symbolic_data_unknowns, 1);

        reasoner.active_cancel_token = None;
        reasoner.bulk_rule_cancelled = false;
        let retry = reasoner
            .symbolic_integer_witness_batch(
                &mut network,
                variable,
                Some(SYMBOLIC_WITNESS_SOURCE_REASON),
            )
            .expect("the unmodified network remains enumerable");
        assert_eq!(retry.len(), 3);
        assert_eq!(retry.first(), Some(&baseline));
    }

    #[test]
    fn cancelled_alternative_search_returns_no_publishable_branch() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        let node = reasoner.tableau.create_blockable_node();
        let range = DataRange::one_of([Literal::int_literal("0"), Literal::int_literal("1")]);
        let problem = Problem {
            slots: vec![Slot {
                property,
                supers: BTreeSet::from([property]),
                range: range.clone(),
                emit: true,
                requirement: None,
            }],
            ..Problem::default()
        };
        let mut network = SymbolicDataNetwork::new();
        let variable = network.add_variable(range, Some(SYMBOLIC_WITNESS_SOURCE_REASON));
        reasoner.active_cancel_token = Some(crate::CancellationToken::after_checks(0));

        assert!(
            reasoner
                .integer_witness_alternatives(
                    node,
                    &problem,
                    0,
                    Literal::int_literal("0"),
                    network,
                    variable,
                )
                .is_none()
        );
        assert!(reasoner.bulk_rule_cancelled);
        assert!(reasoner.branches.is_empty());
    }

    #[test]
    fn preparation_budget_polls_at_the_bounded_charge_stride() {
        let token = crate::CancellationToken::after_checks(1);
        let mut preparation = PreparationBudget::new(Some(token));

        assert!(preparation.checkpoint());
        for _ in 0..PREPARATION_CANCELLATION_POLL_CHARGES {
            assert!(preparation.charge());
        }
        assert!(!preparation.charge());
        assert!(preparation.cancelled);
    }

    #[test]
    fn cancelled_negative_guard_preparation_is_atomic_and_retryable() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let individual = ontology.interner_mut().intern_individual("a");
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
            property,
            individual,
            Literal::int_literal("0"),
        ));
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        reasoner.seed_nominals();
        let node = reasoner
            .tableau
            .abox
            .node_for_individual(individual)
            .unwrap();
        let source = reasoner.tableau.proof.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                c: ConceptName::from_raw(0),
                polarity: Polarity::Pos,
                n: node,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(1),
            },
            deps: DependencySet::empty(),
            depth: reasoner.tableau.depth,
        });
        let proof_checkpoint = reasoner.tableau.proof.len();
        let mut network = SymbolicDataNetwork::new();
        let variable = network.add_variable(
            DataRange::Datatype(Datatype::NonNegativeInteger),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        let bindings = vec![SymbolicDataBinding { property, variable }];
        // The initial preparation checkpoint succeeds; the singleton-domain
        // validation then observes cancellation before any guard is published.
        reasoner.active_cancel_token = Some(crate::CancellationToken::after_checks(1));

        assert!(
            reasoner
                .seed_static_negative_data_guards(node, &bindings, &mut network, source)
                .is_none()
        );
        assert!(reasoner.bulk_rule_cancelled);
        assert_eq!(reasoner.tableau.proof.len(), proof_checkpoint);

        reasoner.active_cancel_token = None;
        reasoner.bulk_rule_cancelled = false;
        let (reasons, guards, _) = reasoner
            .seed_static_negative_data_guards(node, &bindings, &mut network, source)
            .expect("the same network remains usable after cancellation");
        assert_eq!(reasons.len(), 2);
        assert_eq!(guards.len(), 1);
        assert_eq!(reasoner.tableau.proof.len(), proof_checkpoint + 1);
    }

    #[test]
    fn symbolic_network_keeps_a_binding_for_every_problem_slot() {
        let mut ontology = Ontology::new();
        let first = ontology.interner_mut().intern_data_property("first");
        let second = ontology.interner_mut().intern_data_property("second");
        let reasoner = AlchReasoner::new(ontology).unwrap();
        let range = DataRange::one_of([Literal::int_literal("0"), Literal::int_literal("1")]);
        let problem = Problem {
            slots: vec![
                Slot {
                    property: first,
                    supers: BTreeSet::from([first]),
                    range: range.clone(),
                    emit: true,
                    requirement: None,
                },
                Slot {
                    property: second,
                    supers: BTreeSet::from([second]),
                    range,
                    emit: false,
                    requirement: None,
                },
            ],
            ..Problem::default()
        };

        let SymbolicNetworkSeed {
            network: _network,
            variables,
            bindings,
            maxima,
        } = reasoner
            .symbolic_network_for_problem(&problem, &mut PreparationBudget::new(None))
            .unwrap();
        assert_eq!(bindings.len(), 2);
        assert_eq!(bindings[0].property, first);
        assert_eq!(bindings[0].variable, variables[0]);
        assert_eq!(bindings[1].property, second);
        assert_eq!(bindings[1].variable, variables[1]);
        assert!(maxima.is_empty());
    }

    #[test]
    fn symbolic_network_retains_initial_qualified_maxima() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let reasoner = AlchReasoner::new(ontology).unwrap();
        let range = DataRange::Datatype(Datatype::Integer);
        let problem = Problem {
            slots: vec![
                Slot {
                    property,
                    supers: BTreeSet::from([property]),
                    range: range.clone(),
                    emit: true,
                    requirement: None,
                },
                Slot {
                    property,
                    supers: BTreeSet::from([property]),
                    range: range.clone(),
                    emit: false,
                    requirement: None,
                },
            ],
            maxima: vec![MaximumSpec {
                property,
                variables: vec![0, 1],
                range,
                bound: 1,
                proof: ProofNodeId::null(),
            }],
            ..Problem::default()
        };

        let SymbolicNetworkSeed {
            network: _network,
            variables,
            bindings: _bindings,
            maxima,
        } = reasoner
            .symbolic_network_for_problem(&problem, &mut PreparationBudget::new(None))
            .unwrap();

        assert_eq!(maxima.len(), 1);
        assert_eq!(maxima[0].property, property);
        assert_eq!(maxima[0].variables, variables);
        assert_eq!(maxima[0].bound, 1);
    }

    #[test]
    fn late_fixed_value_refreshes_an_initial_qualified_maximum() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        let node = reasoner.tableau.create_blockable_node();
        let proof = reasoner.tableau.proof.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                c: ConceptName::from_raw(0),
                polarity: Polarity::Pos,
                n: node,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
            deps: DependencySet::empty(),
            depth: reasoner.tableau.depth,
        });
        let integer = DataRange::Datatype(Datatype::Integer);
        let mut network = SymbolicDataNetwork::new();
        let initial = network.add_variable(
            DataRange::Intersection(vec![
                integer.clone(),
                DataRange::OneOf(vec![Literal::int_literal("1")]),
            ]),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        network
            .add_maximum(
                vec![initial],
                integer.clone(),
                1,
                Some(SYMBOLIC_WITNESS_SOURCE_REASON),
            )
            .unwrap();
        let mut state = DataWitnessBranch {
            node,
            property,
            network_id: SymbolicNetworkId::from_raw(0),
            attempted: Vec::new(),
            network,
            bindings: vec![SymbolicDataBinding {
                property,
                variable: initial,
            }],
            variable: initial,
            source_proof: Some(proof),
            reason_proofs: vec![proof],
            guards: Vec::new(),
            maxima: vec![DataWitnessMaximum {
                property,
                variables: vec![initial],
                range: integer,
                bound: 1,
                proof,
            }],
            fixed_values: Vec::new(),
            relations: Vec::new(),
            source_axioms: BTreeSet::new(),
            rejected: Vec::new(),
        };

        let late = state
            .record_fixed_value(property, Literal::int_literal("0"), proof)
            .unwrap();
        let supers = BTreeSet::from([property]);
        let binding_supers = vec![(initial, supers.clone()), (late, supers)];
        state.refresh_maxima(&binding_supers);

        assert_eq!(state.maxima[0].variables, vec![initial, late]);
        assert!(matches!(
            state
                .network
                .solve(&reasoner.compiled.registry, JointNumericLimits::default()),
            SymbolicDataOutcome::Unsatisfiable(_)
        ));
    }

    #[test]
    fn late_nonnumeric_value_joins_the_retained_maximum() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        let node = reasoner.tableau.create_blockable_node();
        let proof = reasoner.tableau.proof.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                c: ConceptName::from_raw(0),
                polarity: Polarity::Pos,
                n: node,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
            deps: DependencySet::empty(),
            depth: reasoner.tableau.depth,
        });
        let integer = DataRange::Datatype(Datatype::Integer);
        let literal = DataRange::Datatype(Datatype::RdfsLiteral);
        let mut network = SymbolicDataNetwork::new();
        let initial = network.add_variable(
            DataRange::Intersection(vec![
                integer,
                DataRange::OneOf(vec![Literal::int_literal("1")]),
            ]),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        network
            .add_maximum(
                vec![initial],
                literal.clone(),
                1,
                Some(SYMBOLIC_WITNESS_SOURCE_REASON),
            )
            .unwrap();
        let mut state = DataWitnessBranch {
            node,
            property,
            network_id: SymbolicNetworkId::from_raw(0),
            attempted: Vec::new(),
            network,
            bindings: vec![SymbolicDataBinding {
                property,
                variable: initial,
            }],
            variable: initial,
            source_proof: Some(proof),
            reason_proofs: vec![proof],
            guards: Vec::new(),
            maxima: vec![DataWitnessMaximum {
                property,
                variables: vec![initial],
                range: literal,
                bound: 1,
                proof,
            }],
            fixed_values: Vec::new(),
            relations: Vec::new(),
            source_axioms: BTreeSet::new(),
            rejected: Vec::new(),
        };
        let late = state
            .record_fixed_value(property, Literal::string_literal("foreign"), proof)
            .unwrap();
        let supers = BTreeSet::from([property]);
        state.refresh_maxima(&[(initial, supers.clone()), (late, supers)]);

        assert_eq!(state.fixed_values.len(), 1);
        assert_eq!(state.maxima[0].variables, vec![initial, late]);
        assert_eq!(state.maxima[0].bound, 1);
        assert!(matches!(
            state
                .network
                .solve(&reasoner.compiled.registry, JointNumericLimits::default()),
            SymbolicDataOutcome::Unsatisfiable(_)
        ));
    }

    #[test]
    fn late_value_outside_maximum_range_does_not_consume_capacity() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        let node = reasoner.tableau.create_blockable_node();
        let proof = reasoner.tableau.proof.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                c: ConceptName::from_raw(0),
                polarity: Polarity::Pos,
                n: node,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
            deps: DependencySet::empty(),
            depth: reasoner.tableau.depth,
        });
        let integer = DataRange::Datatype(Datatype::Integer);
        let strings = DataRange::Datatype(Datatype::String);
        let mut network = SymbolicDataNetwork::new();
        let initial = network.add_variable(
            DataRange::Intersection(vec![
                integer,
                DataRange::OneOf(vec![Literal::int_literal("1")]),
            ]),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        network
            .add_maximum(
                vec![initial],
                strings.clone(),
                1,
                Some(SYMBOLIC_WITNESS_SOURCE_REASON),
            )
            .unwrap();
        let mut state = DataWitnessBranch {
            node,
            property,
            network_id: SymbolicNetworkId::from_raw(0),
            attempted: Vec::new(),
            network,
            bindings: vec![SymbolicDataBinding {
                property,
                variable: initial,
            }],
            variable: initial,
            source_proof: Some(proof),
            reason_proofs: vec![proof],
            guards: Vec::new(),
            maxima: vec![DataWitnessMaximum {
                property,
                variables: vec![initial],
                range: strings,
                bound: 1,
                proof,
            }],
            fixed_values: Vec::new(),
            relations: Vec::new(),
            source_axioms: BTreeSet::new(),
            rejected: Vec::new(),
        };
        let late = state
            .record_fixed_value(property, Literal::typed("true", Datatype::Boolean), proof)
            .unwrap();
        let supers = BTreeSet::from([property]);
        state.refresh_maxima(&[(initial, supers.clone()), (late, supers)]);

        assert_eq!(state.fixed_values.len(), 1);
        assert_eq!(state.maxima[0].bound, 1);
        assert!(matches!(
            state
                .network
                .solve(&reasoner.compiled.registry, JointNumericLimits::default()),
            SymbolicDataOutcome::Satisfiable(_)
        ));
    }

    #[test]
    fn static_negative_assertion_preconstrains_a_named_integer_witness() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let individual = ontology.interner_mut().intern_individual("a");
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
            property,
            individual,
            Literal::int_literal("0"),
        ));
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        reasoner.seed_nominals();
        let node = reasoner
            .tableau
            .abox
            .node_for_individual(individual)
            .unwrap();
        let source = reasoner.tableau.proof.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                c: ConceptName::from_raw(0),
                polarity: Polarity::Pos,
                n: node,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(1),
            },
            deps: DependencySet::empty(),
            depth: reasoner.tableau.depth,
        });
        let mut network = SymbolicDataNetwork::new();
        let variable = network.add_variable(
            DataRange::Datatype(Datatype::NonNegativeInteger),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        let bindings = vec![SymbolicDataBinding { property, variable }];

        let (reasons, guards, axioms) = reasoner
            .seed_static_negative_data_guards(node, &bindings, &mut network, source)
            .unwrap();

        assert_eq!(reasons.len(), 2);
        assert_eq!(guards.len(), 1);
        assert_eq!(axioms, BTreeSet::from([AxiomId::from_raw(0)]));
        assert!(matches!(
            reasoner.tableau.proof.get(guards[0].proof).unwrap().conclusion,
            ProofConclusion::SymbolicDataConstraint { value: Some(ref value), .. }
                if value == &Literal::int_literal("0")
        ));
        let SymbolicDataOutcome::Satisfiable(model) =
            network.solve(&reasoner.compiled.registry, JointNumericLimits::default())
        else {
            panic!("excluding zero leaves a nonnegative integer model");
        };
        assert_ne!(model.value(variable), Some(&Literal::int_literal("0")));
    }

    #[test]
    fn negative_assertion_is_retained_on_the_live_symbolic_witness() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let individual = ontology.interner_mut().intern_individual("a");
        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::DataSomeValuesFrom(
                property,
                DataRange::Datatype(Datatype::NonNegativeInteger),
            ),
            individual,
        ));
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
            property,
            individual,
            Literal::int_literal("0"),
        ));
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        assert_eq!(reasoner.check_consistency(), Consistency::Consistent);

        let state = reasoner
            .branches
            .last()
            .and_then(|branch| branch.data_witness.as_ref())
            .expect("the unbounded data requirement opens a symbolic witness");
        assert_eq!(state.guards.len(), 1);
        assert!(matches!(
            reasoner.tableau.proof.get(state.guards[0].proof).unwrap().conclusion,
            ProofConclusion::SymbolicDataConstraint { value: Some(ref value), .. }
                if value == &Literal::int_literal("0")
        ));
        let node = reasoner
            .tableau
            .abox
            .node_for_individual(individual)
            .unwrap();
        let values: Vec<_> = reasoner
            .tableau
            .index
            .data_values_for(node, property)
            .map(|(value, _)| reasoner.tableau.interner.resolve_literal(*value).cloned())
            .collect();
        assert!(!values.is_empty());
        assert!(
            values
                .iter()
                .all(|value| value.as_ref() != Some(&Literal::int_literal("0")))
        );
    }

    #[test]
    fn static_negative_assertion_refutes_a_singleton_integer_domain() {
        let mut ontology = Ontology::new();
        let property = ontology.interner_mut().intern_data_property("p");
        let individual = ontology.interner_mut().intern_individual("a");
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
            property,
            individual,
            Literal::int_literal("0"),
        ));
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        reasoner.seed_nominals();
        let node = reasoner
            .tableau
            .abox
            .node_for_individual(individual)
            .unwrap();
        let source = reasoner.tableau.proof.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                c: ConceptName::from_raw(0),
                polarity: Polarity::Pos,
                n: node,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(1),
            },
            deps: DependencySet::empty(),
            depth: reasoner.tableau.depth,
        });
        let mut network = SymbolicDataNetwork::new();
        let variable = network.add_variable(
            DataRange::Intersection(vec![
                DataRange::Datatype(Datatype::Integer),
                DataRange::OneOf(vec![Literal::int_literal("0")]),
            ]),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        let bindings = vec![SymbolicDataBinding { property, variable }];

        let (reasons, guards, axioms) = reasoner
            .seed_static_negative_data_guards(node, &bindings, &mut network, source)
            .unwrap();

        assert_eq!(reasons.len(), 2);
        assert_eq!(guards.len(), 1);
        assert_eq!(axioms, BTreeSet::from([AxiomId::from_raw(0)]));
        assert!(matches!(
            network.solve(&reasoner.compiled.registry, JointNumericLimits::default()),
            SymbolicDataOutcome::Unsatisfiable(_)
        ));
    }

    #[test]
    fn negative_superproperty_assertion_constrains_a_subproperty_witness() {
        let mut ontology = Ontology::new();
        let subproperty = ontology.interner_mut().intern_data_property("q");
        let superproperty = ontology.interner_mut().intern_data_property("p");
        let individual = ontology.interner_mut().intern_individual("a");
        ontology.add_axiom(Axiom::SubDataPropertyOf(subproperty, superproperty));
        ontology.add_axiom(Axiom::NegativeDataPropertyAssertion(
            superproperty,
            individual,
            Literal::int_literal("0"),
        ));
        let mut reasoner = AlchReasoner::new(ontology).unwrap();
        reasoner.seed_nominals();
        let node = reasoner
            .tableau
            .abox
            .node_for_individual(individual)
            .unwrap();
        let source = reasoner.tableau.proof.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                c: ConceptName::from_raw(0),
                polarity: Polarity::Pos,
                n: node,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(2),
            },
            deps: DependencySet::empty(),
            depth: reasoner.tableau.depth,
        });
        let mut network = SymbolicDataNetwork::new();
        let variable = network.add_variable(
            DataRange::Datatype(Datatype::NonNegativeInteger),
            Some(SYMBOLIC_WITNESS_SOURCE_REASON),
        );
        let bindings = vec![SymbolicDataBinding {
            property: subproperty,
            variable,
        }];

        let (_, guards, axioms) = reasoner
            .seed_static_negative_data_guards(node, &bindings, &mut network, source)
            .unwrap();

        assert_eq!(axioms, BTreeSet::from([AxiomId::from_raw(1)]));
        assert_eq!(guards.len(), 1);
        assert_eq!(guards[0].property, superproperty);
        let SymbolicDataOutcome::Satisfiable(model) =
            network.solve(&reasoner.compiled.registry, JointNumericLimits::default())
        else {
            panic!("the superproperty exclusion leaves a nonnegative integer model");
        };
        assert_ne!(model.value(variable), Some(&Literal::int_literal("0")));
    }
}
