//! Branch-local symbolic data constraints.
//!
//! [`SymbolicDataNetwork`] is the small, reusable interface between tableau
//! search and the datatype decision procedures.  It gives each symbolic data
//! variable a stable id, keeps equality/disequality and qualified maximum
//! constraints separate from its domain, and supports cheap checkpoint /
//! rollback while a branch explores alternatives.
//!
//! The network delegates value-space algebra to the certified carrier-neutral
//! joint solver. A satisfiable result is a model of this network only; it
//! is never an entailment certificate for constraints that were not inserted.
//! An unsatisfiable result is a proof about the inserted network.  Unsupported
//! datatypes and exhausted budgets remain [`SymbolicDataOutcome::Unknown`].
//! This distinction is what lets a hypertableau use the component for
//! deterministic witness continuation without turning a bounded search into
//! an unsound refutation.

use super::joint::{
    JointNumericLimits, JointNumericOutcome, JointNumericUnknown, QualifiedNumericMaximum,
    solve_data_constraints_with_maxima_and_cancel,
};
use super::{CheckerError, CheckerRegistry, DataRange, Literal};
use std::collections::{BTreeMap, BTreeSet};

/// Stable id of a symbolic data variable in one network.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct DataVarId(u32);

impl DataVarId {
    /// Construct an id from its zero-based raw index.
    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    /// Return the zero-based raw index.
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

/// Opaque proof/evidence id attached by a caller to a network constraint.
/// The network does not interpret it; conflicts return the ids that were
/// present in the unsatisfiable network so the tableau can map them back to
/// proof nodes or source axioms.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SymbolicReasonId(u32);

impl SymbolicReasonId {
    /// Construct an id from a caller-owned raw value.
    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    /// Return the caller-owned raw value.
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

/// Stable id of one constraint mutation in a network.
///
/// Constraint ids are local to a network clone. They are monotonic across
/// checkpoints, so a rollback never silently reuses an id that a caller may
/// still have recorded in a proof or dirty-component queue.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SymbolicConstraintId(u32);

impl SymbolicConstraintId {
    /// Construct an id from a caller-owned raw value.
    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    /// Return the raw id.
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

/// Identifier for one connected symbolic component.
///
/// The raw value is the smallest live [`DataVarId`] in the component. A
/// component id is therefore deterministic, but it may change when a new
/// equality or maximum joins two components.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SymbolicComponentId(u32);

impl SymbolicComponentId {
    /// Construct an id from a zero-based variable id.
    #[must_use]
    pub const fn from_raw(raw: u32) -> Self {
        Self(raw)
    }

    /// Return the smallest variable id represented by this component.
    #[must_use]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

#[derive(Clone, Debug)]
struct Variable {
    domain: DataRange,
    reasons: Vec<SymbolicReasonId>,
    constraint: SymbolicConstraintId,
}

#[derive(Clone, Debug)]
struct Equality {
    left: DataVarId,
    right: DataVarId,
    reason: Option<SymbolicReasonId>,
}

#[derive(Clone, Debug)]
struct Disequality {
    left: DataVarId,
    right: DataVarId,
    reason: Option<SymbolicReasonId>,
}

#[derive(Clone, Debug)]
struct Maximum {
    variables: Vec<DataVarId>,
    range: DataRange,
    bound: u32,
    reason: Option<SymbolicReasonId>,
}

#[derive(Clone, Debug)]
enum TrailEntry {
    VariableAdded {
        constraint: SymbolicConstraintId,
    },
    DomainChanged {
        constraint: SymbolicConstraintId,
        variable: DataVarId,
        previous: DataRange,
        previous_reasons: Vec<SymbolicReasonId>,
    },
    EqualityAdded {
        constraint: SymbolicConstraintId,
    },
    DisequalityAdded {
        constraint: SymbolicConstraintId,
    },
    MaximumAdded {
        constraint: SymbolicConstraintId,
    },
}

#[derive(Clone, Debug, Default)]
struct ComponentIndex {
    by_variable: Vec<SymbolicComponentId>,
    variables: BTreeMap<SymbolicComponentId, Vec<DataVarId>>,
}

/// A recoverable mutation error. Invalid ids are rejected before any state is
/// changed; callers can therefore safely retry or roll back a failed update.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SymbolicDataError {
    /// A relation referred to an id that is not live in this network.
    InvalidVariable(DataVarId),
    /// A maximum contained an invalid variable id.
    InvalidMaximumVariable(DataVarId),
}

/// A value assigned by a symbolic model.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolicAssignment {
    pub variable: DataVarId,
    pub value: Literal,
}

/// One complete model of the network, in variable-id order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolicDataModel {
    assignments: Vec<SymbolicAssignment>,
    forced: Vec<(DataVarId, bool)>,
    has_choices: bool,
}

impl SymbolicDataModel {
    /// All assignments in stable variable-id order.
    #[must_use]
    pub fn assignments(&self) -> &[SymbolicAssignment] {
        &self.assignments
    }

    /// Look up one assignment without exposing the internal vector layout.
    #[must_use]
    pub fn value(&self, variable: DataVarId) -> Option<&Literal> {
        self.assignments
            .iter()
            .find(|assignment| assignment.variable == variable)
            .map(|assignment| &assignment.value)
    }

    /// Whether the corresponding input domain was a singleton.
    #[must_use]
    pub fn forced(&self, variable: DataVarId) -> bool {
        self.forced
            .iter()
            .find(|(candidate, _)| *candidate == variable)
            .map(|(_, forced)| *forced)
            .unwrap_or(false)
    }

    /// False only when every merged domain is a singleton. A model choice
    /// cannot justify refuting constraints outside this network.
    #[must_use]
    pub fn has_choices(&self) -> bool {
        self.has_choices
    }
}

/// Why a symbolic network could not be decided.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SymbolicDataUnknown {
    /// The exact concrete-domain backend declined an unsupported or over-budget operation.
    Integer(JointNumericUnknown),
    /// The backend returned a model that could not be validated through the
    /// ordinary datatype interface.
    ModelValidation,
    /// A checker error made value comparison undecidable.
    Checker(CheckerError),
}

/// Result of solving the constraints currently present in a network.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SymbolicDataOutcome {
    /// A complete model of this network. Values are choices unless
    /// [`SymbolicDataModel::forced`] says the input domain was a singleton.
    Satisfiable(SymbolicDataModel),
    /// Every assignment in this network violates at least one constraint.
    Unsatisfiable(SymbolicDataConflict),
    /// The certified backend could not decide this network.
    Unknown(SymbolicDataUnknown),
}

/// Conservative conflict evidence. Reasons are deduplicated and sorted for
/// deterministic proof construction. The list is a superset of the minimal
/// unsat core; extracting a smaller core belongs to a later proof-minimisation
/// pass and is never required for soundness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SymbolicDataConflict {
    reasons: Vec<SymbolicReasonId>,
}

impl SymbolicDataConflict {
    /// Reasons attached to active variables and constraints.
    #[must_use]
    pub fn reasons(&self) -> &[SymbolicReasonId] {
        &self.reasons
    }
}

/// Reversible symbolic network for one tableau branch.
#[derive(Clone, Debug, Default)]
pub struct SymbolicDataNetwork {
    variables: Vec<Variable>,
    equalities: Vec<Equality>,
    disequalities: Vec<Disequality>,
    maxima: Vec<Maximum>,
    trail: Vec<TrailEntry>,
    next_constraint: u32,
    active_constraints: Vec<SymbolicConstraintId>,
    component_index: Option<ComponentIndex>,
    dirty_variables: BTreeSet<DataVarId>,
    component_rebuilds: u64,
}

impl SymbolicDataNetwork {
    /// Create an empty network.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of live variables.
    #[must_use]
    pub fn variable_count(&self) -> usize {
        self.variables.len()
    }

    /// Number of active constraint mutations in this network.
    #[must_use]
    pub fn constraint_count(&self) -> usize {
        self.active_constraints.len()
    }

    /// Number of container records retained by this network.
    ///
    /// This is deliberately a structural work count rather than a byte
    /// estimate: callers use it alongside agenda and branch-record counts to
    /// enforce one request-scoped retained-work ceiling. It includes the
    /// reversible trail and optional component index because both own memory
    /// independently of the live constraint vectors.
    #[must_use]
    pub fn retained_record_count(&self) -> usize {
        let variable_records = self
            .variables
            .iter()
            .fold(self.variables.len(), |count, var| {
                count.saturating_add(var.reasons.len())
            });
        let maximum_records = self
            .maxima
            .iter()
            .fold(self.maxima.len(), |count, maximum| {
                count.saturating_add(maximum.variables.len())
            });
        let trail_records = self.trail.iter().fold(self.trail.len(), |count, entry| {
            let nested = match entry {
                TrailEntry::DomainChanged {
                    previous_reasons, ..
                } => previous_reasons.len(),
                TrailEntry::VariableAdded { .. }
                | TrailEntry::EqualityAdded { .. }
                | TrailEntry::DisequalityAdded { .. }
                | TrailEntry::MaximumAdded { .. } => 0,
            };
            count.saturating_add(nested)
        });
        let component_records = self.component_index.as_ref().map_or(0, |index| {
            index.variables.values().fold(
                index
                    .by_variable
                    .len()
                    .saturating_add(index.variables.len()),
                |count, variables| count.saturating_add(variables.len()),
            )
        });

        variable_records
            .saturating_add(self.equalities.len())
            .saturating_add(self.disequalities.len())
            .saturating_add(maximum_records)
            .saturating_add(trail_records)
            .saturating_add(self.active_constraints.len())
            .saturating_add(component_records)
            .saturating_add(self.dirty_variables.len())
    }

    /// Active constraint ids in insertion order.
    #[must_use]
    pub fn constraint_ids(&self) -> &[SymbolicConstraintId] {
        &self.active_constraints
    }

    /// The constraint id of a variable's initial domain.
    #[must_use]
    pub fn variable_constraint(&self, variable: DataVarId) -> Option<SymbolicConstraintId> {
        self.variables
            .get(variable.0 as usize)
            .map(|variable| variable.constraint)
    }

    /// Number of connected symbolic components currently indexed.
    ///
    /// Building the index is lazy and may occur on this read. Use
    /// [`Self::components`] when the component ids themselves are needed.
    #[must_use]
    pub fn component_count(&mut self) -> usize {
        self.ensure_component_index();
        self.component_index
            .as_ref()
            .map_or(0, |index| index.variables.len())
    }

    /// Return all component ids in deterministic order.
    #[must_use]
    pub fn components(&mut self) -> Vec<SymbolicComponentId> {
        self.ensure_component_index();
        self.component_index
            .as_ref()
            .map(|index| index.variables.keys().copied().collect())
            .unwrap_or_default()
    }

    /// Find the component containing a variable.
    #[must_use]
    pub fn component_of(&mut self, variable: DataVarId) -> Option<SymbolicComponentId> {
        if !self.is_live(variable) {
            return None;
        }
        self.ensure_component_index();
        self.component_index
            .as_ref()
            .and_then(|index| index.by_variable.get(variable.0 as usize).copied())
    }

    /// Return the variables in one component in stable id order.
    #[must_use]
    pub fn component_variables(&mut self, component: SymbolicComponentId) -> Option<&[DataVarId]> {
        self.ensure_component_index();
        self.component_index
            .as_ref()
            .and_then(|index| index.variables.get(&component).map(Vec::as_slice))
    }

    /// Return components touched by mutations since the last caller reset.
    ///
    /// A component remains dirty until [`Self::clear_dirty_component`] is
    /// called. Mutations after that point mark it dirty again. The index is
    /// rebuilt lazily if a structural relation changed.
    #[must_use]
    pub fn dirty_components(&mut self) -> Vec<SymbolicComponentId> {
        self.ensure_component_index();
        let mut dirty = BTreeSet::new();
        if let Some(index) = &self.component_index {
            for variable in &self.dirty_variables {
                if let Some(component) = index.by_variable.get(variable.0 as usize) {
                    dirty.insert(*component);
                }
            }
        }
        dirty.into_iter().collect()
    }

    /// Mark one indexed component clean after its caller has consumed the
    /// current result.
    pub fn clear_dirty_component(&mut self, component: SymbolicComponentId) {
        self.ensure_component_index();
        let Some(index) = &self.component_index else {
            return;
        };
        let variables = index.variables.get(&component).cloned().unwrap_or_default();
        for variable in variables {
            self.dirty_variables.remove(&variable);
        }
    }

    /// Number of times the structural component index has been rebuilt.
    #[must_use]
    pub fn component_rebuilds(&self) -> u64 {
        self.component_rebuilds
    }

    /// Add a variable and return its stable id. The id remains valid until a
    /// rollback removes this variable and all later variables.
    pub fn add_variable(
        &mut self,
        domain: DataRange,
        reason: Option<SymbolicReasonId>,
    ) -> DataVarId {
        let raw = u32::try_from(self.variables.len()).unwrap_or(u32::MAX);
        let id = DataVarId::from_raw(raw);
        let constraint = self.allocate_constraint();
        self.variables.push(Variable {
            domain,
            reasons: reason.into_iter().collect(),
            constraint,
        });
        self.active_constraints.push(constraint);
        self.trail.push(TrailEntry::VariableAdded { constraint });
        self.component_index = None;
        self.mark_dirty([id]);
        id
    }

    /// Return the current symbolic domain of a variable.
    #[must_use]
    pub fn domain(&self, variable: DataVarId) -> Option<&DataRange> {
        self.variables
            .get(variable.0 as usize)
            .map(|variable| &variable.domain)
    }

    /// Intersect a variable's domain with another data range.
    pub fn restrict_domain(
        &mut self,
        variable: DataVarId,
        range: DataRange,
        reason: Option<SymbolicReasonId>,
    ) -> Result<SymbolicConstraintId, SymbolicDataError> {
        if !self.is_live(variable) {
            return Err(SymbolicDataError::InvalidVariable(variable));
        }
        let constraint = self.allocate_constraint();
        let entry = &mut self.variables[variable.0 as usize];
        let previous = entry.domain.clone();
        let previous_reasons = entry.reasons.clone();
        entry.domain = DataRange::Intersection(vec![previous.clone(), range]);
        if let Some(reason) = reason
            && !entry.reasons.contains(&reason)
        {
            entry.reasons.push(reason);
        }
        self.active_constraints.push(constraint);
        self.trail.push(TrailEntry::DomainChanged {
            constraint,
            variable,
            previous,
            previous_reasons,
        });
        self.mark_dirty([variable]);
        Ok(constraint)
    }

    /// Exclude one value from a variable's domain using OWL value equality.
    pub fn exclude_value(
        &mut self,
        variable: DataVarId,
        value: Literal,
        reason: Option<SymbolicReasonId>,
    ) -> Result<SymbolicConstraintId, SymbolicDataError> {
        self.restrict_domain(
            variable,
            DataRange::Complement(Box::new(DataRange::OneOf(vec![value]))),
            reason,
        )
    }

    /// Add an equality relation.
    pub fn add_equality(
        &mut self,
        left: DataVarId,
        right: DataVarId,
        reason: Option<SymbolicReasonId>,
    ) -> Result<SymbolicConstraintId, SymbolicDataError> {
        self.validate_pair(left, right)?;
        let constraint = self.allocate_constraint();
        self.equalities.push(Equality {
            left,
            right,
            reason,
        });
        self.active_constraints.push(constraint);
        self.trail.push(TrailEntry::EqualityAdded { constraint });
        self.component_index = None;
        self.mark_dirty([left, right]);
        Ok(constraint)
    }

    /// Add a disequality relation.
    pub fn add_disequality(
        &mut self,
        left: DataVarId,
        right: DataVarId,
        reason: Option<SymbolicReasonId>,
    ) -> Result<SymbolicConstraintId, SymbolicDataError> {
        self.validate_pair(left, right)?;
        let constraint = self.allocate_constraint();
        self.disequalities.push(Disequality {
            left,
            right,
            reason,
        });
        self.active_constraints.push(constraint);
        self.trail.push(TrailEntry::DisequalityAdded { constraint });
        self.component_index = None;
        self.mark_dirty([left, right]);
        Ok(constraint)
    }

    /// Add `at most bound` distinct values among variables satisfying range.
    pub fn add_maximum(
        &mut self,
        variables: impl IntoIterator<Item = DataVarId>,
        range: DataRange,
        bound: u32,
        reason: Option<SymbolicReasonId>,
    ) -> Result<SymbolicConstraintId, SymbolicDataError> {
        let variables: Vec<_> = variables.into_iter().collect();
        for &variable in &variables {
            if !self.is_live(variable) {
                return Err(SymbolicDataError::InvalidMaximumVariable(variable));
            }
        }
        let constraint = self.allocate_constraint();
        self.maxima.push(Maximum {
            variables,
            range,
            bound,
            reason,
        });
        self.active_constraints.push(constraint);
        self.trail.push(TrailEntry::MaximumAdded { constraint });
        self.component_index = None;
        let touched = self
            .maxima
            .last()
            .map(|maximum| maximum.variables.clone())
            .unwrap_or_default();
        self.mark_dirty(touched);
        Ok(constraint)
    }

    /// Append a copy of `source` and return the target id for every source
    /// variable in source-id order.
    ///
    /// `map_reason` translates source-local proof ids into this network's
    /// reason namespace. This is useful when a caller constructs a temporary
    /// product network from several independently owned components. Domains,
    /// equality, disequality and qualified-maximum constraints are copied; the
    /// source and target stay otherwise independent and retain their normal
    /// checkpoint/rollback behavior.
    pub fn append_from<F>(
        &mut self,
        source: &Self,
        mut map_reason: F,
    ) -> Result<Vec<DataVarId>, SymbolicDataError>
    where
        F: FnMut(SymbolicReasonId) -> Option<SymbolicReasonId>,
    {
        let mut variables = Vec::with_capacity(source.variables.len());
        for variable in &source.variables {
            let mut reasons = Vec::new();
            for source_reason in &variable.reasons {
                if let Some(reason) = map_reason(*source_reason)
                    && !reasons.contains(&reason)
                {
                    reasons.push(reason);
                }
            }
            let target = self.add_variable(variable.domain.clone(), reasons.first().copied());
            // `add_variable` carries one initial reason. Replaying the same
            // domain for remaining reasons preserves value-space semantics
            // while keeping each reason visible in a potential conflict.
            for reason in reasons.into_iter().skip(1) {
                self.restrict_domain(target, variable.domain.clone(), Some(reason))?;
            }
            variables.push(target);
        }
        for equality in &source.equalities {
            self.add_equality(
                variables[equality.left.0 as usize],
                variables[equality.right.0 as usize],
                equality.reason.and_then(&mut map_reason),
            )?;
        }
        for disequality in &source.disequalities {
            self.add_disequality(
                variables[disequality.left.0 as usize],
                variables[disequality.right.0 as usize],
                disequality.reason.and_then(&mut map_reason),
            )?;
        }
        for maximum in &source.maxima {
            let members = maximum
                .variables
                .iter()
                .map(|variable| variables[variable.0 as usize]);
            self.add_maximum(
                members,
                maximum.range.clone(),
                maximum.bound,
                maximum.reason.and_then(&mut map_reason),
            )?;
        }
        Ok(variables)
    }

    /// Capture a rollback point. The mark is local to this network clone.
    #[must_use]
    pub fn checkpoint(&self) -> usize {
        self.trail.len()
    }

    /// Undo all mutations made after `mark`.
    pub fn rollback(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let Some(entry) = self.trail.pop() else {
                break;
            };
            match entry {
                TrailEntry::VariableAdded { constraint } => {
                    self.variables.pop();
                    self.active_constraints
                        .retain(|candidate| *candidate != constraint);
                }
                TrailEntry::DomainChanged {
                    constraint,
                    variable,
                    previous,
                    previous_reasons,
                } => {
                    if let Some(entry) = self.variables.get_mut(variable.0 as usize) {
                        entry.domain = previous;
                        entry.reasons = previous_reasons;
                    }
                    self.active_constraints
                        .retain(|candidate| *candidate != constraint);
                }
                TrailEntry::EqualityAdded { constraint } => {
                    self.equalities.pop();
                    self.active_constraints
                        .retain(|candidate| *candidate != constraint);
                }
                TrailEntry::DisequalityAdded { constraint } => {
                    self.disequalities.pop();
                    self.active_constraints
                        .retain(|candidate| *candidate != constraint);
                }
                TrailEntry::MaximumAdded { constraint } => {
                    self.maxima.pop();
                    self.active_constraints
                        .retain(|candidate| *candidate != constraint);
                }
            }
        }
        self.component_index = None;
        self.dirty_variables = (0..self.variables.len())
            .map(|raw| DataVarId::from_raw(raw as u32))
            .collect();
    }

    /// Solve the live network through the certified carrier-neutral backend.
    #[must_use]
    pub fn solve(
        &self,
        registry: &CheckerRegistry,
        limits: JointNumericLimits,
    ) -> SymbolicDataOutcome {
        self.solve_with_cancel(registry, limits, &mut || false)
    }

    /// Cancellation-aware whole-network solve.
    #[must_use]
    pub fn solve_with_cancel(
        &self,
        registry: &CheckerRegistry,
        limits: JointNumericLimits,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> SymbolicDataOutcome {
        let variables: Vec<_> = (0..self.variables.len())
            .map(|raw| DataVarId::from_raw(raw as u32))
            .collect();
        self.solve_indices(&variables, registry, limits, cancelled)
    }

    /// Solve one connected component, rebuilding only its local constraint
    /// view. Components are independent because every relational constraint
    /// joins all variables that it mentions.
    #[must_use]
    pub fn solve_component(
        &mut self,
        component: SymbolicComponentId,
        registry: &CheckerRegistry,
        limits: JointNumericLimits,
    ) -> Option<SymbolicDataOutcome> {
        self.solve_component_with_cancel(component, registry, limits, &mut || false)
    }

    /// Cancellation-aware connected-component solve.
    #[must_use]
    pub fn solve_component_with_cancel(
        &mut self,
        component: SymbolicComponentId,
        registry: &CheckerRegistry,
        limits: JointNumericLimits,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Option<SymbolicDataOutcome> {
        let variables = self.component_variables(component)?.to_vec();
        Some(self.solve_indices(&variables, registry, limits, cancelled))
    }

    /// Solve the component containing one variable.
    #[must_use]
    pub fn solve_variable(
        &mut self,
        variable: DataVarId,
        registry: &CheckerRegistry,
        limits: JointNumericLimits,
    ) -> Option<SymbolicDataOutcome> {
        self.solve_variable_with_cancel(variable, registry, limits, &mut || false)
    }

    /// Cancellation-aware solve for the component containing `variable`.
    #[must_use]
    pub fn solve_variable_with_cancel(
        &mut self,
        variable: DataVarId,
        registry: &CheckerRegistry,
        limits: JointNumericLimits,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> Option<SymbolicDataOutcome> {
        let component = self.component_of(variable)?;
        self.solve_component_with_cancel(component, registry, limits, cancelled)
    }

    fn solve_indices(
        &self,
        variables: &[DataVarId],
        registry: &CheckerRegistry,
        limits: JointNumericLimits,
        cancelled: &mut dyn FnMut() -> bool,
    ) -> SymbolicDataOutcome {
        let mut local_by_global = vec![usize::MAX; self.variables.len()];
        let mut ranges = Vec::with_capacity(variables.len());
        for (local, &variable) in variables.iter().enumerate() {
            let Some(entry) = self.variables.get(variable.0 as usize) else {
                return SymbolicDataOutcome::Unknown(SymbolicDataUnknown::ModelValidation);
            };
            local_by_global[variable.0 as usize] = local;
            ranges.push(entry.domain.clone());
        }

        let equalities = self
            .equalities
            .iter()
            .filter_map(|relation| {
                Some((
                    *local_by_global.get(relation.left.0 as usize)?,
                    *local_by_global.get(relation.right.0 as usize)?,
                ))
            })
            .filter(|(left, right)| *left != usize::MAX && *right != usize::MAX)
            .collect::<Vec<_>>();
        let disequalities = self
            .disequalities
            .iter()
            .filter_map(|relation| {
                Some((
                    *local_by_global.get(relation.left.0 as usize)?,
                    *local_by_global.get(relation.right.0 as usize)?,
                ))
            })
            .filter(|(left, right)| *left != usize::MAX && *right != usize::MAX)
            .collect::<Vec<_>>();
        let maxima = self
            .maxima
            .iter()
            .filter_map(|maximum| {
                let local_variables = maximum
                    .variables
                    .iter()
                    .filter_map(|variable| local_by_global.get(variable.0 as usize).copied())
                    .collect::<Vec<_>>();
                if local_variables.len() == maximum.variables.len() {
                    Some(QualifiedNumericMaximum {
                        variables: local_variables,
                        range: maximum.range.clone(),
                        bound: maximum.bound,
                    })
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();

        match solve_data_constraints_with_maxima_and_cancel(
            &ranges,
            &equalities,
            &disequalities,
            &maxima,
            registry,
            limits,
            cancelled,
        ) {
            JointNumericOutcome::Unsatisfiable => {
                SymbolicDataOutcome::Unsatisfiable(SymbolicDataConflict {
                    reasons: self.reasons_for(variables),
                })
            }
            JointNumericOutcome::Unknown(reason) => {
                SymbolicDataOutcome::Unknown(SymbolicDataUnknown::Integer(reason))
            }
            JointNumericOutcome::Satisfiable(solution) => {
                let mut assignments = Vec::with_capacity(solution.values.len());
                let forced = variables
                    .iter()
                    .copied()
                    .zip(solution.forced)
                    .collect::<Vec<_>>();
                for (index, value) in solution.values.iter().enumerate() {
                    let variable = variables[index];
                    match self.variables[variable.0 as usize]
                        .domain
                        .satisfies(value, registry)
                    {
                        Ok(true) => {}
                        Ok(false) => {
                            return SymbolicDataOutcome::Unknown(
                                SymbolicDataUnknown::ModelValidation,
                            );
                        }
                        Err(error) => {
                            return SymbolicDataOutcome::Unknown(SymbolicDataUnknown::Checker(
                                error,
                            ));
                        }
                    }
                    assignments.push(SymbolicAssignment {
                        variable,
                        value: value.clone(),
                    });
                }
                SymbolicDataOutcome::Satisfiable(SymbolicDataModel {
                    assignments,
                    forced,
                    has_choices: solution.has_choices,
                })
            }
        }
    }

    fn is_live(&self, variable: DataVarId) -> bool {
        variable.0 < self.variables.len() as u32
    }

    fn allocate_constraint(&mut self) -> SymbolicConstraintId {
        let id = SymbolicConstraintId::from_raw(self.next_constraint);
        self.next_constraint = self.next_constraint.saturating_add(1);
        id
    }

    fn mark_dirty<I>(&mut self, variables: I)
    where
        I: IntoIterator<Item = DataVarId>,
    {
        self.dirty_variables.extend(variables);
    }

    fn ensure_component_index(&mut self) {
        if self.component_index.is_some() {
            return;
        }
        let count = self.variables.len();
        if count == 0 {
            self.component_index = Some(ComponentIndex::default());
            self.component_rebuilds = self.component_rebuilds.saturating_add(1);
            return;
        }

        let mut parent: Vec<_> = (0..count).collect();
        for relation in &self.equalities {
            union_components(
                &mut parent,
                relation.left.0 as usize,
                relation.right.0 as usize,
            );
        }
        for relation in &self.disequalities {
            union_components(
                &mut parent,
                relation.left.0 as usize,
                relation.right.0 as usize,
            );
        }
        for maximum in &self.maxima {
            let Some(&first) = maximum.variables.first() else {
                continue;
            };
            for &variable in maximum.variables.iter().skip(1) {
                union_components(&mut parent, first.0 as usize, variable.0 as usize);
            }
        }

        let mut groups: BTreeMap<usize, Vec<DataVarId>> = BTreeMap::new();
        for raw in 0..count {
            let root = find_component(&mut parent, raw);
            groups
                .entry(root)
                .or_default()
                .push(DataVarId::from_raw(raw as u32));
        }

        let mut by_variable = vec![SymbolicComponentId::from_raw(0); count];
        let mut variables = BTreeMap::new();
        for members in groups.into_values() {
            let component = SymbolicComponentId::from_raw(
                members.first().map_or(0, |variable| variable.as_u32()),
            );
            for &variable in &members {
                by_variable[variable.0 as usize] = component;
            }
            variables.insert(component, members);
        }
        self.component_index = Some(ComponentIndex {
            by_variable,
            variables,
        });
        self.component_rebuilds = self.component_rebuilds.saturating_add(1);
    }

    fn validate_pair(&self, left: DataVarId, right: DataVarId) -> Result<(), SymbolicDataError> {
        if !self.is_live(left) {
            return Err(SymbolicDataError::InvalidVariable(left));
        }
        if !self.is_live(right) {
            return Err(SymbolicDataError::InvalidVariable(right));
        }
        Ok(())
    }

    fn reasons_for(&self, variables: &[DataVarId]) -> Vec<SymbolicReasonId> {
        let live: BTreeSet<_> = variables.iter().copied().collect();
        let mut reasons = Vec::new();
        for &variable in variables {
            if let Some(entry) = self.variables.get(variable.0 as usize) {
                reasons.extend(entry.reasons.iter().copied());
            }
        }
        for relation in &self.equalities {
            if live.contains(&relation.left)
                && live.contains(&relation.right)
                && let Some(reason) = relation.reason
            {
                reasons.push(reason);
            }
        }
        for relation in &self.disequalities {
            if live.contains(&relation.left)
                && live.contains(&relation.right)
                && let Some(reason) = relation.reason
            {
                reasons.push(reason);
            }
        }
        for maximum in &self.maxima {
            if maximum
                .variables
                .iter()
                .all(|variable| live.contains(variable))
                && let Some(reason) = maximum.reason
            {
                reasons.push(reason);
            }
        }
        reasons.sort_unstable();
        reasons.dedup();
        reasons
    }
}

fn find_component(parent: &mut [usize], mut node: usize) -> usize {
    while parent[node] != node {
        parent[node] = parent[parent[node]];
        node = parent[node];
    }
    node
}

fn union_components(parent: &mut [usize], left: usize, right: usize) {
    let left_root = find_component(parent, left);
    let right_root = find_component(parent, right);
    if left_root != right_root {
        let (small, large) = if left_root < right_root {
            (left_root, right_root)
        } else {
            (right_root, left_root)
        };
        parent[large] = small;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datatype::constraints::finite_value_eq;
    use crate::datatype::{Datatype, Facet};

    fn bounded(lo: &str, hi: &str) -> DataRange {
        DataRange::restriction(
            Datatype::Integer,
            [
                (Facet::MinInclusive, Literal::int_literal(lo)),
                (Facet::MaxInclusive, Literal::int_literal(hi)),
            ],
        )
    }

    fn registry() -> CheckerRegistry {
        CheckerRegistry::new()
    }

    #[test]
    fn checkpoint_rollback_restores_domain_and_ids() {
        let mut network = SymbolicDataNetwork::new();
        let value = network.add_variable(bounded("1", "3"), None);
        let mark = network.checkpoint();
        network
            .exclude_value(value, Literal::int_literal("1"), None)
            .unwrap();
        assert_eq!(network.variable_count(), 1);
        network.rollback(mark);
        assert_eq!(network.domain(value), Some(&bounded("1", "3")));
        let model = match network.solve(&registry(), JointNumericLimits::default()) {
            SymbolicDataOutcome::Satisfiable(model) => model,
            other => panic!("expected restored model, got {other:?}"),
        };
        assert_eq!(model.value(value), Some(&Literal::int_literal("1")));
        let next = network.add_variable(bounded("7", "7"), None);
        assert_eq!(next, DataVarId::from_raw(1));
    }

    #[test]
    fn equality_and_disequality_are_decided_together() {
        let mut network = SymbolicDataNetwork::new();
        let left = network.add_variable(DataRange::one_of([Literal::int_literal("1")]), None);
        let right = network.add_variable(DataRange::one_of([Literal::int_literal("1")]), None);
        network
            .add_disequality(left, right, Some(SymbolicReasonId::from_raw(4)))
            .unwrap();
        let outcome = network.solve(&registry(), JointNumericLimits::default());
        assert!(
            matches!(outcome, SymbolicDataOutcome::Unsatisfiable(conflict) if conflict.reasons() == [SymbolicReasonId::from_raw(4)])
        );
    }

    #[test]
    fn domain_restrictions_retain_all_conflict_reasons() {
        let mut network = SymbolicDataNetwork::new();
        let value = network.add_variable(
            DataRange::one_of([Literal::int_literal("1")]),
            Some(SymbolicReasonId::from_raw(1)),
        );
        network
            .exclude_value(
                value,
                Literal::int_literal("1"),
                Some(SymbolicReasonId::from_raw(2)),
            )
            .unwrap();
        let outcome = network.solve(&registry(), JointNumericLimits::default());
        assert!(
            matches!(outcome, SymbolicDataOutcome::Unsatisfiable(conflict) if conflict.reasons() == [SymbolicReasonId::from_raw(1), SymbolicReasonId::from_raw(2)])
        );
    }

    #[test]
    fn qualified_maximum_can_refute_disjoint_singletons() {
        let mut network = SymbolicDataNetwork::new();
        let left = network.add_variable(DataRange::one_of([Literal::int_literal("1")]), None);
        let right = network.add_variable(DataRange::one_of([Literal::int_literal("2")]), None);
        network
            .add_maximum(
                [left, right],
                DataRange::datatype(Datatype::Integer),
                1,
                None,
            )
            .unwrap();
        assert!(matches!(
            network.solve(&registry(), JointNumericLimits::default()),
            SymbolicDataOutcome::Unsatisfiable(_)
        ));
    }

    #[test]
    fn append_from_copies_constraints_and_remaps_reasons() {
        let mut source = SymbolicDataNetwork::new();
        let left = source.add_variable(
            DataRange::one_of([Literal::int_literal("1")]),
            Some(SymbolicReasonId::from_raw(1)),
        );
        let right = source.add_variable(
            DataRange::one_of([Literal::int_literal("2")]),
            Some(SymbolicReasonId::from_raw(2)),
        );
        source
            .add_maximum(
                [left, right],
                DataRange::datatype(Datatype::Integer),
                1,
                Some(SymbolicReasonId::from_raw(3)),
            )
            .unwrap();

        let mut target = SymbolicDataNetwork::new();
        let copied = target
            .append_from(&source, |reason| {
                Some(SymbolicReasonId::from_raw(reason.as_u32() + 10))
            })
            .unwrap();

        assert_eq!(copied, vec![DataVarId::from_raw(0), DataVarId::from_raw(1)]);
        assert!(matches!(
            target.solve(&registry(), JointNumericLimits::default()),
            SymbolicDataOutcome::Unsatisfiable(conflict)
                if conflict.reasons()
                    == [
                        SymbolicReasonId::from_raw(11),
                        SymbolicReasonId::from_raw(12),
                        SymbolicReasonId::from_raw(13),
                    ]
        ));
        assert_eq!(source.variable_count(), 2, "copying never mutates source");
    }

    #[test]
    fn finite_disequality_model_matches_exhaustive_assignments() {
        let mut network = SymbolicDataNetwork::new();
        let left = network.add_variable(
            DataRange::one_of([Literal::int_literal("1"), Literal::int_literal("2")]),
            None,
        );
        let right = network.add_variable(
            DataRange::one_of([Literal::int_literal("1"), Literal::int_literal("2")]),
            None,
        );
        network.add_disequality(left, right, None).unwrap();
        let model = match network.solve(&registry(), JointNumericLimits::default()) {
            SymbolicDataOutcome::Satisfiable(model) => model,
            other => panic!("expected model, got {other:?}"),
        };
        assert_ne!(model.value(left), model.value(right));
        let left_value = model.value(left).unwrap();
        let right_value = model.value(right).unwrap();
        assert!(!finite_value_eq(left_value, right_value, &registry()).unwrap());
    }

    #[test]
    fn constraint_ids_are_monotonic_and_rollback_safe() {
        let mut network = SymbolicDataNetwork::new();
        let value = network.add_variable(bounded("1", "3"), None);
        let base = network.variable_constraint(value).unwrap();
        let mark = network.checkpoint();
        let restricted = network
            .exclude_value(value, Literal::int_literal("1"), None)
            .unwrap();
        assert!(restricted > base);
        assert_eq!(network.constraint_count(), 2);
        network.rollback(mark);
        assert_eq!(network.constraint_count(), 1);
        let next = network
            .exclude_value(value, Literal::int_literal("2"), None)
            .unwrap();
        assert!(next > restricted);
        assert_eq!(network.constraint_ids(), &[base, next]);
    }

    #[test]
    fn connected_components_and_dirty_tracking_are_deterministic() {
        let mut network = SymbolicDataNetwork::new();
        let left = network.add_variable(bounded("0", "2"), None);
        let right = network.add_variable(bounded("0", "2"), None);
        let isolated = network.add_variable(bounded("9", "9"), None);
        let components = network.components();
        assert_eq!(
            components,
            vec![
                SymbolicComponentId::from_raw(0),
                SymbolicComponentId::from_raw(1),
                SymbolicComponentId::from_raw(2)
            ]
        );
        assert_eq!(network.component_count(), 3);
        let isolated_component = network.component_of(isolated).unwrap();
        network.clear_dirty_component(isolated_component);
        assert_eq!(
            network.dirty_components(),
            vec![
                SymbolicComponentId::from_raw(0),
                SymbolicComponentId::from_raw(1)
            ]
        );

        network.add_disequality(left, right, None).unwrap();
        let merged = network.component_of(left).unwrap();
        assert_eq!(merged, network.component_of(right).unwrap());
        assert_ne!(merged, network.component_of(isolated).unwrap());
        assert_eq!(network.component_variables(merged).unwrap(), &[left, right]);
        assert!(network.dirty_components().contains(&merged));
    }

    #[test]
    fn component_solve_returns_only_component_assignments() {
        let mut network = SymbolicDataNetwork::new();
        let left = network.add_variable(bounded("1", "2"), None);
        let right = network.add_variable(bounded("1", "2"), None);
        let isolated = network.add_variable(DataRange::one_of([Literal::int_literal("7")]), None);
        network.add_disequality(left, right, None).unwrap();
        let component = network.component_of(left).unwrap();
        let model = match network
            .solve_component(component, &registry(), JointNumericLimits::default())
            .unwrap()
        {
            SymbolicDataOutcome::Satisfiable(model) => model,
            other => panic!("expected component model, got {other:?}"),
        };
        assert_eq!(model.assignments().len(), 2);
        assert!(model.value(left).is_some());
        assert!(model.value(right).is_some());
        assert!(model.value(isolated).is_none());
        assert!(!model.forced(left));
    }

    #[test]
    fn retained_record_count_includes_reversible_and_cached_state() {
        let mut network = SymbolicDataNetwork::new();
        assert_eq!(network.retained_record_count(), 0);

        let value = network.add_variable(bounded("1", "3"), Some(SymbolicReasonId::from_raw(7)));
        assert_eq!(network.retained_record_count(), 5);

        assert_eq!(network.component_count(), 1);
        assert_eq!(network.retained_record_count(), 8);

        network
            .exclude_value(
                value,
                Literal::int_literal("1"),
                Some(SymbolicReasonId::from_raw(8)),
            )
            .unwrap();
        assert_eq!(network.retained_record_count(), 12);

        network.rollback(1);
        assert_eq!(network.retained_record_count(), 5);
    }
}
