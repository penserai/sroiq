//! Support-indexed retention and edit invalidation for certified discoveries
//! and conservative expression definitions.
//!
//! Certified consequences carry original-source `AxiomId` supports bound to an
//! immutable source snapshot. Across ontology edits (additions, removals,
//! reorderings, or vocabulary extensions), numeric `AxiomId` and interner IDs
//! cannot be reused blindly, and OWL 2 monotonicity of entailment does NOT
//! preserve base consistency, antecedent satisfiability (non-vacuity), novelty
//! (unasserted status), or fresh-name non-collision.
//!
//! [`ExpressionSupportIndex`] and [`ClosureSupportIndex`] index certified
//! closures by their immutable `certified_support` so removed premises
//! immediately invalidate dependent closures without reasoner calls. Surviving
//! closures are translated by public IRI (and document-scoped anonymous label),
//! checked against target consistency, novelty, and antecedent satisfiability,
//! and rebound by replaying only their compact target support subset.

use crate::cancel::CancellationToken;
use crate::closure_discovery::{
    DiscoveryReport, NamedConsequence, Refutation as NamedRefutation, VerifiedClosure,
    asserted as asserted_named, denial_ontology_named, public_class as public_named_class,
    refute_with_positive, same_snapshot, valid_consequence,
};
use crate::explanation::Proof;
use crate::expression_discovery::{
    ExpressionBudget, ExpressionCheck, ExpressionConsequence, ExpressionDiscoveryReport,
    Refutation, VerifiedExpressionClosure, asserted, canonical_expression, check_cancel,
    check_consistency, check_expression_entailment, check_expression_satisfiability,
    denial_ontology, expression_cost, expression_key, refute_with_cancel, valid_old_signature,
    valid_query,
};
use crate::expression_naming::{
    ConservativeDefinition, NamingOptions, canonical_query, contains, context_count, datatype_iris,
    gain, iri_collides_with_source, occurrences, query_key as naming_query_key, query_roots,
};
use crate::justification::ontology_with_subset;
use crate::reasoner::{AlchReasoner, Consistency, ReasonerError};
use sroiq_syntax::datatype::{DataRange, Literal};
use sroiq_syntax::{
    Atom, Axiom, AxiomId, Concept, ConceptName, DataPropertyName, DlSafeRule, FxMap,
    IndividualName, LiteralId, Ontology, Role, RoleName, SubRoleExpression, Term,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

const MAX_REMAP_DEPTH: usize = 128;

fn map_concept_name(
    source: &Ontology,
    target: &Ontology,
    name: ConceptName,
) -> Option<ConceptName> {
    if !source.interner().is_public_concept(name) {
        return None;
    }
    let iri = source.interner().resolve_concept(name)?;
    let mapped = target.interner().get_concept(iri)?;
    target
        .interner()
        .is_public_concept(mapped)
        .then_some(mapped)
}

fn map_role_name(source: &Ontology, target: &Ontology, name: RoleName) -> Option<RoleName> {
    if !source.interner().is_public_role(name) {
        return None;
    }
    let iri = source.interner().resolve_role(name)?;
    let mapped = target.interner().get_role(iri)?;
    target.interner().is_public_role(mapped).then_some(mapped)
}

fn map_role(source: &Ontology, target: &Ontology, role: Role) -> Option<Role> {
    match role {
        Role::Top => Some(Role::Top),
        Role::Atomic(name) => Some(Role::Atomic(map_role_name(source, target, name)?)),
        Role::Inverse(name) => Some(Role::Inverse(map_role_name(source, target, name)?)),
    }
}

fn map_data_property(
    source: &Ontology,
    target: &Ontology,
    prop: DataPropertyName,
) -> Option<DataPropertyName> {
    let iri = source.interner().resolve_data_property(prop)?;
    target.interner().get_data_property(iri)
}

fn map_individual(
    source: &Ontology,
    target: &Ontology,
    individual: IndividualName,
) -> Option<IndividualName> {
    let label = source.interner().resolve_individual(individual)?;
    if source.interner().is_anonymous_individual(individual) {
        let mapped = target.interner().get_anonymous_individual(label)?;
        target
            .interner()
            .is_anonymous_individual(mapped)
            .then_some(mapped)
    } else if source.interner().is_named_individual(individual) {
        let mapped = target.interner().get_individual(label)?;
        target
            .interner()
            .is_named_individual(mapped)
            .then_some(mapped)
    } else {
        None
    }
}

fn build_literal_lookup(target: &Ontology) -> FxMap<Literal, LiteralId> {
    let mut map = FxMap::default();
    for raw in 0..target.interner().literal_count() {
        let id = LiteralId::from_raw(raw as u32);
        if let Some(lit) = target.interner().resolve_literal(id) {
            map.entry(lit.clone()).or_insert(id);
        }
    }
    map
}

fn map_term(
    source: &Ontology,
    target: &Ontology,
    literals: &FxMap<Literal, LiteralId>,
    term: Term,
) -> Option<Term> {
    match term {
        Term::Var(v) => Some(Term::Var(v)),
        Term::Ind(i) => Some(Term::Ind(map_individual(source, target, i)?)),
        Term::Literal(id) => {
            let lit = source.interner().resolve_literal(id)?;
            Some(Term::Literal(*literals.get(lit)?))
        }
    }
}

fn map_atom(
    source: &Ontology,
    target: &Ontology,
    literals: &FxMap<Literal, LiteralId>,
    atom: &Atom,
) -> Option<Atom> {
    Some(match atom {
        Atom::Concept { c, polarity, x } => Atom::Concept {
            c: map_concept_name(source, target, *c)?,
            polarity: *polarity,
            x: map_term(source, target, literals, *x)?,
        },
        Atom::Role { r, x, y } => Atom::Role {
            r: map_role(source, target, *r)?,
            x: map_term(source, target, literals, *x)?,
            y: map_term(source, target, literals, *y)?,
        },
        Atom::SelfRole { r, polarity, x } => Atom::SelfRole {
            r: map_role(source, target, *r)?,
            polarity: *polarity,
            x: map_term(source, target, literals, *x)?,
        },
        Atom::Equal { x, y } => Atom::Equal {
            x: map_term(source, target, literals, *x)?,
            y: map_term(source, target, literals, *y)?,
        },
        Atom::Nominal { o, polarity, x } => Atom::Nominal {
            o: map_individual(source, target, *o)?,
            polarity: *polarity,
            x: map_term(source, target, literals, *x)?,
        },
        Atom::DataProperty { p, x, y } => Atom::DataProperty {
            p: map_data_property(source, target, *p)?,
            x: map_term(source, target, literals, *x)?,
            y: map_term(source, target, literals, *y)?,
        },
    })
}

fn validate_data_range_depth(range: &DataRange) -> bool {
    let mut stack = vec![(range, 0usize)];
    let mut visited = 0usize;
    while let Some((current, depth)) = stack.pop() {
        visited += 1;
        if depth > MAX_REMAP_DEPTH || visited > 65_536 {
            return false;
        }
        match current {
            DataRange::Datatype(_) | DataRange::Restriction { .. } | DataRange::OneOf(_) => {}
            DataRange::Intersection(parts) | DataRange::Union(parts) => {
                stack.extend(parts.iter().map(|p| (p, depth + 1)));
            }
            DataRange::Complement(inner) => stack.push((inner, depth + 1)),
        }
    }
    true
}

fn map_concept(
    source: &Ontology,
    target: &Ontology,
    concept: &Concept,
    depth: usize,
) -> Option<Concept> {
    if depth > MAX_REMAP_DEPTH {
        return None;
    }
    Some(match concept {
        Concept::Top => Concept::Top,
        Concept::Bottom => Concept::Bottom,
        Concept::Named(name) => Concept::Named(map_concept_name(source, target, *name)?),
        Concept::Nominal(ind) => Concept::Nominal(map_individual(source, target, *ind)?),
        Concept::Not(inner) => {
            Concept::Not(Box::new(map_concept(source, target, inner, depth + 1)?))
        }
        Concept::And(parts) => Concept::And(
            parts
                .iter()
                .map(|p| map_concept(source, target, p, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        ),
        Concept::Or(parts) => Concept::Or(
            parts
                .iter()
                .map(|p| map_concept(source, target, p, depth + 1))
                .collect::<Option<Vec<_>>>()?,
        ),
        Concept::Exists(role, filler) => Concept::Exists(
            map_role(source, target, *role)?,
            Box::new(map_concept(source, target, filler, depth + 1)?),
        ),
        Concept::Forall(role, filler) => Concept::Forall(
            map_role(source, target, *role)?,
            Box::new(map_concept(source, target, filler, depth + 1)?),
        ),
        Concept::AtLeast(k, role, filler) => Concept::AtLeast(
            *k,
            map_role(source, target, *role)?,
            Box::new(map_concept(source, target, filler, depth + 1)?),
        ),
        Concept::AtMost(k, role, filler) => Concept::AtMost(
            *k,
            map_role(source, target, *role)?,
            Box::new(map_concept(source, target, filler, depth + 1)?),
        ),
        Concept::HasSelf(role) => Concept::HasSelf(map_role(source, target, *role)?),
        Concept::DataSomeValuesFrom(prop, range) => {
            if !validate_data_range_depth(range) {
                return None;
            }
            Concept::DataSomeValuesFrom(map_data_property(source, target, *prop)?, range.clone())
        }
        Concept::DataAllValuesFrom(prop, range) => {
            if !validate_data_range_depth(range) {
                return None;
            }
            Concept::DataAllValuesFrom(map_data_property(source, target, *prop)?, range.clone())
        }
        Concept::DataHasValue(prop, lit) => {
            Concept::DataHasValue(map_data_property(source, target, *prop)?, lit.clone())
        }
        Concept::DataMinCardinality(k, prop, range) => {
            if !validate_data_range_depth(range) {
                return None;
            }
            Concept::DataMinCardinality(
                *k,
                map_data_property(source, target, *prop)?,
                range.clone(),
            )
        }
        Concept::DataMaxCardinality(k, prop, range) => {
            if !validate_data_range_depth(range) {
                return None;
            }
            Concept::DataMaxCardinality(
                *k,
                map_data_property(source, target, *prop)?,
                range.clone(),
            )
        }
    })
}

fn map_axiom(
    source: &Ontology,
    target: &Ontology,
    literals: &FxMap<Literal, LiteralId>,
    axiom: &Axiom,
) -> Option<Axiom> {
    Some(match axiom {
        Axiom::SubClassOf(a, b) => Axiom::SubClassOf(
            map_concept(source, target, a, 0)?,
            map_concept(source, target, b, 0)?,
        ),
        Axiom::EquivalentClasses(parts) => Axiom::EquivalentClasses(
            parts
                .iter()
                .map(|c| map_concept(source, target, c, 0))
                .collect::<Option<Vec<_>>>()?,
        ),
        Axiom::DisjointClasses(parts) => Axiom::DisjointClasses(
            parts
                .iter()
                .map(|c| map_concept(source, target, c, 0))
                .collect::<Option<Vec<_>>>()?,
        ),
        Axiom::SubObjectPropertyOf(sub, sup) => {
            let mapped_sub = match sub {
                SubRoleExpression::Role(r) => {
                    SubRoleExpression::Role(map_role(source, target, *r)?)
                }
                SubRoleExpression::Chain(roles) => SubRoleExpression::Chain(
                    roles
                        .iter()
                        .map(|r| map_role(source, target, *r))
                        .collect::<Option<Vec<_>>>()?,
                ),
            };
            Axiom::SubObjectPropertyOf(mapped_sub, map_role(source, target, *sup)?)
        }
        Axiom::EquivalentObjectProperties(roles) => Axiom::EquivalentObjectProperties(
            roles
                .iter()
                .map(|r| map_role(source, target, *r))
                .collect::<Option<Vec<_>>>()?,
        ),
        Axiom::DisjointObjectProperties(roles) => Axiom::DisjointObjectProperties(
            roles
                .iter()
                .map(|r| map_role(source, target, *r))
                .collect::<Option<Vec<_>>>()?,
        ),
        Axiom::InverseObjectProperties(a, b) => Axiom::InverseObjectProperties(
            map_role(source, target, *a)?,
            map_role(source, target, *b)?,
        ),
        Axiom::ObjectPropertyDomain(r, c) => Axiom::ObjectPropertyDomain(
            map_role(source, target, *r)?,
            map_concept(source, target, c, 0)?,
        ),
        Axiom::ObjectPropertyRange(r, c) => Axiom::ObjectPropertyRange(
            map_role(source, target, *r)?,
            map_concept(source, target, c, 0)?,
        ),
        Axiom::FunctionalObjectProperty(r) => {
            Axiom::FunctionalObjectProperty(map_role(source, target, *r)?)
        }
        Axiom::InverseFunctionalObjectProperty(r) => {
            Axiom::InverseFunctionalObjectProperty(map_role(source, target, *r)?)
        }
        Axiom::ReflexiveObjectProperty(r) => {
            Axiom::ReflexiveObjectProperty(map_role(source, target, *r)?)
        }
        Axiom::IrreflexiveObjectProperty(r) => {
            Axiom::IrreflexiveObjectProperty(map_role(source, target, *r)?)
        }
        Axiom::SymmetricObjectProperty(r) => {
            Axiom::SymmetricObjectProperty(map_role(source, target, *r)?)
        }
        Axiom::AsymmetricObjectProperty(r) => {
            Axiom::AsymmetricObjectProperty(map_role(source, target, *r)?)
        }
        Axiom::TransitiveObjectProperty(r) => {
            Axiom::TransitiveObjectProperty(map_role(source, target, *r)?)
        }
        Axiom::ClassAssertion(c, i) => Axiom::ClassAssertion(
            map_concept(source, target, c, 0)?,
            map_individual(source, target, *i)?,
        ),
        Axiom::ObjectPropertyAssertion(r, a, b) => Axiom::ObjectPropertyAssertion(
            map_role(source, target, *r)?,
            map_individual(source, target, *a)?,
            map_individual(source, target, *b)?,
        ),
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => Axiom::NegativeObjectPropertyAssertion(
            map_role(source, target, *r)?,
            map_individual(source, target, *a)?,
            map_individual(source, target, *b)?,
        ),
        Axiom::SameIndividual(inds) => Axiom::SameIndividual(
            inds.iter()
                .map(|i| map_individual(source, target, *i))
                .collect::<Option<Vec<_>>>()?,
        ),
        Axiom::DifferentIndividuals(inds) => Axiom::DifferentIndividuals(
            inds.iter()
                .map(|i| map_individual(source, target, *i))
                .collect::<Option<Vec<_>>>()?,
        ),
        Axiom::DataPropertyAssertion(p, i, lit) => Axiom::DataPropertyAssertion(
            map_data_property(source, target, *p)?,
            map_individual(source, target, *i)?,
            lit.clone(),
        ),
        Axiom::NegativeDataPropertyAssertion(p, i, lit) => Axiom::NegativeDataPropertyAssertion(
            map_data_property(source, target, *p)?,
            map_individual(source, target, *i)?,
            lit.clone(),
        ),
        Axiom::DataPropertyDomain(p, c) => Axiom::DataPropertyDomain(
            map_data_property(source, target, *p)?,
            map_concept(source, target, c, 0)?,
        ),
        Axiom::DataPropertyRange(p, range) => {
            if !validate_data_range_depth(range) {
                return None;
            }
            Axiom::DataPropertyRange(map_data_property(source, target, *p)?, range.clone())
        }
        Axiom::FunctionalDataProperty(p) => {
            Axiom::FunctionalDataProperty(map_data_property(source, target, *p)?)
        }
        Axiom::SubDataPropertyOf(a, b) => Axiom::SubDataPropertyOf(
            map_data_property(source, target, *a)?,
            map_data_property(source, target, *b)?,
        ),
        Axiom::EquivalentDataProperties(props) => Axiom::EquivalentDataProperties(
            props
                .iter()
                .map(|p| map_data_property(source, target, *p))
                .collect::<Option<Vec<_>>>()?,
        ),
        Axiom::DisjointDataProperties(props) => Axiom::DisjointDataProperties(
            props
                .iter()
                .map(|p| map_data_property(source, target, *p))
                .collect::<Option<Vec<_>>>()?,
        ),
        Axiom::DatatypeDefinition(dt, range) => {
            if !validate_data_range_depth(range) {
                return None;
            }
            Axiom::DatatypeDefinition(dt.clone(), range.clone())
        }
        Axiom::HasKey(c, roles, props) => Axiom::HasKey(
            map_concept(source, target, c, 0)?,
            roles
                .iter()
                .map(|r| map_role(source, target, *r))
                .collect::<Option<Vec<_>>>()?,
            props
                .iter()
                .map(|p| map_data_property(source, target, *p))
                .collect::<Option<Vec<_>>>()?,
        ),
        Axiom::DlSafeRule(rule) => Axiom::DlSafeRule(DlSafeRule {
            body: rule
                .body
                .iter()
                .map(|a| map_atom(source, target, literals, a))
                .collect::<Option<Vec<_>>>()?,
            head: rule
                .head
                .iter()
                .map(|a| map_atom(source, target, literals, a))
                .collect::<Option<Vec<_>>>()?,
            num_vars: rule.num_vars,
        }),
    })
}

fn map_canonical_expression(
    source: &Ontology,
    target: &Ontology,
    expr: &Concept,
) -> Option<Concept> {
    let mapped = map_concept(source, target, expr, 0)?;
    match mapped {
        Concept::Top | Concept::Bottom => Some(mapped),
        other => canonical_expression(&other),
    }
}

fn map_expression_consequence(
    source: &Ontology,
    target: &Ontology,
    consequence: &ExpressionConsequence,
) -> Option<ExpressionConsequence> {
    match consequence {
        ExpressionConsequence::Subsumption { sub, sup } => {
            Some(ExpressionConsequence::Subsumption {
                sub: map_canonical_expression(source, target, sub)?,
                sup: map_canonical_expression(source, target, sup)?,
            })
        }
        ExpressionConsequence::Instance { individual, class } => {
            if !source.interner().is_named_individual(*individual) {
                return None;
            }
            Some(ExpressionConsequence::Instance {
                individual: map_individual(source, target, *individual)?,
                class: map_canonical_expression(source, target, class)?,
            })
        }
    }
}

fn map_named_consequence(
    source: &Ontology,
    target: &Ontology,
    consequence: &NamedConsequence,
) -> Option<NamedConsequence> {
    match *consequence {
        NamedConsequence::Subsumption { sub, sup } => {
            let sub = map_concept_name(source, target, sub)?;
            let sup = map_concept_name(source, target, sup)?;
            (public_named_class(target, sub) && public_named_class(target, sup))
                .then_some(NamedConsequence::Subsumption { sub, sup })
        }
        NamedConsequence::Instance { individual, class } => {
            if !source.interner().is_named_individual(individual) {
                return None;
            }
            let individual = map_individual(source, target, individual)?;
            let class = map_concept_name(source, target, class)?;
            (target.interner().is_named_individual(individual) && public_named_class(target, class))
                .then_some(NamedConsequence::Instance { individual, class })
        }
    }
}

fn map_cited_supports(
    source: &Ontology,
    target: &Ontology,
    cited_axioms: impl IntoIterator<Item = AxiomId>,
) -> BTreeMap<AxiomId, AxiomId> {
    let mut target_index: FxMap<&Axiom, AxiomId> = FxMap::default();
    for (id, axiom) in target.axioms() {
        target_index.entry(axiom).or_insert(id);
    }
    let literals = build_literal_lookup(target);
    let mut mapped = BTreeMap::new();
    for source_id in cited_axioms {
        let Some(source_axiom) = source.axiom(source_id) else {
            continue;
        };
        let Some(translated) = map_axiom(source, target, &literals, source_axiom) else {
            continue;
        };
        if let Some(&target_id) = target_index.get(&translated) {
            mapped.insert(source_id, target_id);
        }
    }
    mapped
}

#[derive(Clone, Debug)]
struct IndexedExpressionEntry {
    consequence: ExpressionConsequence,
    support: BTreeSet<AxiomId>,
}

/// Inverted support index over certified object-expression consequences.
///
/// Built from immutable `certified_consequence` and `certified_support` fields
/// so caller modifications to diagnostic fields cannot suppress invalidation.
#[derive(Clone, Debug)]
pub struct ExpressionSupportIndex {
    source: Arc<Ontology>,
    entries: Vec<IndexedExpressionEntry>,
    by_axiom: BTreeMap<AxiomId, Vec<usize>>,
}

/// Diagnostics and rebound certificates after transitioning an
/// [`ExpressionSupportIndex`] (and optional [`ConservativeDefinition`]s) to a
/// new ontology snapshot.
#[derive(Clone, Debug)]
pub struct ExpressionRetentionReport {
    pub base_consistency: Consistency,
    pub base_checked: bool,
    pub retained_closures: Vec<VerifiedExpressionClosure>,
    pub retained_definitions: Vec<ConservativeDefinition>,
    pub considered_closures: usize,
    pub invalidated_base: usize,
    pub invalidated_missing_support: usize,
    pub invalidated_signature: usize,
    pub invalidated_now_asserted: usize,
    pub invalidated_unsatisfiable_antecedent: usize,
    pub invalidated_replay_failed: usize,
    pub unknown_antecedents: usize,
    pub unknown_replays: usize,
    pub considered_definitions: usize,
    pub invalidated_definitions_base: usize,
    pub invalidated_definitions_collision: usize,
    pub invalidated_definitions_signature: usize,
    pub invalidated_definitions_insufficient_contexts: usize,
    pub invalidated_definitions_no_gain: usize,
    pub invalidated_definitions_unsatisfiable: usize,
    pub invalidated_definitions_universal: usize,
    pub invalidated_definitions_equivalent: usize,
    pub unknown_definition_checks: usize,
    pub workload_limit_reached: bool,
    pub reasoner_call_limit_reached: bool,
    pub proof_node_limit_reached: bool,
    target: Arc<Ontology>,
}

impl ExpressionRetentionReport {
    /// Whether every indexed closure and supplied definition was evaluated on a
    /// decided-Consistent target without unresolved outcomes or budget stops.
    pub fn complete(&self) -> bool {
        self.base_checked
            && self.base_consistency == Consistency::Consistent
            && !self.workload_limit_reached
            && !self.reasoner_call_limit_reached
            && !self.proof_node_limit_reached
            && self.unknown_antecedents == 0
            && self.unknown_replays == 0
            && self.unknown_definition_checks == 0
            && self.invalidated_replay_failed == 0
    }

    pub fn matches_target(&self, ontology: &Ontology) -> bool {
        same_snapshot(&self.target, ontology)
    }

    fn new(target: Arc<Ontology>, closures: usize, definitions: usize) -> Self {
        Self {
            base_consistency: Consistency::Unknown,
            base_checked: false,
            retained_closures: Vec::new(),
            retained_definitions: Vec::new(),
            considered_closures: closures,
            invalidated_base: 0,
            invalidated_missing_support: 0,
            invalidated_signature: 0,
            invalidated_now_asserted: 0,
            invalidated_unsatisfiable_antecedent: 0,
            invalidated_replay_failed: 0,
            unknown_antecedents: 0,
            unknown_replays: 0,
            considered_definitions: definitions,
            invalidated_definitions_base: 0,
            invalidated_definitions_collision: 0,
            invalidated_definitions_signature: 0,
            invalidated_definitions_insufficient_contexts: 0,
            invalidated_definitions_no_gain: 0,
            invalidated_definitions_unsatisfiable: 0,
            invalidated_definitions_universal: 0,
            invalidated_definitions_equivalent: 0,
            unknown_definition_checks: 0,
            workload_limit_reached: false,
            reasoner_call_limit_reached: false,
            proof_node_limit_reached: false,
            target,
        }
    }

    fn sync_budget(&mut self, budget: &ExpressionBudget) {
        self.reasoner_call_limit_reached = budget.reasoner_call_limit_reached;
        self.proof_node_limit_reached = budget.proof_node_limit_reached;
    }
}

impl ExpressionSupportIndex {
    /// Build an inverted support index over all certified consequences in `report`.
    pub fn from_report(report: &ExpressionDiscoveryReport) -> Result<Self, ReasonerError> {
        let source = Arc::clone(report.source_arc());
        let mut entries = Vec::with_capacity(report.closures.len());
        let mut by_axiom: BTreeMap<AxiomId, Vec<usize>> = BTreeMap::new();
        for (idx, closure) in report.closures.iter().enumerate() {
            if !same_snapshot(closure.source_arc(), &source) {
                return Err(ReasonerError::InvalidArgument(
                    "closure certificate snapshot differs from discovery report source".into(),
                ));
            }
            let support = closure.certified_support();
            if support.is_empty() || support.iter().any(|id| source.axiom(*id).is_none()) {
                return Err(ReasonerError::InvalidArgument(
                    "closure certificate has empty or out-of-bounds original support".into(),
                ));
            }
            for &axiom_id in support {
                by_axiom.entry(axiom_id).or_default().push(idx);
            }
            entries.push(IndexedExpressionEntry {
                consequence: closure.certified_consequence().clone(),
                support: support.clone(),
            });
        }
        Ok(Self {
            source,
            entries,
            by_axiom,
        })
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn matches_source(&self, ontology: &Ontology) -> bool {
        same_snapshot(&self.source, ontology)
    }

    /// Indices of indexed closures whose certified support cites `axiom`.
    pub fn closures_for_axiom(&self, axiom: AxiomId) -> &[usize] {
        self.by_axiom.get(&axiom).map_or(&[], Vec::as_slice)
    }

    /// Support-indexed set of closure indices invalidated when `removed` source
    /// `AxiomId`s are deleted. Runs in time proportional to the affected
    /// postings without invoking the reasoner.
    pub fn invalidated_by_removed_axioms(&self, removed: &BTreeSet<AxiomId>) -> BTreeSet<usize> {
        let mut invalidated = BTreeSet::new();
        for id in removed {
            if let Some(indices) = self.by_axiom.get(id) {
                invalidated.extend(indices.iter().copied());
            }
        }
        invalidated
    }

    /// Retain and rebind surviving expression consequences onto `target`.
    pub fn retain_for_snapshot(
        &self,
        target: &Ontology,
        budget: &mut ExpressionBudget,
    ) -> Result<ExpressionRetentionReport, ReasonerError> {
        self.retain_with_definitions(
            &[],
            target,
            None,
            std::iter::empty(),
            NamingOptions::default(),
            budget,
            None,
        )
    }

    /// Cancellation-aware retention of BOTH expression consequences and
    /// previously selected conservative definitions onto `target`.
    ///
    /// If `target_workload` is `Some(queries)` (expressed in `target`'s
    /// signature), definitions are also re-scored for non-overlapping
    /// multi-context gain on `target_workload`. If `None`, definitions retain
    /// their recorded workload counts provided their name does not collide with
    /// `target` (or `reserved_iris`), their expression remains satisfiable,
    /// non-universal, and non-equivalent to any named class in `target`, and at
    /// least two certified contexts survive on `target`.
    #[allow(clippy::too_many_arguments)]
    pub fn retain_with_definitions<'a>(
        &self,
        definitions: &[ConservativeDefinition],
        target: &Ontology,
        target_workload: Option<&[ExpressionConsequence]>,
        reserved_iris: impl IntoIterator<Item = &'a str>,
        naming_options: NamingOptions,
        budget: &mut ExpressionBudget,
        cancel: Option<&CancellationToken>,
    ) -> Result<ExpressionRetentionReport, ReasonerError> {
        check_cancel(cancel)?;
        if !target.imports().is_empty() {
            return Err(ReasonerError::InvalidArgument(
                "support-indexed retention requires a materialized target ontology without unresolved imports"
                    .into(),
            ));
        }
        let target_arc = Arc::new(target.clone());
        let mut report = ExpressionRetentionReport::new(
            Arc::clone(&target_arc),
            self.entries.len(),
            definitions.len(),
        );
        if !budget.consume_call() {
            report.sync_budget(budget);
            return Ok(report);
        }
        let mut base = AlchReasoner::new(target.clone())?;
        report.base_consistency = check_consistency(&mut base, cancel)?;
        report.base_checked = true;
        if report.base_consistency != Consistency::Consistent {
            report.invalidated_base = self.entries.len();
            report.invalidated_definitions_base = definitions.len();
            report.sync_budget(budget);
            return Ok(report);
        }

        // Support-indexed pre-filter: translate only source axioms actually cited
        // by at least one indexed closure, then mark any closure with a missing
        // premise before touching the reasoner.
        let support_map = map_cited_supports(&self.source, target, self.by_axiom.keys().copied());
        let mut missing = vec![false; self.entries.len()];
        for (&source_id, dependents) in &self.by_axiom {
            if !support_map.contains_key(&source_id) {
                for &idx in dependents {
                    missing[idx] = true;
                }
            }
        }

        let mut antecedent_cache: BTreeMap<String, ExpressionCheck> = BTreeMap::new();
        for (idx, entry) in self.entries.iter().enumerate() {
            check_cancel(cancel)?;
            if missing[idx] {
                report.invalidated_missing_support += 1;
                continue;
            }
            let Some(mapped_consequence) =
                map_expression_consequence(&self.source, target, &entry.consequence)
            else {
                report.invalidated_signature += 1;
                continue;
            };
            if !valid_query(target, &mapped_consequence) {
                report.invalidated_signature += 1;
                continue;
            }
            if asserted(target, &mapped_consequence) {
                report.invalidated_now_asserted += 1;
                continue;
            }
            if let ExpressionConsequence::Subsumption { sub, .. } = &mapped_consequence {
                let key = expression_key(sub);
                let status = if let Some(&cached) = antecedent_cache.get(&key) {
                    cached
                } else {
                    let status = check_expression_satisfiability(target, sub, budget, cancel)?;
                    antecedent_cache.insert(key, status);
                    status
                };
                match status {
                    ExpressionCheck::No => {
                        report.invalidated_unsatisfiable_antecedent += 1;
                        continue;
                    }
                    ExpressionCheck::Unknown => {
                        report.unknown_antecedents += 1;
                        continue;
                    }
                    ExpressionCheck::Limit => break,
                    ExpressionCheck::Yes => {}
                }
            }
            let target_support: BTreeSet<AxiomId> =
                entry.support.iter().map(|id| support_map[id]).collect();
            if !budget.consume_call() {
                break;
            }
            let subset = ontology_with_subset(target, &target_support);
            let half_remaining = budget.remaining_proof_nodes() / 2;
            match refute_with_cancel(&subset, &mapped_consequence, half_remaining, cancel)? {
                Refutation::Proved(replay) => {
                    let rebound_support: BTreeSet<AxiomId> = replay
                        .used_axioms()
                        .into_iter()
                        .filter(|id| target.axiom(*id).is_some())
                        .collect();
                    if rebound_support.is_empty() || !rebound_support.is_subset(&target_support) {
                        report.invalidated_replay_failed += 1;
                        continue;
                    }
                    let nodes = replay.graph.len().saturating_mul(2);
                    if !budget.retain_proofs(nodes) {
                        break;
                    }
                    let full_proof = Proof {
                        root: replay.root,
                        graph: replay.graph.clone(),
                        ontology: denial_ontology(target, &mapped_consequence),
                        clause_sources: replay.clause_sources.clone(),
                        source_origins: replay.source_origins.clone(),
                    };
                    report
                        .retained_closures
                        .push(VerifiedExpressionClosure::from_rebound(
                            mapped_consequence,
                            rebound_support,
                            full_proof,
                            *replay,
                            Arc::clone(&target_arc),
                        ));
                }
                Refutation::Countermodel | Refutation::MissingProof => {
                    report.invalidated_replay_failed += 1;
                }
                Refutation::Unknown => {
                    report.unknown_replays += 1;
                }
                Refutation::ProofLimit => {
                    budget.proof_node_limit_reached = true;
                    break;
                }
            }
        }

        if !definitions.is_empty()
            && !budget.reasoner_call_limit_reached
            && !budget.proof_node_limit_reached
        {
            self.retain_definitions_into(
                definitions,
                target,
                target_workload,
                reserved_iris,
                naming_options,
                budget,
                cancel,
                &mut report,
            )?;
        }

        report.sync_budget(budget);
        Ok(report)
    }

    #[allow(clippy::too_many_arguments)]
    fn retain_definitions_into<'a>(
        &self,
        definitions: &[ConservativeDefinition],
        target: &Ontology,
        target_workload: Option<&[ExpressionConsequence]>,
        reserved_iris: impl IntoIterator<Item = &'a str>,
        naming_options: NamingOptions,
        budget: &mut ExpressionBudget,
        cancel: Option<&CancellationToken>,
        report: &mut ExpressionRetentionReport,
    ) -> Result<(), ReasonerError> {
        let validated_workload = if let Some(queries) = target_workload {
            let mut unique = BTreeMap::new();
            let mut nodes = 0usize;
            for query in queries {
                if let ExpressionConsequence::Instance { individual, .. } = query
                    && !target.interner().is_named_individual(*individual)
                {
                    return Err(ReasonerError::InvalidArgument(
                        "target naming workload requires named individuals in target signature"
                            .into(),
                    ));
                }
                for root in query_roots(query) {
                    let mut pending = vec![(root, 0usize)];
                    while let Some((concept, depth)) = pending.pop() {
                        if nodes >= naming_options.max_workload_ast_nodes || depth > 64 {
                            report.workload_limit_reached = true;
                            return Ok(());
                        }
                        nodes += 1;
                        if !matches!(
                            concept,
                            Concept::Top
                                | Concept::Bottom
                                | Concept::Named(_)
                                | Concept::Not(_)
                                | Concept::And(_)
                                | Concept::Or(_)
                                | Concept::Exists(_, _)
                                | Concept::Forall(_, _)
                        ) {
                            return Err(ReasonerError::InvalidArgument(
                                "target naming workload is outside the expression query language"
                                    .into(),
                            ));
                        }
                        let kids = crate::expression_naming::children(concept);
                        if kids.len() > naming_options.max_workload_ast_nodes.saturating_sub(nodes)
                        {
                            report.workload_limit_reached = true;
                            return Ok(());
                        }
                        pending.extend(kids.iter().map(|c| (c, depth + 1)));
                    }
                    let mut pending = vec![root];
                    while let Some(concept) = pending.pop() {
                        let ok = match concept {
                            Concept::Named(name) => {
                                target.interner().is_public_concept(*name)
                                    && target.interner().resolve_concept(*name).is_some()
                            }
                            Concept::Exists(role, _) | Concept::Forall(role, _) => {
                                matches!(role, Role::Top)
                                    || role.name().is_some_and(|name| {
                                        target.interner().is_public_role(name)
                                            && target.interner().resolve_role(name).is_some()
                                    })
                            }
                            _ => true,
                        };
                        if !ok {
                            return Err(ReasonerError::InvalidArgument(
                                "target naming workload mentions a name outside target signature"
                                    .into(),
                            ));
                        }
                        pending.extend(crate::expression_naming::children(concept));
                    }
                }
                let canonical = canonical_query(query);
                let key = naming_query_key(&canonical);
                let count = unique.len();
                if let std::collections::btree_map::Entry::Vacant(entry) = unique.entry(key) {
                    if count >= naming_options.max_workload_contexts {
                        report.workload_limit_reached = true;
                        return Ok(());
                    }
                    entry.insert(canonical);
                }
            }
            Some(unique.into_values().collect::<Vec<_>>())
        } else {
            None
        };

        let mut reserved = datatype_iris(target);
        reserved.extend(reserved_iris.into_iter().map(str::to_owned));
        let mut occupied = Vec::new();
        let certified_queries: Vec<_> = report
            .retained_closures
            .iter()
            .map(VerifiedExpressionClosure::certified_consequence)
            .collect();

        for def in definitions {
            check_cancel(cancel)?;
            if report.retained_definitions.len() >= naming_options.max_definitions {
                break;
            }
            if iri_collides_with_source(target, &def.name_iri)
                || !reserved.insert(def.name_iri.clone())
            {
                report.invalidated_definitions_collision += 1;
                continue;
            }
            let Some(mapped_expr) = map_canonical_expression(&self.source, target, &def.expression)
            else {
                report.invalidated_definitions_signature += 1;
                continue;
            };
            if matches!(
                mapped_expr,
                Concept::Top | Concept::Bottom | Concept::Named(_)
            ) || !valid_old_signature(target, &mapped_expr)
            {
                report.invalidated_definitions_signature += 1;
                continue;
            }
            let certified_contexts = certified_queries
                .iter()
                .copied()
                .filter(|query| {
                    query_roots(query)
                        .iter()
                        .any(|root| contains(root, &mapped_expr))
                })
                .map(naming_query_key)
                .collect::<BTreeSet<_>>()
                .len();
            if certified_contexts < 2 {
                report.invalidated_definitions_insufficient_contexts += 1;
                continue;
            }
            let cost = expression_cost(&mapped_expr);
            let (occ_count, ctx_count, score, matched_occs) =
                if let Some(workload) = &validated_workload {
                    let matched = occurrences(workload, &mapped_expr, &occupied);
                    let ctx = context_count(&matched);
                    let g = gain(cost, matched.len());
                    if ctx < 2 || g == 0 {
                        report.invalidated_definitions_no_gain += 1;
                        continue;
                    }
                    (matched.len(), ctx, g, matched)
                } else {
                    if def.contexts < 2 || def.gain == 0 {
                        report.invalidated_definitions_no_gain += 1;
                        continue;
                    }
                    (def.occurrences, def.contexts, def.gain, Vec::new())
                };

            match check_expression_satisfiability(target, &mapped_expr, budget, cancel)? {
                ExpressionCheck::Yes => {}
                ExpressionCheck::No => {
                    report.invalidated_definitions_unsatisfiable += 1;
                    continue;
                }
                ExpressionCheck::Unknown => {
                    report.unknown_definition_checks += 1;
                    continue;
                }
                ExpressionCheck::Limit => break,
            }
            let top_query = ExpressionConsequence::Subsumption {
                sub: Concept::Top,
                sup: mapped_expr.clone(),
            };
            match check_expression_entailment(target, &top_query, budget, cancel)? {
                ExpressionCheck::No => {}
                ExpressionCheck::Yes => {
                    report.invalidated_definitions_universal += 1;
                    continue;
                }
                ExpressionCheck::Unknown => {
                    report.unknown_definition_checks += 1;
                    continue;
                }
                ExpressionCheck::Limit => break,
            }
            let mut equivalent = false;
            let mut unresolved = false;
            for raw in 0..target.interner().concept_count() {
                let named = Concept::Named(ConceptName::from_raw(raw as u32));
                if !valid_old_signature(target, &named) {
                    continue;
                }
                let forward = ExpressionConsequence::Subsumption {
                    sub: mapped_expr.clone(),
                    sup: named.clone(),
                };
                match check_expression_entailment(target, &forward, budget, cancel)? {
                    ExpressionCheck::No => continue,
                    ExpressionCheck::Unknown => {
                        report.unknown_definition_checks += 1;
                        unresolved = true;
                        break;
                    }
                    ExpressionCheck::Limit => {
                        unresolved = true;
                        break;
                    }
                    ExpressionCheck::Yes => {}
                }
                let reverse = ExpressionConsequence::Subsumption {
                    sub: named,
                    sup: mapped_expr.clone(),
                };
                match check_expression_entailment(target, &reverse, budget, cancel)? {
                    ExpressionCheck::Yes => {
                        equivalent = true;
                        break;
                    }
                    ExpressionCheck::No => {}
                    ExpressionCheck::Unknown => {
                        report.unknown_definition_checks += 1;
                        unresolved = true;
                        break;
                    }
                    ExpressionCheck::Limit => {
                        unresolved = true;
                        break;
                    }
                }
            }
            if equivalent {
                report.invalidated_definitions_equivalent += 1;
                continue;
            }
            if unresolved {
                if budget.reasoner_call_limit_reached {
                    break;
                }
                continue;
            }
            occupied.extend(matched_occs);
            report.retained_definitions.push(ConservativeDefinition {
                name_iri: def.name_iri.clone(),
                expression: mapped_expr,
                cost,
                occurrences: occ_count,
                contexts: ctx_count,
                certified_contexts,
                gain: score,
            });
        }
        Ok(())
    }
}

impl ExpressionDiscoveryReport {
    /// Construct a support-indexed retention view over this report's certified
    /// consequences.
    pub fn support_index(&self) -> Result<ExpressionSupportIndex, ReasonerError> {
        ExpressionSupportIndex::from_report(self)
    }
}

#[derive(Clone, Debug)]
struct IndexedNamedEntry {
    consequence: NamedConsequence,
    support: BTreeSet<AxiomId>,
    positive_replay: bool,
}

/// Inverted support index over certified named consequences from
/// [`crate::closure_discovery::discover_closures`].
#[derive(Clone, Debug)]
pub struct ClosureSupportIndex {
    source: Arc<Ontology>,
    entries: Vec<IndexedNamedEntry>,
    by_axiom: BTreeMap<AxiomId, Vec<usize>>,
}

/// Diagnostics and rebound named certificates after transitioning a
/// [`ClosureSupportIndex`] to a new ontology snapshot.
#[derive(Clone, Debug)]
pub struct NamedRetentionReport {
    pub base_consistency: Consistency,
    pub base_checked: bool,
    pub retained_closures: Vec<VerifiedClosure>,
    pub considered_closures: usize,
    pub invalidated_base: usize,
    pub invalidated_missing_support: usize,
    pub invalidated_signature: usize,
    pub invalidated_now_asserted: usize,
    pub invalidated_unsatisfiable_antecedent: usize,
    pub invalidated_replay_failed: usize,
    pub unknown_antecedents: usize,
    pub unknown_replays: usize,
    pub reasoner_calls: usize,
    pub reasoner_call_limit_reached: bool,
    target: Arc<Ontology>,
}

impl NamedRetentionReport {
    pub fn complete(&self) -> bool {
        self.base_checked
            && self.base_consistency == Consistency::Consistent
            && !self.reasoner_call_limit_reached
            && self.unknown_antecedents == 0
            && self.unknown_replays == 0
            && self.invalidated_replay_failed == 0
    }

    pub fn matches_target(&self, ontology: &Ontology) -> bool {
        same_snapshot(&self.target, ontology)
    }
}

impl ClosureSupportIndex {
    pub fn from_report(report: &DiscoveryReport) -> Result<Self, ReasonerError> {
        let source = Arc::clone(report.source_arc());
        let mut entries = Vec::with_capacity(report.closures.len());
        let mut by_axiom: BTreeMap<AxiomId, Vec<usize>> = BTreeMap::new();
        for (idx, closure) in report.closures.iter().enumerate() {
            if !same_snapshot(closure.source_arc(), &source) {
                return Err(ReasonerError::InvalidArgument(
                    "named closure snapshot differs from discovery report source".into(),
                ));
            }
            let support = closure.certified_support();
            if support.iter().any(|id| source.axiom(*id).is_none()) {
                return Err(ReasonerError::InvalidArgument(
                    "named closure certificate cites an out-of-bounds source axiom".into(),
                ));
            }
            for &axiom_id in support {
                by_axiom.entry(axiom_id).or_default().push(idx);
            }
            let positive_replay = closure
                .proof
                .graph
                .get(closure.proof.root)
                .is_some_and(|p| {
                    matches!(
                        p.justification,
                        crate::proof::Justification::CheckedImplicationClash { .. }
                    )
                });
            entries.push(IndexedNamedEntry {
                consequence: closure.certified_consequence().clone(),
                support: support.clone(),
                positive_replay,
            });
        }
        Ok(Self {
            source,
            entries,
            by_axiom,
        })
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn matches_source(&self, ontology: &Ontology) -> bool {
        same_snapshot(&self.source, ontology)
    }

    pub fn closures_for_axiom(&self, axiom: AxiomId) -> &[usize] {
        self.by_axiom.get(&axiom).map_or(&[], Vec::as_slice)
    }

    pub fn invalidated_by_removed_axioms(&self, removed: &BTreeSet<AxiomId>) -> BTreeSet<usize> {
        let mut invalidated = BTreeSet::new();
        for id in removed {
            if let Some(indices) = self.by_axiom.get(id) {
                invalidated.extend(indices.iter().copied());
            }
        }
        invalidated
    }

    /// Retain and rebind surviving named consequences onto `target`.
    pub fn retain_for_snapshot(
        &self,
        target: &Ontology,
        max_reasoner_calls: usize,
    ) -> Result<NamedRetentionReport, ReasonerError> {
        if !target.imports().is_empty() {
            return Err(ReasonerError::InvalidArgument(
                "named support retention requires a materialized target ontology".into(),
            ));
        }
        let target_arc = Arc::new(target.clone());
        let mut report = NamedRetentionReport {
            base_consistency: Consistency::Unknown,
            base_checked: false,
            retained_closures: Vec::new(),
            considered_closures: self.entries.len(),
            invalidated_base: 0,
            invalidated_missing_support: 0,
            invalidated_signature: 0,
            invalidated_now_asserted: 0,
            invalidated_unsatisfiable_antecedent: 0,
            invalidated_replay_failed: 0,
            unknown_antecedents: 0,
            unknown_replays: 0,
            reasoner_calls: 0,
            reasoner_call_limit_reached: false,
            target: Arc::clone(&target_arc),
        };
        if report.reasoner_calls >= max_reasoner_calls {
            report.reasoner_call_limit_reached = true;
            return Ok(report);
        }
        report.reasoner_calls += 1;
        let session = crate::services::ReasonerSession::from_ontology(target.clone())?;
        report.base_consistency = session.check_consistency();
        report.base_checked = true;
        if report.base_consistency != Consistency::Consistent {
            report.invalidated_base = self.entries.len();
            return Ok(report);
        }

        let support_map = map_cited_supports(&self.source, target, self.by_axiom.keys().copied());
        let mut missing = vec![false; self.entries.len()];
        for (&source_id, dependents) in &self.by_axiom {
            if !support_map.contains_key(&source_id) {
                for &idx in dependents {
                    missing[idx] = true;
                }
            }
        }

        let mut antecedent_cache: BTreeMap<ConceptName, crate::services::SatisfiabilityResult> =
            BTreeMap::new();
        for (idx, entry) in self.entries.iter().enumerate() {
            if missing[idx] {
                report.invalidated_missing_support += 1;
                continue;
            }
            let Some(mapped_consequence) =
                map_named_consequence(&self.source, target, &entry.consequence)
            else {
                report.invalidated_signature += 1;
                continue;
            };
            if !valid_consequence(target, &mapped_consequence) {
                report.invalidated_signature += 1;
                continue;
            }
            if asserted_named(target, &mapped_consequence) {
                report.invalidated_now_asserted += 1;
                continue;
            }
            if let NamedConsequence::Subsumption { sub, .. } = mapped_consequence {
                let sat = if let Some(&cached) = antecedent_cache.get(&sub) {
                    cached
                } else {
                    if report.reasoner_calls >= max_reasoner_calls {
                        report.reasoner_call_limit_reached = true;
                        break;
                    }
                    report.reasoner_calls += 1;
                    let sat = session.is_satisfiable(&Concept::Named(sub))?;
                    antecedent_cache.insert(sub, sat);
                    sat
                };
                match sat {
                    crate::services::SatisfiabilityResult::Unsatisfiable => {
                        report.invalidated_unsatisfiable_antecedent += 1;
                        continue;
                    }
                    crate::services::SatisfiabilityResult::Unknown => {
                        report.unknown_antecedents += 1;
                        continue;
                    }
                    crate::services::SatisfiabilityResult::Satisfiable => {}
                }
            }
            if report.reasoner_calls >= max_reasoner_calls {
                report.reasoner_call_limit_reached = true;
                break;
            }
            report.reasoner_calls += 1;
            let target_support: BTreeSet<AxiomId> =
                entry.support.iter().map(|id| support_map[id]).collect();
            let subset = ontology_with_subset(target, &target_support);
            match refute_with_positive(&subset, &mapped_consequence, entry.positive_replay)? {
                NamedRefutation::Proved(replay) => {
                    let rebound_support: BTreeSet<AxiomId> = replay
                        .used_axioms()
                        .into_iter()
                        .filter(|id| target.axiom(*id).is_some())
                        .collect();
                    if !rebound_support.is_subset(&target_support) {
                        report.invalidated_replay_failed += 1;
                        continue;
                    }
                    let full_proof = Proof {
                        root: replay.root,
                        graph: replay.graph.clone(),
                        ontology: denial_ontology_named(target, &mapped_consequence),
                        clause_sources: replay.clause_sources.clone(),
                        source_origins: replay.source_origins.clone(),
                    };
                    report.retained_closures.push(VerifiedClosure::from_rebound(
                        mapped_consequence,
                        rebound_support,
                        full_proof,
                        *replay,
                        Arc::clone(&target_arc),
                    ));
                }
                NamedRefutation::Countermodel | NamedRefutation::MissingProof => {
                    report.invalidated_replay_failed += 1;
                }
                NamedRefutation::Unknown => {
                    report.unknown_replays += 1;
                }
            }
        }
        Ok(report)
    }
}

impl DiscoveryReport {
    /// Construct a support-indexed retention view over this report's certified
    /// named consequences.
    pub fn support_index(&self) -> Result<ClosureSupportIndex, ReasonerError> {
        ClosureSupportIndex::from_report(self)
    }
}
