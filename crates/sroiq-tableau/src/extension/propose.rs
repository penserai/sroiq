use super::definitions::Definitions;
use super::{Budget, ExtensionLimits, ExtensionMiss, LocalDataAtom, TypeExtensionProposal};
use crate::CancellationToken;
use sroiq_syntax::datatype::constraints::finite_value_eq;
use sroiq_syntax::datatype::integer::{DEFAULT_INTEGER_INTERVAL_LIMIT, solve_integer_range};
use sroiq_syntax::datatype::joint::{
    JointDataLimits, JointIntegerOutcome, JointIntegerUnknown,
    solve_data_constraints_with_maxima_and_cancel,
};
use sroiq_syntax::datatype::{
    CheckerRegistry, DataRange, Datatype, Literal, is_xsd_string_datatype, plain_literal_parts,
};
use sroiq_syntax::{Axiom, Concept, ConceptName, DataPropertyName, Ontology, Role};
use std::collections::BTreeSet;
use std::sync::Arc;

#[derive(Clone)]
struct State {
    classes: BTreeSet<ConceptName>,
    pinned_true: BTreeSet<ConceptName>,
    pinned_false: BTreeSet<ConceptName>,
    data: Vec<LocalDataAtom>,
    choice: usize,
    definitions: Arc<Definitions>,
}

impl State {
    fn new(
        positive: ConceptName,
        negative: Option<ConceptName>,
        choice: usize,
        definitions: Arc<Definitions>,
    ) -> Option<Self> {
        if negative == Some(positive) {
            return None;
        }
        Some(Self {
            classes: BTreeSet::from([positive]),
            pinned_true: BTreeSet::from([positive]),
            pinned_false: negative.into_iter().collect(),
            data: Vec::new(),
            choice,
            definitions,
        })
    }

    fn contains_value(
        &self,
        property: DataPropertyName,
        value: &Literal,
        registry: &CheckerRegistry,
    ) -> bool {
        self.data.iter().any(|atom| {
            atom.property == property
                && (atom.value == *value
                    || finite_value_eq(&atom.value, value, registry).is_ok_and(|equal| equal))
        })
    }

    fn add_value(
        &mut self,
        property: DataPropertyName,
        value: Literal,
        registry: &CheckerRegistry,
        budget: &mut Budget<'_>,
    ) -> Result<bool, ExtensionMiss> {
        let canonical = normalize_witness_literal(value, registry)?;
        if self.contains_value(property, &canonical, registry) {
            return Ok(false);
        }
        let custom_bytes = match &canonical.datatype {
            Datatype::Custom(iri) => iri.len(),
            _ => 0,
        };
        budget.charge(
            std::mem::size_of::<LocalDataAtom>()
                .checked_add(canonical.lexical.len())
                .and_then(|n| n.checked_add(canonical.lang.as_ref().map_or(0, String::len)))
                .and_then(|n| n.checked_add(custom_bytes))
                .ok_or(ExtensionMiss::Budget)?,
        )?;
        if self.data.len() >= budget.limits.data_atoms {
            return Err(ExtensionMiss::Budget);
        }
        self.data.push(LocalDataAtom {
            property,
            value: canonical,
        });
        Ok(true)
    }
}

/// Produce a few deterministic candidates.  The verifier never trusts this
/// closure procedure, so an incomplete proposal is merely a miss.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn propose(
    source: Arc<Ontology>,
    registry: &CheckerRegistry,
    positive: ConceptName,
    negative: Option<ConceptName>,
    limits: ExtensionLimits,
    token: Option<&CancellationToken>,
) -> Result<Vec<TypeExtensionProposal>, ExtensionMiss> {
    let mut budget = Budget::new(limits, token);
    propose_with_budget(source, registry, positive, negative, &mut budget)
}

pub(crate) fn propose_with_budget(
    source: Arc<Ontology>,
    registry: &CheckerRegistry,
    positive: ConceptName,
    negative: Option<ConceptName>,
    budget: &mut Budget<'_>,
) -> Result<Vec<TypeExtensionProposal>, ExtensionMiss> {
    let limits = budget.limits;
    let interner = source.interner();
    if interner.resolve_concept(positive).is_none()
        || negative.is_some_and(|name| interner.resolve_concept(name).is_none())
        || interner.concept_count() > limits.classes
        || interner.data_property_count() > limits.data_properties
        || source.len() > limits.axioms
        || !source.imports_are_resolved()
    {
        return Ok(Vec::new());
    }

    let mut proposals = Vec::new();
    let definitions = Arc::new(Definitions::collect(&source, budget)?);
    for alternative in 0..limits.alternatives {
        let Some(mut state) = State::new(positive, negative, alternative, Arc::clone(&definitions))
        else {
            return Ok(Vec::new());
        };
        match close(&source, registry, &mut state, budget) {
            Ok(()) => {
                let classes = state.classes.into_iter().collect::<Vec<_>>();
                state.data.sort_by(|left, right| {
                    left.property
                        .cmp(&right.property)
                        .then_with(|| left.value.datatype.iri().cmp(right.value.datatype.iri()))
                        .then_with(|| left.value.lexical.cmp(&right.value.lexical))
                        .then_with(|| left.value.lang.cmp(&right.value.lang))
                });
                let proposal = TypeExtensionProposal {
                    source: Arc::clone(&source),
                    classes,
                    data: state.data,
                    positive,
                    negative,
                };
                if !proposals.iter().any(|prior: &TypeExtensionProposal| {
                    prior.classes == proposal.classes && prior.data == proposal.data
                }) {
                    proposals.push(proposal);
                }
            }
            Err(ExtensionMiss::Budget) => {
                budget.mark_exhausted();
                return Err(ExtensionMiss::Budget);
            }
            Err(ExtensionMiss::Cancelled) => return Err(ExtensionMiss::Cancelled),
            Err(_) => {}
        }
        budget.check()?;
    }
    Ok(proposals)
}

fn close(
    source: &Ontology,
    registry: &CheckerRegistry,
    state: &mut State,
    budget: &mut Budget<'_>,
) -> Result<(), ExtensionMiss> {
    let rounds = source
        .len()
        .checked_add(source.interner().concept_count())
        .and_then(|n| n.checked_mul(4))
        .ok_or(ExtensionMiss::Budget)?
        .max(1);
    for _ in 0..rounds {
        budget.step()?;
        let mut changed = false;
        for (_, axiom) in source.axioms() {
            budget.step()?;
            match axiom {
                Axiom::SubClassOf(left, right) => {
                    if eval(left, state, registry, budget, 0)?
                        && !eval(right, state, registry, budget, 0)?
                    {
                        changed |= make_true(right, state, registry, budget, 0)?;
                    }
                }
                Axiom::EquivalentClasses(expressions) => {
                    let any = expressions.iter().try_fold(false, |any, expression| {
                        Ok::<_, ExtensionMiss>(any || eval(expression, state, registry, budget, 0)?)
                    })?;
                    if any {
                        for expression in expressions {
                            if !eval(expression, state, registry, budget, 0)? {
                                changed |= make_true(expression, state, registry, budget, 0)?;
                            }
                        }
                    }
                }
                Axiom::DisjointClasses(expressions) => {
                    let mut count = 0usize;
                    for expression in expressions {
                        count += usize::from(eval(expression, state, registry, budget, 0)?);
                    }
                    if count > 1 {
                        return Err(ExtensionMiss::Violated);
                    }
                }
                Axiom::DataPropertyDomain(property, domain)
                    if state.data.iter().any(|atom| atom.property == *property) =>
                {
                    if !eval(domain, state, registry, budget, 0)? {
                        changed |= make_true(domain, state, registry, budget, 0)?;
                    }
                }
                Axiom::SubDataPropertyOf(sub, sup) => {
                    changed |= copy_property(*sub, *sup, state, registry, budget)?;
                }
                Axiom::EquivalentDataProperties(properties) => {
                    for &left in properties {
                        for &right in properties {
                            changed |= copy_property(left, right, state, registry, budget)?;
                        }
                    }
                }
                _ => {}
            }
        }
        if !changed {
            return Ok(());
        }
    }
    Err(ExtensionMiss::Budget)
}

fn copy_property(
    sub: DataPropertyName,
    sup: DataPropertyName,
    state: &mut State,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
) -> Result<bool, ExtensionMiss> {
    let values = state
        .data
        .iter()
        .filter(|atom| atom.property == sub)
        .map(|atom| atom.value.clone())
        .collect::<Vec<_>>();
    let mut changed = false;
    for value in values {
        changed |= state.add_value(sup, value, registry, budget)?;
    }
    Ok(changed)
}

fn eval(
    expression: &Concept,
    state: &State,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
    depth: usize,
) -> Result<bool, ExtensionMiss> {
    budget.node(depth)?;
    match expression {
        Concept::Top => Ok(true),
        Concept::Bottom | Concept::Nominal(_) => Ok(false),
        Concept::Named(name) => Ok(state.classes.contains(name)),
        Concept::Not(inner) => Ok(!eval(inner, state, registry, budget, depth + 1)?),
        Concept::And(children) => {
            for child in children {
                if !eval(child, state, registry, budget, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::Or(children) => {
            for child in children {
                if eval(child, state, registry, budget, depth + 1)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Concept::Exists(role, _) | Concept::Forall(role, _) if matches!(role, Role::Top) => {
            Err(ExtensionMiss::Unsupported)
        }
        Concept::Exists(..) | Concept::HasSelf(_) => Ok(false),
        Concept::Forall(..) => Ok(true),
        Concept::AtLeast(bound, role, _) => {
            if matches!(role, Role::Top) {
                Err(ExtensionMiss::Unsupported)
            } else {
                Ok(*bound == 0)
            }
        }
        Concept::AtMost(_, role, _) => {
            if matches!(role, Role::Top) {
                Err(ExtensionMiss::Unsupported)
            } else {
                Ok(true)
            }
        }
        Concept::DataSomeValuesFrom(property, range) => {
            any_matching(*property, range, state, registry, budget)
        }
        Concept::DataAllValuesFrom(property, range) => {
            all_matching(*property, range, state, registry, budget)
        }
        Concept::DataHasValue(property, value) => {
            Ok(state.contains_value(*property, value, registry))
        }
        Concept::DataMinCardinality(bound, property, range) => {
            Ok(count_matching(*property, range, state, registry, budget)? >= *bound as usize)
        }
        Concept::DataMaxCardinality(bound, property, range) => {
            Ok(count_matching(*property, range, state, registry, budget)? <= *bound as usize)
        }
    }
}

fn make_true(
    expression: &Concept,
    state: &mut State,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
    depth: usize,
) -> Result<bool, ExtensionMiss> {
    budget.node(depth)?;
    if eval(expression, state, registry, budget, depth + 1)? {
        return Ok(false);
    }
    match expression {
        Concept::Top => Ok(false),
        Concept::Bottom | Concept::Nominal(_) => Err(ExtensionMiss::Violated),
        Concept::Named(name) => {
            if state.pinned_false.contains(name) {
                return Err(ExtensionMiss::Violated);
            }
            Ok(state.classes.insert(*name))
        }
        Concept::Not(inner) => make_false(inner, state, registry, budget, depth + 1),
        Concept::And(children) => {
            let mut changed = false;
            for child in children {
                changed |= make_true(child, state, registry, budget, depth + 1)?;
            }
            Ok(changed)
        }
        Concept::Or(children) => {
            if children.is_empty() {
                return Err(ExtensionMiss::Violated);
            }
            for offset in 0..children.len() {
                let index = (state.choice + offset) % children.len();
                let mut candidate = state.clone();
                match make_true(
                    &children[index],
                    &mut candidate,
                    registry,
                    budget,
                    depth + 1,
                ) {
                    Ok(changed) => {
                        *state = candidate;
                        return Ok(changed);
                    }
                    Err(miss @ (ExtensionMiss::Budget | ExtensionMiss::Cancelled)) => {
                        return Err(miss);
                    }
                    Err(_) => {}
                }
            }
            Err(ExtensionMiss::Violated)
        }
        Concept::Exists(..) | Concept::HasSelf(_) => Err(ExtensionMiss::Unsupported),
        Concept::Forall(role, _) => {
            if matches!(role, Role::Top) {
                Err(ExtensionMiss::Unsupported)
            } else {
                Ok(false)
            }
        }
        Concept::AtLeast(bound, role, _) => {
            if matches!(role, Role::Top) || *bound > 0 {
                Err(ExtensionMiss::Unsupported)
            } else {
                Ok(false)
            }
        }
        Concept::AtMost(_, role, _) => {
            if matches!(role, Role::Top) {
                Err(ExtensionMiss::Unsupported)
            } else {
                Ok(false)
            }
        }
        Concept::DataSomeValuesFrom(property, range) => {
            let value = data_witness(*property, range, state, registry, budget)?
                .ok_or(ExtensionMiss::Unsupported)?;
            state.add_value(*property, value, registry, budget)
        }
        Concept::DataAllValuesFrom(property, range) => {
            if all_matching(*property, range, state, registry, budget)? {
                Ok(false)
            } else {
                Err(ExtensionMiss::Violated)
            }
        }
        Concept::DataHasValue(property, value) => {
            if !is_supported_source_literal(value, registry) {
                return Err(ExtensionMiss::Unsupported);
            }
            state.add_value(*property, value.clone(), registry, budget)
        }
        Concept::DataMinCardinality(bound, property, range) => {
            let mut changed = false;
            let needed = usize::try_from(*bound).map_err(|_| ExtensionMiss::Budget)?;
            if needed > budget.limits.data_atoms {
                return Err(ExtensionMiss::Budget);
            }
            let current = count_matching(*property, range, state, registry, budget)?;
            let missing = needed.saturating_sub(current);
            if missing > 0 {
                for candidate in
                    data_candidates(*property, range, state, registry, missing, budget)?
                {
                    if count_matching(*property, range, state, registry, budget)? >= needed {
                        break;
                    }
                    changed |= state.add_value(*property, candidate, registry, budget)?;
                }
            }
            if count_matching(*property, range, state, registry, budget)? < needed {
                return Err(ExtensionMiss::Unsupported);
            }
            Ok(changed)
        }
        Concept::DataMaxCardinality(_, _, _) => Ok(false),
    }
}

fn make_false(
    expression: &Concept,
    state: &mut State,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
    depth: usize,
) -> Result<bool, ExtensionMiss> {
    budget.node(depth)?;
    if !eval(expression, state, registry, budget, depth + 1)? {
        return Ok(false);
    }
    match expression {
        Concept::Top => Err(ExtensionMiss::Violated),
        Concept::Bottom | Concept::Nominal(_) => Ok(false),
        Concept::Named(name) => {
            if state.pinned_true.contains(name) {
                return Err(ExtensionMiss::Violated);
            }
            state.pinned_false.insert(*name);
            Ok(state.classes.remove(name))
        }
        Concept::Not(inner) => make_true(inner, state, registry, budget, depth + 1),
        Concept::And(children) => {
            for child in children {
                let mut candidate = state.clone();
                match make_false(child, &mut candidate, registry, budget, depth + 1) {
                    Ok(changed) => {
                        *state = candidate;
                        return Ok(changed);
                    }
                    Err(miss @ (ExtensionMiss::Budget | ExtensionMiss::Cancelled)) => {
                        return Err(miss);
                    }
                    Err(_) => {}
                }
            }
            Err(ExtensionMiss::Violated)
        }
        Concept::Or(children) => {
            let mut changed = false;
            for child in children {
                changed |= make_false(child, state, registry, budget, depth + 1)?;
            }
            Ok(changed)
        }
        Concept::Exists(..) | Concept::HasSelf(_) => Ok(false),
        Concept::Forall(..) | Concept::AtMost(..) => Err(ExtensionMiss::Unsupported),
        Concept::AtLeast(bound, role, _) => {
            if matches!(role, Role::Top) || *bound == 0 {
                Err(ExtensionMiss::Unsupported)
            } else {
                Ok(false)
            }
        }
        Concept::DataAllValuesFrom(property, range) => {
            let complement = DataRange::Complement(Box::new(range.clone()));
            let value = data_witness(*property, &complement, state, registry, budget)?
                .ok_or(ExtensionMiss::Unsupported)?;
            state.add_value(*property, value, registry, budget)
        }
        Concept::DataSomeValuesFrom(_, _)
        | Concept::DataHasValue(_, _)
        | Concept::DataMinCardinality(_, _, _)
        | Concept::DataMaxCardinality(_, _, _) => Err(ExtensionMiss::Unsupported),
    }
}

fn is_concrete_witness_datatype(datatype: &Datatype) -> bool {
    datatype.is_integer_family()
        || matches!(
            datatype,
            Datatype::Decimal
                | Datatype::OwlRational
                | Datatype::DateTime
                | Datatype::DateTimeStamp
                | Datatype::Boolean
                | Datatype::AnyUri
                | Datatype::XmlLiteral
                | Datatype::HexBinary
                | Datatype::Base64Binary
                | Datatype::Float
                | Datatype::Double
        )
        || is_xsd_string_datatype(datatype)
        || datatype.is_language_string()
}

fn is_supported_source_literal(value: &Literal, registry: &CheckerRegistry) -> bool {
    if value.datatype.is_language_string() {
        return value.is_valid_language_string();
    }
    if value.datatype == Datatype::PlainLiteral {
        return value.lang.is_none() && plain_literal_parts(&value.lexical).is_some();
    }
    is_concrete_witness_datatype(&value.datatype)
        && value.lang.is_none()
        && registry
            .checker_for(&value.datatype)
            .is_some_and(|checker| checker.is_valid_lexical(&value.lexical))
}

fn normalize_witness_literal(
    value: Literal,
    registry: &CheckerRegistry,
) -> Result<Literal, ExtensionMiss> {
    let concrete = match value.datatype {
        Datatype::OwlReal => Literal::typed(value.lexical, Datatype::Decimal),
        Datatype::RdfsLiteral => Literal::int_literal("0"),
        _ => value,
    };
    let canonical = registry.canonicalize_literal(&concrete);
    if !is_concrete_witness_datatype(&canonical.datatype) {
        return Err(ExtensionMiss::Unsupported);
    }
    if canonical.datatype.is_language_string() {
        if !canonical.is_valid_language_string() {
            return Err(ExtensionMiss::Unsupported);
        }
    } else if canonical.lang.is_some()
        || !registry
            .checker_for(&canonical.datatype)
            .is_some_and(|checker| checker.is_valid_lexical(&canonical.lexical))
    {
        return Err(ExtensionMiss::Unsupported);
    }
    Ok(canonical)
}

fn data_witness(
    property: DataPropertyName,
    range: &DataRange,
    state: &State,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
) -> Result<Option<Literal>, ExtensionMiss> {
    Ok(
        data_candidates(property, range, state, registry, 1, budget)?
            .into_iter()
            .next(),
    )
}

fn data_candidates(
    property: DataPropertyName,
    range: &DataRange,
    state: &State,
    registry: &CheckerRegistry,
    needed: usize,
    budget: &mut Budget<'_>,
) -> Result<Vec<Literal>, ExtensionMiss> {
    budget.step()?;
    if needed == 0 {
        return Ok(Vec::new());
    }
    let range = state.definitions.resolve(range, budget)?;
    let existing: Vec<Literal> = state
        .data
        .iter()
        .filter(|atom| atom.property == property)
        .map(|atom| atom.value.clone())
        .collect();
    if let Ok(domain) = solve_integer_range(&range, registry, DEFAULT_INTEGER_INTERVAL_LIMIT) {
        let mut excluded = existing;
        let mut candidates = Vec::with_capacity(needed.min(64));
        while candidates.len() < needed {
            budget.step()?;
            let Ok(Some(value)) = domain.pick_value(&excluded, registry) else {
                break;
            };
            excluded.push(value.clone());
            candidates.push(value);
        }
        return Ok(candidates);
    }

    let total_vars = needed
        .checked_add(existing.len())
        .ok_or(ExtensionMiss::Budget)?;
    if total_vars > 64 {
        return Ok(Vec::new());
    }
    let mut ranges = Vec::with_capacity(total_vars);
    for _ in 0..needed {
        ranges.push(range.clone());
    }
    for atom in &existing {
        ranges.push(DataRange::OneOf(vec![atom.clone()]));
    }
    let mut disequalities = Vec::new();
    for left in 0..needed {
        for right in (left + 1)..total_vars {
            disequalities.push((left, right));
        }
    }
    let limits = JointDataLimits {
        variables: 64,
        relations: 4_096,
        search_steps: 4_096,
        candidate_bytes: 65_536,
    };
    let mut cancelled = false;
    let outcome = solve_data_constraints_with_maxima_and_cancel(
        &ranges,
        &[],
        &disequalities,
        &[],
        registry,
        limits,
        &mut || {
            let is_cancelled = budget.check().is_err();
            cancelled |= is_cancelled;
            is_cancelled
        },
    );
    if cancelled
        || matches!(
            outcome,
            JointIntegerOutcome::Unknown(JointIntegerUnknown::Cancelled)
        )
    {
        return Err(ExtensionMiss::Cancelled);
    }
    let JointIntegerOutcome::Satisfiable(solution) = outcome else {
        return Ok(Vec::new());
    };
    let mut out = Vec::with_capacity(needed);
    for candidate in solution.values.into_iter().take(needed) {
        budget.step()?;
        let normalized = if candidate.datatype == Datatype::RdfsLiteral {
            let int_zero = Literal::int_literal("0");
            let empty_str = Literal::string_literal("");
            if range.satisfies(&int_zero, registry) == Ok(true) {
                int_zero
            } else if range.satisfies(&empty_str, registry) == Ok(true) {
                empty_str
            } else {
                return Ok(Vec::new());
            }
        } else {
            normalize_witness_literal(candidate, registry)?
        };
        if range.satisfies(&normalized, registry) != Ok(true) {
            return Ok(Vec::new());
        }
        out.push(normalized);
    }
    Ok(out)
}

fn range_check(
    range: &DataRange,
    value: &Literal,
    state: &State,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
) -> Result<bool, ExtensionMiss> {
    state
        .definitions
        .resolve(range, budget)?
        .satisfies(value, registry)
        .map_err(|_| ExtensionMiss::Unsupported)
}

fn any_matching(
    property: DataPropertyName,
    range: &DataRange,
    state: &State,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
) -> Result<bool, ExtensionMiss> {
    for atom in state.data.iter().filter(|atom| atom.property == property) {
        if range_check(range, &atom.value, state, registry, budget)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn all_matching(
    property: DataPropertyName,
    range: &DataRange,
    state: &State,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
) -> Result<bool, ExtensionMiss> {
    for atom in state.data.iter().filter(|atom| atom.property == property) {
        if !range_check(range, &atom.value, state, registry, budget)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn count_matching(
    property: DataPropertyName,
    range: &DataRange,
    state: &State,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
) -> Result<usize, ExtensionMiss> {
    let mut values: Vec<&Literal> = Vec::new();
    for atom in state.data.iter().filter(|atom| atom.property == property) {
        if range_check(range, &atom.value, state, registry, budget)?
            && !values
                .iter()
                .any(|prior| finite_value_eq(prior, &atom.value, registry).is_ok_and(|equal| equal))
        {
            values.push(&atom.value);
        }
    }
    Ok(values.len())
}
