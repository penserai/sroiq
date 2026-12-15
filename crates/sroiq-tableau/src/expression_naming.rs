//! Optional conservative abbreviations, selected using a separate query workload.
//!
//! Definitions never enter the source or a consequence proof. Every right-hand
//! side uses the original signature. Utility is AST storage saved after paying
//! for the definition, not measured reasoning time. The caller must freeze the
//! workload before discovery; this API cannot establish when bytes were chosen.

use crate::cancel::CancellationToken;
use crate::expression_discovery::{
    ExpressionBudget, ExpressionCheck, ExpressionConsequence, ExpressionDiscoveryReport,
    canonical_expression, check_cancel, check_expression_entailment,
    check_expression_satisfiability, expression_cost, expression_key, valid_old_signature,
};
use crate::{Consistency, ReasonerError};
use sroiq_syntax::{Concept, ConceptName, IndividualName, Ontology};
use std::collections::{BTreeMap, BTreeSet};

/// Independent bounds for optional naming and the supplied workload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NamingOptions {
    pub max_definitions: usize,
    pub max_workload_contexts: usize,
    pub max_workload_ast_nodes: usize,
}

impl Default for NamingOptions {
    fn default() -> Self {
        Self {
            max_definitions: 8,
            max_workload_contexts: 128,
            max_workload_ast_nodes: 65_536,
        }
    }
}

/// An export-only `name_iri ≡ expression` over the unchanged source signature.
/// Names are strings, not newly interned source IDs. No definition RHS mentions
/// another fresh name. `contexts` counts distinct workload queries, while
/// `certified_contexts` counts distinct source-certified consequences using E.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConservativeDefinition {
    pub name_iri: String,
    pub expression: Concept,
    pub cost: usize,
    pub occurrences: usize,
    pub contexts: usize,
    pub certified_contexts: usize,
    pub gain: usize,
}

/// Naming diagnostics. Rejection counters describe checks, not a partition of
/// all original candidates. Definitions carry no claim of faster query time.
#[derive(Clone, Debug)]
pub struct NamingReport {
    pub definitions: Vec<ConservativeDefinition>,
    pub candidates_considered: usize,
    pub workload_contexts: usize,
    pub duplicate_workload_contexts: usize,
    pub unknown_checks: usize,
    pub rejected_unsatisfiable: usize,
    pub rejected_universal: usize,
    pub rejected_equivalent: usize,
    pub rejected_insufficient_contexts: usize,
    pub rejected_no_gain: usize,
    pub redundant_conjuncts_removed: usize,
    pub definition_limit_reached: bool,
    pub workload_limit_reached: bool,
    pub reasoner_call_limit_reached: bool,
    pub proof_node_limit_reached: bool,
    pub discovery_complete: bool,
}

impl NamingReport {
    /// Completion only of this bounded naming procedure over the harvested
    /// candidates and supplied workload, never all possible useful definitions.
    pub fn complete(&self) -> bool {
        self.discovery_complete
            && self.unknown_checks == 0
            && !self.definition_limit_reached
            && !self.workload_limit_reached
            && !self.reasoner_call_limit_reached
            && !self.proof_node_limit_reached
    }

    fn new(discovery_complete: bool) -> Self {
        Self {
            definitions: Vec::new(),
            candidates_considered: 0,
            workload_contexts: 0,
            duplicate_workload_contexts: 0,
            unknown_checks: 0,
            rejected_unsatisfiable: 0,
            rejected_universal: 0,
            rejected_equivalent: 0,
            rejected_insufficient_contexts: 0,
            rejected_no_gain: 0,
            redundant_conjuncts_removed: 0,
            definition_limit_reached: false,
            workload_limit_reached: false,
            reasoner_call_limit_reached: false,
            proof_node_limit_reached: false,
            discovery_complete,
        }
    }

    fn sync_budget(&mut self, budget: &ExpressionBudget) {
        self.reasoner_call_limit_reached = budget.reasoner_call_limit_reached;
        self.proof_node_limit_reached = budget.proof_node_limit_reached;
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Occurrence {
    context: usize,
    path: Vec<usize>,
}

impl Occurrence {
    pub(crate) fn overlaps(&self, other: &Self) -> bool {
        self.context == other.context
            && (self.path.starts_with(&other.path) || other.path.starts_with(&self.path))
    }
}

pub(crate) fn children(concept: &Concept) -> &[Concept] {
    match concept {
        Concept::Not(inner) | Concept::Exists(_, inner) | Concept::Forall(_, inner) => {
            std::slice::from_ref(inner)
        }
        Concept::And(children) | Concept::Or(children) => children,
        _ => &[],
    }
}

pub(crate) fn query_roots(query: &ExpressionConsequence) -> Vec<&Concept> {
    match query {
        ExpressionConsequence::Subsumption { sub, sup } => vec![sub, sup],
        ExpressionConsequence::Instance { class, .. } => vec![class],
    }
}

pub(crate) fn query_key(query: &ExpressionConsequence) -> String {
    match query {
        ExpressionConsequence::Subsumption { sub, sup } => {
            format!("sub:{}:{}", expression_key(sub), expression_key(sup))
        }
        ExpressionConsequence::Instance { individual, class } => {
            format!("inst:{}:{}", individual.as_u32(), expression_key(class))
        }
    }
}

// Workload queries may use broader Boolean contexts than candidate expressions.
// This is structural canonicalization only, not equivalence mining.
pub(crate) fn canonical_workload_expression(expression: &Concept) -> Concept {
    match expression {
        Concept::And(parts) | Concept::Or(parts) => {
            let conjunction = matches!(expression, Concept::And(_));
            let mut unique = BTreeMap::new();
            for part in parts {
                let part = canonical_workload_expression(part);
                let flattened = match part {
                    Concept::And(parts) if conjunction => parts,
                    Concept::Or(parts) if !conjunction => parts,
                    other => vec![other],
                };
                for child in flattened {
                    unique.insert(expression_key(&child), child);
                }
            }
            let mut parts: Vec<_> = unique.into_values().collect();
            match parts.len() {
                0 => {
                    if conjunction {
                        Concept::Top
                    } else {
                        Concept::Bottom
                    }
                }
                1 => parts.remove(0),
                _ => {
                    if conjunction {
                        Concept::And(parts)
                    } else {
                        Concept::Or(parts)
                    }
                }
            }
        }
        Concept::Not(inner) => Concept::not(canonical_workload_expression(inner)),
        Concept::Exists(role, inner) => {
            Concept::exists(*role, canonical_workload_expression(inner))
        }
        Concept::Forall(role, inner) => {
            Concept::forall(*role, canonical_workload_expression(inner))
        }
        other => other.clone(),
    }
}

pub(crate) fn canonical_query(query: &ExpressionConsequence) -> ExpressionConsequence {
    match query {
        ExpressionConsequence::Subsumption { sub, sup } => ExpressionConsequence::Subsumption {
            sub: canonical_workload_expression(sub),
            sup: canonical_workload_expression(sup),
        },
        ExpressionConsequence::Instance { individual, class } => ExpressionConsequence::Instance {
            individual: *individual,
            class: canonical_workload_expression(class),
        },
    }
}

pub(crate) fn occurrences(
    workload: &[ExpressionConsequence],
    expression: &Concept,
    occupied: &[Occurrence],
) -> Vec<Occurrence> {
    let mut found = Vec::new();
    for (context, query) in workload.iter().enumerate() {
        for (root, concept) in query_roots(query).into_iter().enumerate() {
            let mut pending = vec![(concept, vec![root])];
            while let Some((current, path)) = pending.pop() {
                if current == expression {
                    let occurrence = Occurrence { context, path };
                    if !occupied.iter().any(|old| old.overlaps(&occurrence)) {
                        found.push(occurrence);
                    }
                    // Count a maximal occurrence once, never its descendants.
                    continue;
                }
                for (index, child) in children(current).iter().enumerate().rev() {
                    let mut next = path.clone();
                    next.push(index);
                    pending.push((child, next));
                }
            }
        }
    }
    found
}

pub(crate) fn context_count(occurrences: &[Occurrence]) -> usize {
    occurrences
        .iter()
        .map(|o| o.context)
        .collect::<BTreeSet<_>>()
        .len()
}

pub(crate) fn gain(cost: usize, occurrences: usize) -> usize {
    occurrences
        .saturating_mul(cost.saturating_sub(1))
        .saturating_sub(cost.saturating_add(2))
}

/// Validate before recursive canonicalization. The depth bound avoids accepting
/// adversarially nested public Concept values into the bounded mining utility.
fn validate_workload(
    source: &Ontology,
    workload: &[ExpressionConsequence],
    options: NamingOptions,
    report: &mut NamingReport,
) -> Result<Vec<ExpressionConsequence>, ReasonerError> {
    let mut unique = BTreeMap::new();
    let mut nodes = 0usize;
    for query in workload {
        if let ExpressionConsequence::Instance { individual, .. } = query
            && (source.interner().resolve_individual(*individual).is_none()
                || source.interner().is_anonymous_individual(*individual))
        {
            return Err(ReasonerError::InvalidArgument(
                "naming workload requires original named individuals".into(),
            ));
        }
        for root in query_roots(query) {
            let mut pending = vec![(root, 0usize)];
            while let Some((concept, depth)) = pending.pop() {
                if nodes >= options.max_workload_ast_nodes || depth > 64 {
                    report.workload_contexts = unique.len();
                    report.workload_limit_reached = true;
                    return Ok(Vec::new());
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
                        "naming workload is outside the expression query language".into(),
                    ));
                }
                if children(concept).len() > options.max_workload_ast_nodes.saturating_sub(nodes) {
                    report.workload_contexts = unique.len();
                    report.workload_limit_reached = true;
                    return Ok(Vec::new());
                }
                pending.extend(children(concept).iter().map(|c| (c, depth + 1)));
            }
            let mut pending = vec![root];
            while let Some(concept) = pending.pop() {
                let valid = match concept {
                    Concept::Named(name) => {
                        source.interner().is_public_concept(*name)
                            && source.interner().resolve_concept(*name).is_some()
                    }
                    Concept::Exists(role, _) | Concept::Forall(role, _) => {
                        matches!(role, sroiq_syntax::Role::Top)
                            || role.name().is_some_and(|name| {
                                source.interner().is_public_role(name)
                                    && source.interner().resolve_role(name).is_some()
                            })
                    }
                    _ => true,
                };
                if !valid {
                    return Err(ReasonerError::InvalidArgument(
                        "naming workload mentions a name outside the original signature".into(),
                    ));
                }
                pending.extend(children(concept));
            }
        }
        let query = canonical_query(query);
        let key = query_key(&query);
        let count = unique.len();
        match unique.entry(key) {
            std::collections::btree_map::Entry::Occupied(_) => {
                report.duplicate_workload_contexts += 1;
            }
            std::collections::btree_map::Entry::Vacant(entry) => {
                if count >= options.max_workload_contexts {
                    report.workload_contexts = count;
                    report.workload_limit_reached = true;
                    return Ok(Vec::new());
                }
                entry.insert(query);
            }
        }
    }
    report.workload_contexts = unique.len();
    Ok(unique.into_values().collect())
}

pub(crate) fn contains(concept: &Concept, target: &Concept) -> bool {
    concept == target
        || children(concept)
            .iter()
            .any(|child| contains(child, target))
}

fn check(result: ExpressionCheck, desired: bool, report: &mut NamingReport) -> bool {
    match result {
        ExpressionCheck::Yes => desired,
        ExpressionCheck::No => !desired,
        ExpressionCheck::Unknown => {
            report.unknown_checks += 1;
            false
        }
        ExpressionCheck::Limit => false,
    }
}

/// Remove only semantically proved redundant conjuncts. A reduced candidate
/// must subsequently have its own exact certified contexts; equivalence checks
/// here do not manufacture new certificates or retain unbudgeted proof graphs.
fn reduce_conjuncts(
    source: &Ontology,
    expression: &Concept,
    budget: &mut ExpressionBudget,
    report: &mut NamingReport,
    cancel: Option<&CancellationToken>,
) -> Result<Option<Concept>, ReasonerError> {
    check_cancel(cancel)?;
    let rebuilt = match expression {
        Concept::And(parts) => {
            let mut reduced = Vec::with_capacity(parts.len());
            for part in parts {
                let Some(part) = reduce_conjuncts(source, part, budget, report, cancel)? else {
                    return Ok(None);
                };
                reduced.push(part);
            }
            let mut index = 0;
            while reduced.len() > 1 && index < reduced.len() {
                let rest: Vec<_> = reduced
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != index)
                    .map(|(_, c)| c.clone())
                    .collect();
                let rest = if rest.len() == 1 {
                    rest[0].clone()
                } else {
                    Concept::And(rest)
                };
                let query = ExpressionConsequence::Subsumption {
                    sub: rest,
                    sup: reduced[index].clone(),
                };
                match check_expression_entailment(source, &query, budget, cancel)? {
                    ExpressionCheck::Yes => {
                        reduced.remove(index);
                        report.redundant_conjuncts_removed += 1;
                    }
                    ExpressionCheck::No => index += 1,
                    ExpressionCheck::Unknown => {
                        report.unknown_checks += 1;
                        return Ok(None);
                    }
                    ExpressionCheck::Limit => return Ok(None),
                }
            }
            if reduced.len() == 1 {
                reduced.remove(0)
            } else {
                Concept::And(reduced)
            }
        }
        Concept::Exists(role, filler) | Concept::Forall(role, filler) => {
            let Some(filler) = reduce_conjuncts(source, filler, budget, report, cancel)? else {
                return Ok(None);
            };
            if matches!(expression, Concept::Exists(_, _)) {
                Concept::Exists(*role, Box::new(filler))
            } else {
                Concept::Forall(*role, Box::new(filler))
            }
        }
        other => other.clone(),
    };
    Ok(canonical_expression(&rebuilt))
}

// Datatype IRIs live outside the four name pools. Reserve them as well: a
// fresh class abbreviation must not reuse a source datatype's IRI.
pub(crate) fn datatype_iris(source: &Ontology) -> BTreeSet<String> {
    use sroiq_syntax::Axiom;
    use sroiq_syntax::datatype::DataRange;
    let mut reserved = BTreeSet::new();
    let mut concepts = Vec::new();
    let mut ranges = Vec::new();
    for (_, axiom) in source.axioms() {
        match axiom {
            Axiom::SubClassOf(a, b) => concepts.extend([a, b]),
            Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
                concepts.extend(parts)
            }
            Axiom::ClassAssertion(concept, _)
            | Axiom::ObjectPropertyDomain(_, concept)
            | Axiom::ObjectPropertyRange(_, concept)
            | Axiom::DataPropertyDomain(_, concept)
            | Axiom::HasKey(concept, _, _) => concepts.push(concept),
            Axiom::DataPropertyRange(_, range) => ranges.push(range),
            Axiom::DatatypeDefinition(datatype, range) => {
                reserved.insert(datatype.iri().to_owned());
                ranges.push(range);
            }
            Axiom::DataPropertyAssertion(_, _, literal)
            | Axiom::NegativeDataPropertyAssertion(_, _, literal) => {
                reserved.insert(literal.datatype.iri().to_owned());
            }
            _ => {}
        }
    }
    for index in 0..source.interner().literal_count() {
        if let Some(literal) = source
            .interner()
            .resolve_literal(sroiq_syntax::LiteralId::from_raw(index as u32))
        {
            reserved.insert(literal.datatype.iri().to_owned());
        }
    }
    while let Some(concept) = concepts.pop() {
        match concept {
            Concept::DataSomeValuesFrom(_, range)
            | Concept::DataAllValuesFrom(_, range)
            | Concept::DataMinCardinality(_, _, range)
            | Concept::DataMaxCardinality(_, _, range) => ranges.push(range),
            Concept::DataHasValue(_, literal) => {
                reserved.insert(literal.datatype.iri().to_owned());
            }
            Concept::AtLeast(_, _, child) | Concept::AtMost(_, _, child) => concepts.push(child),
            _ => concepts.extend(children(concept)),
        }
    }
    while let Some(range) = ranges.pop() {
        match range {
            DataRange::Datatype(datatype) => {
                reserved.insert(datatype.iri().to_owned());
            }
            DataRange::Restriction { base, facets } => {
                reserved.insert(base.iri().to_owned());
                reserved.extend(
                    facets
                        .iter()
                        .map(|(_, literal)| literal.datatype.iri().to_owned()),
                );
            }
            DataRange::OneOf(literals) => reserved.extend(
                literals
                    .iter()
                    .map(|literal| literal.datatype.iri().to_owned()),
            ),
            DataRange::Intersection(parts) | DataRange::Union(parts) => ranges.extend(parts),
            DataRange::Complement(inner) => ranges.push(inner),
        }
    }
    reserved
}

pub(crate) fn iri_collides_with_source(source: &Ontology, iri: &str) -> bool {
    let names = source.interner();
    names.get_concept(iri).is_some()
        || names.get_role(iri).is_some()
        || names.get_data_property(iri).is_some()
        || (0..names.individual_count())
            .any(|i| names.resolve_individual(IndividualName::from_raw(i as u32)) == Some(iri))
}

fn fresh_name(source: &Ontology, issued: &mut BTreeSet<String>, next: &mut usize) -> String {
    loop {
        let iri = format!("urn:sroiq:discovered:expression:{next}");
        *next += 1;
        if !iri_collides_with_source(source, &iri) && issued.insert(iri.clone()) {
            return iri;
        }
    }
}

#[derive(Clone)]
struct Eligible {
    expression: Concept,
    key: String,
    cost: usize,
    certified_contexts: usize,
}

/// Select fresh conservative definitions with strictly positive held-out gain.
/// The exact source snapshot must match. Reasoning checks consume the discovery
/// report's shared budget; this function does not silently reset that budget.
/// Duplicate workload queries count once. Naming never mutates the source.
pub fn name_expressions(
    source: &Ontology,
    discovery: &mut ExpressionDiscoveryReport,
    workload: &[ExpressionConsequence],
    options: NamingOptions,
) -> Result<NamingReport, ReasonerError> {
    name_expressions_with_reserved_iris(source, discovery, workload, options, std::iter::empty())
}

/// As [`name_expressions`], additionally reserving IRIs from external metadata,
/// such as declarations omitted from a materialized ontology. Reservations only
/// affect exported names, never premises, certification or the shared budget.
pub fn name_expressions_with_reserved_iris<'a>(
    source: &Ontology,
    discovery: &mut ExpressionDiscoveryReport,
    workload: &[ExpressionConsequence],
    options: NamingOptions,
    reserved_iris: impl IntoIterator<Item = &'a str>,
) -> Result<NamingReport, ReasonerError> {
    name_expressions_with_cancel(source, discovery, workload, options, reserved_iris, None)
}

/// Cancellation-aware sibling of [`name_expressions_with_reserved_iris`].
pub fn name_expressions_with_cancel<'a>(
    source: &Ontology,
    discovery: &mut ExpressionDiscoveryReport,
    workload: &[ExpressionConsequence],
    options: NamingOptions,
    reserved_iris: impl IntoIterator<Item = &'a str>,
    cancel: Option<&CancellationToken>,
) -> Result<NamingReport, ReasonerError> {
    check_cancel(cancel)?;
    if !discovery.matches_source(source) || !source.imports().is_empty() {
        return Err(ReasonerError::InvalidArgument(
            "conservative naming requires the exact materialized discovery source".into(),
        ));
    }
    let mut report = NamingReport::new(discovery.complete());
    let workload = validate_workload(source, workload, options, &mut report)?;
    if report.workload_limit_reached || discovery.base_consistency != Consistency::Consistent {
        report.sync_budget(&discovery.budget);
        return Ok(report);
    }
    let certified_queries: Vec<_> = discovery
        .closures
        .iter()
        .filter(|closure| closure.matches_source(source))
        .map(|closure| closure.certified_consequence())
        .collect();
    let mut eligible = Vec::new();
    let mut visited = BTreeSet::new();
    for candidate in &discovery.expressions {
        check_cancel(cancel)?;
        let expression = &candidate.expression;
        if matches!(
            expression,
            Concept::Top | Concept::Bottom | Concept::Named(_)
        ) || !valid_old_signature(source, expression)
        {
            continue;
        }
        report.candidates_considered += 1;
        let initial = occurrences(&workload, expression, &[]);
        if context_count(&initial) < 2 || gain(expression_cost(expression), initial.len()) == 0 {
            report.rejected_no_gain += 1;
            continue;
        }
        let Some(expression) = reduce_conjuncts(
            source,
            expression,
            &mut discovery.budget,
            &mut report,
            cancel,
        )?
        else {
            if discovery.budget.reasoner_call_limit_reached {
                break;
            }
            continue;
        };
        if matches!(
            expression,
            Concept::Top | Concept::Bottom | Concept::Named(_)
        ) {
            continue;
        }
        let key = expression_key(&expression);
        if !visited.insert(key.clone()) {
            continue;
        }
        let cost = expression_cost(&expression);
        let matched = occurrences(&workload, &expression, &[]);
        if context_count(&matched) < 2 || gain(cost, matched.len()) == 0 {
            report.rejected_no_gain += 1;
            continue;
        }
        let certified_contexts = certified_queries
            .iter()
            .copied()
            .filter(|query| {
                query_roots(query)
                    .iter()
                    .any(|root| contains(root, &expression))
            })
            .map(query_key)
            .collect::<BTreeSet<_>>()
            .len();
        if certified_contexts < 2 {
            report.rejected_insufficient_contexts += 1;
            continue;
        }
        let status =
            check_expression_satisfiability(source, &expression, &mut discovery.budget, cancel)?;
        if !check(status, true, &mut report) {
            if matches!(status, ExpressionCheck::No) {
                report.rejected_unsatisfiable += 1;
            }
            continue;
        }
        let query = ExpressionConsequence::Subsumption {
            sub: Concept::Top,
            sup: expression.clone(),
        };
        let status = check_expression_entailment(source, &query, &mut discovery.budget, cancel)?;
        if !check(status, false, &mut report) {
            if matches!(status, ExpressionCheck::Yes) {
                report.rejected_universal += 1;
            }
            continue;
        }
        let mut existing_equivalent = false;
        let mut unresolved = false;
        for id in 0..source.interner().concept_count() {
            let named = Concept::Named(ConceptName::from_raw(id as u32));
            if !valid_old_signature(source, &named) {
                continue;
            }
            let forward = ExpressionConsequence::Subsumption {
                sub: expression.clone(),
                sup: named.clone(),
            };
            match check_expression_entailment(source, &forward, &mut discovery.budget, cancel)? {
                ExpressionCheck::No => continue,
                ExpressionCheck::Unknown => {
                    report.unknown_checks += 1;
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
                sup: expression.clone(),
            };
            match check_expression_entailment(source, &reverse, &mut discovery.budget, cancel)? {
                ExpressionCheck::Yes => {
                    existing_equivalent = true;
                    break;
                }
                ExpressionCheck::No => {}
                ExpressionCheck::Unknown => {
                    report.unknown_checks += 1;
                    unresolved = true;
                    break;
                }
                ExpressionCheck::Limit => {
                    unresolved = true;
                    break;
                }
            }
        }
        if existing_equivalent {
            report.rejected_equivalent += 1;
        } else if !unresolved {
            eligible.push(Eligible {
                expression,
                key,
                cost,
                certified_contexts,
            });
        }
        if discovery.budget.reasoner_call_limit_reached {
            break;
        }
    }
    let mut occupied = Vec::new();
    let mut issued = datatype_iris(source);
    issued.extend(reserved_iris.into_iter().map(str::to_owned));
    let mut next = 1;
    loop {
        check_cancel(cancel)?;
        // Recount after every selection. Original workload queries are immutable;
        // occupied paths represent replacements without introducing fresh IDs.
        let winner = eligible
            .iter()
            .enumerate()
            .filter_map(|(index, candidate)| {
                let matches = occurrences(&workload, &candidate.expression, &occupied);
                let score = gain(candidate.cost, matches.len());
                (score > 0 && context_count(&matches) >= 2).then_some((index, score, matches))
            })
            .max_by(|(a, score_a, _), (b, score_b, _)| {
                score_a
                    .cmp(score_b)
                    .then_with(|| eligible[*b].key.cmp(&eligible[*a].key))
            });
        let Some((index, score, matched)) = winner else {
            break;
        };
        if report.definitions.len() >= options.max_definitions {
            report.definition_limit_reached = true;
            break;
        }
        let candidate = eligible.remove(index);
        report.definitions.push(ConservativeDefinition {
            name_iri: fresh_name(source, &mut issued, &mut next),
            expression: candidate.expression,
            cost: candidate.cost,
            occurrences: matched.len(),
            contexts: context_count(&matched),
            certified_contexts: candidate.certified_contexts,
            gain: score,
        });
        occupied.extend(matched);
    }
    report.sync_budget(&discovery.budget);
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::Role;

    fn atom(id: u32) -> Concept {
        Concept::Named(ConceptName::from_raw(id))
    }

    fn instance(id: u32, class: Concept) -> ExpressionConsequence {
        ExpressionConsequence::Instance {
            individual: IndividualName::from_raw(id),
            class,
        }
    }

    #[test]
    fn nonoverlap_recount_blocks_both_ancestors_and_descendants() {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("urn:A");
        let b = source.interner_mut().intern_concept("urn:B");
        let r = Role::Atomic(source.interner_mut().intern_role("urn:r"));
        let child = Concept::And(vec![Concept::Named(a), Concept::Named(b)]);
        let outer = Concept::Exists(r, Box::new(child.clone()));
        let workload = vec![instance(0, outer.clone()), instance(1, outer.clone())];
        let outer_occurrences = occurrences(&workload, &outer, &[]);
        let child_occurrences = occurrences(&workload, &child, &[]);
        assert_eq!(outer_occurrences.len(), 2);
        assert_eq!(child_occurrences.len(), 2);
        assert!(occurrences(&workload, &child, &outer_occurrences).is_empty());
        assert!(occurrences(&workload, &outer, &child_occurrences).is_empty());
        let first_only = vec![outer_occurrences[0].clone()];
        assert_eq!(occurrences(&workload, &child, &first_only).len(), 1);
    }

    #[test]
    fn context_dedup_and_score_cannot_reward_repeated_generated_queries() {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("urn:A");
        let b = source.interner_mut().intern_concept("urn:B");
        let i = source.interner_mut().intern_individual("urn:i");
        let expression = Concept::And(vec![Concept::Named(a), Concept::Named(b)]);
        let query = ExpressionConsequence::Instance {
            individual: i,
            class: expression.clone(),
        };
        let mut report = NamingReport::new(true);
        let workload = validate_workload(
            &source,
            &vec![query; 10],
            NamingOptions::default(),
            &mut report,
        )
        .unwrap();
        assert_eq!(workload.len(), 1);
        assert_eq!(report.workload_contexts, 1);
        assert_eq!(report.duplicate_workload_contexts, 9);
        assert_eq!(context_count(&occurrences(&workload, &expression, &[])), 1);
    }

    #[test]
    fn fresh_names_avoid_every_pool_without_mutating_source() {
        let mut source = Ontology::new();
        source
            .interner_mut()
            .intern_concept("urn:sroiq:discovered:expression:1");
        source
            .interner_mut()
            .intern_role("urn:sroiq:discovered:expression:2");
        source
            .interner_mut()
            .intern_data_property("urn:sroiq:discovered:expression:3");
        source
            .interner_mut()
            .intern_individual("urn:sroiq:discovered:expression:4");
        source
            .interner_mut()
            .intern_anonymous_individual_with_label("urn:sroiq:discovered:expression:5");
        let mut issued = BTreeSet::new();
        let mut next = 1;
        assert_eq!(
            fresh_name(&source, &mut issued, &mut next),
            "urn:sroiq:discovered:expression:6"
        );
        assert_eq!(
            fresh_name(&source, &mut issued, &mut next),
            "urn:sroiq:discovered:expression:7"
        );
        assert_eq!(source.interner().concept_count(), 1);
        assert_eq!(source.interner().role_count(), 1);
        assert_eq!(source.interner().data_property_count(), 1);
        assert_eq!(source.interner().individual_count(), 2);
        assert!(source.is_empty());
    }

    #[test]
    fn fresh_names_also_avoid_datatype_iris_outside_name_pools() {
        use sroiq_syntax::Axiom;
        use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
        let mut source = Ontology::new();
        let property = source.interner_mut().intern_data_property("urn:p");
        let individual = source.interner_mut().intern_individual("urn:i");
        let custom = |n| Datatype::Custom(format!("urn:sroiq:discovered:expression:{n}"));
        source.add_axiom(Axiom::DatatypeDefinition(
            custom(1),
            DataRange::Datatype(Datatype::String),
        ));
        source.add_axiom(Axiom::DataPropertyRange(
            property,
            DataRange::Datatype(custom(2)),
        ));
        source.add_axiom(Axiom::DataPropertyAssertion(
            property,
            individual,
            Literal {
                lexical: "v".into(),
                datatype: custom(3),
                lang: None,
            },
        ));
        source.add_axiom(Axiom::ClassAssertion(
            Concept::DataAllValuesFrom(property, DataRange::Datatype(custom(4))),
            individual,
        ));
        source.interner_mut().intern_literal(Literal {
            lexical: "v".into(),
            datatype: custom(5),
            lang: None,
        });
        let mut issued = datatype_iris(&source);
        let mut next = 1;
        assert_eq!(
            fresh_name(&source, &mut issued, &mut next),
            "urn:sroiq:discovered:expression:6"
        );
        assert_eq!(source.interner().concept_count(), 0);
        assert_eq!(source.len(), 4);
    }

    #[test]
    fn workload_boolean_contexts_are_broader_than_candidate_grammar() {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("urn:A");
        let b = source.interner_mut().intern_concept("urn:B");
        let i = source.interner_mut().intern_individual("urn:i");
        let expression =
            canonical_expression(&Concept::And(vec![Concept::Named(a), Concept::Named(b)]))
                .unwrap();
        let query = ExpressionConsequence::Instance {
            individual: i,
            class: Concept::Or(vec![Concept::not(expression.clone()), Concept::Top]),
        };
        let mut report = NamingReport::new(true);
        let workload =
            validate_workload(&source, &[query], NamingOptions::default(), &mut report).unwrap();
        assert_eq!(occurrences(&workload, &expression, &[]).len(), 1);
        assert!(!report.workload_limit_reached);
    }

    #[test]
    fn semantic_redundancy_removal_uses_shared_call_budget() {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("urn:A");
        let b = source.interner_mut().intern_concept("urn:B");
        source.add_axiom(sroiq_syntax::Axiom::SubClassOf(
            Concept::Named(a),
            Concept::Named(b),
        ));
        let expression = Concept::And(vec![Concept::Named(a), Concept::Named(b)]);
        let mut report = NamingReport::new(true);
        let mut budget = ExpressionBudget::new(16, 0);
        assert_eq!(
            reduce_conjuncts(&source, &expression, &mut budget, &mut report, None).unwrap(),
            Some(Concept::Named(a))
        );
        assert_eq!(report.redundant_conjuncts_removed, 1);
        assert!(budget.reasoner_calls > 0);
        assert_eq!(budget.retained_proof_nodes, 0);
        let mut empty_budget = ExpressionBudget::new(0, 0);
        assert!(
            reduce_conjuncts(&source, &expression, &mut empty_budget, &mut report, None)
                .unwrap()
                .is_none()
        );
        assert!(empty_budget.reasoner_call_limit_reached);
        assert!(!check(ExpressionCheck::Unknown, false, &mut report));
        assert_eq!(report.unknown_checks, 1);
    }

    #[test]
    fn distinct_query_sides_are_nonoverlapping_contexts_are_not_occurrences() {
        let expression = Concept::And(vec![atom(0), atom(1)]);
        let workload = vec![ExpressionConsequence::Subsumption {
            sub: expression.clone(),
            sup: expression.clone(),
        }];
        let found = occurrences(&workload, &expression, &[]);
        assert_eq!(found.len(), 2);
        assert_eq!(context_count(&found), 1);
        assert!(!found[0].overlaps(&found[1]));
    }
}
