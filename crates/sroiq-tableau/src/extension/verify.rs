use super::definitions::Definitions;
use super::{
    Budget, CheckedTypeExtension, ExtensionLimits, ExtensionMiss, LocalDataAtom,
    TypeExtensionProposal,
};
use crate::CancellationToken;
use crate::services::CheckedConsistency;
use sroiq_syntax::datatype::constraints::finite_value_eq;
use sroiq_syntax::datatype::ieee::IeeeDomain;
use sroiq_syntax::datatype::{
    CheckerRegistry, DataRange, Datatype, DatatypeChecker, DecimalChecker, ExactRational, Facet,
    Literal, basic_language_range, is_valid_xsd_pattern, is_xsd_string_datatype,
    parse_temporal_bound, plain_literal_parts,
};
use sroiq_syntax::{
    Axiom, Concept, ConceptName, DataPropertyName, IndividualName, Ontology, Role,
    SubRoleExpression,
};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::sync::Arc;

const TOP_DATA: &str = "http://www.w3.org/2002/07/owl#topDataProperty";

/// Scan the complete source grammar once before attempting endpoint-specific
/// proposals. This is only an admission optimization; every accepted proposal
/// is still independently replayed against the whole source by [`verify`].
pub(crate) fn supports_source(
    source: &Arc<Ontology>,
    registry: &CheckerRegistry,
    limits: ExtensionLimits,
    token: Option<&CancellationToken>,
) -> Result<(), ExtensionMiss> {
    let mut budget = Budget::new(limits, token);
    check_source_bounds(source, limits)?;
    let classes = BTreeSet::new();
    let data = Vec::new();
    let definitions = Definitions::collect(source, &mut budget)?;
    let mut verifier = Verifier {
        source,
        registry,
        classes: &classes,
        data: &data,
        definitions: &definitions,
        budget: &mut budget,
    };
    for (_, axiom) in source.axioms() {
        verifier.budget.step()?;
        let _ = verifier.axiom(axiom)?;
    }
    verifier.budget.check()
}

/// Independently replay a proposal against the complete exact source.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn verify(
    source: &Arc<Ontology>,
    consistency: &CheckedConsistency,
    registry: &CheckerRegistry,
    proposal: TypeExtensionProposal,
    limits: ExtensionLimits,
    token: Option<&CancellationToken>,
) -> Result<CheckedTypeExtension, ExtensionMiss> {
    let mut budget = Budget::new(limits, token);
    verify_with_budget(source, consistency, registry, proposal, &mut budget)
}

pub(crate) fn verify_with_budget(
    source: &Arc<Ontology>,
    consistency: &CheckedConsistency,
    registry: &CheckerRegistry,
    proposal: TypeExtensionProposal,
    budget: &mut Budget<'_>,
) -> Result<CheckedTypeExtension, ExtensionMiss> {
    let result = verify_with_budget_inner(source, consistency, registry, proposal, budget);
    if matches!(result, Err(ExtensionMiss::Budget)) {
        budget.mark_exhausted();
    }
    result
}

fn verify_with_budget_inner(
    source: &Arc<Ontology>,
    consistency: &CheckedConsistency,
    registry: &CheckerRegistry,
    proposal: TypeExtensionProposal,
    budget: &mut Budget<'_>,
) -> Result<CheckedTypeExtension, ExtensionMiss> {
    if !consistency.is_for(source) || !Arc::ptr_eq(source, &proposal.source) {
        return Err(ExtensionMiss::SourceMismatch);
    }
    budget.check()?;
    let limits = budget.limits;
    check_source_bounds(source, limits)?;
    if proposal.classes.len() > limits.classes || proposal.data.len() > limits.data_atoms {
        return Err(ExtensionMiss::Unsupported);
    }

    let classes = check_classes(source, &proposal, budget)?;
    let data = check_data(source, registry, &proposal, budget)?;
    let definitions = Definitions::collect(source, budget)?;
    let mut verifier = Verifier {
        source,
        registry,
        classes: &classes,
        data: &data,
        definitions: &definitions,
        budget,
    };
    for (_, axiom) in source.axioms() {
        verifier.budget.step()?;
        if !verifier.axiom(axiom)? {
            return Err(ExtensionMiss::Violated);
        }
    }
    verifier.budget.check()?;
    if !consistency.is_for(source)
        || !Arc::ptr_eq(source, &proposal.source)
        || !classes.contains(&proposal.positive)
        || proposal
            .negative
            .is_some_and(|negative| classes.contains(&negative))
    {
        return Err(ExtensionMiss::SourceMismatch);
    }
    Ok(CheckedTypeExtension {
        source: Arc::clone(source),
        classes: classes.into_iter().collect::<Vec<_>>().into(),
        _data: data.into(),
        positive: proposal.positive,
        negative: proposal.negative,
    })
}

fn check_source_bounds(source: &Ontology, limits: ExtensionLimits) -> Result<(), ExtensionMiss> {
    if !source.imports_are_resolved()
        || source.len() > limits.axioms
        || source.interner().concept_count() > limits.classes
        || source.interner().data_property_count() > limits.data_properties
        || source.interner().get_data_property(TOP_DATA).is_some()
    {
        return Err(ExtensionMiss::Unsupported);
    }
    Ok(())
}

fn check_classes(
    source: &Ontology,
    proposal: &TypeExtensionProposal,
    budget: &mut Budget<'_>,
) -> Result<BTreeSet<ConceptName>, ExtensionMiss> {
    budget.charge(
        proposal
            .classes
            .len()
            .checked_mul(std::mem::size_of::<ConceptName>())
            .ok_or(ExtensionMiss::Budget)?,
    )?;
    let mut previous = None;
    let mut classes = BTreeSet::new();
    for &class in &proposal.classes {
        budget.step()?;
        if source.interner().resolve_concept(class).is_none()
            || previous.is_some_and(|value| value >= class)
            || !classes.insert(class)
        {
            return Err(ExtensionMiss::Malformed);
        }
        previous = Some(class);
    }
    if !classes.contains(&proposal.positive)
        || proposal
            .negative
            .is_some_and(|negative| classes.contains(&negative))
        || source
            .interner()
            .resolve_concept(proposal.positive)
            .is_none()
        || proposal
            .negative
            .is_some_and(|negative| source.interner().resolve_concept(negative).is_none())
    {
        return Err(ExtensionMiss::Malformed);
    }
    Ok(classes)
}

fn check_data(
    source: &Ontology,
    registry: &CheckerRegistry,
    proposal: &TypeExtensionProposal,
    budget: &mut Budget<'_>,
) -> Result<Vec<LocalDataAtom>, ExtensionMiss> {
    let mut data: Vec<LocalDataAtom> = Vec::with_capacity(proposal.data.len());
    let mut previous: Option<&LocalDataAtom> = None;
    for atom in &proposal.data {
        budget.step()?;
        let custom_bytes = match &atom.value.datatype {
            Datatype::Custom(iri) => iri.len(),
            _ => 0,
        };
        budget.charge(
            std::mem::size_of::<LocalDataAtom>()
                .checked_add(atom.value.lexical.len())
                .and_then(|n| n.checked_add(atom.value.lang.as_ref().map_or(0, String::len)))
                .and_then(|n| n.checked_add(custom_bytes))
                .ok_or(ExtensionMiss::Budget)?,
        )?;
        if !is_concrete_witness_datatype(&atom.value.datatype) {
            return Err(ExtensionMiss::Malformed);
        }
        let valid_value = is_valid_concrete_witness_literal(&atom.value, registry, budget)?;
        let mut duplicate = false;
        for prior in data.iter().filter(|prior| prior.property == atom.property) {
            budget.step()?;
            if same_value(&prior.value, &atom.value, registry)? {
                duplicate = true;
                break;
            }
        }
        if previous.is_some_and(|prior| data_order(prior, atom) != Ordering::Less)
            || source
                .interner()
                .resolve_data_property(atom.property)
                .is_none()
            || registry.canonicalize_literal(&atom.value) != atom.value
            || !valid_value
            || duplicate
        {
            return Err(ExtensionMiss::Malformed);
        }
        data.push(atom.clone());
        previous = Some(atom);
    }
    Ok(data)
}

fn data_order(left: &LocalDataAtom, right: &LocalDataAtom) -> Ordering {
    left.property
        .cmp(&right.property)
        .then_with(|| left.value.datatype.iri().cmp(right.value.datatype.iri()))
        .then_with(|| left.value.lexical.cmp(&right.value.lexical))
        .then_with(|| left.value.lang.cmp(&right.value.lang))
}

struct Verifier<'source, 'values, 'definitions, 'budget, 'token> {
    source: &'source Ontology,
    registry: &'source CheckerRegistry,
    classes: &'values BTreeSet<ConceptName>,
    data: &'values [LocalDataAtom],
    definitions: &'definitions Definitions,
    budget: &'budget mut Budget<'token>,
}

impl Verifier<'_, '_, '_, '_, '_> {
    fn axiom(&mut self, axiom: &Axiom) -> Result<bool, ExtensionMiss> {
        match axiom {
            Axiom::SubClassOf(left, right) => {
                let left = self.concept(left, 0)?;
                let right = self.concept(right, 0)?;
                Ok(!left || right)
            }
            Axiom::EquivalentClasses(expressions) => {
                if expressions.len() < 2 {
                    return Err(ExtensionMiss::Malformed);
                }
                let values = expressions
                    .iter()
                    .map(|expression| self.concept(expression, 0))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(values.windows(2).all(|pair| pair[0] == pair[1]))
            }
            Axiom::DisjointClasses(expressions) => {
                if expressions.len() < 2 {
                    return Err(ExtensionMiss::Malformed);
                }
                let values = expressions
                    .iter()
                    .map(|expression| self.concept(expression, 0))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(values.into_iter().filter(|value| *value).count() <= 1)
            }
            Axiom::SubObjectPropertyOf(sub, sup) => {
                self.role(*sup)?;
                match sub {
                    SubRoleExpression::Role(role) => self.role(*role)?,
                    SubRoleExpression::Chain(roles) => {
                        if roles.len() < 2 {
                            return Err(ExtensionMiss::Malformed);
                        }
                        for &role in roles {
                            self.role(role)?;
                        }
                    }
                }
                Ok(true)
            }
            Axiom::EquivalentObjectProperties(roles) | Axiom::DisjointObjectProperties(roles) => {
                if roles.len() < 2 {
                    return Err(ExtensionMiss::Malformed);
                }
                for &role in roles {
                    self.role(role)?;
                }
                Ok(true)
            }
            Axiom::InverseObjectProperties(left, right) => {
                self.role(*left)?;
                self.role(*right)?;
                Ok(true)
            }
            Axiom::ObjectPropertyDomain(role, concept)
            | Axiom::ObjectPropertyRange(role, concept) => {
                self.role(*role)?;
                let _ = self.concept(concept, 0)?;
                Ok(true)
            }
            Axiom::FunctionalObjectProperty(role)
            | Axiom::InverseFunctionalObjectProperty(role)
            | Axiom::IrreflexiveObjectProperty(role)
            | Axiom::SymmetricObjectProperty(role)
            | Axiom::AsymmetricObjectProperty(role)
            | Axiom::TransitiveObjectProperty(role) => {
                self.role(*role)?;
                Ok(true)
            }
            Axiom::ReflexiveObjectProperty(_) => Err(ExtensionMiss::Unsupported),
            Axiom::ClassAssertion(concept, individual) => {
                self.individual(*individual)?;
                let _ = self.concept(concept, 0)?;
                Ok(true)
            }
            Axiom::ObjectPropertyAssertion(role, left, right)
            | Axiom::NegativeObjectPropertyAssertion(role, left, right) => {
                self.role(*role)?;
                self.individual(*left)?;
                self.individual(*right)?;
                Ok(true)
            }
            Axiom::SameIndividual(individuals) | Axiom::DifferentIndividuals(individuals) => {
                if individuals.len() < 2 {
                    return Err(ExtensionMiss::Malformed);
                }
                for &individual in individuals {
                    self.individual(individual)?;
                }
                Ok(true)
            }
            Axiom::DataPropertyAssertion(property, individual, value)
            | Axiom::NegativeDataPropertyAssertion(property, individual, value) => {
                self.property(*property)?;
                self.individual(*individual)?;
                self.literal(value)?;
                Ok(true)
            }
            Axiom::DataPropertyDomain(property, domain) => {
                self.property(*property)?;
                let domain = self.concept(domain, 0)?;
                Ok(!self.has_property(*property) || domain)
            }
            Axiom::DataPropertyRange(property, range) => {
                self.property(*property)?;
                self.range(range, 0)?;
                for atom in self.data.iter().filter(|atom| atom.property == *property) {
                    if !self.satisfies(range, &atom.value)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Axiom::FunctionalDataProperty(property) => {
                self.property(*property)?;
                Ok(self.distinct_values(*property, None)? <= 1)
            }
            Axiom::SubDataPropertyOf(sub, sup) => {
                self.property(*sub)?;
                self.property(*sup)?;
                for atom in self.data.iter().filter(|atom| atom.property == *sub) {
                    if !self.has_value(*sup, &atom.value)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Axiom::EquivalentDataProperties(properties)
            | Axiom::DisjointDataProperties(properties) => {
                if properties.len() < 2 {
                    return Err(ExtensionMiss::Malformed);
                }
                for &property in properties {
                    self.property(property)?;
                }
                for left in 0..properties.len() {
                    for right in left + 1..properties.len() {
                        self.budget.step()?;
                        let a = properties[left];
                        let b = properties[right];
                        if matches!(axiom, Axiom::EquivalentDataProperties(_)) {
                            if !self.property_subset(a, b)? || !self.property_subset(b, a)? {
                                return Ok(false);
                            }
                        } else if self.properties_overlap(a, b)? {
                            return Ok(false);
                        }
                    }
                }
                Ok(true)
            }
            Axiom::DatatypeDefinition(datatype, range) => {
                let Datatype::Custom(iri) = datatype else {
                    return Err(ExtensionMiss::Unsupported);
                };
                if self.definitions.ranges.get(iri) != Some(range) {
                    return Err(ExtensionMiss::Malformed);
                }
                let _ = self
                    .definitions
                    .resolve(&DataRange::Datatype(datatype.clone()), self.budget)?;
                Ok(true)
            }
            Axiom::HasKey(..) | Axiom::DlSafeRule(..) => Err(ExtensionMiss::Unsupported),
        }
    }

    fn concept(&mut self, concept: &Concept, depth: usize) -> Result<bool, ExtensionMiss> {
        self.budget.node(depth)?;
        match concept {
            Concept::Top => Ok(true),
            Concept::Bottom => Ok(false),
            Concept::Named(name) => {
                if self.source.interner().resolve_concept(*name).is_none() {
                    Err(ExtensionMiss::Malformed)
                } else {
                    Ok(self.classes.contains(name))
                }
            }
            Concept::Nominal(individual) => {
                self.individual(*individual)?;
                Ok(false)
            }
            Concept::Not(inner) => Ok(!self.concept(inner, depth + 1)?),
            Concept::And(children) | Concept::Or(children) => {
                if children.len() < 2 {
                    return Err(ExtensionMiss::Malformed);
                }
                let values = children
                    .iter()
                    .map(|child| self.concept(child, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                if matches!(concept, Concept::And(_)) {
                    Ok(values.into_iter().all(|value| value))
                } else {
                    Ok(values.into_iter().any(|value| value))
                }
            }
            Concept::Exists(role, filler)
            | Concept::Forall(role, filler)
            | Concept::AtLeast(_, role, filler)
            | Concept::AtMost(_, role, filler) => {
                self.role(*role)?;
                let _ = self.concept(filler, depth + 1)?;
                Ok(match concept {
                    Concept::Exists(..) => false,
                    Concept::Forall(..) => true,
                    Concept::AtLeast(bound, ..) => *bound == 0,
                    Concept::AtMost(..) => true,
                    _ => unreachable!(),
                })
            }
            Concept::HasSelf(role) => {
                self.role(*role)?;
                Ok(false)
            }
            Concept::DataSomeValuesFrom(property, range)
            | Concept::DataAllValuesFrom(property, range)
            | Concept::DataMinCardinality(_, property, range)
            | Concept::DataMaxCardinality(_, property, range) => {
                self.property(*property)?;
                self.range(range, depth + 1)?;
                let count = self.distinct_values(*property, Some(range))?;
                Ok(match concept {
                    Concept::DataSomeValuesFrom(..) => count > 0,
                    Concept::DataAllValuesFrom(..) => {
                        let mut all = true;
                        for atom in self.data.iter().filter(|atom| atom.property == *property) {
                            all &= self.satisfies(range, &atom.value)?;
                        }
                        all
                    }
                    Concept::DataMinCardinality(bound, ..) => count >= *bound as usize,
                    Concept::DataMaxCardinality(bound, ..) => count <= *bound as usize,
                    _ => unreachable!(),
                })
            }
            Concept::DataHasValue(property, value) => {
                self.property(*property)?;
                self.literal(value)?;
                self.has_value(*property, value)
            }
        }
    }

    fn range(&mut self, range: &DataRange, depth: usize) -> Result<(), ExtensionMiss> {
        self.budget.node(depth)?;
        let resolved = self.definitions.resolve(range, self.budget)?;
        self.resolved_range(&resolved, depth)
    }

    fn resolved_range(&mut self, range: &DataRange, depth: usize) -> Result<(), ExtensionMiss> {
        match range {
            DataRange::Datatype(datatype) => self.datatype(datatype),
            DataRange::Restriction { base, facets } => {
                self.datatype(base)?;
                self.restriction(base, facets)
            }
            DataRange::OneOf(values) => {
                for value in values {
                    self.literal(value)?;
                }
                Ok(())
            }
            DataRange::Intersection(parts) | DataRange::Union(parts) => {
                if parts.len() < 2 {
                    return Err(ExtensionMiss::Malformed);
                }
                for part in parts {
                    self.budget.node(depth + 1)?;
                    self.resolved_range(part, depth + 1)?;
                }
                Ok(())
            }
            DataRange::Complement(inner) => {
                self.budget.node(depth + 1)?;
                self.resolved_range(inner, depth + 1)
            }
        }
    }

    fn restriction(
        &mut self,
        base: &Datatype,
        facets: &[(Facet, Literal)],
    ) -> Result<(), ExtensionMiss> {
        if matches!(base, Datatype::Boolean | Datatype::RdfsLiteral) || base.is_language_string() {
            return Err(ExtensionMiss::Unsupported);
        }
        if matches!(base, Datatype::Float | Datatype::Double) {
            for (_, bound) in facets {
                self.literal(bound)?;
            }
            self.budget.charge(64)?;
            IeeeDomain::restriction(base, facets).map_err(|_| ExtensionMiss::Unsupported)?;
            return Ok(());
        }
        for (facet, bound) in facets {
            self.literal(bound)?;
            if base.is_integer_family() {
                if !matches!(
                    facet,
                    Facet::MinInclusive
                        | Facet::MinExclusive
                        | Facet::MaxInclusive
                        | Facet::MaxExclusive
                ) || bound.lang.is_some()
                {
                    return Err(ExtensionMiss::Unsupported);
                }
                let canonical = self.registry.canonicalize_value(bound);
                self.budget.charge(canonical.lexical.len())?;
                if !canonical.datatype.is_integer_family()
                    || !self
                        .registry
                        .checker_for(&canonical.datatype)
                        .is_some_and(|checker| checker.is_valid_lexical(&canonical.lexical))
                {
                    return Err(ExtensionMiss::Unsupported);
                }
                let value = ExactRational::from_decimal_lexical(&canonical.lexical)
                    .ok_or(ExtensionMiss::Unsupported)?;
                self.budget.charge(value.estimated_bytes())?;
                if !value.is_integer() {
                    return Err(ExtensionMiss::Unsupported);
                }
            } else if *base == Datatype::Decimal {
                if !matches!(
                    facet,
                    Facet::MinInclusive
                        | Facet::MinExclusive
                        | Facet::MaxInclusive
                        | Facet::MaxExclusive
                ) || bound.lang.is_some()
                    || !bound.datatype.is_decimal_family()
                    || !DecimalChecker::new().is_valid_lexical(&bound.lexical)
                {
                    return Err(ExtensionMiss::Unsupported);
                }
                let value = ExactRational::from_decimal_lexical(&bound.lexical)
                    .ok_or(ExtensionMiss::Unsupported)?;
                self.budget.charge(value.estimated_bytes())?;
            } else if *base == Datatype::OwlRational {
                if !matches!(
                    facet,
                    Facet::MinInclusive
                        | Facet::MinExclusive
                        | Facet::MaxInclusive
                        | Facet::MaxExclusive
                ) || bound.lang.is_some()
                    || !bound.datatype.is_rational_family()
                {
                    return Err(ExtensionMiss::Unsupported);
                }
                let value = parse_exact_numeric(bound).ok_or(ExtensionMiss::Unsupported)?;
                self.budget.charge(value.estimated_bytes())?;
            } else if *base == Datatype::OwlReal {
                if !matches!(
                    facet,
                    Facet::MinInclusive
                        | Facet::MinExclusive
                        | Facet::MaxInclusive
                        | Facet::MaxExclusive
                ) || bound.lang.is_some()
                    || !(bound.datatype.is_rational_family() || bound.datatype == Datatype::OwlReal)
                {
                    return Err(ExtensionMiss::Unsupported);
                }
                let value = parse_exact_numeric(bound).ok_or(ExtensionMiss::Unsupported)?;
                self.budget.charge(value.estimated_bytes())?;
            } else if matches!(base, Datatype::HexBinary | Datatype::Base64Binary) {
                if !matches!(facet, Facet::Length | Facet::MinLength | Facet::MaxLength)
                    || bound.lang.is_some()
                    || !bound.datatype.is_integer_family()
                    || bound.lexical.parse::<u64>().is_err()
                {
                    return Err(ExtensionMiss::Unsupported);
                }
            } else if is_xsd_string_datatype(base)
                || matches!(base, Datatype::PlainLiteral | Datatype::AnyUri)
            {
                match facet {
                    Facet::Length | Facet::MinLength | Facet::MaxLength => {
                        if bound.lang.is_some()
                            || !bound.datatype.is_integer_family()
                            || bound.lexical.parse::<u64>().is_err()
                        {
                            return Err(ExtensionMiss::Unsupported);
                        }
                    }
                    Facet::Pattern => {
                        if bound.lang.is_some()
                            || !is_xsd_string_datatype(&bound.datatype)
                            || !is_valid_xsd_pattern(&bound.lexical)
                        {
                            return Err(ExtensionMiss::Unsupported);
                        }
                    }
                    Facet::LangRange if *base == Datatype::PlainLiteral => {
                        if bound.lang.is_some()
                            || !is_xsd_string_datatype(&bound.datatype)
                            || basic_language_range(&bound.lexical).is_none()
                        {
                            return Err(ExtensionMiss::Unsupported);
                        }
                    }
                    _ => return Err(ExtensionMiss::Unsupported),
                }
            } else if matches!(base, Datatype::DateTime | Datatype::DateTimeStamp) {
                if !matches!(
                    facet,
                    Facet::MinInclusive
                        | Facet::MinExclusive
                        | Facet::MaxInclusive
                        | Facet::MaxExclusive
                ) || bound.lang.is_some()
                    || !matches!(bound.datatype, Datatype::DateTime | Datatype::DateTimeStamp)
                {
                    return Err(ExtensionMiss::Unsupported);
                }
                let require_tz =
                    *base == Datatype::DateTimeStamp || bound.datatype == Datatype::DateTimeStamp;
                let (coord, _) = parse_temporal_bound(&bound.lexical, require_tz)
                    .ok_or(ExtensionMiss::Unsupported)?;
                self.budget.charge(coord.estimated_bytes())?;
            } else {
                return Err(ExtensionMiss::Unsupported);
            }
        }
        Ok(())
    }

    fn datatype(&mut self, datatype: &Datatype) -> Result<(), ExtensionMiss> {
        self.budget.step()?;
        if let Datatype::Custom(iri) = datatype {
            self.budget.charge(iri.len())?;
        }
        if is_supported_range_datatype(datatype) {
            Ok(())
        } else {
            Err(ExtensionMiss::Unsupported)
        }
    }

    fn literal(&mut self, literal: &Literal) -> Result<(), ExtensionMiss> {
        self.budget.step()?;
        let custom_bytes = match &literal.datatype {
            Datatype::Custom(iri) => iri.len(),
            _ => 0,
        };
        self.budget.charge(
            std::mem::size_of::<Literal>()
                .checked_add(literal.lexical.len())
                .and_then(|n| n.checked_add(literal.lang.as_ref().map_or(0, String::len)))
                .and_then(|n| n.checked_add(custom_bytes))
                .ok_or(ExtensionMiss::Budget)?,
        )?;
        if literal.datatype.is_language_string() {
            if literal.is_valid_language_string() {
                return Ok(());
            }
            return Err(ExtensionMiss::Unsupported);
        }
        if literal.datatype == Datatype::PlainLiteral {
            if literal.lang.is_none() && plain_literal_parts(&literal.lexical).is_some() {
                return Ok(());
            }
            return Err(ExtensionMiss::Unsupported);
        }
        if literal.datatype == Datatype::OwlReal {
            if literal.lang.is_none()
                && self
                    .registry
                    .checker_for(&Datatype::OwlReal)
                    .is_some_and(|checker| checker.is_valid_lexical(&literal.lexical))
            {
                let value = ExactRational::from_decimal_lexical(&literal.lexical)
                    .ok_or(ExtensionMiss::Unsupported)?;
                self.budget.charge(value.estimated_bytes())?;
                return Ok(());
            }
            return Err(ExtensionMiss::Unsupported);
        }
        if !is_concrete_witness_datatype(&literal.datatype)
            || !is_valid_concrete_witness_literal(literal, self.registry, self.budget)?
        {
            return Err(ExtensionMiss::Unsupported);
        }
        Ok(())
    }

    fn role(&mut self, role: Role) -> Result<(), ExtensionMiss> {
        self.budget.step()?;
        let Some(name) = role.name() else {
            return Err(ExtensionMiss::Unsupported);
        };
        if self.source.interner().resolve_role(name).is_none() {
            Err(ExtensionMiss::Malformed)
        } else {
            Ok(())
        }
    }

    fn property(&mut self, property: DataPropertyName) -> Result<(), ExtensionMiss> {
        self.budget.step()?;
        if self
            .source
            .interner()
            .resolve_data_property(property)
            .is_none()
        {
            Err(ExtensionMiss::Malformed)
        } else {
            Ok(())
        }
    }

    fn individual(&mut self, individual: IndividualName) -> Result<(), ExtensionMiss> {
        self.budget.step()?;
        if self
            .source
            .interner()
            .resolve_individual(individual)
            .is_none()
        {
            Err(ExtensionMiss::Malformed)
        } else {
            Ok(())
        }
    }

    fn has_property(&self, property: DataPropertyName) -> bool {
        self.data.iter().any(|atom| atom.property == property)
    }

    fn satisfies(&mut self, range: &DataRange, value: &Literal) -> Result<bool, ExtensionMiss> {
        self.budget.step()?;
        self.definitions
            .resolve(range, self.budget)?
            .satisfies(value, self.registry)
            .map_err(|_| ExtensionMiss::Unsupported)
    }

    fn has_value(
        &mut self,
        property: DataPropertyName,
        value: &Literal,
    ) -> Result<bool, ExtensionMiss> {
        for atom in self.data.iter().filter(|atom| atom.property == property) {
            self.budget.step()?;
            if same_value(&atom.value, value, self.registry)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn distinct_values(
        &mut self,
        property: DataPropertyName,
        range: Option<&DataRange>,
    ) -> Result<usize, ExtensionMiss> {
        let mut values: Vec<&Literal> = Vec::new();
        for atom in self.data.iter().filter(|atom| atom.property == property) {
            self.budget.step()?;
            if let Some(range) = range
                && !self.satisfies(range, &atom.value)?
            {
                continue;
            }
            let mut seen = false;
            for prior in &values {
                self.budget.step()?;
                if same_value(prior, &atom.value, self.registry)? {
                    seen = true;
                    break;
                }
            }
            if !seen {
                values.push(&atom.value);
            }
        }
        Ok(values.len())
    }

    fn property_subset(
        &mut self,
        left: DataPropertyName,
        right: DataPropertyName,
    ) -> Result<bool, ExtensionMiss> {
        for atom in self.data.iter().filter(|atom| atom.property == left) {
            if !self.has_value(right, &atom.value)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn properties_overlap(
        &mut self,
        left: DataPropertyName,
        right: DataPropertyName,
    ) -> Result<bool, ExtensionMiss> {
        for atom in self.data.iter().filter(|atom| atom.property == left) {
            if self.has_value(right, &atom.value)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

fn same_value(
    left: &Literal,
    right: &Literal,
    registry: &CheckerRegistry,
) -> Result<bool, ExtensionMiss> {
    finite_value_eq(left, right, registry).map_err(|_| ExtensionMiss::Unsupported)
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

fn is_supported_range_datatype(datatype: &Datatype) -> bool {
    is_concrete_witness_datatype(datatype)
        || matches!(
            datatype,
            Datatype::PlainLiteral | Datatype::OwlReal | Datatype::RdfsLiteral
        )
}

fn parse_exact_numeric(literal: &Literal) -> Option<ExactRational> {
    match literal.datatype {
        Datatype::OwlRational => ExactRational::from_fraction_lexical(&literal.lexical),
        Datatype::OwlReal => ExactRational::from_decimal_lexical(&literal.lexical),
        _ if literal.datatype.is_decimal_family() => {
            ExactRational::from_decimal_lexical(&literal.lexical)
        }
        _ => None,
    }
}

fn is_valid_concrete_witness_literal(
    literal: &Literal,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
) -> Result<bool, ExtensionMiss> {
    if literal.datatype.is_language_string() {
        return Ok(literal.is_valid_language_string());
    }
    if literal.lang.is_some()
        || !registry
            .checker_for(&literal.datatype)
            .is_some_and(|checker| checker.is_valid_lexical(&literal.lexical))
    {
        return Ok(false);
    }
    if literal.datatype.is_decimal_family() || literal.datatype == Datatype::OwlRational {
        let Some(value) = parse_exact_numeric(literal) else {
            return Ok(false);
        };
        budget.charge(value.estimated_bytes())?;
    } else if matches!(
        literal.datatype,
        Datatype::DateTime | Datatype::DateTimeStamp
    ) {
        let Some((coord, _)) = parse_temporal_bound(
            &literal.lexical,
            literal.datatype == Datatype::DateTimeStamp,
        ) else {
            return Ok(false);
        };
        budget.charge(coord.estimated_bytes())?;
    }
    Ok(true)
}
