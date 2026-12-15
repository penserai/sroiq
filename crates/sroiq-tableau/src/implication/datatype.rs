//! Bounded proposals for source-level implications through data existentials.
//!
//! This module deliberately does not extend the object-expression arena with
//! datatype nodes.  It proposes named endpoints from the original syntax tree;
//! `verify_bridge` then replays both source paths and the range derivation
//! independently before the ordinary implication program may publish an edge.

use super::*;
use sroiq_syntax::datatype::constraints::{
    FiniteDomainUnknown, character_restriction_subset as exact_character_restriction_subset,
};
use sroiq_syntax::datatype::ieee::IeeeDomain;
use sroiq_syntax::datatype::{
    CheckerRegistry, DataRange, Datatype, DatatypeChecker, DecimalChecker, ExactRational, Facet,
    TIMEZONE_UNCERTAINTY_SECONDS, TemporalCoordinate, basic_language_range,
    implicit_integer_bounds, is_valid_xsd_pattern, is_xsd_string_datatype, parse_temporal_bound,
    plain_literal_parts, resolve_user_datatypes_checked,
};
use sroiq_syntax::{Axiom, Concept, DataPropertyName, FxMap, Literal};

const MAX_PATH_DEPTH: usize = 128;
const MAX_DEFINITION_NODES: usize = 4_096;
const MAX_PATTERN_COUNTEREXAMPLE_BYTES: usize = 64 * 1024;
pub(super) const PATTERN_PRODUCT_ALLOCATION_CHARGE: usize = 1024 * 1024;

#[cfg(test)]
mod tests;

#[derive(Clone, Debug)]
pub(super) struct SourceDirection {
    pub(super) axiom: AxiomId,
    pub(super) left: usize,
    pub(super) right: usize,
}

#[derive(Clone, Debug)]
pub(super) enum RangeProof {
    Reflexive,
    TopLiteral,
    EmptySource,
    DatatypeSubtype,
    RestrictionBase,
    RestrictionSubsumes,
    OneOfInclusion,
    IntersectionEliminate { index: usize, next: Box<RangeProof> },
    IntersectionIntroduce { proofs: Box<[RangeProof]> },
    UnionIntroduce { index: usize, next: Box<RangeProof> },
    UnionEliminate { proofs: Box<[RangeProof]> },
}

#[derive(Clone, Debug)]
pub(super) struct Bridge {
    pub(super) sub: ConceptName,
    pub(super) sup: ConceptName,
    pub(super) property: DataPropertyName,
    pub(super) producer: SourceDirection,
    pub(super) producer_path: Box<[usize]>,
    pub(super) consumer: SourceDirection,
    pub(super) consumer_path: Box<[usize]>,
    pub(super) range: RangeProof,
    pub(super) datatype_definitions: Box<[AxiomId]>,
}

impl Bridge {
    pub(super) fn sources(&self, mut visit: impl FnMut(AxiomId)) {
        visit(self.producer.axiom);
        visit(self.consumer.axiom);
        for &definition in &self.datatype_definitions {
            visit(definition);
        }
    }
}

struct Producer {
    sub: ConceptName,
    property: DataPropertyName,
    range: DataRange,
    direction: SourceDirection,
    path: Box<[usize]>,
    datatype_definitions: Box<[AxiomId]>,
}

struct Consumer {
    sup: ConceptName,
    property: DataPropertyName,
    range: DataRange,
    direction: SourceDirection,
    path: Box<[usize]>,
    datatype_definitions: Box<[AxiomId]>,
}

struct DefinitionTable {
    ranges: FxMap<String, DataRange>,
    axioms: FxMap<String, AxiomId>,
}

struct ResolvedRange {
    range: DataRange,
    sources: Box<[AxiomId]>,
}

fn definition_table(
    source: &Ontology,
    budget: &mut Budget<'_>,
) -> Result<DefinitionTable, ImplicationMiss> {
    let mut ranges = FxMap::default();
    let mut axioms = FxMap::default();
    for (axiom, value) in source.axioms() {
        let Axiom::DatatypeDefinition(datatype, range) = value else {
            continue;
        };
        budget.work(1)?;
        if datatype.is_language_string() {
            return Err(ImplicationMiss::Unsupported);
        }
        let Datatype::Custom(iri) = datatype else {
            return Err(ImplicationMiss::Unsupported);
        };
        budget.charge(iri.len().saturating_add(64))?;
        charge_range(range, budget, 0)?;
        if ranges.insert(iri.clone(), range.clone()).is_some()
            || axioms.insert(iri.clone(), axiom).is_some()
        {
            return Err(ImplicationMiss::Unsupported);
        }
    }
    let definitions = DefinitionTable { ranges, axioms };
    let names = definitions.ranges.keys().cloned().collect::<Vec<_>>();
    for iri in names {
        if resolve_range(
            &DataRange::Datatype(Datatype::Custom(iri)),
            &definitions,
            budget,
        )?
        .is_none()
        {
            return Err(ImplicationMiss::Unsupported);
        }
    }
    Ok(definitions)
}

fn resolve_range(
    range: &DataRange,
    definitions: &DefinitionTable,
    budget: &mut Budget<'_>,
) -> Result<Option<ResolvedRange>, ImplicationMiss> {
    let resolved = match resolve_user_datatypes_checked(
        range,
        &definitions.ranges,
        MAX_PATH_DEPTH,
        MAX_DEFINITION_NODES,
    ) {
        Ok(resolved) => resolved,
        Err(
            sroiq_syntax::datatype::DatatypeDefinitionError::Depth
            | sroiq_syntax::datatype::DatatypeDefinitionError::Nodes,
        ) => return Err(ImplicationMiss::Resource),
        Err(_) => return Ok(None),
    };
    charge_range(&resolved.range, budget, 0)?;
    let mut sources = Vec::with_capacity(resolved.definitions.len());
    for iri in resolved.definitions {
        let Some(&axiom) = definitions.axioms.get(&iri) else {
            return Ok(None);
        };
        sources.push(axiom);
    }
    sources.sort_unstable();
    sources.dedup();
    budget.charge(
        sources
            .len()
            .checked_mul(std::mem::size_of::<AxiomId>())
            .ok_or(ImplicationMiss::Resource)?,
    )?;
    Ok(Some(ResolvedRange {
        range: resolved.range,
        sources: sources.into_boxed_slice(),
    }))
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Endpoint<T> {
    value: T,
    inclusive: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct OrderedInterval<T> {
    lower: Option<Endpoint<T>>,
    upper: Option<Endpoint<T>>,
}

impl<T: Ord> OrderedInterval<T> {
    fn unbounded() -> Self {
        Self {
            lower: None,
            upper: None,
        }
    }

    fn is_empty(&self) -> bool {
        match (&self.lower, &self.upper) {
            (Some(lower), Some(upper)) => {
                lower.value > upper.value
                    || (lower.value == upper.value && !(lower.inclusive && upper.inclusive))
            }
            _ => false,
        }
    }

    fn tighten_lower(&mut self, candidate: Endpoint<T>) {
        let replace = match &self.lower {
            None => true,
            Some(current) => {
                candidate.value > current.value
                    || (candidate.value == current.value && !candidate.inclusive)
            }
        };
        if replace {
            self.lower = Some(candidate);
        }
    }

    fn tighten_upper(&mut self, candidate: Endpoint<T>) {
        let replace = match &self.upper {
            None => true,
            Some(current) => {
                candidate.value < current.value
                    || (candidate.value == current.value && !candidate.inclusive)
            }
        };
        if replace {
            self.upper = Some(candidate);
        }
    }

    fn is_subset_of(&self, other: &Self) -> bool {
        if self.is_empty() {
            return true;
        }
        let lower_ok = match (&self.lower, &other.lower) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(from), Some(to)) => {
                from.value > to.value
                    || (from.value == to.value && (!from.inclusive || to.inclusive))
            }
        };
        let upper_ok = match (&self.upper, &other.upper) {
            (_, None) => true,
            (None, Some(_)) => false,
            (Some(from), Some(to)) => {
                from.value < to.value
                    || (from.value == to.value && (!from.inclusive || to.inclusive))
            }
        };
        lower_ok && upper_ok
    }
}

fn directed<'a>(
    source: &'a Ontology,
    direction: &SourceDirection,
) -> Option<(&'a Concept, &'a Concept)> {
    match source.axiom(direction.axiom)? {
        Axiom::SubClassOf(left, right) if direction.left == 0 && direction.right == 1 => {
            Some((left, right))
        }
        Axiom::EquivalentClasses(classes) if direction.left != direction.right => classes
            .get(direction.left)
            .zip(classes.get(direction.right)),
        _ => None,
    }
}

fn visit_directions(
    source: &Ontology,
    mut visit: impl FnMut(SourceDirection, &Concept, &Concept) -> Result<(), ImplicationMiss>,
) -> Result<(), ImplicationMiss> {
    for (axiom, value) in source.axioms() {
        match value {
            Axiom::SubClassOf(left, right) => visit(
                SourceDirection {
                    axiom,
                    left: 0,
                    right: 1,
                },
                left,
                right,
            )?,
            Axiom::EquivalentClasses(classes) => {
                for (left_index, left) in classes.iter().enumerate() {
                    for (right_index, right) in classes.iter().enumerate() {
                        if left_index != right_index {
                            visit(
                                SourceDirection {
                                    axiom,
                                    left: left_index,
                                    right: right_index,
                                },
                                left,
                                right,
                            )?;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn visit_conjuncts<'a>(
    concept: &'a Concept,
    path: &mut Vec<usize>,
    budget: &mut Budget<'_>,
    visit: &mut impl FnMut(&'a Concept, &[usize]) -> Result<(), ImplicationMiss>,
) -> Result<(), ImplicationMiss> {
    budget.work(1)?;
    if path.len() > MAX_PATH_DEPTH {
        return Err(ImplicationMiss::Resource);
    }
    budget.charge(path.len().saturating_mul(8).saturating_add(32))?;
    visit(concept, path)?;
    if let Concept::And(children) = concept {
        for (index, child) in children.iter().enumerate() {
            path.push(index);
            visit_conjuncts(child, path, budget, visit)?;
            path.pop();
        }
    }
    Ok(())
}

fn at_conjunct_path<'a>(mut concept: &'a Concept, path: &[usize]) -> Option<&'a Concept> {
    if path.len() > MAX_PATH_DEPTH {
        return None;
    }
    for &index in path {
        let Concept::And(children) = concept else {
            return None;
        };
        concept = children.get(index)?;
    }
    Some(concept)
}

fn is_numeric_datatype(datatype: &Datatype) -> bool {
    datatype.is_integer_family()
        || matches!(
            datatype,
            Datatype::Decimal | Datatype::OwlRational | Datatype::OwlReal
        )
}

fn is_character_datatype(datatype: &Datatype) -> bool {
    is_xsd_string_datatype(datatype)
        || *datatype == Datatype::PlainLiteral
        || *datatype == Datatype::AnyUri
        || datatype.is_language_string()
}

fn is_automaton_character_datatype(datatype: &Datatype) -> bool {
    is_xsd_string_datatype(datatype)
        || matches!(datatype, Datatype::PlainLiteral | Datatype::AnyUri)
}

fn is_temporal_datatype(datatype: &Datatype) -> bool {
    matches!(datatype, Datatype::DateTime | Datatype::DateTimeStamp)
}

fn is_ieee_datatype(datatype: &Datatype) -> bool {
    matches!(datatype, Datatype::Float | Datatype::Double)
}

fn is_binary_datatype(datatype: &Datatype) -> bool {
    matches!(datatype, Datatype::HexBinary | Datatype::Base64Binary)
}

fn is_supported_datatype(datatype: &Datatype) -> bool {
    is_numeric_datatype(datatype)
        || is_character_datatype(datatype)
        || is_temporal_datatype(datatype)
        || is_binary_datatype(datatype)
        || is_ieee_datatype(datatype)
        || matches!(datatype, Datatype::XmlLiteral | Datatype::RdfsLiteral)
}

/// Exact OWL 2 Direct Semantics value-space inclusion `(sub)^DT ⊆ (sup)^DT`
/// over the supported built-in datatype map.
fn datatype_subsumes(sub: &Datatype, sup: &Datatype) -> bool {
    if !is_supported_datatype(sub) || !is_supported_datatype(sup) {
        return false;
    }
    if *sup == Datatype::RdfsLiteral {
        return true;
    }
    if *sub == Datatype::RdfsLiteral {
        return false;
    }
    if sub.is_language_string() && sup.is_language_string() {
        return true;
    }
    if sub == sup {
        return true;
    }
    if sub.is_integer_family() && sup.is_integer_family() {
        let (sub_lo, sub_hi) = implicit_integer_bounds(sub);
        let (sup_lo, sup_hi) = implicit_integer_bounds(sup);
        return sup_lo.is_none_or(|lo| sub_lo.is_some_and(|s_lo| s_lo >= lo))
            && sup_hi.is_none_or(|hi| sub_hi.is_some_and(|s_hi| s_hi <= hi));
    }
    if sub.is_integer_family()
        && matches!(
            sup,
            Datatype::Decimal | Datatype::OwlRational | Datatype::OwlReal
        )
    {
        return true;
    }
    if *sub == Datatype::Decimal && matches!(sup, Datatype::OwlRational | Datatype::OwlReal) {
        return true;
    }
    if *sub == Datatype::OwlRational && *sup == Datatype::OwlReal {
        return true;
    }
    if (is_xsd_string_datatype(sub) || sub.is_language_string()) && *sup == Datatype::PlainLiteral {
        return true;
    }
    if is_xsd_string_datatype(sub) && is_xsd_string_datatype(sup) {
        return match sup {
            Datatype::String => true,
            Datatype::NormalizedString => *sub != Datatype::String,
            Datatype::Token => !matches!(sub, Datatype::String | Datatype::NormalizedString),
            Datatype::NmToken => {
                matches!(sub, Datatype::NmToken | Datatype::Name | Datatype::NcName)
            }
            Datatype::Name => matches!(sub, Datatype::Name | Datatype::NcName),
            Datatype::NcName => *sub == Datatype::NcName,
            Datatype::Language => *sub == Datatype::Language,
            _ => false,
        };
    }
    *sub == Datatype::DateTimeStamp && *sup == Datatype::DateTime
}

fn charge_literal_surface(
    literal: &Literal,
    budget: &mut Budget<'_>,
) -> Result<(), ImplicationMiss> {
    budget.charge(
        literal
            .lexical
            .len()
            .saturating_add(literal.lang.as_ref().map_or(0, String::len))
            .saturating_add(64),
    )?;
    if let Datatype::Custom(iri) = &literal.datatype {
        budget.charge(iri.len())?;
    }
    Ok(())
}

fn parse_rational_bound(
    bound: &Literal,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
) -> Result<Option<ExactRational>, ImplicationMiss> {
    if bound.lang.is_some()
        || !registry
            .checker_for(&bound.datatype)
            .is_some_and(|checker| checker.is_valid_lexical(&bound.lexical))
    {
        return Ok(None);
    }
    let parsed = match bound.datatype {
        Datatype::OwlRational => ExactRational::from_fraction_lexical(&bound.lexical),
        Datatype::OwlReal => ExactRational::from_decimal_lexical(&bound.lexical),
        _ if bound.datatype.is_decimal_family() => {
            ExactRational::from_decimal_lexical(&bound.lexical)
        }
        _ => None,
    };
    if let Some(value) = &parsed {
        budget.charge(value.estimated_bytes())?;
    }
    Ok(parsed)
}

fn supported_one_of_literal(
    literal: &Literal,
    registry: &CheckerRegistry,
    budget: &mut Budget<'_>,
) -> Result<bool, ImplicationMiss> {
    budget.work(1)?;
    charge_literal_surface(literal, budget)?;
    if literal.datatype.is_language_string() {
        return Ok(literal.is_valid_language_string());
    }
    if literal.datatype == Datatype::PlainLiteral {
        return Ok(literal.lang.is_none() && plain_literal_parts(&literal.lexical).is_some());
    }
    if literal.datatype.is_decimal_family() || literal.datatype == Datatype::OwlRational {
        return Ok(parse_rational_bound(literal, registry, budget)?.is_some());
    }
    if is_xsd_string_datatype(&literal.datatype)
        || literal.datatype == Datatype::AnyUri
        || literal.datatype == Datatype::XmlLiteral
        || is_binary_datatype(&literal.datatype)
        || is_ieee_datatype(&literal.datatype)
    {
        return Ok(literal.lang.is_none()
            && registry
                .checker_for(&literal.datatype)
                .is_some_and(|checker| checker.is_valid_lexical(&literal.lexical)));
    }
    if is_temporal_datatype(&literal.datatype) {
        if literal.lang.is_some() {
            return Ok(false);
        }
        let Some((coord, _)) = parse_temporal_bound(
            &literal.lexical,
            literal.datatype == Datatype::DateTimeStamp,
        ) else {
            return Ok(false);
        };
        budget.charge(coord.estimated_bytes())?;
        return Ok(true);
    }
    Ok(false)
}

fn supported_restriction(
    base: &Datatype,
    facets: &[(Facet, Literal)],
    budget: &mut Budget<'_>,
) -> Result<bool, ImplicationMiss> {
    budget.work(facets.len().saturating_add(1))?;
    if !is_supported_datatype(base) || *base == Datatype::RdfsLiteral || base.is_language_string() {
        return Ok(false);
    }
    let registry = CheckerRegistry::new();
    if registry.checker_for(base).is_none() {
        return Ok(false);
    }
    if is_ieee_datatype(base) {
        for (_, bound) in facets {
            charge_literal_surface(bound, budget)?;
        }
        budget.charge(64)?;
        return Ok(IeeeDomain::restriction(base, facets).is_ok());
    }
    for (facet, bound) in facets {
        charge_literal_surface(bound, budget)?;
        if base.is_integer_family() {
            if !matches!(
                facet,
                Facet::MinInclusive
                    | Facet::MinExclusive
                    | Facet::MaxInclusive
                    | Facet::MaxExclusive
            ) || bound.lang.is_some()
            {
                return Ok(false);
            }
            let canonical = registry.canonicalize_value(bound);
            budget.charge(canonical.lexical.len().saturating_add(64))?;
            if !canonical.datatype.is_integer_family()
                || !registry
                    .checker_for(&canonical.datatype)
                    .is_some_and(|checker| checker.is_valid_lexical(&canonical.lexical))
            {
                return Ok(false);
            }
            let Some(value) = ExactRational::from_decimal_lexical(&canonical.lexical) else {
                return Ok(false);
            };
            budget.charge(value.estimated_bytes())?;
            if !value.is_integer() {
                return Ok(false);
            }
        } else if *base == Datatype::Decimal {
            if !matches!(
                facet,
                Facet::MinInclusive
                    | Facet::MinExclusive
                    | Facet::MaxInclusive
                    | Facet::MaxExclusive
            ) || !bound.datatype.is_decimal_family()
                || !DecimalChecker::new().is_valid_lexical(&bound.lexical)
            {
                return Ok(false);
            }
            if parse_rational_bound(bound, &registry, budget)?.is_none() {
                return Ok(false);
            }
        } else if *base == Datatype::OwlRational {
            if !matches!(
                facet,
                Facet::MinInclusive
                    | Facet::MinExclusive
                    | Facet::MaxInclusive
                    | Facet::MaxExclusive
            ) || !bound.datatype.is_rational_family()
            {
                return Ok(false);
            }
            if parse_rational_bound(bound, &registry, budget)?.is_none() {
                return Ok(false);
            }
        } else if *base == Datatype::OwlReal {
            if !matches!(
                facet,
                Facet::MinInclusive
                    | Facet::MinExclusive
                    | Facet::MaxInclusive
                    | Facet::MaxExclusive
            ) || !(bound.datatype.is_rational_family() || bound.datatype == Datatype::OwlReal)
            {
                return Ok(false);
            }
            if parse_rational_bound(bound, &registry, budget)?.is_none() {
                return Ok(false);
            }
        } else if is_binary_datatype(base) {
            if !matches!(facet, Facet::Length | Facet::MinLength | Facet::MaxLength)
                || bound.lang.is_some()
                || !bound.datatype.is_integer_family()
                || !registry
                    .checker_for(&bound.datatype)
                    .is_some_and(|checker| checker.is_valid_lexical(&bound.lexical))
                || bound.lexical.parse::<u64>().is_err()
            {
                return Ok(false);
            }
        } else if is_xsd_string_datatype(base)
            || matches!(base, Datatype::PlainLiteral | Datatype::AnyUri)
        {
            match facet {
                Facet::Length | Facet::MinLength | Facet::MaxLength => {
                    if bound.lang.is_some()
                        || !bound.datatype.is_integer_family()
                        || !registry
                            .checker_for(&bound.datatype)
                            .is_some_and(|checker| checker.is_valid_lexical(&bound.lexical))
                        || bound.lexical.parse::<u64>().is_err()
                    {
                        return Ok(false);
                    }
                }
                Facet::Pattern => {
                    if bound.lang.is_some()
                        || !is_xsd_string_datatype(&bound.datatype)
                        || !registry
                            .checker_for(&bound.datatype)
                            .is_some_and(|checker| checker.is_valid_lexical(&bound.lexical))
                        || !is_valid_xsd_pattern(&bound.lexical)
                    {
                        return Ok(false);
                    }
                }
                Facet::LangRange if *base == Datatype::PlainLiteral => {
                    if bound.lang.is_some()
                        || !is_xsd_string_datatype(&bound.datatype)
                        || !registry
                            .checker_for(&bound.datatype)
                            .is_some_and(|checker| checker.is_valid_lexical(&bound.lexical))
                        || basic_language_range(&bound.lexical).is_none()
                    {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        } else if is_temporal_datatype(base) {
            if !matches!(
                facet,
                Facet::MinInclusive
                    | Facet::MinExclusive
                    | Facet::MaxInclusive
                    | Facet::MaxExclusive
            ) || bound.lang.is_some()
                || !is_temporal_datatype(&bound.datatype)
            {
                return Ok(false);
            }
            let require_tz =
                *base == Datatype::DateTimeStamp || bound.datatype == Datatype::DateTimeStamp;
            let Some((coord, _)) = parse_temporal_bound(&bound.lexical, require_tz) else {
                return Ok(false);
            };
            budget.charge(coord.estimated_bytes())?;
        } else {
            return Ok(false);
        }
    }
    Ok(true)
}

fn supported_range(
    range: &DataRange,
    budget: &mut Budget<'_>,
    depth: usize,
) -> Result<bool, ImplicationMiss> {
    budget.work(1)?;
    if depth > MAX_PATH_DEPTH {
        return Err(ImplicationMiss::Resource);
    }
    if let Datatype::Custom(iri) = match range {
        DataRange::Datatype(datatype) | DataRange::Restriction { base: datatype, .. } => datatype,
        _ => &Datatype::Integer,
    } {
        budget.charge(iri.len())?;
    }
    match range {
        DataRange::Datatype(datatype) => Ok(is_supported_datatype(datatype)),
        DataRange::Restriction { base, facets } => supported_restriction(base, facets, budget),
        DataRange::OneOf(literals) => {
            let registry = CheckerRegistry::new();
            for literal in literals {
                if !supported_one_of_literal(literal, &registry, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        DataRange::Intersection(parts) | DataRange::Union(parts) if !parts.is_empty() => {
            for part in parts {
                if !supported_range(part, budget, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn numeric_interval(
    base: &Datatype,
    facets: &[(Facet, Literal)],
    budget: &mut Budget<'_>,
) -> Result<Option<OrderedInterval<ExactRational>>, ImplicationMiss> {
    let registry = CheckerRegistry::new();
    let mut interval = OrderedInterval::unbounded();
    if base.is_integer_family() {
        let (lo, hi) = implicit_integer_bounds(base);
        if let Some(lo) = lo {
            interval.tighten_lower(Endpoint {
                value: ExactRational::from_i128(lo),
                inclusive: true,
            });
        }
        if let Some(hi) = hi {
            interval.tighten_upper(Endpoint {
                value: ExactRational::from_i128(hi),
                inclusive: true,
            });
        }
        for (facet, bound) in facets {
            budget.work(1)?;
            let canonical = registry.canonicalize_value(bound);
            let Some(raw) = ExactRational::from_decimal_lexical(&canonical.lexical) else {
                return Ok(None);
            };
            budget.charge(raw.estimated_bytes())?;
            if !raw.is_integer() {
                return Ok(None);
            }
            match facet {
                Facet::MinInclusive => interval.tighten_lower(Endpoint {
                    value: raw,
                    inclusive: true,
                }),
                Facet::MinExclusive => interval.tighten_lower(Endpoint {
                    value: raw.add_integer(1),
                    inclusive: true,
                }),
                Facet::MaxInclusive => interval.tighten_upper(Endpoint {
                    value: raw,
                    inclusive: true,
                }),
                Facet::MaxExclusive => interval.tighten_upper(Endpoint {
                    value: raw.add_integer(-1),
                    inclusive: true,
                }),
                _ => return Ok(None),
            }
        }
        return Ok(Some(interval));
    }
    if !matches!(
        base,
        Datatype::Decimal | Datatype::OwlRational | Datatype::OwlReal
    ) {
        return Ok(None);
    }
    for (facet, bound) in facets {
        budget.work(1)?;
        let Some(value) = parse_rational_bound(bound, &registry, budget)? else {
            return Ok(None);
        };
        let inclusive = matches!(facet, Facet::MinInclusive | Facet::MaxInclusive);
        match facet {
            Facet::MinInclusive | Facet::MinExclusive => {
                interval.tighten_lower(Endpoint { value, inclusive });
            }
            Facet::MaxInclusive | Facet::MaxExclusive => {
                interval.tighten_upper(Endpoint { value, inclusive });
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(interval))
}

struct StringConstraintSummary {
    min_len: u64,
    max_len: Option<u64>,
}

impl StringConstraintSummary {
    fn is_empty(&self) -> bool {
        self.max_len.is_some_and(|max| self.min_len > max)
    }
}

fn summarize_string_constraints(
    base: &Datatype,
    facets: &[(Facet, Literal)],
    budget: &mut Budget<'_>,
) -> Result<Option<StringConstraintSummary>, ImplicationMiss> {
    if !is_character_datatype(base) {
        return Ok(None);
    }
    let mut min_len = if matches!(
        base,
        Datatype::NcName | Datatype::Name | Datatype::NmToken | Datatype::Language
    ) {
        1u64
    } else {
        0u64
    };
    let mut max_len: Option<u64> = None;
    for (facet, bound) in facets {
        budget.work(1)?;
        match facet {
            Facet::Length => {
                let Ok(n) = bound.lexical.parse::<u64>() else {
                    return Ok(None);
                };
                min_len = min_len.max(n);
                max_len = Some(max_len.map_or(n, |m| m.min(n)));
            }
            Facet::MinLength => {
                let Ok(n) = bound.lexical.parse::<u64>() else {
                    return Ok(None);
                };
                min_len = min_len.max(n);
            }
            Facet::MaxLength => {
                let Ok(n) = bound.lexical.parse::<u64>() else {
                    return Ok(None);
                };
                max_len = Some(max_len.map_or(n, |m| m.min(n)));
            }
            Facet::Pattern => {}
            Facet::LangRange if *base == Datatype::PlainLiteral => {
                let Some(normalized) = basic_language_range(&bound.lexical) else {
                    return Ok(None);
                };
                budget.charge(normalized.len().saturating_add(32))?;
            }
            _ => return Ok(None),
        }
    }
    Ok(Some(StringConstraintSummary { min_len, max_len }))
}

struct TemporalIntervals {
    zoned: OrderedInterval<TemporalCoordinate>,
    unzoned: Option<OrderedInterval<TemporalCoordinate>>,
}

impl TemporalIntervals {
    fn is_empty(&self) -> bool {
        self.zoned.is_empty() && self.unzoned.as_ref().is_none_or(OrderedInterval::is_empty)
    }

    fn is_subset_of(&self, other: &Self) -> bool {
        if !self.zoned.is_subset_of(&other.zoned) {
            return false;
        }
        match (&self.unzoned, &other.unzoned) {
            (None, _) => true,
            (Some(from), None) => from.is_empty(),
            (Some(from), Some(to)) => from.is_subset_of(to),
        }
    }
}

fn temporal_intervals(
    base: &Datatype,
    facets: &[(Facet, Literal)],
    budget: &mut Budget<'_>,
) -> Result<Option<TemporalIntervals>, ImplicationMiss> {
    let require_tz = match base {
        Datatype::DateTime => false,
        Datatype::DateTimeStamp => true,
        _ => return Ok(None),
    };
    let mut zoned = OrderedInterval::unbounded();
    let mut unzoned = (!require_tz).then(OrderedInterval::unbounded);
    for (facet, bound) in facets {
        budget.work(1)?;
        let (lower, inclusive) = match facet {
            Facet::MinInclusive => (true, true),
            Facet::MinExclusive => (true, false),
            Facet::MaxInclusive => (false, true),
            Facet::MaxExclusive => (false, false),
            _ => return Ok(None),
        };
        let Some((coordinate, tz_present)) = parse_temporal_bound(
            &bound.lexical,
            require_tz || bound.datatype == Datatype::DateTimeStamp,
        ) else {
            return Ok(None);
        };
        budget.charge(coordinate.estimated_bytes())?;
        let cross_coordinate = if lower {
            coordinate.add_seconds(TIMEZONE_UNCERTAINTY_SECONDS)
        } else {
            coordinate.add_seconds(-TIMEZONE_UNCERTAINTY_SECONDS)
        };
        let same_endpoint = Endpoint {
            value: coordinate,
            inclusive,
        };
        let opposite_endpoint = Endpoint {
            value: cross_coordinate,
            inclusive: false,
        };
        if tz_present {
            if lower {
                zoned.tighten_lower(same_endpoint);
                if let Some(unzoned) = &mut unzoned {
                    unzoned.tighten_lower(opposite_endpoint);
                }
            } else {
                zoned.tighten_upper(same_endpoint);
                if let Some(unzoned) = &mut unzoned {
                    unzoned.tighten_upper(opposite_endpoint);
                }
            }
        } else if lower {
            zoned.tighten_lower(opposite_endpoint);
            if let Some(unzoned) = &mut unzoned {
                unzoned.tighten_lower(same_endpoint);
            }
        } else {
            zoned.tighten_upper(opposite_endpoint);
            if let Some(unzoned) = &mut unzoned {
                unzoned.tighten_upper(same_endpoint);
            }
        }
    }
    Ok(Some(TemporalIntervals { zoned, unzoned }))
}

/// Length is measured in octets, independently of the lexical encoding.
/// The two binary datatypes retain their distinct OWL value spaces: this
/// summary never establishes a cross-carrier inclusion.
fn binary_length_interval(
    facets: &[(Facet, Literal)],
    budget: &mut Budget<'_>,
) -> Result<Option<OrderedInterval<u64>>, ImplicationMiss> {
    let mut interval = OrderedInterval::unbounded();
    interval.tighten_lower(Endpoint {
        value: 0,
        inclusive: true,
    });
    for (facet, bound) in facets {
        budget.work(1)?;
        let Ok(value) = bound.lexical.parse::<u64>() else {
            return Ok(None);
        };
        let endpoint = Endpoint {
            value,
            inclusive: true,
        };
        match facet {
            Facet::Length => {
                interval.tighten_lower(endpoint.clone());
                interval.tighten_upper(endpoint);
            }
            Facet::MinLength => interval.tighten_lower(endpoint),
            Facet::MaxLength => interval.tighten_upper(endpoint),
            _ => return Ok(None),
        }
    }
    Ok(Some(interval))
}

fn is_provably_empty_source(
    range: &DataRange,
    budget: &mut Budget<'_>,
) -> Result<bool, ImplicationMiss> {
    budget.work(1)?;
    match range {
        DataRange::OneOf(literals) => Ok(literals.is_empty()),
        DataRange::Restriction { base, facets } => {
            if is_ieee_datatype(base) {
                budget.work(facets.len())?;
                budget.charge(64)?;
                return Ok(
                    IeeeDomain::restriction(base, facets).is_ok_and(|domain| domain.is_empty())
                );
            }
            if is_binary_datatype(base) {
                return Ok(binary_length_interval(facets, budget)?
                    .is_some_and(|interval| interval.is_empty()));
            }
            if is_numeric_datatype(base) {
                return Ok(numeric_interval(base, facets, budget)?
                    .is_some_and(|interval| interval.is_empty()));
            }
            if is_character_datatype(base) {
                return Ok(summarize_string_constraints(base, facets, budget)?
                    .is_some_and(|summary| summary.is_empty()));
            }
            if is_temporal_datatype(base) {
                return Ok(temporal_intervals(base, facets, budget)?
                    .is_some_and(|intervals| intervals.is_empty()));
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

fn restriction_subsumes(
    from: &DataRange,
    to: &DataRange,
    budget: &mut Budget<'_>,
) -> Result<bool, ImplicationMiss> {
    budget.work(1)?;
    let (from_base, from_facets): (&Datatype, &[(Facet, Literal)]) = match from {
        DataRange::Datatype(base) => (base, &[]),
        DataRange::Restriction { base, facets } => (base, facets),
        _ => return Ok(false),
    };
    let (to_base, to_facets): (&Datatype, &[(Facet, Literal)]) = match to {
        DataRange::Restriction { base, facets } => (base, facets),
        DataRange::Datatype(base)
            if from_base.is_integer_family() && base.is_integer_family()
                || is_automaton_character_datatype(from_base)
                    && is_automaton_character_datatype(base) =>
        {
            (base, &[])
        }
        _ => return Ok(false),
    };
    let character_pair = is_automaton_character_datatype(from_base)
        && is_automaton_character_datatype(to_base)
        && (matches!(from_base, Datatype::AnyUri) == matches!(to_base, Datatype::AnyUri));
    if !(datatype_subsumes(from_base, to_base)
        || from_base.is_integer_family() && to_base.is_integer_family()
        || character_pair)
    {
        return Ok(false);
    }
    if is_numeric_datatype(from_base) && is_numeric_datatype(to_base) {
        let Some(from_interval) = numeric_interval(from_base, from_facets, budget)? else {
            return Ok(false);
        };
        let Some(to_interval) = numeric_interval(to_base, to_facets, budget)? else {
            return Ok(false);
        };
        return Ok(from_interval.is_subset_of(&to_interval));
    }
    if is_ieee_datatype(from_base) && from_base == to_base {
        budget.work(from_facets.len().saturating_add(to_facets.len()))?;
        budget.charge(128)?;
        let Ok(from) = IeeeDomain::restriction(from_base, from_facets) else {
            return Ok(false);
        };
        let Ok(to) = IeeeDomain::restriction(to_base, to_facets) else {
            return Ok(false);
        };
        return Ok(from.is_subset_of(&to));
    }
    if is_binary_datatype(from_base) && from_base == to_base {
        let Some(from_interval) = binary_length_interval(from_facets, budget)? else {
            return Ok(false);
        };
        let Some(to_interval) = binary_length_interval(to_facets, budget)? else {
            return Ok(false);
        };
        return Ok(from_interval.is_subset_of(&to_interval));
    }
    if from_base.is_language_string() && *to_base == Datatype::PlainLiteral {
        if !from_facets.is_empty() {
            return Ok(false);
        }
        for (facet, bound) in to_facets {
            budget.work(1)?;
            if *facet != Facet::LangRange
                || basic_language_range(&bound.lexical).as_deref() != Some("*")
            {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    if character_pair {
        budget.work(from_facets.len().saturating_add(to_facets.len()))?;
        budget.charge(PATTERN_PRODUCT_ALLOCATION_CHARGE)?;
        return exact_character_restriction_subset(
            from_base,
            from_facets,
            to_base,
            to_facets,
            MAX_PATTERN_COUNTEREXAMPLE_BYTES,
        )
        .map_err(|error| match error {
            FiniteDomainUnknown::ValueLimit | FiniteDomainUnknown::DepthLimit => {
                ImplicationMiss::Resource
            }
            _ => ImplicationMiss::Unsupported,
        });
    }
    if is_temporal_datatype(from_base) && is_temporal_datatype(to_base) {
        let Some(from_intervals) = temporal_intervals(from_base, from_facets, budget)? else {
            return Ok(false);
        };
        let Some(to_intervals) = temporal_intervals(to_base, to_facets, budget)? else {
            return Ok(false);
        };
        return Ok(from_intervals.is_subset_of(&to_intervals));
    }
    Ok(false)
}

fn one_of_included_in(
    literals: &[Literal],
    to: &DataRange,
    budget: &mut Budget<'_>,
) -> Result<bool, ImplicationMiss> {
    let registry = CheckerRegistry::new();
    for literal in literals {
        budget.work(1)?;
        if !supported_one_of_literal(literal, &registry, budget)? {
            return Ok(false);
        }
        if to.satisfies(literal, &registry) != Ok(true) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn charge_range(
    range: &DataRange,
    budget: &mut Budget<'_>,
    depth: usize,
) -> Result<(), ImplicationMiss> {
    budget.work(1)?;
    if depth > MAX_PATH_DEPTH {
        return Err(ImplicationMiss::Resource);
    }
    budget.charge(std::mem::size_of::<DataRange>())?;
    let charge_datatype =
        |datatype: &Datatype, budget: &mut Budget<'_>| -> Result<(), ImplicationMiss> {
            if let Datatype::Custom(iri) = datatype {
                budget.charge(iri.len())?;
            }
            Ok(())
        };
    let charge_literal =
        |literal: &Literal, budget: &mut Budget<'_>| -> Result<(), ImplicationMiss> {
            budget.charge(
                literal
                    .lexical
                    .len()
                    .saturating_add(literal.lang.as_ref().map_or(0, String::len))
                    .saturating_add(64),
            )?;
            charge_datatype(&literal.datatype, budget)
        };
    match range {
        DataRange::Datatype(datatype) => charge_datatype(datatype, budget)?,
        DataRange::Restriction { base, facets } => {
            charge_datatype(base, budget)?;
            budget.charge(
                facets
                    .len()
                    .checked_mul(std::mem::size_of::<(Facet, Literal)>())
                    .ok_or(ImplicationMiss::Resource)?,
            )?;
            for (_, literal) in facets {
                charge_literal(literal, budget)?;
            }
        }
        DataRange::OneOf(literals) => {
            budget.charge(
                literals
                    .len()
                    .checked_mul(std::mem::size_of::<Literal>())
                    .ok_or(ImplicationMiss::Resource)?,
            )?;
            for literal in literals {
                charge_literal(literal, budget)?;
            }
        }
        DataRange::Intersection(parts) | DataRange::Union(parts) => {
            budget.charge(
                parts
                    .len()
                    .checked_mul(std::mem::size_of::<DataRange>())
                    .ok_or(ImplicationMiss::Resource)?,
            )?;
            for part in parts {
                charge_range(part, budget, depth + 1)?;
            }
        }
        DataRange::Complement(inner) => charge_range(inner, budget, depth + 1)?,
    }
    Ok(())
}

fn propose_range(
    from: &DataRange,
    to: &DataRange,
    budget: &mut Budget<'_>,
    depth: usize,
) -> Result<Option<RangeProof>, ImplicationMiss> {
    budget.work(1)?;
    if depth > MAX_PATH_DEPTH {
        return Err(ImplicationMiss::Resource);
    }
    if depth == 0 && (!supported_range(from, budget, 0)? || !supported_range(to, budget, 0)?) {
        return Ok(None);
    }
    if from == to {
        return Ok(Some(RangeProof::Reflexive));
    }
    if matches!(to, DataRange::Datatype(Datatype::RdfsLiteral)) {
        return Ok(Some(RangeProof::TopLiteral));
    }
    if is_provably_empty_source(from, budget)? {
        return Ok(Some(RangeProof::EmptySource));
    }
    if let (DataRange::Datatype(sub), DataRange::Datatype(sup)) = (from, to)
        && datatype_subsumes(sub, sup)
    {
        return Ok(Some(RangeProof::DatatypeSubtype));
    }
    if let (DataRange::Restriction { base, .. }, DataRange::Datatype(expected)) = (from, to)
        && datatype_subsumes(base, expected)
    {
        return Ok(Some(RangeProof::RestrictionBase));
    }
    if matches!(
        (from, to),
        (
            DataRange::Datatype(_) | DataRange::Restriction { .. },
            DataRange::Restriction { .. }
        ) | (DataRange::Restriction { .. }, DataRange::Datatype(_))
    ) && restriction_subsumes(from, to, budget)?
    {
        return Ok(Some(RangeProof::RestrictionSubsumes));
    }
    if let DataRange::OneOf(literals) = from
        && one_of_included_in(literals, to, budget)?
    {
        return Ok(Some(RangeProof::OneOfInclusion));
    }
    // Invertible connectives first (`Union` on left, `Intersection` on right).
    if let DataRange::Union(parts) = from {
        let mut proofs = Vec::with_capacity(parts.len());
        let mut all_proved = true;
        for part in parts {
            let Some(proof) = propose_range(part, to, budget, depth + 1)? else {
                all_proved = false;
                break;
            };
            proofs.push(proof);
        }
        if all_proved {
            budget.charge(
                proofs
                    .len()
                    .checked_mul(std::mem::size_of::<RangeProof>())
                    .ok_or(ImplicationMiss::Resource)?,
            )?;
            return Ok(Some(RangeProof::UnionEliminate {
                proofs: proofs.into_boxed_slice(),
            }));
        }
    }
    if let DataRange::Intersection(parts) = to {
        let mut proofs = Vec::with_capacity(parts.len());
        let mut all_proved = true;
        for part in parts {
            let Some(proof) = propose_range(from, part, budget, depth + 1)? else {
                all_proved = false;
                break;
            };
            proofs.push(proof);
        }
        if all_proved {
            budget.charge(
                proofs
                    .len()
                    .checked_mul(std::mem::size_of::<RangeProof>())
                    .ok_or(ImplicationMiss::Resource)?,
            )?;
            return Ok(Some(RangeProof::IntersectionIntroduce {
                proofs: proofs.into_boxed_slice(),
            }));
        }
    }
    // Non-invertible choice connectives (`Intersection` on left, `Union` on right).
    if let DataRange::Intersection(parts) = from {
        for (index, part) in parts.iter().enumerate() {
            if let Some(next) = propose_range(part, to, budget, depth + 1)? {
                budget.charge(std::mem::size_of::<RangeProof>())?;
                return Ok(Some(RangeProof::IntersectionEliminate {
                    index,
                    next: Box::new(next),
                }));
            }
        }
    }
    if let DataRange::Union(parts) = to {
        for (index, part) in parts.iter().enumerate() {
            if let Some(next) = propose_range(from, part, budget, depth + 1)? {
                budget.charge(std::mem::size_of::<RangeProof>())?;
                return Ok(Some(RangeProof::UnionIntroduce {
                    index,
                    next: Box::new(next),
                }));
            }
        }
    }
    Ok(None)
}

pub(super) fn propose(
    source: &Ontology,
    budget: &mut Budget<'_>,
) -> Result<Vec<Bridge>, ImplicationMiss> {
    let definitions = definition_table(source, budget)?;
    let mut producers = Vec::new();
    let mut consumers = Vec::new();
    visit_directions(source, |direction, left, right| {
        budget.work(1)?;
        if let Concept::Named(sub) = left {
            let mut path = Vec::new();
            let mut found = Vec::new();
            visit_conjuncts(right, &mut path, budget, &mut |concept, path| {
                if let Concept::DataSomeValuesFrom(property, range) = concept {
                    found.push((*property, range, path.to_vec().into_boxed_slice()));
                }
                Ok(())
            })?;
            for (property, range, path) in found {
                let Some(resolved) = resolve_range(range, &definitions, budget)? else {
                    continue;
                };
                if !supported_range(&resolved.range, budget, 0)? {
                    continue;
                }
                producers.push(Producer {
                    sub: *sub,
                    property,
                    range: resolved.range,
                    direction: direction.clone(),
                    path,
                    datatype_definitions: resolved.sources,
                });
            }
        }
        if let Concept::DataSomeValuesFrom(property, range) = left {
            let mut path = Vec::new();
            let mut found = Vec::new();
            visit_conjuncts(right, &mut path, budget, &mut |concept, path| {
                if let Concept::Named(sup) = concept {
                    found.push((*sup, path.to_vec().into_boxed_slice()));
                }
                Ok(())
            })?;
            for (sup, path) in found {
                let Some(resolved) = resolve_range(range, &definitions, budget)? else {
                    continue;
                };
                if !supported_range(&resolved.range, budget, 0)? {
                    continue;
                }
                consumers.push(Consumer {
                    sup,
                    property: *property,
                    range: resolved.range,
                    direction: direction.clone(),
                    path,
                    datatype_definitions: resolved.sources,
                });
            }
        }
        Ok(())
    })?;

    let mut bridges = Vec::new();
    for producer in &producers {
        for consumer in &consumers {
            budget.work(1)?;
            if producer.property != consumer.property {
                continue;
            }
            let Some(range) = propose_range(&producer.range, &consumer.range, budget, 0)? else {
                continue;
            };
            if bridges.len() >= budget.limits.edges {
                return Err(ImplicationMiss::Resource);
            }
            budget.charge(
                producer
                    .path
                    .len()
                    .saturating_add(consumer.path.len())
                    .saturating_mul(8)
                    .saturating_add(512),
            )?;
            let mut datatype_definitions = producer.datatype_definitions.to_vec();
            datatype_definitions.extend_from_slice(&consumer.datatype_definitions);
            datatype_definitions.sort_unstable();
            datatype_definitions.dedup();
            budget.charge(
                datatype_definitions
                    .len()
                    .checked_mul(std::mem::size_of::<AxiomId>())
                    .ok_or(ImplicationMiss::Resource)?,
            )?;
            bridges.push(Bridge {
                sub: producer.sub,
                sup: consumer.sup,
                property: producer.property,
                producer: producer.direction.clone(),
                producer_path: producer.path.clone(),
                consumer: consumer.direction.clone(),
                consumer_path: consumer.path.clone(),
                range,
                datatype_definitions: datatype_definitions.into_boxed_slice(),
            });
        }
    }
    Ok(bridges)
}

/// Independently replay `proof` against the raw `from` and `to` source ASTs.
/// Every structural step, facet, and literal byte is re-validated without
/// consulting proposer state.
fn verify_range(
    from: &DataRange,
    to: &DataRange,
    proof: &RangeProof,
    budget: &mut Budget<'_>,
    depth: usize,
) -> Result<bool, ImplicationMiss> {
    budget.work(1)?;
    if depth > MAX_PATH_DEPTH {
        return Err(ImplicationMiss::InvalidProof);
    }
    if depth == 0 && (!supported_range(from, budget, 0)? || !supported_range(to, budget, 0)?) {
        return Ok(false);
    }
    match proof {
        RangeProof::Reflexive => Ok(from == to),
        RangeProof::TopLiteral => Ok(matches!(to, DataRange::Datatype(Datatype::RdfsLiteral))),
        RangeProof::EmptySource => is_provably_empty_source(from, budget),
        RangeProof::DatatypeSubtype => match (from, to) {
            (DataRange::Datatype(sub), DataRange::Datatype(sup)) => Ok(datatype_subsumes(sub, sup)),
            _ => Ok(false),
        },
        RangeProof::RestrictionBase => match (from, to) {
            (DataRange::Restriction { base, facets }, DataRange::Datatype(expected))
                if datatype_subsumes(base, expected) =>
            {
                supported_restriction(base, facets, budget)
            }
            _ => Ok(false),
        },
        RangeProof::RestrictionSubsumes => restriction_subsumes(from, to, budget),
        RangeProof::OneOfInclusion => match from {
            DataRange::OneOf(literals) => one_of_included_in(literals, to, budget),
            _ => Ok(false),
        },
        RangeProof::IntersectionEliminate { index, next } => {
            let DataRange::Intersection(parts) = from else {
                return Ok(false);
            };
            let Some(part) = parts.get(*index) else {
                return Ok(false);
            };
            verify_range(part, to, next, budget, depth + 1)
        }
        RangeProof::IntersectionIntroduce { proofs } => {
            let DataRange::Intersection(parts) = to else {
                return Ok(false);
            };
            if parts.is_empty() || proofs.len() != parts.len() {
                return Ok(false);
            }
            for (part, subproof) in parts.iter().zip(proofs.iter()) {
                if !verify_range(from, part, subproof, budget, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        RangeProof::UnionIntroduce { index, next } => {
            let DataRange::Union(parts) = to else {
                return Ok(false);
            };
            let Some(part) = parts.get(*index) else {
                return Ok(false);
            };
            verify_range(from, part, next, budget, depth + 1)
        }
        RangeProof::UnionEliminate { proofs } => {
            let DataRange::Union(parts) = from else {
                return Ok(false);
            };
            if parts.is_empty() || proofs.len() != parts.len() {
                return Ok(false);
            }
            for (part, subproof) in parts.iter().zip(proofs.iter()) {
                if !verify_range(part, to, subproof, budget, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

pub(super) fn verify_bridge(
    source: &Ontology,
    bridge: &Bridge,
    budget: &mut Budget<'_>,
) -> Result<bool, ImplicationMiss> {
    budget.work(1)?;
    let definitions = definition_table(source, budget)?;
    let Some((producer_left, producer_right)) = directed(source, &bridge.producer) else {
        return Ok(false);
    };
    let Some((consumer_left, consumer_right)) = directed(source, &bridge.consumer) else {
        return Ok(false);
    };
    if !matches!(producer_left, Concept::Named(name) if *name == bridge.sub) {
        return Ok(false);
    }
    let Some(Concept::DataSomeValuesFrom(producer_property, producer_range)) =
        at_conjunct_path(producer_right, &bridge.producer_path)
    else {
        return Ok(false);
    };
    let Concept::DataSomeValuesFrom(consumer_property, consumer_range) = consumer_left else {
        return Ok(false);
    };
    if *producer_property != bridge.property || *consumer_property != bridge.property {
        return Ok(false);
    }
    if !matches!(
        at_conjunct_path(consumer_right, &bridge.consumer_path),
        Some(Concept::Named(name)) if *name == bridge.sup
    ) {
        return Ok(false);
    }
    let Some(producer) = resolve_range(producer_range, &definitions, budget)? else {
        return Ok(false);
    };
    let Some(consumer) = resolve_range(consumer_range, &definitions, budget)? else {
        return Ok(false);
    };
    let mut expected_definitions = producer.sources.to_vec();
    expected_definitions.extend_from_slice(&consumer.sources);
    expected_definitions.sort_unstable();
    expected_definitions.dedup();
    if expected_definitions.as_slice() != bridge.datatype_definitions.as_ref() {
        return Ok(false);
    }
    verify_range(&producer.range, &consumer.range, &bridge.range, budget, 0)
}
