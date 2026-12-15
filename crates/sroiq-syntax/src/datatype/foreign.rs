//! Exact symbolic domains for non-rational OWL value spaces.
//!
//! Each disjoint carrier has a normalized set of bulk value lengths plus finite
//! per-value membership flips. Carriers without a length algebra use only the
//! empty and universal bulk sets, which is the former finite/cofinite model.
//! String, URI and binary carriers additionally admit arbitrary Boolean
//! combinations of length intervals without enumerating their value spaces.

use super::constraints::{CertifiedValueKey, FiniteDomainUnknown, certified_value_key};
use super::ieee::IeeeDomain;
use super::pattern::{StringLanguage, XsdPattern};
use super::string::{builtin_pattern, is_xsd_string_datatype};
use super::temporal_domain::TemporalDomain;
use super::{CheckerError, CheckerRegistry, Datatype, Facet, Literal};
use std::collections::BTreeMap;
use std::sync::OnceLock;

const XML_CHARACTER_COUNT: usize = 1_112_033;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum ForeignCarrier {
    Boolean,
    String,
    Language,
    Float,
    Double,
    DateTime,
    AnyUri,
    HexBinary,
    Base64Binary,
    XmlLiteral,
    RdfsLiteral,
}

impl ForeignCarrier {
    const ALL: [Self; 11] = [
        Self::Boolean,
        Self::String,
        Self::Language,
        Self::Float,
        Self::Double,
        Self::DateTime,
        Self::AnyUri,
        Self::HexBinary,
        Self::Base64Binary,
        Self::XmlLiteral,
        Self::RdfsLiteral,
    ];

    fn for_datatype(datatype: &Datatype) -> Option<Self> {
        match datatype {
            Datatype::Boolean => Some(Self::Boolean),
            datatype if is_xsd_string_datatype(datatype) => Some(Self::String),
            datatype if datatype.is_language_string() => Some(Self::Language),
            Datatype::Float => Some(Self::Float),
            Datatype::Double => Some(Self::Double),
            Datatype::DateTime | Datatype::DateTimeStamp => Some(Self::DateTime),
            Datatype::AnyUri => Some(Self::AnyUri),
            Datatype::HexBinary => Some(Self::HexBinary),
            Datatype::Base64Binary => Some(Self::Base64Binary),
            Datatype::XmlLiteral => Some(Self::XmlLiteral),
            _ => None,
        }
    }

    fn default_datatype(self) -> Datatype {
        match self {
            Self::Boolean => Datatype::Boolean,
            Self::String => Datatype::String,
            Self::Language => {
                Datatype::Custom("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString".into())
            }
            Self::Float => Datatype::Float,
            Self::Double => Datatype::Double,
            Self::DateTime => Datatype::DateTime,
            Self::AnyUri => Datatype::AnyUri,
            Self::HexBinary => Datatype::HexBinary,
            Self::Base64Binary => Datatype::Base64Binary,
            Self::XmlLiteral => Datatype::XmlLiteral,
            Self::RdfsLiteral => Datatype::RdfsLiteral,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LengthInterval {
    min: u64,
    max: Option<u64>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct LengthSet {
    intervals: Vec<LengthInterval>,
}

impl LengthSet {
    pub(super) fn empty() -> Self {
        Self {
            intervals: Vec::new(),
        }
    }

    pub(super) fn all() -> Self {
        Self {
            intervals: vec![LengthInterval { min: 0, max: None }],
        }
    }

    pub(super) fn bounded(min: u64, max: Option<u64>) -> Self {
        if max.is_some_and(|max| max < min) {
            Self::empty()
        } else {
            Self {
                intervals: vec![LengthInterval { min, max }],
            }
        }
    }

    pub(super) fn contains(&self, length: u64) -> bool {
        self.intervals
            .iter()
            .any(|interval| length >= interval.min && interval.max.is_none_or(|max| length <= max))
    }

    pub(super) fn contains_any_at_least(&self, min_length: u64) -> bool {
        self.intervals
            .iter()
            .any(|interval| interval.max.is_none_or(|max| max >= min_length))
    }

    pub(super) fn contains_all_at_least(&self, min_length: u64) -> bool {
        self.intervals
            .iter()
            .any(|interval| interval.min <= min_length && interval.max.is_none())
    }

    fn is_empty(&self) -> bool {
        self.intervals.is_empty()
    }

    fn is_all(&self) -> bool {
        self.intervals == [LengthInterval { min: 0, max: None }]
    }

    fn intersection(&self, other: &Self) -> Self {
        let mut intervals = Vec::new();
        for left in &self.intervals {
            for right in &other.intervals {
                let min = left.min.max(right.min);
                let max = match (left.max, right.max) {
                    (Some(left), Some(right)) => Some(left.min(right)),
                    (Some(max), None) | (None, Some(max)) => Some(max),
                    (None, None) => None,
                };
                if max.is_none_or(|max| min <= max) {
                    intervals.push(LengthInterval { min, max });
                }
            }
        }
        Self::normalized(intervals)
    }

    fn union(&self, other: &Self) -> Self {
        Self::normalized(
            self.intervals
                .iter()
                .chain(&other.intervals)
                .copied()
                .collect(),
        )
    }

    fn complement(&self) -> Self {
        let mut intervals = Vec::new();
        let mut next = 0u64;
        for interval in &self.intervals {
            if next < interval.min {
                intervals.push(LengthInterval {
                    min: next,
                    max: Some(interval.min - 1),
                });
            }
            let Some(max) = interval.max else {
                return Self { intervals };
            };
            let Some(after) = max.checked_add(1) else {
                return Self { intervals };
            };
            next = after;
        }
        intervals.push(LengthInterval {
            min: next,
            max: None,
        });
        Self { intervals }
    }

    fn cardinality(&self, alphabet_size: usize) -> Option<usize> {
        let mut total = 0usize;
        for interval in &self.intervals {
            let max = interval.max?;
            let mut length = interval.min;
            loop {
                let exponent = u32::try_from(length).ok()?;
                total = total.checked_add(alphabet_size.checked_pow(exponent)?)?;
                if length == max {
                    break;
                }
                length = length.checked_add(1)?;
            }
        }
        Some(total)
    }

    pub(super) fn stability_cutoff(&self) -> u64 {
        self.intervals
            .iter()
            .map(|interval| match interval.max {
                Some(max) => max.saturating_add(1),
                None => interval.min,
            })
            .max()
            .unwrap_or(0)
    }

    fn normalized(mut intervals: Vec<LengthInterval>) -> Self {
        intervals.sort_by_key(|interval| interval.min);
        let mut normalized: Vec<LengthInterval> = Vec::with_capacity(intervals.len());
        for interval in intervals {
            let Some(previous) = normalized.last_mut() else {
                normalized.push(interval);
                continue;
            };
            let overlaps = previous
                .max
                .is_none_or(|max| max == u64::MAX || interval.min <= max + 1);
            if !overlaps {
                normalized.push(interval);
                continue;
            }
            previous.max = match (previous.max, interval.max) {
                (None, _) | (_, None) => None,
                (Some(left), Some(right)) => Some(left.max(right)),
            };
        }
        Self {
            intervals: normalized,
        }
    }
}

const MAX_TAGGED_LANGUAGE_LEAVES: usize = 8;
const MAX_TAGGED_PAIR_CHECKS: usize = 1_048_576;

/// A Boolean language over pairs `(lexical string, normalized language tag)`.
/// Each leaf is a rectangle of two regular languages. Boolean combinations
/// stay exact, while witnesses are found by enumerating the finitely many
/// acceptance cells induced by those regular languages.
#[derive(Clone, Debug, Eq, PartialEq)]
struct TaggedLanguage {
    expression: TaggedExpression,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum TaggedExpression {
    Rectangle {
        lexical: StringLanguage,
        tag: StringLanguage,
    },
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
}

impl TaggedLanguage {
    fn all() -> Self {
        Self::lexical(StringLanguage::lengths(LengthSet::all()))
    }

    fn lexical(lexical: StringLanguage) -> Self {
        Self {
            expression: TaggedExpression::Rectangle {
                lexical,
                tag: valid_tag_language(),
            },
        }
    }

    fn tag_range(range: &str) -> Result<Self, FiniteDomainUnknown> {
        let normalized = super::basic_language_range(range).ok_or_else(|| {
            FiniteDomainUnknown::Checker(CheckerError::BadFacetBound {
                facet: Facet::LangRange,
                reason: format!("invalid basic language range: {range:?}"),
            })
        })?;
        let tag = if normalized == "*" {
            valid_tag_language()
        } else {
            let mut subtags = normalized.split('-');
            let mut source = subtags
                .next()
                .expect("a validated range has a primary")
                .to_owned();
            // Extended filtering skips only non-singleton subtags before
            // matching each remaining range subtag. Intersecting this regular
            // language with the valid-tag universe preserves BCP 47 syntax.
            for subtag in subtags {
                source.push_str("(-[a-z0-9]{2,8})*-");
                source.push_str(subtag);
            }
            source.push_str("(-[a-z0-9]{1,8})*");
            StringLanguage::pattern(XsdPattern::compile(&source).map_err(|reason| {
                FiniteDomainUnknown::Checker(CheckerError::BadFacetBound {
                    facet: Facet::LangRange,
                    reason,
                })
            })?)
        };
        Ok(Self {
            expression: TaggedExpression::Rectangle {
                lexical: StringLanguage::lengths(LengthSet::all()),
                tag,
            },
        })
    }

    fn contains(&self, lexical: &str, tag: &str) -> bool {
        self.expression.contains(lexical, tag)
    }

    fn intersection(&self, other: &Self) -> Self {
        Self {
            expression: TaggedExpression::And(
                Box::new(self.expression.clone()),
                Box::new(other.expression.clone()),
            ),
        }
    }

    fn union(&self, other: &Self) -> Self {
        Self {
            expression: TaggedExpression::Or(
                Box::new(self.expression.clone()),
                Box::new(other.expression.clone()),
            ),
        }
    }

    fn complement(&self) -> Self {
        Self {
            expression: TaggedExpression::Not(Box::new(self.expression.clone())),
        }
    }

    fn candidates(
        &self,
        blocked: &[(String, String)],
        limit: usize,
        byte_budget: usize,
    ) -> Result<Vec<(String, String)>, FiniteDomainUnknown> {
        if limit == 0 {
            return Ok(Vec::new());
        }
        let empty_language = StringLanguage::lengths(LengthSet::empty());
        let lexical_universe = StringLanguage::lengths(LengthSet::all());
        let tag_universe = valid_tag_language();
        let mut lexical_languages = Vec::new();
        let mut tag_languages = Vec::new();
        self.expression
            .leaves(&mut lexical_languages, &mut tag_languages);
        // Tableau guards can repeat a restriction already folded into a
        // slot, and rectangle leaves fix one coordinate to the full universe
        // or empty set. Removing duplicates and trivial coordinates avoids
        // empty `universe ∩ ¬universe` NFA products and preserves cells.
        lexical_languages =
            unique_nontrivial_languages(lexical_languages, &lexical_universe, &empty_language);
        tag_languages = unique_nontrivial_languages(tag_languages, &tag_universe, &empty_language);
        if lexical_languages.len() > MAX_TAGGED_LANGUAGE_LEAVES
            || tag_languages.len() > MAX_TAGGED_LANGUAGE_LEAVES
        {
            return Err(FiniteDomainUnknown::ValueLimit);
        }
        let lex_masks = 1usize
            .checked_shl(u32::try_from(lexical_languages.len()).unwrap_or(u32::MAX))
            .ok_or(FiniteDomainUnknown::ValueLimit)?;
        let tag_masks = 1usize
            .checked_shl(u32::try_from(tag_languages.len()).unwrap_or(u32::MAX))
            .ok_or(FiniteDomainUnknown::ValueLimit)?;
        let mut active_lex_masks = vec![false; lex_masks];
        let mut active_tag_masks = vec![false; tag_masks];
        let mut any_active = false;
        for (lex_mask, lex_active) in active_lex_masks.iter_mut().enumerate() {
            for (tag_mask, tag_active) in active_tag_masks.iter_mut().enumerate() {
                if self.expression.eval_cell(
                    &empty_language,
                    &lexical_universe,
                    &lexical_languages,
                    lex_mask,
                    &tag_universe,
                    &tag_languages,
                    tag_mask,
                ) {
                    *lex_active = true;
                    *tag_active = true;
                    any_active = true;
                }
            }
        }
        if !any_active {
            return Ok(Vec::new());
        }
        let needed = limit.saturating_add(blocked.len());
        let active_lex_count = active_lex_masks.iter().filter(|&&active| active).count();
        let active_tag_count = active_tag_masks.iter().filter(|&&active| active).count();
        let mut remaining_pair_checks = MAX_TAGGED_PAIR_CHECKS;
        let mut result = Vec::new();
        if active_lex_count > 2 || active_tag_count > 2 {
            let lexical_seeds = coordinate_seeds(
                &lexical_languages,
                &lexical_universe,
                &active_lex_masks,
                needed,
                byte_budget,
            )?;
            let tag_seeds = coordinate_seeds(
                &tag_languages,
                &tag_universe,
                &active_tag_masks,
                needed,
                byte_budget,
            )?;
            result = matching_pairs(
                &self.expression,
                blocked,
                &lexical_seeds,
                &tag_seeds,
                limit,
                &mut remaining_pair_checks,
            )?;
            if result.len() == limit {
                return Ok(result);
            }
        }
        let lexicals = coordinate_candidates(
            &lexical_languages,
            lexical_universe,
            &active_lex_masks,
            needed,
            byte_budget,
        )?;
        let tags = coordinate_candidates(
            &tag_languages,
            tag_universe,
            &active_tag_masks,
            needed,
            byte_budget,
        )?;
        result.extend(matching_pairs(
            &self.expression,
            blocked,
            &lexicals,
            &tags,
            limit,
            &mut remaining_pair_checks,
        )?);
        result.sort_by_key(|(lexical, tag)| {
            (
                lexical.len().saturating_add(tag.len()),
                lexical.clone(),
                tag.clone(),
            )
        });
        result.dedup();
        result.truncate(limit);
        Ok(result)
    }
}

fn unique_nontrivial_languages<'a>(
    languages: Vec<&'a StringLanguage>,
    universe: &StringLanguage,
    empty: &StringLanguage,
) -> Vec<&'a StringLanguage> {
    let mut unique = Vec::with_capacity(languages.len());
    for language in languages {
        if language != universe && language != empty && !unique.contains(&language) {
            unique.push(language);
        }
    }
    unique
}

fn coordinate_seeds(
    languages: &[&StringLanguage],
    universe: &StringLanguage,
    active_masks: &[bool],
    limit: usize,
    byte_budget: usize,
) -> Result<Vec<String>, FiniteDomainUnknown> {
    let mut result = universe.candidates(&[], limit, byte_budget)?;
    for (index, language) in languages.iter().enumerate() {
        let bit = 1usize << index;
        let has_positive = active_masks
            .iter()
            .enumerate()
            .any(|(mask, &active)| active && (mask & bit) != 0);
        let has_negative = active_masks
            .iter()
            .enumerate()
            .any(|(mask, &active)| active && (mask & bit) == 0);
        if has_positive {
            result.extend(
                universe
                    .intersection(language)
                    .candidates(&[], limit, byte_budget)?,
            );
        }
        if has_negative {
            result.extend(universe.intersection(&language.complement()).candidates(
                &[],
                limit,
                byte_budget,
            )?);
        }
    }
    result.sort_by_key(|value| (value.len(), value.clone()));
    result.dedup();
    Ok(result)
}

fn matching_pairs(
    expression: &TaggedExpression,
    blocked: &[(String, String)],
    lexicals: &[String],
    tags: &[String],
    limit: usize,
    remaining_checks: &mut usize,
) -> Result<Vec<(String, String)>, FiniteDomainUnknown> {
    let mut result = Vec::new();
    if limit == 0 {
        return Ok(result);
    }
    for lexical in lexicals {
        for tag in tags {
            *remaining_checks = remaining_checks
                .checked_sub(1)
                .ok_or(FiniteDomainUnknown::ValueLimit)?;
            let pair = (lexical.clone(), tag.clone());
            if expression.contains(lexical, tag)
                && !blocked.contains(&pair)
                && !result.contains(&pair)
            {
                result.push(pair);
                if result.len() == limit {
                    return Ok(result);
                }
            }
        }
    }
    Ok(result)
}

impl TaggedExpression {
    fn contains(&self, lexical: &str, tag: &str) -> bool {
        match self {
            Self::Rectangle {
                lexical: lexical_language,
                tag: tag_language,
            } => lexical_language.contains(lexical) && tag_language.contains(tag),
            Self::And(left, right) => left.contains(lexical, tag) && right.contains(lexical, tag),
            Self::Or(left, right) => left.contains(lexical, tag) || right.contains(lexical, tag),
            Self::Not(inner) => !inner.contains(lexical, tag),
        }
    }

    fn leaves<'a>(
        &'a self,
        lexicals: &mut Vec<&'a StringLanguage>,
        tags: &mut Vec<&'a StringLanguage>,
    ) {
        match self {
            Self::Rectangle { lexical, tag } => {
                lexicals.push(lexical);
                tags.push(tag);
            }
            Self::And(left, right) | Self::Or(left, right) => {
                left.leaves(lexicals, tags);
                right.leaves(lexicals, tags);
            }
            Self::Not(inner) => inner.leaves(lexicals, tags),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_cell(
        &self,
        empty: &StringLanguage,
        lexical_universe: &StringLanguage,
        lexical_languages: &[&StringLanguage],
        lex_mask: usize,
        tag_universe: &StringLanguage,
        tag_languages: &[&StringLanguage],
        tag_mask: usize,
    ) -> bool {
        match self {
            Self::Rectangle { lexical, tag } => {
                let lex_true = if lexical == lexical_universe {
                    true
                } else if lexical == empty {
                    false
                } else {
                    let index = lexical_languages
                        .iter()
                        .position(|candidate| *candidate == lexical)
                        .expect("non-trivial lexical leaf was collected");
                    (lex_mask & (1usize << index)) != 0
                };
                let tag_true = if tag == tag_universe {
                    true
                } else if tag == empty {
                    false
                } else {
                    let index = tag_languages
                        .iter()
                        .position(|candidate| *candidate == tag)
                        .expect("non-trivial tag leaf was collected");
                    (tag_mask & (1usize << index)) != 0
                };
                lex_true && tag_true
            }
            Self::And(left, right) => {
                left.eval_cell(
                    empty,
                    lexical_universe,
                    lexical_languages,
                    lex_mask,
                    tag_universe,
                    tag_languages,
                    tag_mask,
                ) && right.eval_cell(
                    empty,
                    lexical_universe,
                    lexical_languages,
                    lex_mask,
                    tag_universe,
                    tag_languages,
                    tag_mask,
                )
            }
            Self::Or(left, right) => {
                left.eval_cell(
                    empty,
                    lexical_universe,
                    lexical_languages,
                    lex_mask,
                    tag_universe,
                    tag_languages,
                    tag_mask,
                ) || right.eval_cell(
                    empty,
                    lexical_universe,
                    lexical_languages,
                    lex_mask,
                    tag_universe,
                    tag_languages,
                    tag_mask,
                )
            }
            Self::Not(inner) => !inner.eval_cell(
                empty,
                lexical_universe,
                lexical_languages,
                lex_mask,
                tag_universe,
                tag_languages,
                tag_mask,
            ),
        }
    }
}

fn valid_tag_language() -> StringLanguage {
    static VALID_TAG: OnceLock<XsdPattern> = OnceLock::new();
    StringLanguage::pattern(
        VALID_TAG
            .get_or_init(|| {
                // Lowercase form of the BCP 47 `Language-Tag` ABNF. The
                // extension singleton class excludes `x`, whose private-use
                // production is handled separately. Grandfathered tags with a
                // one-character primary subtag are listed explicitly.
                XsdPattern::compile(concat!(
                    "(",
                    "([a-z]{2,3}(-[a-z]{3}){0,3}|[a-z]{4}|[a-z]{5,8})",
                    "(-[a-z]{4})?",
                    "(-([a-z]{2}|[0-9]{3}))?",
                    "(-([a-z0-9]{5,8}|[0-9][a-z0-9]{3}))*",
                    "(-[0-9a-wy-z](-[a-z0-9]{2,8})+)*",
                    "(-x(-[a-z0-9]{1,8})+)?",
                    "|x(-[a-z0-9]{1,8})+",
                    "|en-gb-oed|i-ami|i-bnn|i-default|i-enochian|i-hak|i-klingon",
                    "|i-lux|i-mingo|i-navajo|i-pwn|i-tao|i-tay|i-tsu",
                    "|sgn-be-fr|sgn-be-nl|sgn-ch-de|art-lojban|cel-gaulish",
                    "|no-bok|no-nyn|zh-guoyu|zh-hakka|zh-min|zh-min-nan|zh-xiang",
                    ")"
                ))
                .expect("built-in BCP 47 language-tag pattern is valid")
            })
            .clone(),
    )
}

fn coordinate_candidates(
    languages: &[&StringLanguage],
    universe: StringLanguage,
    active_masks: &[bool],
    limit: usize,
    byte_budget: usize,
) -> Result<Vec<String>, FiniteDomainUnknown> {
    let mut result = Vec::new();
    for (mask, &active) in active_masks.iter().enumerate() {
        if !active {
            continue;
        }
        let mut cell = universe.clone();
        for (index, language) in languages.iter().enumerate() {
            cell = if mask & (1 << index) == 0 {
                cell.intersection(&language.complement())
            } else {
                cell.intersection(language)
            };
        }
        result.extend(cell.candidates(&[], limit, byte_budget)?);
    }
    result.sort_by_key(|value| (value.len(), value.clone()));
    result.dedup();
    Ok(result)
}

#[derive(Clone, Debug)]
enum BulkSet {
    Lengths(LengthSet),
    Strings(StringLanguage),
    Tagged(TaggedLanguage),
    Temporal(TemporalDomain),
    Ieee(IeeeDomain),
}

impl BulkSet {
    fn empty() -> Self {
        Self::Lengths(LengthSet::empty())
    }

    fn all() -> Self {
        Self::Lengths(LengthSet::all())
    }

    fn lengths(lengths: LengthSet) -> Self {
        Self::Lengths(lengths)
    }

    fn strings(language: StringLanguage) -> Self {
        Self::Strings(language)
    }

    fn tagged(language: TaggedLanguage) -> Self {
        Self::Tagged(language)
    }

    fn contains(&self, key: &CertifiedValueKey) -> bool {
        match self {
            Self::Lengths(lengths) => lengths.contains(key_length(key)),
            Self::Strings(language) => {
                key_string(key).is_some_and(|value| language.contains(value))
            }
            Self::Tagged(language) => match key {
                CertifiedValueKey::Language(value, tag) => language.contains(value, tag),
                _ => false,
            },
            Self::Ieee(domain) => domain.contains_key(key),
            Self::Temporal(domain) => match key {
                CertifiedValueKey::DateTime(value) => domain.contains(value),
                _ => false,
            },
        }
    }

    fn is_definitely_empty(&self) -> bool {
        match self {
            Self::Lengths(lengths) => lengths.is_empty(),
            Self::Temporal(domain) => domain.is_empty(),
            Self::Ieee(domain) => domain.is_empty(),
            _ => false,
        }
    }

    fn as_lengths(&self) -> Option<&LengthSet> {
        match self {
            Self::Lengths(lengths) => Some(lengths),
            Self::Strings(_) | Self::Tagged(_) | Self::Temporal(_) | Self::Ieee(_) => None,
        }
    }

    fn as_language(&self) -> StringLanguage {
        match self {
            Self::Lengths(lengths) => StringLanguage::lengths(lengths.clone()),
            Self::Strings(language) => language.clone(),
            Self::Tagged(_) => unreachable!("tagged values need the pair language"),
            Self::Temporal(_) | Self::Ieee(_) => {
                unreachable!("ordered values need interval domains")
            }
        }
    }

    fn as_tagged(&self) -> TaggedLanguage {
        match self {
            Self::Lengths(lengths) => {
                TaggedLanguage::lexical(StringLanguage::lengths(lengths.clone()))
            }
            Self::Strings(language) => TaggedLanguage::lexical(language.clone()),
            Self::Tagged(language) => language.clone(),
            Self::Temporal(_) | Self::Ieee(_) => {
                unreachable!("ordered values need interval domains")
            }
        }
    }

    fn as_ieee(&self, datatype: &Datatype) -> IeeeDomain {
        match self {
            Self::Ieee(domain) => domain.clone(),
            Self::Lengths(lengths) if lengths.is_empty() => IeeeDomain::for_datatype(datatype)
                .expect("known IEEE carrier")
                .complement()
                .expect("empty IEEE domain"),
            Self::Lengths(lengths) if lengths.is_all() => {
                IeeeDomain::for_datatype(datatype).expect("known IEEE carrier")
            }
            _ => unreachable!("IEEE carriers only combine with universal or empty bulk sets"),
        }
    }

    fn as_temporal(&self) -> TemporalDomain {
        match self {
            Self::Temporal(domain) => domain.clone(),
            Self::Lengths(lengths) if lengths.is_empty() => TemporalDomain::empty(),
            Self::Lengths(lengths) if lengths.is_all() => TemporalDomain::all(),
            _ => unreachable!("temporal carriers only combine with universal or empty bulk sets"),
        }
    }

    fn complement(&self) -> Result<Self, FiniteDomainUnknown> {
        Ok(match self {
            Self::Lengths(lengths) => Self::Lengths(lengths.complement()),
            Self::Strings(language) => Self::Strings(language.complement()),
            Self::Tagged(language) => Self::Tagged(language.complement()),
            Self::Temporal(domain) => Self::Temporal(domain.complement()?),
            Self::Ieee(domain) => Self::Ieee(domain.complement()?),
        })
    }

    fn intersection(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        Ok(match (self, other) {
            (Self::Lengths(left), Self::Lengths(right)) => Self::Lengths(left.intersection(right)),
            (Self::Ieee(domain), _) | (_, Self::Ieee(domain)) => {
                let datatype = domain.datatype();
                Self::Ieee(
                    self.as_ieee(&datatype)
                        .intersection(&other.as_ieee(&datatype))?,
                )
            }
            (Self::Temporal(_), _) | (_, Self::Temporal(_)) => {
                Self::Temporal(self.as_temporal().intersection(&other.as_temporal())?)
            }
            (Self::Tagged(_), _) | (_, Self::Tagged(_)) => {
                Self::Tagged(self.as_tagged().intersection(&other.as_tagged()))
            }
            _ => Self::Strings(self.as_language().intersection(&other.as_language())),
        })
    }

    fn union(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        Ok(match (self, other) {
            (Self::Lengths(left), Self::Lengths(right)) => Self::Lengths(left.union(right)),
            (Self::Ieee(domain), _) | (_, Self::Ieee(domain)) => {
                let datatype = domain.datatype();
                Self::Ieee(self.as_ieee(&datatype).union(&other.as_ieee(&datatype))?)
            }
            (Self::Temporal(_), _) | (_, Self::Temporal(_)) => {
                Self::Temporal(self.as_temporal().union(&other.as_temporal())?)
            }
            (Self::Tagged(_), _) | (_, Self::Tagged(_)) => {
                Self::Tagged(self.as_tagged().union(&other.as_tagged()))
            }
            _ => Self::Strings(self.as_language().union(&other.as_language())),
        })
    }
}

#[derive(Clone, Debug)]
struct SetDomain {
    /// Every value whose measure is in `bulk` is present, except that keys in
    /// `exceptions` flip membership. This also represents ordinary finite and
    /// cofinite sets when `bulk` is empty or universal.
    bulk: BulkSet,
    exceptions: BTreeMap<CertifiedValueKey, Literal>,
}

impl SetDomain {
    fn empty() -> Self {
        Self {
            bulk: BulkSet::empty(),
            exceptions: BTreeMap::new(),
        }
    }

    fn all() -> Self {
        Self {
            bulk: BulkSet::all(),
            exceptions: BTreeMap::new(),
        }
    }

    fn lengths(lengths: LengthSet) -> Self {
        Self {
            bulk: BulkSet::lengths(lengths),
            exceptions: BTreeMap::new(),
        }
    }

    fn strings(language: StringLanguage) -> Self {
        Self {
            bulk: BulkSet::strings(language),
            exceptions: BTreeMap::new(),
        }
    }

    fn tagged(language: TaggedLanguage) -> Self {
        Self {
            bulk: BulkSet::tagged(language),
            exceptions: BTreeMap::new(),
        }
    }

    fn ieee(domain: IeeeDomain) -> Self {
        Self {
            bulk: BulkSet::Ieee(domain),
            exceptions: BTreeMap::new(),
        }
    }

    fn temporal(domain: TemporalDomain) -> Self {
        Self {
            bulk: BulkSet::Temporal(domain),
            exceptions: BTreeMap::new(),
        }
    }

    fn singleton(key: CertifiedValueKey, literal: Literal) -> Self {
        Self {
            bulk: BulkSet::empty(),
            exceptions: BTreeMap::from([(key, literal)]),
        }
    }

    fn contains(&self, key: &CertifiedValueKey) -> bool {
        self.bulk.contains(key) != self.exceptions.contains_key(key)
    }

    fn complement(mut self) -> Result<Self, FiniteDomainUnknown> {
        self.bulk = self.bulk.complement()?;
        Ok(self)
    }

    fn intersection(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        self.combine(other, BulkSet::intersection, |left, right| left && right)
    }

    fn union(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        self.combine(other, BulkSet::union, |left, right| left || right)
    }

    fn combine(
        &self,
        other: &Self,
        bulk_operation: impl FnOnce(&BulkSet, &BulkSet) -> Result<BulkSet, FiniteDomainUnknown>,
        value_operation: impl Fn(bool, bool) -> bool,
    ) -> Result<Self, FiniteDomainUnknown> {
        let bulk = bulk_operation(&self.bulk, &other.bulk)?;
        let mut exceptions = BTreeMap::new();
        for key in self.exceptions.keys().chain(other.exceptions.keys()) {
            let membership = value_operation(self.contains(key), other.contains(key));
            if membership != bulk.contains(key) {
                let literal = self
                    .exceptions
                    .get(key)
                    .or_else(|| other.exceptions.get(key))
                    .expect("combined exception has a source representative")
                    .clone();
                exceptions.insert(key.clone(), literal);
            }
        }
        Ok(Self { bulk, exceptions })
    }

    fn is_empty(&self, carrier: ForeignCarrier) -> bool {
        self.cardinality(carrier) == Some(0)
    }

    fn cardinality(&self, carrier: ForeignCarrier) -> Option<usize> {
        let mut cardinality = if let BulkSet::Temporal(domain) = &self.bulk {
            domain.finite_cardinality()?
        } else if let BulkSet::Ieee(domain) = &self.bulk {
            usize::try_from(domain.cardinality()).ok()?
        } else {
            let lengths = self.bulk.as_lengths()?;
            if lengths.is_empty() {
                0
            } else {
                match carrier {
                    ForeignCarrier::Boolean if lengths.is_all() => 2,
                    ForeignCarrier::String | ForeignCarrier::AnyUri => {
                        lengths.cardinality(XML_CHARACTER_COUNT)?
                    }
                    ForeignCarrier::HexBinary | ForeignCarrier::Base64Binary => {
                        lengths.cardinality(256)?
                    }
                    _ => return None,
                }
            }
        };
        for key in self.exceptions.keys() {
            if self.bulk.contains(key) {
                cardinality = cardinality.checked_sub(1)?;
            } else {
                cardinality = cardinality.checked_add(1)?;
            }
        }
        Some(cardinality)
    }
}

#[derive(Clone, Debug)]
pub(super) struct ForeignDomain {
    components: BTreeMap<ForeignCarrier, SetDomain>,
    preferences: BTreeMap<ForeignCarrier, Datatype>,
}

impl ForeignDomain {
    pub(super) fn empty() -> Self {
        Self {
            components: ForeignCarrier::ALL
                .into_iter()
                .map(|carrier| {
                    let component = if carrier == ForeignCarrier::DateTime {
                        SetDomain::temporal(TemporalDomain::empty())
                    } else if matches!(carrier, ForeignCarrier::Float | ForeignCarrier::Double) {
                        SetDomain::ieee(
                            IeeeDomain::for_datatype(&carrier.default_datatype())
                                .expect("known IEEE carrier")
                                .complement()
                                .expect("empty IEEE domain"),
                        )
                    } else {
                        SetDomain::empty()
                    };
                    (carrier, component)
                })
                .collect(),
            preferences: BTreeMap::new(),
        }
    }

    pub(super) fn all() -> Self {
        Self {
            components: ForeignCarrier::ALL
                .into_iter()
                .map(|carrier| {
                    let component = if carrier == ForeignCarrier::DateTime {
                        SetDomain::temporal(TemporalDomain::all())
                    } else if matches!(carrier, ForeignCarrier::Float | ForeignCarrier::Double) {
                        SetDomain::ieee(
                            IeeeDomain::for_datatype(&carrier.default_datatype())
                                .expect("known IEEE carrier"),
                        )
                    } else {
                        SetDomain::all()
                    };
                    (carrier, component)
                })
                .collect(),
            preferences: BTreeMap::new(),
        }
    }

    pub(super) fn datatype(datatype: &Datatype) -> Option<Self> {
        if *datatype == Datatype::PlainLiteral {
            let mut domain = Self::empty();
            domain
                .components
                .insert(ForeignCarrier::String, SetDomain::all());
            domain.components.insert(
                ForeignCarrier::Language,
                SetDomain::tagged(TaggedLanguage::all()),
            );
            domain
                .preferences
                .insert(ForeignCarrier::String, Datatype::String);
            domain.preferences.insert(
                ForeignCarrier::Language,
                ForeignCarrier::Language.default_datatype(),
            );
            return Some(domain);
        }
        let carrier = ForeignCarrier::for_datatype(datatype)?;
        let mut domain = Self::empty();
        let component = if carrier == ForeignCarrier::DateTime {
            SetDomain::temporal(TemporalDomain::datatype(
                *datatype == Datatype::DateTimeStamp,
            ))
        } else if matches!(carrier, ForeignCarrier::Float | ForeignCarrier::Double) {
            SetDomain::ieee(IeeeDomain::for_datatype(datatype).expect("known IEEE carrier"))
        } else {
            builtin_pattern(datatype).map_or_else(SetDomain::all, |pattern| {
                SetDomain::strings(StringLanguage::pattern(pattern))
            })
        };
        domain.components.insert(carrier, component);
        domain.preferences.insert(carrier, datatype.clone());
        Some(domain)
    }

    pub(super) fn restriction(
        datatype: &Datatype,
        facets: &[(Facet, Literal)],
    ) -> Result<Option<Self>, FiniteDomainUnknown> {
        if matches!(datatype, Datatype::Float | Datatype::Double) {
            let mut domain = Self::empty();
            let carrier = ForeignCarrier::for_datatype(datatype).expect("known IEEE carrier");
            domain.components.insert(
                carrier,
                SetDomain::ieee(IeeeDomain::restriction(datatype, facets)?),
            );
            domain.preferences.insert(carrier, datatype.clone());
            return Ok(Some(domain));
        }
        if matches!(datatype, Datatype::DateTime | Datatype::DateTimeStamp) {
            let mut domain = Self::empty();
            domain.components.insert(
                ForeignCarrier::DateTime,
                SetDomain::temporal(TemporalDomain::restriction(datatype, facets)?),
            );
            domain
                .preferences
                .insert(ForeignCarrier::DateTime, datatype.clone());
            return Ok(Some(domain));
        }
        let plain_literal = *datatype == Datatype::PlainLiteral;
        let carrier = match datatype {
            datatype if is_xsd_string_datatype(datatype) => ForeignCarrier::String,
            Datatype::PlainLiteral => ForeignCarrier::String,
            Datatype::AnyUri => ForeignCarrier::AnyUri,
            Datatype::HexBinary => ForeignCarrier::HexBinary,
            Datatype::Base64Binary => ForeignCarrier::Base64Binary,
            _ => return Ok(None),
        };
        let mut lengths = LengthSet::all();
        let mut patterns = Vec::new();
        let mut tags: Option<TaggedLanguage> = None;
        for (facet, bound) in facets {
            match facet {
                Facet::Length | Facet::MinLength | Facet::MaxLength => {
                    let value = bound.lexical.parse::<u64>().map_err(|_| {
                        FiniteDomainUnknown::Checker(CheckerError::BadFacetBound {
                            facet: *facet,
                            reason: format!("non-u64 length bound: {:?}", bound.lexical),
                        })
                    })?;
                    let restriction = match facet {
                        Facet::Length => LengthSet::bounded(value, Some(value)),
                        Facet::MinLength => LengthSet::bounded(value, None),
                        Facet::MaxLength => LengthSet::bounded(0, Some(value)),
                        _ => unreachable!("non-length facets returned above"),
                    };
                    lengths = lengths.intersection(&restriction);
                }
                Facet::Pattern
                    if plain_literal
                        || matches!(carrier, ForeignCarrier::String | ForeignCarrier::AnyUri) =>
                {
                    patterns.push(XsdPattern::compile(&bound.lexical).map_err(|reason| {
                        FiniteDomainUnknown::Checker(CheckerError::BadFacetBound {
                            facet: *facet,
                            reason,
                        })
                    })?);
                }
                Facet::LangRange if plain_literal => {
                    let range = TaggedLanguage::tag_range(&bound.lexical)?;
                    tags = Some(tags.map_or_else(|| range.clone(), |old| old.intersection(&range)));
                }
                _ => return Err(FiniteDomainUnknown::UnsupportedFacet(*facet)),
            }
        }
        let builtin = builtin_pattern(datatype);
        let component = if patterns.is_empty() && builtin.is_none() {
            SetDomain::lengths(lengths)
        } else {
            let mut language = StringLanguage::lengths(lengths);
            if let Some(pattern) = builtin {
                language = language.intersection(&StringLanguage::pattern(pattern));
            }
            for pattern in patterns {
                language = language.intersection(&StringLanguage::pattern(pattern));
            }
            SetDomain::strings(language)
        };
        let mut domain = Self::empty();
        if plain_literal {
            if tags.is_none() {
                domain
                    .components
                    .insert(ForeignCarrier::String, component.clone());
            }
            let language_component = SetDomain::tagged(tags.map_or_else(
                || component.bulk.as_tagged(),
                |tags| component.bulk.as_tagged().intersection(&tags),
            ));
            domain
                .components
                .insert(ForeignCarrier::Language, language_component);
            domain
                .preferences
                .insert(ForeignCarrier::String, Datatype::String);
            domain.preferences.insert(
                ForeignCarrier::Language,
                ForeignCarrier::Language.default_datatype(),
            );
            return Ok(Some(domain));
        }
        domain.components.insert(carrier, component);
        domain.preferences.insert(carrier, datatype.clone());
        Ok(Some(domain))
    }

    pub(super) fn points(
        literals: &[Literal],
        registry: &CheckerRegistry,
    ) -> Result<Self, FiniteDomainUnknown> {
        let mut domain = Self::empty();
        for literal in literals {
            let key = certified_value_key(literal, registry)?;
            let Some(carrier) = carrier_for_key(&key) else {
                continue;
            };
            let component = domain
                .components
                .get_mut(&carrier)
                .expect("every foreign carrier has a component");
            let singleton = SetDomain::singleton(key, registry.canonicalize_literal(literal));
            *component = component.union(&singleton)?;
            domain
                .preferences
                .entry(carrier)
                .or_insert_with(|| literal.datatype.clone());
        }
        Ok(domain)
    }

    pub(super) fn is_empty(&self) -> bool {
        ForeignCarrier::ALL.into_iter().all(|carrier| {
            self.components
                .get(&carrier)
                .expect("every foreign carrier has a component")
                .is_empty(carrier)
        })
    }

    pub(super) fn finite_cardinality(&self) -> Option<usize> {
        let mut total = 0usize;
        for carrier in ForeignCarrier::ALL {
            total = total.checked_add(
                self.components
                    .get(&carrier)
                    .expect("every foreign carrier has a component")
                    .cardinality(carrier)?,
            )?;
        }
        Some(total)
    }

    pub(super) fn intersection(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        let mut domain = Self::empty();
        for carrier in ForeignCarrier::ALL {
            domain.components.insert(
                carrier,
                self.components[&carrier].intersection(&other.components[&carrier])?,
            );
            if let Some(preference) = self
                .preferences
                .get(&carrier)
                .or_else(|| other.preferences.get(&carrier))
            {
                domain.preferences.insert(carrier, preference.clone());
            }
        }
        Ok(domain)
    }

    pub(super) fn union(&self, other: &Self) -> Result<Self, FiniteDomainUnknown> {
        let mut domain = Self::empty();
        for carrier in ForeignCarrier::ALL {
            domain.components.insert(
                carrier,
                self.components[&carrier].union(&other.components[&carrier])?,
            );
            if let Some(preference) = self
                .preferences
                .get(&carrier)
                .or_else(|| other.preferences.get(&carrier))
            {
                domain.preferences.insert(carrier, preference.clone());
            }
        }
        Ok(domain)
    }

    pub(super) fn complement(mut self) -> Result<Self, FiniteDomainUnknown> {
        for component in self.components.values_mut() {
            *component = component.clone().complement()?;
        }
        Ok(self)
    }

    pub(super) fn candidate_values(
        &self,
        limit: usize,
        byte_budget: usize,
        registry: &CheckerRegistry,
    ) -> Result<Vec<(Literal, CertifiedValueKey)>, FiniteDomainUnknown> {
        let mut result = Vec::with_capacity(limit);
        let mut bytes = 0usize;
        for carrier in ForeignCarrier::ALL {
            if result.len() == limit {
                break;
            }
            let component = &self.components[&carrier];
            for (key, literal) in &component.exceptions {
                if result.len() == limit {
                    break;
                }
                if component.contains(key) {
                    push_candidate(
                        &mut result,
                        &mut bytes,
                        byte_budget,
                        literal.clone(),
                        key.clone(),
                    )?;
                }
            }
            if result.len() == limit || component.bulk.is_definitely_empty() {
                continue;
            }
            let needed = limit - result.len();
            let attempts = component.exceptions.len().saturating_add(needed);
            let preference = self
                .preferences
                .get(&carrier)
                .cloned()
                .unwrap_or_else(|| carrier.default_datatype());
            if let BulkSet::Ieee(domain) = &component.bulk {
                for key in domain.candidates(attempts)? {
                    if result.len() == limit {
                        break;
                    }
                    if component.contains(&key) {
                        let literal = literal_for_key(&key, &preference, registry)
                            .expect("IEEE key has a literal");
                        push_candidate(&mut result, &mut bytes, byte_budget, literal, key)?;
                    }
                }
            } else if let BulkSet::Temporal(domain) = &component.bulk {
                for value in domain.candidates(attempts, byte_budget.saturating_sub(bytes))? {
                    if result.len() == limit {
                        break;
                    }
                    let key = CertifiedValueKey::DateTime(value.clone());
                    if component.contains(&key) {
                        let datatype =
                            if preference == Datatype::DateTimeStamp && value.timezone_present() {
                                Datatype::DateTimeStamp
                            } else {
                                Datatype::DateTime
                            };
                        let literal = Literal::typed(
                            value.lexical_bounded(byte_budget.saturating_sub(bytes))?,
                            datatype,
                        );
                        push_candidate(&mut result, &mut bytes, byte_budget, literal, key)?;
                    }
                }
            } else if let BulkSet::Tagged(language) = &component.bulk {
                generate_tagged_candidates(
                    component,
                    language,
                    needed,
                    limit,
                    byte_budget,
                    &mut bytes,
                    registry,
                    &mut result,
                )?;
            } else if let BulkSet::Strings(language) = &component.bulk {
                generate_pattern_candidates(
                    carrier,
                    component,
                    language,
                    &preference,
                    needed,
                    limit,
                    byte_budget,
                    &mut bytes,
                    registry,
                    &mut result,
                )?;
            } else if matches!(
                carrier,
                ForeignCarrier::String
                    | ForeignCarrier::Language
                    | ForeignCarrier::AnyUri
                    | ForeignCarrier::HexBinary
                    | ForeignCarrier::Base64Binary
            ) {
                generate_length_candidates(
                    carrier,
                    component,
                    &preference,
                    attempts,
                    limit,
                    byte_budget,
                    &mut bytes,
                    registry,
                    &mut result,
                )?;
            } else {
                for index in 0..attempts {
                    if result.len() == limit {
                        break;
                    }
                    let literal = generated_literal(carrier, index, &preference);
                    let key = certified_value_key(&literal, registry)?;
                    if component.contains(&key) {
                        push_candidate(&mut result, &mut bytes, byte_budget, literal, key)?;
                    }
                }
            }
        }
        Ok(result)
    }

    pub(super) fn literal_for_key(
        &self,
        key: &CertifiedValueKey,
        registry: &CheckerRegistry,
    ) -> Option<Literal> {
        let carrier = carrier_for_key(key)?;
        let component = self.components.get(&carrier)?;
        if !component.contains(key) {
            return None;
        }
        if let Some(literal) = component.exceptions.get(key) {
            return Some(literal.clone());
        }
        let preference = self
            .preferences
            .get(&carrier)
            .cloned()
            .unwrap_or_else(|| carrier.default_datatype());
        literal_for_key(key, &preference, registry)
    }

    pub(super) fn contains_key(&self, key: &CertifiedValueKey) -> bool {
        carrier_for_key(key)
            .and_then(|carrier| self.components.get(&carrier))
            .is_some_and(|component| component.contains(key))
    }
}

fn push_candidate(
    result: &mut Vec<(Literal, CertifiedValueKey)>,
    bytes: &mut usize,
    byte_budget: usize,
    literal: Literal,
    key: CertifiedValueKey,
) -> Result<(), FiniteDomainUnknown> {
    if result.iter().any(|(_, existing_key)| existing_key == &key) {
        return Ok(());
    }
    *bytes = bytes
        .checked_add(
            literal
                .lexical
                .len()
                .saturating_add(literal.lang.as_ref().map_or(0, String::len)),
        )
        .filter(|bytes| *bytes <= byte_budget)
        .ok_or(FiniteDomainUnknown::ValueLimit)?;
    result.push((literal, key));
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn generate_length_candidates(
    carrier: ForeignCarrier,
    component: &SetDomain,
    preference: &Datatype,
    attempts: usize,
    limit: usize,
    byte_budget: usize,
    bytes: &mut usize,
    registry: &CheckerRegistry,
    result: &mut Vec<(Literal, CertifiedValueKey)>,
) -> Result<(), FiniteDomainUnknown> {
    let BulkSet::Lengths(lengths) = &component.bulk else {
        unreachable!("regular-language bulk uses the pattern generator")
    };
    let mut examined = 0usize;
    for interval in &lengths.intervals {
        let mut length = interval.min;
        loop {
            let capacity = length_capacity(carrier, length);
            let count = capacity.min(attempts.saturating_sub(examined));
            for index in 0..count {
                let literal = generated_length_literal(
                    carrier,
                    length,
                    index,
                    preference,
                    byte_budget.saturating_sub(*bytes),
                    registry,
                )?;
                examined += 1;
                let key = certified_value_key(&literal, registry)?;
                if component.contains(&key) {
                    push_candidate(result, bytes, byte_budget, literal, key)?;
                    if result.len() == limit {
                        return Ok(());
                    }
                }
            }
            if examined == attempts || interval.max == Some(length) {
                break;
            }
            length = length
                .checked_add(1)
                .ok_or(FiniteDomainUnknown::ValueLimit)?;
        }
        if examined == attempts {
            break;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn generate_pattern_candidates(
    carrier: ForeignCarrier,
    component: &SetDomain,
    language: &StringLanguage,
    preference: &Datatype,
    needed: usize,
    limit: usize,
    byte_budget: usize,
    bytes: &mut usize,
    registry: &CheckerRegistry,
    result: &mut Vec<(Literal, CertifiedValueKey)>,
) -> Result<(), FiniteDomainUnknown> {
    debug_assert!(matches!(
        carrier,
        ForeignCarrier::String | ForeignCarrier::Language | ForeignCarrier::AnyUri
    ));
    let blocked = component
        .exceptions
        .keys()
        .filter_map(key_string)
        .map(str::to_owned)
        .collect::<Vec<_>>();
    for lexical in language.candidates(&blocked, needed, byte_budget.saturating_sub(*bytes))? {
        let literal = match carrier {
            ForeignCarrier::AnyUri => Literal::typed(lexical, Datatype::AnyUri),
            ForeignCarrier::Language => {
                Literal::typed(lexical, ForeignCarrier::Language.default_datatype())
                    .with_lang("und")
            }
            _ => string_literal(lexical, preference, registry),
        };
        let key = certified_value_key(&literal, registry)?;
        debug_assert!(component.contains(&key));
        push_candidate(result, bytes, byte_budget, literal, key)?;
        if result.len() == limit {
            break;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn generate_tagged_candidates(
    component: &SetDomain,
    language: &TaggedLanguage,
    needed: usize,
    limit: usize,
    byte_budget: usize,
    bytes: &mut usize,
    registry: &CheckerRegistry,
    result: &mut Vec<(Literal, CertifiedValueKey)>,
) -> Result<(), FiniteDomainUnknown> {
    let blocked = component
        .exceptions
        .keys()
        .filter_map(|key| match key {
            CertifiedValueKey::Language(value, tag) => Some((value.clone(), tag.clone())),
            _ => None,
        })
        .collect::<Vec<_>>();
    for (lexical, tag) in
        language.candidates(&blocked, needed, byte_budget.saturating_sub(*bytes))?
    {
        let literal =
            Literal::typed(lexical, ForeignCarrier::Language.default_datatype()).with_lang(tag);
        let key = certified_value_key(&literal, registry)?;
        debug_assert!(component.contains(&key));
        push_candidate(result, bytes, byte_budget, literal, key)?;
        if result.len() == limit {
            break;
        }
    }
    Ok(())
}

fn length_capacity(carrier: ForeignCarrier, length: u64) -> usize {
    let alphabet = match carrier {
        ForeignCarrier::String | ForeignCarrier::Language | ForeignCarrier::AnyUri => {
            XML_CHARACTER_COUNT
        }
        ForeignCarrier::HexBinary | ForeignCarrier::Base64Binary => 256,
        _ => return usize::MAX,
    };
    u32::try_from(length)
        .ok()
        .and_then(|length| alphabet.checked_pow(length))
        .unwrap_or(usize::MAX)
}

fn generated_length_literal(
    carrier: ForeignCarrier,
    length: u64,
    index: usize,
    preference: &Datatype,
    byte_budget: usize,
    registry: &CheckerRegistry,
) -> Result<Literal, FiniteDomainUnknown> {
    match carrier {
        ForeignCarrier::String | ForeignCarrier::Language | ForeignCarrier::AnyUri => {
            let lexical = xml_string(length, index, byte_budget)?;
            Ok(match carrier {
                ForeignCarrier::AnyUri => Literal::typed(lexical, Datatype::AnyUri),
                ForeignCarrier::Language => {
                    Literal::typed(lexical, ForeignCarrier::Language.default_datatype())
                        .with_lang("und")
                }
                _ => string_literal(lexical, preference, registry),
            })
        }
        ForeignCarrier::HexBinary | ForeignCarrier::Base64Binary => {
            let length = usize::try_from(length).map_err(|_| FiniteDomainUnknown::ValueLimit)?;
            let lexical_bytes = if carrier == ForeignCarrier::Base64Binary {
                length
                    .checked_add(2)
                    .and_then(|length| length.checked_div(3))
                    .and_then(|groups| groups.checked_mul(4))
            } else {
                length.checked_mul(2)
            }
            .filter(|bytes| *bytes <= byte_budget)
            .ok_or(FiniteDomainUnknown::ValueLimit)?;
            let mut value = index;
            let mut octets = vec![0u8; length];
            for octet in octets.iter_mut().rev() {
                *octet = (value & 0xff) as u8;
                value >>= 8;
            }
            debug_assert_eq!(value, 0, "candidate index fits its length capacity");
            let literal = if carrier == ForeignCarrier::Base64Binary {
                Literal::typed(base64(&octets), Datatype::Base64Binary)
            } else {
                Literal::typed(hex(&octets), Datatype::HexBinary)
            };
            debug_assert_eq!(literal.lexical.len(), lexical_bytes);
            Ok(literal)
        }
        _ => unreachable!("only length-aware carriers use this generator"),
    }
}

fn xml_string(
    length: u64,
    mut index: usize,
    byte_budget: usize,
) -> Result<String, FiniteDomainUnknown> {
    let length = usize::try_from(length).map_err(|_| FiniteDomainUnknown::ValueLimit)?;
    if length > byte_budget {
        return Err(FiniteDomainUnknown::ValueLimit);
    }
    let mut characters = vec![xml_character(0); length];
    for character in characters.iter_mut().rev() {
        *character = xml_character(index % XML_CHARACTER_COUNT);
        index /= XML_CHARACTER_COUNT;
    }
    debug_assert_eq!(index, 0, "candidate index fits its length capacity");
    let lexical = characters.into_iter().collect::<String>();
    if lexical.len() > byte_budget {
        return Err(FiniteDomainUnknown::ValueLimit);
    }
    Ok(lexical)
}

fn xml_character(index: usize) -> char {
    // Rotate the XML Char production so ordinary printable values are emitted
    // before control characters while retaining a bijection over the alphabet.
    let index = (index + 4) % XML_CHARACTER_COUNT;
    let codepoint = match index {
        0 => 0x09,
        1 => 0x0a,
        2 => 0x0d,
        index if index < 3 + 0xd7e0 => 0x20 + (index - 3) as u32,
        index if index < 3 + 0xd7e0 + 0x1ffe => 0xe000 + (index - 3 - 0xd7e0) as u32,
        index => 0x10000 + (index - 3 - 0xd7e0 - 0x1ffe) as u32,
    };
    char::from_u32(codepoint).expect("XML Char production contains Unicode scalar values")
}

fn carrier_for_key(key: &CertifiedValueKey) -> Option<ForeignCarrier> {
    Some(match key {
        CertifiedValueKey::Numeric(_) => return None,
        CertifiedValueKey::Boolean(_) => ForeignCarrier::Boolean,
        CertifiedValueKey::String(_) => ForeignCarrier::String,
        CertifiedValueKey::Language(_, _) => ForeignCarrier::Language,
        CertifiedValueKey::Float(_) => ForeignCarrier::Float,
        CertifiedValueKey::Double(_) => ForeignCarrier::Double,
        CertifiedValueKey::DateTime(_) => ForeignCarrier::DateTime,
        CertifiedValueKey::AnyUri(_) => ForeignCarrier::AnyUri,
        CertifiedValueKey::HexBinary(_) => ForeignCarrier::HexBinary,
        CertifiedValueKey::Base64Binary(_) => ForeignCarrier::Base64Binary,
        CertifiedValueKey::XmlLiteral(_) => ForeignCarrier::XmlLiteral,
        CertifiedValueKey::RdfsLiteral(_) => ForeignCarrier::RdfsLiteral,
    })
}

fn key_length(key: &CertifiedValueKey) -> u64 {
    match key {
        CertifiedValueKey::String(value)
        | CertifiedValueKey::Language(value, _)
        | CertifiedValueKey::AnyUri(value) => value.chars().count() as u64,
        CertifiedValueKey::HexBinary(value) | CertifiedValueKey::Base64Binary(value) => {
            value.len() as u64
        }
        _ => 0,
    }
}

fn key_string(key: &CertifiedValueKey) -> Option<&str> {
    match key {
        CertifiedValueKey::String(value)
        | CertifiedValueKey::Language(value, _)
        | CertifiedValueKey::AnyUri(value) => Some(value),
        _ => None,
    }
}

fn generated_literal(carrier: ForeignCarrier, index: usize, preference: &Datatype) -> Literal {
    match carrier {
        ForeignCarrier::Boolean => Literal::typed(
            if index.is_multiple_of(2) {
                "false"
            } else {
                "true"
            },
            Datatype::Boolean,
        ),
        ForeignCarrier::String => Literal::typed(format!("sroiq-{index}"), preference.clone()),
        ForeignCarrier::Language => Literal::typed(
            format!("sroiq-{index}"),
            ForeignCarrier::Language.default_datatype(),
        )
        .with_lang("und"),
        ForeignCarrier::Float => Literal::typed(alternating_integer(index), Datatype::Float),
        ForeignCarrier::Double => Literal::typed(alternating_integer(index), Datatype::Double),
        ForeignCarrier::DateTime => Literal::typed(
            format!("1970-01-01T00:00:00.{:09}Z", index.saturating_add(1)),
            if *preference == Datatype::DateTimeStamp {
                Datatype::DateTimeStamp
            } else {
                Datatype::DateTime
            },
        ),
        ForeignCarrier::AnyUri => Literal::typed(format!("urn:sroiq:{index}"), Datatype::AnyUri),
        ForeignCarrier::HexBinary | ForeignCarrier::Base64Binary => {
            let bytes = index_bytes(index);
            if carrier == ForeignCarrier::Base64Binary {
                Literal::typed(base64(&bytes), Datatype::Base64Binary)
            } else {
                Literal::typed(hex(&bytes), Datatype::HexBinary)
            }
        }
        ForeignCarrier::XmlLiteral => {
            Literal::typed(format!("<sroiq>{index}</sroiq>"), Datatype::XmlLiteral)
        }
        ForeignCarrier::RdfsLiteral => {
            Literal::typed(format!("sroiq-{index}"), Datatype::RdfsLiteral)
        }
    }
}

fn literal_for_key(
    key: &CertifiedValueKey,
    preference: &Datatype,
    registry: &CheckerRegistry,
) -> Option<Literal> {
    let literal = match key {
        CertifiedValueKey::Numeric(_) => return None,
        CertifiedValueKey::Boolean(value) => Literal::typed(value.to_string(), Datatype::Boolean),
        CertifiedValueKey::String(value) => string_literal(value.clone(), preference, registry),
        CertifiedValueKey::Language(value, tag) => {
            Literal::typed(value.clone(), ForeignCarrier::Language.default_datatype())
                .with_lang(tag.clone())
        }
        CertifiedValueKey::Float(bits) => {
            Literal::typed(float_lexical(f32::from_bits(*bits)), Datatype::Float)
        }
        CertifiedValueKey::Double(bits) => {
            Literal::typed(double_lexical(f64::from_bits(*bits)), Datatype::Double)
        }
        CertifiedValueKey::DateTime(value) => Literal::typed(
            value.lexical(),
            if *preference == Datatype::DateTimeStamp && value.timezone_present() {
                Datatype::DateTimeStamp
            } else {
                Datatype::DateTime
            },
        ),
        CertifiedValueKey::AnyUri(value) => Literal::typed(value.clone(), Datatype::AnyUri),
        CertifiedValueKey::HexBinary(bytes) => Literal::typed(hex(bytes), Datatype::HexBinary),
        CertifiedValueKey::Base64Binary(bytes) => {
            Literal::typed(base64(bytes), Datatype::Base64Binary)
        }
        CertifiedValueKey::XmlLiteral(value) => Literal::typed(value.clone(), Datatype::XmlLiteral),
        CertifiedValueKey::RdfsLiteral(value) => {
            Literal::typed(value.clone(), Datatype::RdfsLiteral)
        }
    };
    (certified_value_key(&literal, registry).ok().as_ref() == Some(key)).then_some(literal)
}

/// Preserve the most specific useful datatype tag when a Boolean domain still
/// lies inside it. Complements and unions can escape that derived datatype, in
/// which case `xsd:string` is the canonical carrier-level spelling.
fn string_literal(lexical: String, preference: &Datatype, registry: &CheckerRegistry) -> Literal {
    if is_xsd_string_datatype(preference)
        && registry
            .checker_for(preference)
            .is_some_and(|checker| checker.is_valid_lexical(&lexical))
    {
        Literal::typed(lexical, preference.clone())
    } else {
        Literal::typed(lexical, Datatype::String)
    }
}

fn alternating_integer(index: usize) -> String {
    if index == 0 {
        return "0".into();
    }
    let magnitude = index.div_ceil(2);
    if index.is_multiple_of(2) {
        format!("-{magnitude}")
    } else {
        magnitude.to_string()
    }
}

fn float_lexical(value: f32) -> String {
    if value.is_nan() {
        "NaN".into()
    } else if value == f32::INFINITY {
        "INF".into()
    } else if value == f32::NEG_INFINITY {
        "-INF".into()
    } else {
        value.to_string()
    }
}

fn double_lexical(value: f64) -> String {
    if value.is_nan() {
        "NaN".into()
    } else if value == f64::INFINITY {
        "INF".into()
    } else if value == f64::NEG_INFINITY {
        "-INF".into()
    } else {
        value.to_string()
    }
}

fn index_bytes(index: usize) -> Vec<u8> {
    if index == 0 {
        return Vec::new();
    }
    let bytes = index.to_be_bytes();
    bytes[bytes
        .iter()
        .position(|byte| *byte != 0)
        .unwrap_or(bytes.len())..]
        .to_vec()
}

pub(super) fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789ABCDEF";
    let mut result = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        result.push(DIGITS[(byte >> 4) as usize] as char);
        result.push(DIGITS[(byte & 0x0f) as usize] as char);
    }
    result
}

pub(super) fn base64(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut result = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let first = chunk[0];
        let second = chunk.get(1).copied().unwrap_or(0);
        let third = chunk.get(2).copied().unwrap_or(0);
        result.push(DIGITS[(first >> 2) as usize] as char);
        result.push(DIGITS[(((first & 0x03) << 4) | (second >> 4)) as usize] as char);
        if chunk.len() > 1 {
            result.push(DIGITS[(((second & 0x0f) << 2) | (third >> 6)) as usize] as char);
        } else {
            result.push('=');
        }
        if chunk.len() > 2 {
            result.push(DIGITS[(third & 0x3f) as usize] as char);
        } else {
            result.push('=');
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausted_pair_budget_is_unknown_and_is_shared_between_phases() {
        let language = TaggedLanguage::all();
        let mut remaining = 1;
        assert_eq!(
            matching_pairs(
                &language.expression,
                &[],
                &["a".into()],
                &["en".into()],
                1,
                &mut remaining,
            )
            .unwrap(),
            vec![("a".into(), "en".into())],
        );
        assert_eq!(remaining, 0);
        assert_eq!(
            matching_pairs(
                &language.expression,
                &[],
                &["a".into()],
                &["fr".into()],
                1,
                &mut remaining,
            ),
            Err(FiniteDomainUnknown::ValueLimit),
        );
        // Rejected pairs consume work too: exhaustion cannot masquerade as
        // an exact emptiness certificate.
        let empty = language.intersection(&language.complement());
        let mut remaining = 1;
        assert_eq!(
            matching_pairs(
                &empty.expression,
                &[],
                &["a".into()],
                &["en".into(), "fr".into()],
                1,
                &mut remaining,
            ),
            Err(FiniteDomainUnknown::ValueLimit),
        );
    }

    #[test]
    fn extended_language_filtering_agrees_with_pair_automata() {
        let tags = [
            "de",
            "de-de",
            "de-latn-de",
            "de-latf-de",
            "de-de-x-goethe",
            "de-latn-de-1996",
            "de-deva-de",
            "de-x-de",
            "de-deva",
            "de-a-de",
            "de-a-foo-de",
            "de-a-foo-x-de",
            "x-de",
            "i-klingon",
        ];
        for range in ["*", "de", "de-de", "de-latn-de", "de-a-de", "x-de", "i"] {
            let language = TaggedLanguage::tag_range(range).unwrap();
            for tag in tags {
                assert!(oxilangtag::LanguageTag::parse(tag).is_ok(), "{tag}");
                assert_eq!(
                    language.contains("a", tag),
                    super::super::language_range_matches(range, tag).unwrap(),
                    "range={range} tag={tag}",
                );
            }
        }
        let de = TaggedLanguage::tag_range("de-DE").unwrap();
        assert!(de.contains("a", "de-latn-de"));
        assert!(!de.contains("a", "de-x-de"));
        assert!(!de.contains("a", "de-a-de"));
        let extension = TaggedLanguage::tag_range("de-a-de").unwrap();
        assert!(extension.contains("a", "de-a-foo-de"));
        assert!(!extension.contains("a", "de-a-foo-x-de"));
    }

    #[test]
    fn finite_language_product_returns_each_value_once() {
        let language = TaggedLanguage {
            expression: TaggedExpression::Rectangle {
                lexical: StringLanguage::pattern(XsdPattern::compile("a").unwrap()),
                tag: StringLanguage::pattern(XsdPattern::compile("en|fr").unwrap()),
            },
        };
        assert!(language.candidates(&[], 0, 1_048_576).unwrap().is_empty());
        assert_eq!(
            language.candidates(&[], 3, 1_048_576).unwrap(),
            vec![("a".into(), "en".into()), ("a".into(), "fr".into())]
        );
    }

    #[test]
    fn generated_language_tags_are_valid_and_cover_bcp47_families() {
        let language = valid_tag_language();
        for tag in [
            "en",
            "zh-hant-tw",
            "de-de-1901",
            "en-us-u-ca-gregory",
            "x-private",
            "i-klingon",
        ] {
            assert!(language.contains(tag), "missing valid tag {tag:?}");
            assert!(oxilangtag::LanguageTag::parse(tag).is_ok());
        }
        for tag in ["", "e", "en_uk", "en-", "x"] {
            assert!(!language.contains(tag), "accepted malformed tag {tag:?}");
        }
        let candidates = language.candidates(&[], 256, 1_048_576).unwrap();
        assert_eq!(candidates.len(), 256);
        assert!(candidates.iter().all(|tag| {
            tag == &tag.to_ascii_lowercase() && oxilangtag::LanguageTag::parse(tag.as_str()).is_ok()
        }));
    }

    #[test]
    fn language_product_continues_after_pair_exclusions() {
        let registry = CheckerRegistry::new();
        let facets = [
            (Facet::Pattern, Literal::string_literal("a")),
            (Facet::LangRange, Literal::string_literal("en")),
        ];
        let domain = ForeignDomain::restriction(&Datatype::PlainLiteral, &facets)
            .unwrap()
            .unwrap();
        let language = Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString");
        let excluded = ForeignDomain::points(
            &[
                Literal::typed("a", language.clone()).with_lang("en"),
                Literal::typed("a", language).with_lang("en-us"),
            ],
            &registry,
        )
        .unwrap();
        let available = domain
            .intersection(&excluded.complement().unwrap())
            .unwrap();
        let candidates = available.candidate_values(3, 1_048_576, &registry).unwrap();
        assert_eq!(candidates.len(), 3);
        assert!(candidates.iter().all(|(literal, _)| {
            literal.lexical == "a"
                && literal
                    .lang
                    .as_deref()
                    .is_some_and(|tag| tag.starts_with("en"))
        }));
    }

    #[test]
    fn empty_tagged_complements_and_subrange_differences_short_circuit_cleanly() {
        assert!(
            TaggedLanguage::all()
                .complement()
                .candidates(&[], 2, 64)
                .unwrap()
                .is_empty()
        );
        let en_us = TaggedLanguage::tag_range("en-US").unwrap();
        let en = TaggedLanguage::tag_range("en").unwrap();
        assert!(
            en_us
                .intersection(&en.complement())
                .candidates(&[], 2, 64)
                .unwrap()
                .is_empty()
        );
        let non_en = TaggedLanguage::tag_range("*")
            .unwrap()
            .intersection(&en.complement())
            .candidates(&[], 2, 64)
            .unwrap();
        assert_eq!(non_en.len(), 2);
        assert!(non_en.iter().all(|(_, tag)| {
            !super::super::language_range_matches("en", tag).unwrap()
                && oxilangtag::LanguageTag::parse(tag.as_str()).is_ok()
        }));
    }
}
