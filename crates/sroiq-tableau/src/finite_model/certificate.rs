use super::CandidateStats;
use sroiq_syntax::{
    Ontology,
    datatype::{DataRange, Datatype, Literal},
};
use std::collections::BTreeSet;

/// Finite object carrier `0..objects`; the data carrier keeps its standard
/// interpretation. Only finitely many integer data edges are represented.
/// Rows use ORIGINAL interner IDs. Missing or extra rows are malformed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Interpretation {
    pub objects: usize,
    pub individuals: Vec<usize>,
    pub classes: Vec<Vec<bool>>,
    pub roles: Vec<BTreeSet<(usize, usize)>>,
    pub data: Vec<BTreeSet<(usize, i128)>>,
}

/// The immutable source borrow binds a certificate to its exact snapshot.
/// No hash collision or changed interner can silently rebind a certificate.
#[derive(Debug)]
pub struct UncheckedModel<'a> {
    pub(crate) source: &'a Ontology,
    pub interpretation: Interpretation,
    pub stats: CandidateStats,
}

impl<'a> UncheckedModel<'a> {
    pub fn new(source: &'a Ontology, interpretation: Interpretation) -> Self {
        Self {
            source,
            interpretation,
            stats: CandidateStats::default(),
        }
    }
}

// Pure integer value semantics, shared only for literal decoding. The
// validator does not share expression evaluation or RBox closure with CNF.
pub(super) fn integer_in_datatype(value: i128, datatype: &Datatype) -> Option<bool> {
    Some(match datatype {
        Datatype::Integer => true,
        Datatype::Long => i64::try_from(value).is_ok(),
        Datatype::Int => i32::try_from(value).is_ok(),
        Datatype::Short => i16::try_from(value).is_ok(),
        Datatype::Byte => i8::try_from(value).is_ok(),
        Datatype::UnsignedLong => u64::try_from(value).is_ok(),
        Datatype::UnsignedInt => u32::try_from(value).is_ok(),
        Datatype::UnsignedShort => u16::try_from(value).is_ok(),
        Datatype::UnsignedByte => u8::try_from(value).is_ok(),
        Datatype::NonNegativeInteger => value >= 0,
        Datatype::PositiveInteger => value > 0,
        Datatype::NonPositiveInteger => value <= 0,
        Datatype::NegativeInteger => value < 0,
        _ => return None,
    })
}

pub(super) fn integer_value(literal: &Literal) -> Option<i128> {
    if literal.lang.is_some() || literal.lexical.len() > 128 {
        return None;
    }
    let value = literal
        .lexical
        .trim_matches([' ', '\t', '\r', '\n'])
        .parse::<i128>()
        .ok()?;
    integer_in_datatype(value, &literal.datatype)?.then_some(value)
}

pub(super) fn integer_range(range: &DataRange) -> Option<&Datatype> {
    match range {
        DataRange::Datatype(d) if integer_in_datatype(0, d).is_some() => Some(d),
        _ => None,
    }
}
