//! Zero-`sorry`, zero-custom-`axiom` kernel-replayed Lean 4 proof export.
//!
//! Translates OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) inconsistency,
//! subsumption, class-assertion, qualified cardinality (`AtMost(k)` /
//! `AtLeast(k)`), and concrete datatype refutations directly into
//! self-contained **Lean 4 (core `Init`-only, zero Mathlib)** theorems whose
//! vocabulary and source axioms are universally quantified theorem parameters
//! (zero `axiom` declarations anywhere in the output) and whose proof body
//! replays every tableau rule step-by-step in Lean 4's kernel:
//!
//! - Propositional & modal decomposition (`∧`, `∨` branching via `rcases`, `¬`,
//!   `∃ R.C` Skolem witnesses, `∀ R.C`, `HasSelf`, `AtLeast(k)` & `AtMost(k)`
//!   pigeonhole equality case-splits for $k \le 6$).
//! - Full RBox inference (`SubObjectPropertyOf`, role chains, `Transitive`,
//!   `Symmetric`, `Inverse`, `Reflexive`, `Irreflexive`, `Asymmetric`,
//!   `DisjointObjectProperties`, `Domain`, `Range`, `Functional`,
//!   `InverseFunctional`).
//! - Nominals, `SameIndividual`, `DifferentIndividuals`, and `Eq.subst`
//!   equality transport across both parameter and witness terms.
//! - Concrete `xsd:integer`-derived (`Int`, `omega`), `xsd:decimal` (native
//!   dense `Rat` / `mkRat` order lemmas + `decide`), `xsd:boolean` (`Bool`,
//!   `cases`/`simp_all`/`decide`), and `xsd:string` (`String`, `minLength`/
//!   `maxLength`/`length` via `omega` + `OneOf`/functional via `decide`), plus
//!   `DataPropertyDomain`/`Range`, `FunctionalDataProperty`,
//!   `NegativeDataPropertyAssertion`, and `DataSomeValuesFrom`/
//!   `DataAllValuesFrom`/`DataHasValue`.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use sroiq_syntax::datatype::{
    Base64BinaryChecker, CompiledPatternDfa, DataRange, Datatype, Facet, HexBinaryChecker, Literal,
    compile_xsd_pattern_dfa, parse_datetime_nanos_with_tz, parse_ieee_order_rank,
    parse_zoned_datetime_nanos,
};
use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, DataPropertyName, FxMap, FxSet, IndividualName, Interner,
    Ontology, Role, SubRoleExpression,
};

use crate::explanation::Proof;

const MAX_BRANCH_DEPTH: usize = 10;
const MAX_PROOF_STEPS: usize = 320;
const MAX_WITNESS_NODES: usize = 24;
/// Qualified cardinalities `k <= 6` use pairwise equality expansion (supporting
/// `AtMost(k)` forced-merge `Eq.subst` branching); `k > 6` use exact
/// `List.Nodup` witness-list encoding with O(1) proof size for arbitrary `k`.
const MAX_PAIRWISE_CARDINALITY: u32 = 6;
/// Maximum DFA states for compiled `xsd:string` `Facet::Pattern` kernel replay.
const MAX_PATTERN_DFA_STATES: usize = 48;
/// Maximum reachable product-DFA states for disjoint/bounded-length regex proofs.
const MAX_PATTERN_PRODUCT_STATES: usize = 128;
/// Maximum `maxLength` bound for cyclic multi-pattern + length DP kernel replay.
const MAX_PATTERN_LEN_DP: usize = 48;
/// 14 hours in nanoseconds (W3C XSD 1.1 Part 2 §3.3.7.4 timezone uncertainty).
const XSD_TZ_UNCERTAINTY_NANOS: i128 = 50_400_000_000_000;

/// Sanitize an IRI fragment into a deterministic Lean 4 identifier.
fn sanitize_ident(prefix: &str, raw: &str, id: u32) -> String {
    let tail = raw.rsplit(['#', '/', ':']).next().unwrap_or(raw);
    let cleaned: String = tail
        .chars()
        .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '_' })
        .collect();
    let trimmed = cleaned.trim_matches('_');
    if trimmed.is_empty() {
        format!("{prefix}_{id}")
    } else {
        format!("{prefix}_{trimmed}_{id}")
    }
}

fn c_ident(interner: &Interner, c: ConceptName) -> String {
    sanitize_ident("C", interner.resolve_concept(c).unwrap_or("C"), c.as_u32())
}

fn r_ident(interner: &Interner, r: sroiq_syntax::RoleName) -> String {
    sanitize_ident("R", interner.resolve_role(r).unwrap_or("R"), r.as_u32())
}

fn dp_ident(interner: &Interner, dp: DataPropertyName) -> String {
    sanitize_ident(
        "D",
        interner.resolve_data_property(dp).unwrap_or("D"),
        dp.as_u32(),
    )
}

fn ind_ident(interner: &Interner, i: IndividualName) -> String {
    sanitize_ident(
        "ind",
        interner.resolve_individual(i).unwrap_or("ind"),
        i.as_u32(),
    )
}

/// Supported concrete Lean 4 Core (`Init`) datatype sorts for kernel replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DataSort {
    /// `xsd:integer` and all XSD integer subtypes (`Int`, discharged by `omega`).
    Int,
    /// `xsd:decimal` (native dense Lean 4 `Rat` / `mkRat`, discharged by `Rat` order lemmas + `decide`).
    Decimal,
    /// `xsd:boolean` (`Bool`, discharged by `cases`/`simp_all`/`decide`).
    Bool,
    /// `xsd:string` (`String`, length facets via `omega`, `OneOf`/equality via `decide`,
    /// `Facet::Pattern` via inline computable DFAs + product/length invariants).
    String,
    /// Zoned `xsd:dateTime` / `xsd:dateTimeStamp` (exact UTC epoch nanoseconds as `Int`, `omega`).
    DateTime,
    /// Mixed or unzoned `xsd:dateTime` (partial-order `(timeline_nanos, has_tz) : Int × Bool`
    /// with W3C XSD 1.1 §3.3.7.4 `±14h` bounds, discharged by `cases` + `omega`).
    DateTimePartial,
    /// IEEE 754 `xsd:float` (gap-free order-preserving integer rank as `Int`, `omega`).
    Float,
    /// IEEE 754 `xsd:double` (gap-free order-preserving integer rank as `Int`, `omega`).
    Double,
    /// `xsd:hexBinary` (canonical byte sequence as `List Nat`, length via `omega`, `OneOf`/eq via `decide`).
    HexBinary,
    /// `xsd:base64Binary` (canonical byte sequence as `List Nat`, length via `omega`, `OneOf`/eq via `decide`).
    Base64Binary,
}

impl DataSort {
    fn lean_type(self) -> &'static str {
        match self {
            Self::Int | Self::DateTime | Self::Float | Self::Double => "Int",
            Self::DateTimePartial => "(Int × Bool)",
            Self::Decimal => "Rat",
            Self::Bool => "Bool",
            Self::String => "String",
            Self::HexBinary | Self::Base64Binary => "(List Nat)",
        }
    }

    fn is_int_backed(self) -> bool {
        matches!(
            self,
            Self::Int | Self::DateTime | Self::Float | Self::Double
        )
    }
}

/// Deterministic registry of compiled XSD regex DFAs referenced by a certificate.
#[derive(Clone, Debug, Default)]
struct PatternRegistry {
    index: BTreeMap<String, usize>,
    dfas: Vec<(String, CompiledPatternDfa)>,
}

impl PatternRegistry {
    fn intern(&mut self, pattern: &str) -> Option<usize> {
        if let Some(&id) = self.index.get(pattern) {
            return Some(id);
        }
        let dfa = compile_xsd_pattern_dfa(pattern, MAX_PATTERN_DFA_STATES)?;
        let id = self.dfas.len();
        self.index.insert(pattern.to_owned(), id);
        self.dfas.push((pattern.to_owned(), dfa));
        Some(id)
    }

    fn get_id(&self, pattern: &str) -> Option<usize> {
        self.index.get(pattern).copied()
    }

    fn dfa(&self, id: usize) -> Option<&CompiledPatternDfa> {
        self.dfas.get(id).map(|(_, d)| d)
    }
}

type DataSortMap = BTreeMap<DataPropertyName, DataSort>;

/// Exact reduced rational value (`num / den`, `den > 0`, `gcd(|num|, den) == 1`)
/// matching Lean 4 Core's `mkRat num den : Rat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RatVal {
    num: i128,
    den: u128,
}

impl RatVal {
    fn new(num: i128, den: u128) -> Option<Self> {
        if den == 0 {
            return None;
        }
        let g = gcd_u128(num.unsigned_abs(), den);
        let red_num = num / i128::try_from(g).ok()?;
        let red_den = den / g;
        Some(Self {
            num: red_num,
            den: red_den,
        })
    }

    fn render(self) -> String {
        format!("(mkRat ({}) ({}))", self.num, self.den)
    }
}

impl Ord for RatVal {
    fn cmp(&self, other: &Self) -> Ordering {
        // `parse_decimal_rat` caps |num| <= 10^18 and den <= 10^18, so cross-products
        // fit comfortably inside i128 (<= 10^36 < 1.7e38).
        let lhs = self.num.saturating_mul(other.den as i128);
        let rhs = other.num.saturating_mul(self.den as i128);
        lhs.cmp(&rhs)
    }
}

impl PartialOrd for RatVal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a.max(1)
}

fn render_int_lit(n: i128) -> String {
    format!("({n} : Int)")
}

fn render_bool_lit(b: bool) -> String {
    if b {
        "true".to_owned()
    } else {
        "false".to_owned()
    }
}

fn render_string_lit(s: &str) -> Option<String> {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => return None,
            c => out.push(c),
        }
    }
    out.push('"');
    Some(out)
}

/// Extract an integer value from an integer-derived OWL literal.
fn parse_int_literal(lit: &Literal) -> Option<i128> {
    if !is_integer_datatype(&lit.datatype) {
        return None;
    }
    lit.lexical.trim().parse::<i128>().ok()
}

/// Extract a non-negative `usize` length facet value.
fn parse_length_facet_literal(lit: &Literal) -> Option<usize> {
    let n = parse_int_literal(lit)?;
    usize::try_from(n).ok()
}

/// Parse an exact decimal-family literal (`xsd:decimal` or `xsd:integer` subtype)
/// into a reduced `RatVal`. Caps mantissa and fractional precision at 18 digits
/// so exact cross-multiplication never overflows `i128`.
fn parse_decimal_rat(lit: &Literal) -> Option<RatVal> {
    if !lit.datatype.is_decimal_family() {
        return None;
    }
    let s = lit.lexical.trim();
    if s.is_empty() {
        return None;
    }
    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };
    let (int_part, frac_part) = match rest.split_once('.') {
        Some((i, f)) => {
            if f.contains('.') {
                return None;
            }
            (i, f)
        }
        None => (rest, ""),
    };
    if int_part.is_empty() && frac_part.is_empty() {
        return None;
    }
    if !int_part.bytes().all(|b| b.is_ascii_digit())
        || !frac_part.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let frac_trimmed = frac_part.trim_end_matches('0');
    let int_trimmed = int_part.trim_start_matches('0');
    let frac_len = frac_trimmed.len();
    if frac_len > 18 || int_trimmed.len() + frac_len > 18 {
        return None;
    }
    let mut digits = String::with_capacity(int_trimmed.len() + frac_len + 1);
    digits.push_str(int_trimmed);
    digits.push_str(frac_trimmed);
    let abs_num: i128 = if digits.is_empty() {
        0
    } else {
        digits.parse::<i128>().ok()?
    };
    let num = if neg && abs_num != 0 {
        abs_num.checked_neg()?
    } else {
        abs_num
    };
    let den = 10u128.checked_pow(u32::try_from(frac_len).ok()?)?;
    RatVal::new(num, den)
}

fn parse_bool_literal(lit: &Literal) -> Option<bool> {
    if lit.datatype != Datatype::Boolean {
        return None;
    }
    match lit.lexical.trim() {
        "true" | "1" => Some(true),
        "false" | "0" => Some(false),
        _ => None,
    }
}

fn parse_string_literal(lit: &Literal) -> Option<String> {
    if lit.datatype != Datatype::String || lit.lang.is_some() {
        return None;
    }
    // Validate Lean-renderability eagerly so we fail closed before emitting.
    render_string_lit(&lit.lexical)?;
    Some(lit.lexical.clone())
}

fn parse_datetime_literal(lit: &Literal) -> Option<i128> {
    if !matches!(lit.datatype, Datatype::DateTime | Datatype::DateTimeStamp) || lit.lang.is_some() {
        return None;
    }
    parse_zoned_datetime_nanos(&lit.lexical)
}

fn parse_datetime_partial_literal(lit: &Literal) -> Option<(i128, bool)> {
    if !matches!(lit.datatype, Datatype::DateTime | Datatype::DateTimeStamp) || lit.lang.is_some() {
        return None;
    }
    let (nanos, has_tz) = parse_datetime_nanos_with_tz(&lit.lexical)?;
    if lit.datatype == Datatype::DateTimeStamp && !has_tz {
        return None;
    }
    // Guard ±14h arithmetic against i128 overflow.
    nanos.checked_add(XSD_TZ_UNCERTAINTY_NANOS)?;
    nanos.checked_sub(XSD_TZ_UNCERTAINTY_NANOS)?;
    Some((nanos, has_tz))
}

fn parse_binary_literal(lit: &Literal, expected: DataSort) -> Option<Vec<u8>> {
    if lit.lang.is_some() {
        return None;
    }
    match (expected, &lit.datatype) {
        (DataSort::HexBinary, Datatype::HexBinary) => HexBinaryChecker::value_decode(&lit.lexical),
        (DataSort::Base64Binary, Datatype::Base64Binary) => {
            Base64BinaryChecker::value_decode(&lit.lexical)
        }
        _ => None,
    }
}

fn render_bytes_lit(bytes: &[u8]) -> String {
    let elems: Vec<String> = bytes.iter().map(|b| b.to_string()).collect();
    format!("([{}] : List Nat)", elems.join(", "))
}

fn render_datetime_partial_lit(nanos: i128, has_tz: bool) -> String {
    format!("(({nanos} : Int), {})", render_bool_lit(has_tz))
}

fn parse_ieee_literal(lit: &Literal, expected: &Datatype) -> Option<i128> {
    if lit.datatype != *expected || lit.lang.is_some() {
        return None;
    }
    parse_ieee_order_rank(expected, &lit.lexical)
}

fn parse_ordered_int_for_sort(lit: &Literal, sort: DataSort) -> Option<i128> {
    match sort {
        DataSort::Int => parse_int_literal(lit),
        DataSort::DateTime => parse_datetime_literal(lit),
        DataSort::Float => parse_ieee_literal(lit, &Datatype::Float),
        DataSort::Double => parse_ieee_literal(lit, &Datatype::Double),
        _ => None,
    }
}

fn parse_literal_for_sort(lit: &Literal, sort: DataSort) -> Option<DataVal> {
    match sort {
        DataSort::Int => parse_int_literal(lit).map(DataVal::IntLit),
        DataSort::DateTime => parse_datetime_literal(lit).map(DataVal::IntLit),
        DataSort::DateTimePartial => {
            parse_datetime_partial_literal(lit).map(|(n, tz)| DataVal::DateTimePartialLit(n, tz))
        }
        DataSort::Float => parse_ieee_literal(lit, &Datatype::Float).map(DataVal::IntLit),
        DataSort::Double => parse_ieee_literal(lit, &Datatype::Double).map(DataVal::IntLit),
        DataSort::Decimal => parse_decimal_rat(lit).map(DataVal::RatLit),
        DataSort::Bool => parse_bool_literal(lit).map(DataVal::BoolLit),
        DataSort::String => parse_string_literal(lit).map(DataVal::StringLit),
        DataSort::HexBinary | DataSort::Base64Binary => {
            parse_binary_literal(lit, sort).map(DataVal::BytesLit)
        }
    }
}

fn is_integer_datatype(dt: &Datatype) -> bool {
    matches!(
        dt,
        Datatype::Integer
            | Datatype::Long
            | Datatype::Int
            | Datatype::Short
            | Datatype::Byte
            | Datatype::UnsignedLong
            | Datatype::UnsignedInt
            | Datatype::UnsignedShort
            | Datatype::UnsignedByte
            | Datatype::NonNegativeInteger
            | Datatype::PositiveInteger
            | Datatype::NonPositiveInteger
            | Datatype::NegativeInteger
    )
}

fn datatype_sort(dt: &Datatype) -> Option<DataSort> {
    if is_integer_datatype(dt) {
        Some(DataSort::Int)
    } else {
        match dt {
            Datatype::Decimal => Some(DataSort::Decimal),
            Datatype::Boolean => Some(DataSort::Bool),
            Datatype::String => Some(DataSort::String),
            Datatype::DateTime | Datatype::DateTimeStamp => Some(DataSort::DateTime),
            Datatype::Float => Some(DataSort::Float),
            Datatype::Double => Some(DataSort::Double),
            Datatype::HexBinary => Some(DataSort::HexBinary),
            Datatype::Base64Binary => Some(DataSort::Base64Binary),
            _ => None,
        }
    }
}

fn unify_data_sort(a: DataSort, b: DataSort) -> Option<DataSort> {
    match (a, b) {
        (x, y) if x == y => Some(x),
        (DataSort::Int, DataSort::Decimal) | (DataSort::Decimal, DataSort::Int) => {
            Some(DataSort::Decimal)
        }
        (DataSort::DateTime, DataSort::DateTimePartial)
        | (DataSort::DateTimePartial, DataSort::DateTime) => Some(DataSort::DateTimePartial),
        _ => None,
    }
}

fn infer_literal_sort(lit: &Literal) -> Option<DataSort> {
    if matches!(lit.datatype, Datatype::DateTime | Datatype::DateTimeStamp) {
        let (_, has_tz) = parse_datetime_partial_literal(lit)?;
        return Some(if has_tz {
            DataSort::DateTime
        } else {
            DataSort::DateTimePartial
        });
    }
    let sort = datatype_sort(&lit.datatype)?;
    parse_literal_for_sort(lit, sort)?;
    Some(sort)
}

/// Infer the `DataSort` of a `DataRange`. Returns `None` if unsupported/mixed,
/// `Some(None)` for empty sort-agnostic ranges (`OneOf([])`, `Intersection([])`, `Union([])`),
/// and `Some(Some(sort))` when a concrete sort is implied.
fn infer_datarange_sort(
    dr: &DataRange,
    patterns: &mut PatternRegistry,
) -> Option<Option<DataSort>> {
    match dr {
        DataRange::Datatype(dt) => Some(Some(datatype_sort(dt)?)),
        DataRange::Restriction { base, facets } => {
            let base_sort = datatype_sort(base)?;
            match base_sort {
                DataSort::Int | DataSort::Float | DataSort::Double => {
                    for (f, lit) in facets {
                        if !matches!(
                            f,
                            Facet::MinInclusive
                                | Facet::MinExclusive
                                | Facet::MaxInclusive
                                | Facet::MaxExclusive
                        ) {
                            return None;
                        }
                        parse_ordered_int_for_sort(lit, base_sort)?;
                    }
                    Some(Some(base_sort))
                }
                DataSort::DateTime | DataSort::DateTimePartial => {
                    let mut saw_unzoned = false;
                    for (f, lit) in facets {
                        if !matches!(
                            f,
                            Facet::MinInclusive
                                | Facet::MinExclusive
                                | Facet::MaxInclusive
                                | Facet::MaxExclusive
                        ) {
                            return None;
                        }
                        let (_, has_tz) = parse_datetime_partial_literal(lit)?;
                        if !has_tz {
                            saw_unzoned = true;
                        }
                    }
                    Some(Some(if saw_unzoned {
                        DataSort::DateTimePartial
                    } else {
                        DataSort::DateTime
                    }))
                }
                DataSort::Decimal => {
                    for (f, lit) in facets {
                        if !matches!(
                            f,
                            Facet::MinInclusive
                                | Facet::MinExclusive
                                | Facet::MaxInclusive
                                | Facet::MaxExclusive
                        ) {
                            return None;
                        }
                        parse_decimal_rat(lit)?;
                    }
                    Some(Some(DataSort::Decimal))
                }
                DataSort::Bool => {
                    if facets.is_empty() {
                        Some(Some(DataSort::Bool))
                    } else {
                        None
                    }
                }
                DataSort::String => {
                    for (f, lit) in facets {
                        match f {
                            Facet::MinLength | Facet::MaxLength | Facet::Length => {
                                parse_length_facet_literal(lit)?;
                            }
                            Facet::Pattern => {
                                if lit.datatype != Datatype::String || lit.lang.is_some() {
                                    return None;
                                }
                                patterns.intern(&lit.lexical)?;
                            }
                            _ => return None,
                        }
                    }
                    Some(Some(DataSort::String))
                }
                DataSort::HexBinary | DataSort::Base64Binary => {
                    for (f, lit) in facets {
                        match f {
                            Facet::MinLength | Facet::MaxLength | Facet::Length => {
                                parse_length_facet_literal(lit)?;
                            }
                            _ => return None,
                        }
                    }
                    Some(Some(base_sort))
                }
            }
        }
        DataRange::OneOf(lits) => {
            let mut acc: Option<DataSort> = None;
            for l in lits {
                let s = infer_literal_sort(l)?;
                acc = match acc {
                    None => Some(s),
                    Some(prev) => Some(unify_data_sort(prev, s)?),
                };
            }
            Some(acc)
        }
        DataRange::Intersection(ds) | DataRange::Union(ds) => {
            let mut acc: Option<DataSort> = None;
            for d in ds {
                if let Some(s) = infer_datarange_sort(d, patterns)? {
                    acc = match acc {
                        None => Some(s),
                        Some(prev) => Some(unify_data_sort(prev, s)?),
                    };
                }
            }
            Some(acc)
        }
        DataRange::Complement(inner) => infer_datarange_sort(inner, patterns),
    }
}

fn record_dp_sort(
    sorts: &mut DataSortMap,
    dp: DataPropertyName,
    sort: DataSort,
) -> Option<()> {
    match sorts.get(&dp).copied() {
        None => {
            sorts.insert(dp, sort);
            Some(())
        }
        Some(existing) => {
            let unified = unify_data_sort(existing, sort)?;
            sorts.insert(dp, unified);
            Some(())
        }
    }
}

fn infer_concept_data_sorts(
    c: &Concept,
    sorts: &mut DataSortMap,
    patterns: &mut PatternRegistry,
) -> Option<()> {
    match c {
        Concept::Not(inner) => infer_concept_data_sorts(inner, sorts, patterns),
        Concept::And(ps) | Concept::Or(ps) => {
            for p in ps {
                infer_concept_data_sorts(p, sorts, patterns)?;
            }
            Some(())
        }
        Concept::Exists(_, f)
        | Concept::Forall(_, f)
        | Concept::AtLeast(_, _, f)
        | Concept::AtMost(_, _, f) => infer_concept_data_sorts(f, sorts, patterns),
        Concept::DataSomeValuesFrom(dp, dr)
        | Concept::DataAllValuesFrom(dp, dr)
        | Concept::DataMinCardinality(_, dp, dr)
        | Concept::DataMaxCardinality(_, dp, dr) => {
            if let Some(s) = infer_datarange_sort(dr, patterns)? {
                record_dp_sort(sorts, *dp, s)?;
            }
            Some(())
        }
        Concept::DataHasValue(dp, lit) => {
            let s = infer_literal_sort(lit)?;
            record_dp_sort(sorts, *dp, s)
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_) => Some(()),
    }
}

fn infer_data_sorts(
    selected: &[(usize, &Axiom)],
    extra_concepts: &[&Concept],
    vocab: &UsedVocab,
) -> Option<(DataSortMap, PatternRegistry)> {
    let mut sorts = DataSortMap::new();
    let mut patterns = PatternRegistry::default();
    let mut sub_edges: Vec<(DataPropertyName, DataPropertyName)> = Vec::new();

    for &(_, ax) in selected {
        match ax {
            Axiom::SubClassOf(c, d) => {
                infer_concept_data_sorts(c, &mut sorts, &mut patterns)?;
                infer_concept_data_sorts(d, &mut sorts, &mut patterns)?;
            }
            Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                for c in cs {
                    infer_concept_data_sorts(c, &mut sorts, &mut patterns)?;
                }
            }
            Axiom::ClassAssertion(c, _)
            | Axiom::ObjectPropertyDomain(_, c)
            | Axiom::ObjectPropertyRange(_, c)
            | Axiom::DataPropertyDomain(_, c) => {
                infer_concept_data_sorts(c, &mut sorts, &mut patterns)?;
            }
            Axiom::DataPropertyAssertion(dp, _, lit)
            | Axiom::NegativeDataPropertyAssertion(dp, _, lit) => {
                let s = infer_literal_sort(lit)?;
                record_dp_sort(&mut sorts, *dp, s)?;
            }
            Axiom::DataPropertyRange(dp, dr) => {
                if let Some(s) = infer_datarange_sort(dr, &mut patterns)? {
                    record_dp_sort(&mut sorts, *dp, s)?;
                }
            }
            Axiom::SubDataPropertyOf(dp1, dp2) => {
                sub_edges.push((*dp1, *dp2));
            }
            _ => {}
        }
    }
    for c in extra_concepts {
        infer_concept_data_sorts(c, &mut sorts, &mut patterns)?;
    }

    // Propagate sorts across SubDataPropertyOf so sub/super properties share a Lean type.
    loop {
        let mut changed = false;
        for &(dp1, dp2) in &sub_edges {
            match (sorts.get(&dp1).copied(), sorts.get(&dp2).copied()) {
                (Some(s1), Some(s2)) => {
                    let u = unify_data_sort(s1, s2)?;
                    if u != s1 {
                        sorts.insert(dp1, u);
                        changed = true;
                    }
                    if u != s2 {
                        sorts.insert(dp2, u);
                        changed = true;
                    }
                }
                (Some(s1), None) => {
                    sorts.insert(dp2, s1);
                    changed = true;
                }
                (None, Some(s2)) => {
                    sorts.insert(dp1, s2);
                    changed = true;
                }
                (None, None) => {}
            }
        }
        if !changed {
            break;
        }
    }

    // Default any unconstrained data properties (e.g. standalone FunctionalDataProperty) to Int.
    for &dp in &vocab.data_props {
        sorts.entry(dp).or_insert(DataSort::Int);
    }

    Some((sorts, patterns))
}

fn datatype_int_bounds(dt: &Datatype) -> Option<(Option<i128>, Option<i128>)> {
    match dt {
        Datatype::Integer => Some((None, None)),
        Datatype::NonNegativeInteger => Some((Some(0), None)),
        Datatype::PositiveInteger => Some((Some(1), None)),
        Datatype::NonPositiveInteger => Some((None, Some(0))),
        Datatype::NegativeInteger => Some((None, Some(-1))),
        Datatype::Byte => Some((Some(-128), Some(127))),
        Datatype::Short => Some((Some(-32_768), Some(32_767))),
        Datatype::Int => Some((Some(-2_147_483_648), Some(2_147_483_647))),
        Datatype::Long => Some((Some(i64::MIN as i128), Some(i64::MAX as i128))),
        Datatype::UnsignedByte => Some((Some(0), Some(255))),
        Datatype::UnsignedShort => Some((Some(0), Some(65_535))),
        Datatype::UnsignedInt => Some((Some(0), Some(4_294_967_295))),
        Datatype::UnsignedLong => Some((Some(0), Some(u64::MAX as i128))),
        _ => None,
    }
}

fn render_int_datatype_prop(dt: &Datatype, v: &str) -> Option<String> {
    let (lo, hi) = datatype_int_bounds(dt)?;
    match (lo, hi) {
        (None, None) => Some("True".to_owned()),
        (Some(a), None) => Some(format!("({} ≤ {v})", render_int_lit(a))),
        (None, Some(b)) => Some(format!("({v} ≤ {})", render_int_lit(b))),
        (Some(a), Some(b)) => Some(format!(
            "({} ≤ {v} ∧ {v} ≤ {})",
            render_int_lit(a),
            render_int_lit(b)
        )),
    }
}

fn render_datarange_prop(
    dr: &DataRange,
    v: &str,
    sort: DataSort,
    patterns: &PatternRegistry,
) -> Option<String> {
    match dr {
        DataRange::Datatype(dt) => match sort {
            DataSort::Int => render_int_datatype_prop(dt, v),
            DataSort::DateTime => {
                matches!(dt, Datatype::DateTime | Datatype::DateTimeStamp)
                    .then(|| "True".to_owned())
            }
            DataSort::DateTimePartial => match dt {
                Datatype::DateTime => Some("True".to_owned()),
                Datatype::DateTimeStamp => Some(format!("(({v}).2 = true)")),
                _ => None,
            },
            DataSort::Float => (*dt == Datatype::Float).then(|| "True".to_owned()),
            DataSort::Double => (*dt == Datatype::Double).then(|| "True".to_owned()),
            DataSort::Decimal => (*dt == Datatype::Decimal).then(|| "True".to_owned()),
            DataSort::Bool => (*dt == Datatype::Boolean).then(|| "True".to_owned()),
            DataSort::String => (*dt == Datatype::String).then(|| "True".to_owned()),
            DataSort::HexBinary => (*dt == Datatype::HexBinary).then(|| "True".to_owned()),
            DataSort::Base64Binary => (*dt == Datatype::Base64Binary).then(|| "True".to_owned()),
        },
        DataRange::Restriction { base, facets } => match sort {
            DataSort::Int | DataSort::DateTime | DataSort::Float | DataSort::Double => {
                let mut parts = Vec::new();
                if sort == DataSort::Int {
                    let base_prop = render_int_datatype_prop(base, v)?;
                    if base_prop != "True" {
                        parts.push(base_prop);
                    }
                } else if datatype_sort(base) != Some(sort) {
                    return None;
                }
                for (facet, lit) in facets {
                    let n = parse_ordered_int_for_sort(lit, sort)?;
                    let lit_s = render_int_lit(n);
                    match facet {
                        Facet::MinInclusive => parts.push(format!("({lit_s} ≤ {v})")),
                        Facet::MinExclusive => parts.push(format!("({lit_s} < {v})")),
                        Facet::MaxInclusive => parts.push(format!("({v} ≤ {lit_s})")),
                        Facet::MaxExclusive => parts.push(format!("({v} < {lit_s})")),
                        _ => return None,
                    }
                }
                if parts.is_empty() {
                    Some("True".to_owned())
                } else if parts.len() == 1 {
                    Some(parts.remove(0))
                } else {
                    Some(format!("({})", parts.join(" ∧ ")))
                }
            }
            DataSort::DateTimePartial => {
                if !matches!(base, Datatype::DateTime | Datatype::DateTimeStamp) {
                    return None;
                }
                let mut parts = Vec::new();
                if *base == Datatype::DateTimeStamp {
                    parts.push(format!("(({v}).2 = true)"));
                }
                for (facet, lit) in facets {
                    let (b, tz_b) = parse_datetime_partial_literal(lit)?;
                    let b_s = render_int_lit(b);
                    let tz_s = render_bool_lit(tz_b);
                    let b_plus = render_int_lit(b + XSD_TZ_UNCERTAINTY_NANOS);
                    let b_minus = render_int_lit(b - XSD_TZ_UNCERTAINTY_NANOS);
                    match facet {
                        Facet::MinInclusive => parts.push(format!(
                            "(if ({v}).2 = {tz_s} then {b_s} ≤ ({v}).1 else {b_plus} < ({v}).1)"
                        )),
                        Facet::MinExclusive => parts.push(format!(
                            "(if ({v}).2 = {tz_s} then {b_s} < ({v}).1 else {b_plus} < ({v}).1)"
                        )),
                        Facet::MaxInclusive => parts.push(format!(
                            "(if ({v}).2 = {tz_s} then ({v}).1 ≤ {b_s} else ({v}).1 < {b_minus})"
                        )),
                        Facet::MaxExclusive => parts.push(format!(
                            "(if ({v}).2 = {tz_s} then ({v}).1 < {b_s} else ({v}).1 < {b_minus})"
                        )),
                        _ => return None,
                    }
                }
                if parts.is_empty() {
                    Some("True".to_owned())
                } else if parts.len() == 1 {
                    Some(parts.remove(0))
                } else {
                    Some(format!("({})", parts.join(" ∧ ")))
                }
            }
            DataSort::Decimal => {
                if *base != Datatype::Decimal {
                    return None;
                }
                let mut parts = Vec::new();
                for (facet, lit) in facets {
                    let r = parse_decimal_rat(lit)?;
                    let lit_s = r.render();
                    match facet {
                        Facet::MinInclusive => parts.push(format!("({lit_s} ≤ {v})")),
                        Facet::MinExclusive => parts.push(format!("({lit_s} < {v})")),
                        Facet::MaxInclusive => parts.push(format!("({v} ≤ {lit_s})")),
                        Facet::MaxExclusive => parts.push(format!("({v} < {lit_s})")),
                        _ => return None,
                    }
                }
                if parts.is_empty() {
                    Some("True".to_owned())
                } else if parts.len() == 1 {
                    Some(parts.remove(0))
                } else {
                    Some(format!("({})", parts.join(" ∧ ")))
                }
            }
            DataSort::Bool => {
                if *base == Datatype::Boolean && facets.is_empty() {
                    Some("True".to_owned())
                } else {
                    None
                }
            }
            DataSort::String => {
                if *base != Datatype::String {
                    return None;
                }
                let mut parts = Vec::new();
                for (facet, lit) in facets {
                    match facet {
                        Facet::MinLength => {
                            let len = parse_length_facet_literal(lit)?;
                            parts.push(format!("(({len} : Nat) ≤ ({v}).length)"));
                        }
                        Facet::MaxLength => {
                            let len = parse_length_facet_literal(lit)?;
                            parts.push(format!("(({v}).length ≤ ({len} : Nat))"));
                        }
                        Facet::Length => {
                            let len = parse_length_facet_literal(lit)?;
                            parts.push(format!("(({v}).length = ({len} : Nat))"));
                        }
                        Facet::Pattern => {
                            let id = patterns.get_id(&lit.lexical)?;
                            parts.push(format!("(dfa_{id}_match {v} = true)"));
                        }
                        _ => return None,
                    }
                }
                if parts.is_empty() {
                    Some("True".to_owned())
                } else if parts.len() == 1 {
                    Some(parts.remove(0))
                } else {
                    Some(format!("({})", parts.join(" ∧ ")))
                }
            }
            DataSort::HexBinary | DataSort::Base64Binary => {
                if datatype_sort(base) != Some(sort) {
                    return None;
                }
                let mut parts = Vec::new();
                for (facet, lit) in facets {
                    match facet {
                        Facet::MinLength => {
                            let len = parse_length_facet_literal(lit)?;
                            parts.push(format!("(({len} : Nat) ≤ ({v}).length)"));
                        }
                        Facet::MaxLength => {
                            let len = parse_length_facet_literal(lit)?;
                            parts.push(format!("(({v}).length ≤ ({len} : Nat))"));
                        }
                        Facet::Length => {
                            let len = parse_length_facet_literal(lit)?;
                            parts.push(format!("(({v}).length = ({len} : Nat))"));
                        }
                        _ => return None,
                    }
                }
                if parts.is_empty() {
                    Some("True".to_owned())
                } else if parts.len() == 1 {
                    Some(parts.remove(0))
                } else {
                    Some(format!("({})", parts.join(" ∧ ")))
                }
            }
        },
        DataRange::OneOf(lits) => {
            if lits.is_empty() {
                return Some("False".to_owned());
            }
            let mut parts = Vec::with_capacity(lits.len());
            for l in lits {
                let dv = parse_literal_for_sort(l, sort)?;
                parts.push(format!("({v} = {})", dv.render()));
            }
            if parts.len() == 1 {
                Some(parts.remove(0))
            } else {
                Some(format!("({})", parts.join(" ∨ ")))
            }
        }
        DataRange::Intersection(ds) => {
            if ds.is_empty() {
                return Some("True".to_owned());
            }
            let mut parts = Vec::with_capacity(ds.len());
            for d in ds {
                parts.push(render_datarange_prop(d, v, sort, patterns)?);
            }
            if parts.len() == 1 {
                Some(parts.remove(0))
            } else {
                Some(format!("({})", parts.join(" ∧ ")))
            }
        }
        DataRange::Union(ds) => {
            if ds.is_empty() {
                return Some("False".to_owned());
            }
            let mut parts = Vec::with_capacity(ds.len());
            for d in ds {
                parts.push(render_datarange_prop(d, v, sort, patterns)?);
            }
            if parts.len() == 1 {
                Some(parts.remove(0))
            } else {
                Some(format!("({})", parts.join(" ∨ ")))
            }
        }
        DataRange::Complement(inner) => Some(format!(
            "(¬ {})",
            render_datarange_prop(inner, v, sort, patterns)?
        )),
    }
}

/// Evaluate whether a `DataRange` holds for a concrete `DataVal` literal.
fn eval_datarange(
    dr: &DataRange,
    val: &DataVal,
    sort: DataSort,
    patterns: &PatternRegistry,
) -> Option<bool> {
    match dr {
        DataRange::Datatype(dt) => match (sort, val) {
            (DataSort::Int, DataVal::IntLit(n)) => {
                let (lo, hi) = datatype_int_bounds(dt)?;
                Some(lo.is_none_or(|a| *n >= a) && hi.is_none_or(|b| *n <= b))
            }
            (DataSort::DateTime, DataVal::IntLit(_)) => {
                matches!(dt, Datatype::DateTime | Datatype::DateTimeStamp).then_some(true)
            }
            (DataSort::DateTimePartial, DataVal::DateTimePartialLit(_, has_tz)) => match dt {
                Datatype::DateTime => Some(true),
                Datatype::DateTimeStamp => Some(*has_tz),
                _ => None,
            },
            (DataSort::Float, DataVal::IntLit(_)) => (*dt == Datatype::Float).then_some(true),
            (DataSort::Double, DataVal::IntLit(_)) => (*dt == Datatype::Double).then_some(true),
            (DataSort::Decimal, DataVal::RatLit(_)) => (*dt == Datatype::Decimal).then_some(true),
            (DataSort::Bool, DataVal::BoolLit(_)) => (*dt == Datatype::Boolean).then_some(true),
            (DataSort::String, DataVal::StringLit(_)) => (*dt == Datatype::String).then_some(true),
            (DataSort::HexBinary, DataVal::BytesLit(_)) => {
                (*dt == Datatype::HexBinary).then_some(true)
            }
            (DataSort::Base64Binary, DataVal::BytesLit(_)) => {
                (*dt == Datatype::Base64Binary).then_some(true)
            }
            _ => None,
        },
        DataRange::Restriction { base, facets } => match (sort, val) {
            (
                DataSort::Int | DataSort::DateTime | DataSort::Float | DataSort::Double,
                DataVal::IntLit(n),
            ) => {
                if sort == DataSort::Int {
                    let (lo, hi) = datatype_int_bounds(base)?;
                    if !(lo.is_none_or(|a| *n >= a) && hi.is_none_or(|b| *n <= b)) {
                        return Some(false);
                    }
                } else if datatype_sort(base) != Some(sort) {
                    return None;
                }
                for (facet, lit) in facets {
                    let b = parse_ordered_int_for_sort(lit, sort)?;
                    let ok = match facet {
                        Facet::MinInclusive => *n >= b,
                        Facet::MinExclusive => *n > b,
                        Facet::MaxInclusive => *n <= b,
                        Facet::MaxExclusive => *n < b,
                        _ => return None,
                    };
                    if !ok {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (DataSort::DateTimePartial, DataVal::DateTimePartialLit(n, has_tz)) => {
                if !matches!(base, Datatype::DateTime | Datatype::DateTimeStamp) {
                    return None;
                }
                if *base == Datatype::DateTimeStamp && !*has_tz {
                    return Some(false);
                }
                for (facet, lit) in facets {
                    let (b, tz_b) = parse_datetime_partial_literal(lit)?;
                    let ok = if *has_tz == tz_b {
                        match facet {
                            Facet::MinInclusive => *n >= b,
                            Facet::MinExclusive => *n > b,
                            Facet::MaxInclusive => *n <= b,
                            Facet::MaxExclusive => *n < b,
                            _ => return None,
                        }
                    } else {
                        match facet {
                            Facet::MinInclusive | Facet::MinExclusive => {
                                *n > b + XSD_TZ_UNCERTAINTY_NANOS
                            }
                            Facet::MaxInclusive | Facet::MaxExclusive => {
                                *n < b - XSD_TZ_UNCERTAINTY_NANOS
                            }
                            _ => return None,
                        }
                    };
                    if !ok {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (DataSort::Decimal, DataVal::RatLit(r)) => {
                if *base != Datatype::Decimal {
                    return None;
                }
                for (facet, lit) in facets {
                    let b = parse_decimal_rat(lit)?;
                    let ok = match facet {
                        Facet::MinInclusive => *r >= b,
                        Facet::MinExclusive => *r > b,
                        Facet::MaxInclusive => *r <= b,
                        Facet::MaxExclusive => *r < b,
                        _ => return None,
                    };
                    if !ok {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (DataSort::Bool, DataVal::BoolLit(_)) => {
                (*base == Datatype::Boolean && facets.is_empty()).then_some(true)
            }
            (DataSort::String, DataVal::StringLit(s)) => {
                if *base != Datatype::String {
                    return None;
                }
                let slen = s.chars().count();
                for (facet, lit) in facets {
                    let ok = match facet {
                        Facet::MinLength => slen >= parse_length_facet_literal(lit)?,
                        Facet::MaxLength => slen <= parse_length_facet_literal(lit)?,
                        Facet::Length => slen == parse_length_facet_literal(lit)?,
                        Facet::Pattern => {
                            let id = patterns.get_id(&lit.lexical)?;
                            patterns.dfa(id)?.is_match(s)
                        }
                        _ => return None,
                    };
                    if !ok {
                        return Some(false);
                    }
                }
                Some(true)
            }
            (DataSort::HexBinary | DataSort::Base64Binary, DataVal::BytesLit(bs)) => {
                if datatype_sort(base) != Some(sort) {
                    return None;
                }
                let blen = bs.len();
                for (facet, lit) in facets {
                    let ok = match facet {
                        Facet::MinLength => blen >= parse_length_facet_literal(lit)?,
                        Facet::MaxLength => blen <= parse_length_facet_literal(lit)?,
                        Facet::Length => blen == parse_length_facet_literal(lit)?,
                        _ => return None,
                    };
                    if !ok {
                        return Some(false);
                    }
                }
                Some(true)
            }
            _ => None,
        },
        DataRange::OneOf(lits) => {
            let mut found = false;
            for l in lits {
                if &parse_literal_for_sort(l, sort)? == val {
                    found = true;
                }
            }
            Some(found)
        }
        DataRange::Intersection(ds) => {
            for d in ds {
                if !eval_datarange(d, val, sort, patterns)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        DataRange::Union(ds) => {
            for d in ds {
                if eval_datarange(d, val, sort, patterns)? {
                    return Some(true);
                }
            }
            Some(false)
        }
        DataRange::Complement(inner) => Some(!eval_datarange(inner, val, sort, patterns)?),
    }
}

/// Conservative check whether a conjunction of `Int`-backed `DataRange`s
/// (`xsd:integer`, zoned `xsd:dateTime`/`xsd:dateTimeStamp`, or IEEE 754
/// `xsd:float`/`xsd:double` order-rank) over a variable `v` is provably
/// unsatisfiable by linear integer arithmetic (`omega`).
fn ordered_int_ranges_unsat(
    ranges: &[DataRange],
    sort: DataSort,
    patterns: &PatternRegistry,
) -> bool {
    let mut lo: Option<i128> = None;
    let mut hi: Option<i128> = None;
    let mut one_of_sets: Vec<BTreeSet<i128>> = Vec::new();
    let mut excluded: BTreeSet<i128> = BTreeSet::new();

    fn collect(
        dr: &DataRange,
        sort: DataSort,
        lo: &mut Option<i128>,
        hi: &mut Option<i128>,
        one_of_sets: &mut Vec<BTreeSet<i128>>,
        excluded: &mut BTreeSet<i128>,
    ) {
        match dr {
            DataRange::Datatype(dt) => {
                if sort == DataSort::Int
                    && let Some((a, b)) = datatype_int_bounds(dt)
                {
                    if let Some(a) = a {
                        *lo = Some(lo.map_or(a, |cur| cur.max(a)));
                    }
                    if let Some(b) = b {
                        *hi = Some(hi.map_or(b, |cur| cur.min(b)));
                    }
                }
            }
            DataRange::Restriction { base, facets } => {
                collect(
                    &DataRange::Datatype(base.clone()),
                    sort,
                    lo,
                    hi,
                    one_of_sets,
                    excluded,
                );
                for (facet, lit) in facets {
                    if let Some(n) = parse_ordered_int_for_sort(lit, sort) {
                        match facet {
                            Facet::MinInclusive => *lo = Some(lo.map_or(n, |c| c.max(n))),
                            Facet::MinExclusive => {
                                if let Some(n1) = n.checked_add(1) {
                                    *lo = Some(lo.map_or(n1, |c| c.max(n1)));
                                }
                            }
                            Facet::MaxInclusive => *hi = Some(hi.map_or(n, |c| c.min(n))),
                            Facet::MaxExclusive => {
                                if let Some(n1) = n.checked_sub(1) {
                                    *hi = Some(hi.map_or(n1, |c| c.min(n1)));
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            DataRange::OneOf(lits) => {
                let mut set = BTreeSet::new();
                for l in lits {
                    if let Some(n) = parse_ordered_int_for_sort(l, sort) {
                        set.insert(n);
                    } else {
                        return;
                    }
                }
                one_of_sets.push(set);
            }
            DataRange::Intersection(ds) => {
                for d in ds {
                    collect(d, sort, lo, hi, one_of_sets, excluded);
                }
            }
            DataRange::Complement(inner) => {
                if let DataRange::OneOf(lits) = inner.as_ref() {
                    for l in lits {
                        if let Some(n) = parse_ordered_int_for_sort(l, sort) {
                            excluded.insert(n);
                        }
                    }
                }
            }
            DataRange::Union(_) => {}
        }
    }

    for dr in ranges {
        collect(dr, sort, &mut lo, &mut hi, &mut one_of_sets, &mut excluded);
    }

    if let (Some(a), Some(b)) = (lo, hi) {
        if a > b {
            return true;
        }
        // Small closed interval where every discrete point is excluded.
        if b.saturating_sub(a) <= 64 {
            let mut any_sat = false;
            for v in a..=b {
                if !excluded.contains(&v)
                    && ranges.iter().all(|dr| {
                        eval_datarange(dr, &DataVal::IntLit(v), sort, patterns) == Some(true)
                    })
                {
                    any_sat = true;
                    break;
                }
            }
            if !any_sat {
                return true;
            }
        }
    }

    if !one_of_sets.is_empty() {
        let mut candidates = one_of_sets[0].clone();
        for s in &one_of_sets[1..] {
            candidates.retain(|v| s.contains(v));
        }
        candidates.retain(|v| {
            !excluded.contains(v)
                && ranges.iter().all(|dr| {
                    eval_datarange(dr, &DataVal::IntLit(*v), sort, patterns) == Some(true)
                })
        });
        if candidates.is_empty() {
            return true;
        }
    }

    false
}

/// Find a dense-order contradiction among `xsd:decimal` (`Rat`) bounds on a variable,
/// returning a direct zero-`sorry` Lean 4 proof term closing `False`.
fn find_decimal_bound_clash(bounds: &[(DataRange, String)]) -> Option<String> {
    // `(bound_val, is_strict, proof_term)`
    let mut lowers: Vec<(RatVal, bool, String)> = Vec::new();
    let mut uppers: Vec<(RatVal, bool, String)> = Vec::new();

    fn collect(
        dr: &DataRange,
        expr: &str,
        lowers: &mut Vec<(RatVal, bool, String)>,
        uppers: &mut Vec<(RatVal, bool, String)>,
    ) {
        match dr {
            DataRange::Restriction { base, facets } if *base == Datatype::Decimal => {
                let total = facets.len();
                for (idx, (facet, lit)) in facets.iter().enumerate() {
                    let Some(r) = parse_decimal_rat(lit) else {
                        continue;
                    };
                    let proj = conj_proj(expr, idx, total);
                    match facet {
                        Facet::MinInclusive => lowers.push((r, false, proj)),
                        Facet::MinExclusive => lowers.push((r, true, proj)),
                        Facet::MaxInclusive => uppers.push((r, false, proj)),
                        Facet::MaxExclusive => uppers.push((r, true, proj)),
                        _ => {}
                    }
                }
            }
            DataRange::Intersection(ds) => {
                let total = ds.len();
                for (idx, d) in ds.iter().enumerate() {
                    let proj = conj_proj(expr, idx, total);
                    collect(d, &proj, lowers, uppers);
                }
            }
            _ => {}
        }
    }

    for (dr, hyp) in bounds {
        collect(dr, hyp, &mut lowers, &mut uppers);
    }

    for (lo, lo_strict, lo_expr) in &lowers {
        for (hi, hi_strict, hi_expr) in &uppers {
            match lo.cmp(hi) {
                Ordering::Greater => {
                    let lo_le = if *lo_strict {
                        format!("Rat.le_of_lt ({lo_expr})")
                    } else {
                        lo_expr.clone()
                    };
                    let hi_le = if *hi_strict {
                        format!("Rat.le_of_lt ({hi_expr})")
                    } else {
                        hi_expr.clone()
                    };
                    return Some(format!(
                        "exact absurd (Rat.le_trans ({lo_le}) ({hi_le})) (by decide)"
                    ));
                }
                Ordering::Equal if *lo_strict || *hi_strict => {
                    return match (*lo_strict, *hi_strict) {
                        (false, true) => Some(format!("exact Rat.not_le.mpr ({hi_expr}) ({lo_expr})")),
                        (true, false) => Some(format!("exact Rat.not_le.mpr ({lo_expr}) ({hi_expr})")),
                        (true, true) => Some(format!(
                            "exact Rat.not_le.mpr ({lo_expr}) (Rat.le_of_lt ({hi_expr}))"
                        )),
                        (false, false) => unreachable!(),
                    };
                }
                _ => {}
            }
        }
    }
    None
}

/// Find a direct zero-`sorry`, zero-axiom Lean 4 refutation for an unsatisfiable
/// conjunction of `xsd:boolean` bounds on `var` by identifying the exact bound
/// violated at `false` and at `true`.
fn find_bool_bound_clash(
    var: &str,
    bounds: &[(DataRange, String)],
    patterns: &PatternRegistry,
) -> Option<String> {
    let (_, h_false) = bounds.iter().find(|(dr, _)| {
        eval_datarange(dr, &DataVal::BoolLit(false), DataSort::Bool, patterns) == Some(false)
    })?;
    let (_, h_true) = bounds.iter().find(|(dr, _)| {
        eval_datarange(dr, &DataVal::BoolLit(true), DataSort::Bool, patterns) == Some(false)
    })?;
    Some(format!(
        "cases {var} with | false => exact absurd ({h_false}) (by decide) | true => exact absurd ({h_true}) (by decide)"
    ))
}

/// Emit pure, total Lean 4 Core (`Init`) definitions for each compiled XSD regex DFA.
fn emit_pattern_dfa_defs(patterns: &PatternRegistry, out: &mut String) {
    for (id, (raw_pat, dfa)) in patterns.dfas.iter().enumerate() {
        let _ = writeln!(out, "  -- Compiled XSD regex DFA #{id} for pattern {raw_pat:?}");
        let _ = writeln!(out, "  private def dfa_{id}_step (q : Nat) (c : Char) : Nat :=");
        let _ = writeln!(out, "    match q with");
        for (q, edges) in dfa.transitions.iter().enumerate() {
            if edges.is_empty() {
                continue;
            }
            let mut expr = "0".to_owned();
            for &(lo, hi, next) in edges.iter().rev() {
                if lo == hi {
                    expr = format!("if c.toNat = {lo} then {next} else {expr}");
                } else {
                    expr = format!("if {lo} ≤ c.toNat ∧ c.toNat ≤ {hi} then {next} else {expr}");
                }
            }
            let _ = writeln!(out, "    | {q} => {expr}");
        }
        let _ = writeln!(out, "    | _ => 0");
        let _ = writeln!(out, "  private def dfa_{id}_accept (q : Nat) : Bool :=");
        let _ = writeln!(out, "    match q with");
        for (q, &acc) in dfa.accept.iter().enumerate() {
            if acc {
                let _ = writeln!(out, "    | {q} => true");
            }
        }
        let _ = writeln!(out, "    | _ => false");
        let _ = writeln!(out, "  private def dfa_{id}_run : Nat → List Char → Nat");
        let _ = writeln!(out, "    | q, [] => q");
        let _ = writeln!(out, "    | q, c :: cs => dfa_{id}_run (dfa_{id}_step q c) cs");
        let _ = writeln!(
            out,
            "  private def dfa_{id}_match (s : String) : Bool := dfa_{id}_accept (dfa_{id}_run {} s.toList)",
            dfa.start
        );
    }
}

type StringPatternAndLengthBounds = (
    Vec<(usize, String)>,
    Vec<(usize, String)>,
    Vec<(usize, String)>,
);

/// Collect `(dfa_id, hyp_expr)`, `(min_length, hyp_expr)`, and `(max_length, hyp_expr)`
/// bounds from string `DataRange`s.
fn collect_string_pattern_and_length_bounds(
    bounds: &[(DataRange, String)],
    patterns: &PatternRegistry,
) -> StringPatternAndLengthBounds {
    let mut pats = Vec::new();
    let mut min_lens = Vec::new();
    let mut max_lens = Vec::new();
    fn visit(
        dr: &DataRange,
        expr: &str,
        patterns: &PatternRegistry,
        pats: &mut Vec<(usize, String)>,
        min_lens: &mut Vec<(usize, String)>,
        max_lens: &mut Vec<(usize, String)>,
    ) {
        match dr {
            DataRange::Restriction { base, facets } if *base == Datatype::String => {
                let total = facets.len();
                for (idx, (facet, lit)) in facets.iter().enumerate() {
                    let proj = conj_proj(expr, idx, total);
                    match facet {
                        Facet::Pattern => {
                            if let Some(id) = patterns.get_id(&lit.lexical) {
                                pats.push((id, proj));
                            }
                        }
                        Facet::MinLength => {
                            if let Some(n) = parse_length_facet_literal(lit) {
                                min_lens.push((n, proj));
                            }
                        }
                        Facet::MaxLength => {
                            if let Some(n) = parse_length_facet_literal(lit) {
                                max_lens.push((n, proj));
                            }
                        }
                        Facet::Length => {
                            if let Some(n) = parse_length_facet_literal(lit) {
                                min_lens.push((n, proj.clone()));
                                max_lens.push((n, proj));
                            }
                        }
                        _ => {}
                    }
                }
            }
            DataRange::Intersection(ds) => {
                let total = ds.len();
                for (idx, d) in ds.iter().enumerate() {
                    visit(
                        d,
                        &conj_proj(expr, idx, total),
                        patterns,
                        pats,
                        min_lens,
                        max_lens,
                    );
                }
            }
            _ => {}
        }
    }
    for (dr, h) in bounds {
        visit(dr, h, patterns, &mut pats, &mut min_lens, &mut max_lens);
    }
    (pats, min_lens, max_lens)
}

/// If `L(dfa_i) ∩ L(dfa_j) = ∅`, return the reachable product state set (bounded
/// by `MAX_PATTERN_PRODUCT_STATES`) certifying disjointness.
fn compute_disjoint_product_invariant(
    dfa_i: &CompiledPatternDfa,
    dfa_j: &CompiledPatternDfa,
) -> Option<Vec<(usize, usize)>> {
    let mut reachable: Vec<(usize, usize)> = Vec::new();
    let mut seen: BTreeSet<(usize, usize)> = BTreeSet::new();
    let init = (dfa_i.start, dfa_j.start);
    seen.insert(init);
    reachable.push(init);

    let mut cursor = 0usize;
    while cursor < reachable.len() {
        let (q1, q2) = reachable[cursor];
        cursor += 1;
        if dfa_i.accept[q1] && dfa_j.accept[q2] {
            return None;
        }
        let mut bounds = vec![0u32, 0x11_0000];
        for &(lo, hi, _) in &dfa_i.transitions[q1] {
            bounds.push(lo);
            bounds.push(hi.saturating_add(1));
        }
        for &(lo, hi, _) in &dfa_j.transitions[q2] {
            bounds.push(lo);
            bounds.push(hi.saturating_add(1));
        }
        bounds.sort_unstable();
        bounds.dedup();
        for win in bounds.windows(2) {
            if win[0] >= win[1] {
                continue;
            }
            let next = (dfa_i.step(q1, win[0]), dfa_j.step(q2, win[0]));
            if seen.insert(next) {
                if reachable.len() >= MAX_PATTERN_PRODUCT_STATES {
                    return None;
                }
                reachable.push(next);
            }
        }
    }
    Some(reachable)
}

/// Compute exact maximum remaining accepting length for every state in `dfa`
/// (`-1` for dead states that cannot reach any accepting state). Returns `None`
/// if any accepting-reaching state participates in a cycle (unbounded length).
fn compute_dfa_max_rem(dfa: &CompiledPatternDfa) -> Option<Vec<i64>> {
    let n = dfa.num_states;
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for (q, edges) in dfa.transitions.iter().enumerate() {
        for &(_, _, next) in edges {
            if next != dfa.sink {
                adj[q].insert(next);
            }
        }
    }
    // Reverse reachability from accepting states.
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (q, nexts) in adj.iter().enumerate() {
        for &nxt in nexts {
            rev[nxt].push(q);
        }
    }
    let mut can_accept = vec![false; n];
    let mut stack: Vec<usize> = (0..n).filter(|&q| dfa.accept[q]).collect();
    for &q in &stack {
        can_accept[q] = true;
    }
    while let Some(u) = stack.pop() {
        for &p in &rev[u] {
            if !can_accept[p] {
                can_accept[p] = true;
                stack.push(p);
            }
        }
    }
    // DFS with 3-color cycle detection on live accepting-reaching subgraph.
    let mut color = vec![0u8; n];
    let mut memo = vec![-1i64; n];
    fn dfs(
        u: usize,
        adj: &[BTreeSet<usize>],
        can_accept: &[bool],
        accept: &[bool],
        color: &mut [u8],
        memo: &mut [i64],
    ) -> Option<i64> {
        if !can_accept[u] {
            return Some(-1);
        }
        if color[u] == 1 {
            return None; // Cycle on live accepting subgraph -> unbounded length.
        }
        if color[u] == 2 {
            return Some(memo[u]);
        }
        color[u] = 1;
        let mut best = if accept[u] { 0i64 } else { -1i64 };
        for &v in &adj[u] {
            if can_accept[v] {
                let sub = dfs(v, adj, can_accept, accept, color, memo)?;
                best = best.max(sub + 1);
            }
        }
        color[u] = 2;
        memo[u] = best;
        Some(best)
    }
    for q in 0..n {
        if can_accept[q] {
            dfs(q, &adj, &can_accept, &dfa.accept, &mut color, &mut memo)?;
        }
    }
    Some(memo)
}

/// Build a zero-`sorry`, zero-axiom Lean 4 refutation closing a `Facet::Pattern`
/// clash on string variable `var` (either disjoint regex intersection
/// `L(P_i) ∩ L(P_j) = ∅` or finite-length regex exceeding `minLength`/`length`).
/// Returns `(helper_decls, closer_tactic_line)`.
fn find_string_pattern_clash(
    var: &str,
    bounds: &[(DataRange, String)],
    patterns: &PatternRegistry,
) -> Option<(String, String)> {
    let (pats, min_lens, max_lens) = collect_string_pattern_and_length_bounds(bounds, patterns);

    // 1. Disjoint regex intersection `P_i ∩ P_j = ∅`.
    for a in 0..pats.len() {
        for b in (a + 1)..pats.len() {
            let (i, ref hi) = pats[a];
            let (j, ref hj) = pats[b];
            if i == j {
                continue;
            }
            let dfa_i = patterns.dfa(i)?;
            let dfa_j = patterns.dfa(j)?;
            if let Some(reachable) = compute_disjoint_product_invariant(dfa_i, dfa_j) {
                let mut helper = String::new();
                let _ = writeln!(helper, "  private def prod_inv_{i}_{j} (q1 q2 : Nat) : Bool :=");
                let _ = writeln!(helper, "    match q1, q2 with");
                for &(r1, r2) in &reachable {
                    let _ = writeln!(helper, "    | {r1}, {r2} => true");
                }
                let _ = writeln!(helper, "    | _, _ => false");
                let _ = writeln!(
                    helper,
                    "  private theorem prod_step_{i}_{j} (q1 q2 : Nat) (c : Char) (h : prod_inv_{i}_{j} q1 q2 = true) : prod_inv_{i}_{j} (dfa_{i}_step q1 c) (dfa_{j}_step q2 c) = true := by"
                );
                let _ = writeln!(helper, "    unfold prod_inv_{i}_{j} at h");
                let _ = writeln!(helper, "    split at h");
                for &(r1, r2) in &reachable {
                    if dfa_i.transitions[r1].is_empty() && dfa_j.transitions[r2].is_empty() {
                        let _ = writeln!(
                            helper,
                            "    · simp only [dfa_{i}_step, dfa_{j}_step]; decide"
                        );
                    } else {
                        let _ = writeln!(
                            helper,
                            "    · simp only [dfa_{i}_step, dfa_{j}_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)"
                        );
                    }
                }
                let _ = writeln!(helper, "    · cases h");
                let _ = writeln!(
                    helper,
                    "  private theorem prod_run_{i}_{j} : ∀ (cs : List Char) (q1 q2 : Nat), prod_inv_{i}_{j} q1 q2 = true → prod_inv_{i}_{j} (dfa_{i}_run q1 cs) (dfa_{j}_run q2 cs) = true"
                );
                let _ = writeln!(helper, "    | [], _, _, h => h");
                let _ = writeln!(
                    helper,
                    "    | c :: cs, q1, q2, h => prod_run_{i}_{j} cs _ _ (prod_step_{i}_{j} q1 q2 c h)"
                );
                let _ = writeln!(
                    helper,
                    "  private theorem prod_disjoint_{i}_{j} (q1 q2 : Nat) (h : prod_inv_{i}_{j} q1 q2 = true) (ha1 : dfa_{i}_accept q1 = true) (ha2 : dfa_{j}_accept q2 = true) : False := by"
                );
                let _ = writeln!(helper, "    unfold prod_inv_{i}_{j} at h");
                let _ = writeln!(helper, "    split at h");
                for _ in &reachable {
                    let _ = writeln!(
                        helper,
                        "    · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)"
                    );
                }
                let _ = writeln!(helper, "    · cases h");

                let closer = format!(
                    "exact prod_disjoint_{i}_{j} _ _ (prod_run_{i}_{j} ({var}).toList {} {} rfl) ({hi}) ({hj})",
                    dfa_i.start, dfa_j.start
                );
                return Some((helper, closer));
            }
        }
    }

    // 2. Bounded-length regex vs `minLength` / `length`.
    if let Some((min_len, h_min)) = min_lens.iter().max_by_key(|(n, _)| *n) {
        for (i, hi) in &pats {
            let i = *i;
            let dfa_i = patterns.dfa(i)?;
            if let Some(max_rem) = compute_dfa_max_rem(dfa_i)
                && max_rem[dfa_i.start] < (*min_len as i64)
            {
                let start_rem = max_rem[dfa_i.start];
                let n_states = dfa_i.num_states;
                let mut helper = String::new();
                let _ = writeln!(helper, "  private def dfa_{i}_max_rem (q : Nat) : Int :=");
                let _ = writeln!(helper, "    match q with");
                for (q, &m) in max_rem.iter().enumerate() {
                    if m >= 0 {
                        let _ = writeln!(helper, "    | {q} => {m}");
                    }
                }
                let _ = writeln!(helper, "    | _ => -1");
                let _ = writeln!(
                    helper,
                    "  private theorem dfa_{i}_len_bound : ∀ (cs : List Char) (q : Nat), dfa_{i}_accept (dfa_{i}_run q cs) = true → (cs.length : Int) ≤ dfa_{i}_max_rem q"
                );
                let _ = writeln!(helper, "    | [], q, ha => by");
                let _ = writeln!(helper, "      unfold dfa_{i}_run dfa_{i}_accept at ha");
                let _ = writeln!(helper, "      split at ha");
                for &acc in &dfa_i.accept {
                    if acc {
                        let _ = writeln!(helper, "      · decide");
                    }
                }
                let _ = writeln!(helper, "      · cases ha");
                let _ = writeln!(helper, "    | c :: cs, q, ha => by");
                let _ = writeln!(
                    helper,
                    "      have ih := dfa_{i}_len_bound cs (dfa_{i}_step q c) ha"
                );
                let _ = writeln!(helper, "      have hstep : dfa_{i}_max_rem (dfa_{i}_step q c) + 1 ≤ dfa_{i}_max_rem q ∨ dfa_{i}_max_rem (dfa_{i}_step q c) < 0 := by");
                let _ = writeln!(helper, "        match q with");
                for q in 0..n_states {
                    if dfa_i.transitions[q].is_empty() {
                        let _ = writeln!(
                            helper,
                            "        | {q} => simp only [dfa_{i}_step, dfa_{i}_max_rem]; omega"
                        );
                    } else {
                        let _ = writeln!(
                            helper,
                            "        | {q} => simp only [dfa_{i}_step]; (repeat (split <;> try (simp only [dfa_{i}_max_rem]; omega))); try (simp only [dfa_{i}_max_rem]; omega)"
                        );
                    }
                }
                let _ = writeln!(
                    helper,
                    "        | _ + {n_states} => right; simp [dfa_{i}_step, dfa_{i}_max_rem]"
                );
                let _ = writeln!(helper, "      simp only [List.length_cons]; omega");

                let closer = format!(
                    "have h_len : (({var}).toList.length : Int) ≤ ({start_rem} : Int) := dfa_{i}_len_bound ({var}).toList {} ({hi}); have h_eq : ({var}).toList.length = ({var}).length := String.length_toList; have _ := {h_min}; omega",
                    dfa_i.start
                );
                return Some((helper, closer));
            }
        }
    }

    // 3. Cyclic single or multi-pattern regex + bounded `maxLength` / `length`
    //    (with optional `minLength`) via exact step-by-step DP induction.
    if let Some(&(max_len, ref h_max)) = max_lens.iter().min_by_key(|(n, _)| *n)
        && max_len <= MAX_PATTERN_LEN_DP
    {
        let (min_len, h_min_opt) = min_lens
            .iter()
            .max_by_key(|(n, _)| *n)
            .map(|(n, h)| (*n, Some(h.as_str())))
            .unwrap_or((0, None));
        if min_len <= max_len {
            // 3a. Single cyclic pattern + `[min_len, max_len]`.
            for &(i, ref hi) in &pats {
                let dfa_i = patterns.dfa(i)?;
                if let Some((helper, closer)) = build_single_cyclic_len_dp_proof(
                    var, i, hi, dfa_i, min_len, max_len, h_min_opt, h_max,
                ) {
                    return Some((helper, closer));
                }
            }
            // 3b. Paired cyclic patterns `P_i ∩ P_j` + `[min_len, max_len]`.
            for a in 0..pats.len() {
                for b in (a + 1)..pats.len() {
                    let (i, ref hi) = pats[a];
                    let (j, ref hj) = pats[b];
                    if i == j {
                        continue;
                    }
                    let dfa_i = patterns.dfa(i)?;
                    let dfa_j = patterns.dfa(j)?;
                    if let Some((helper, closer)) = build_pair_cyclic_len_dp_proof(
                        var, i, hi, dfa_i, j, hj, dfa_j, min_len, max_len, h_min_opt, h_max,
                    ) {
                        return Some((helper, closer));
                    }
                }
            }
        }
    }
    None
}

/// Exact DP over a single (possibly cyclic) DFA for lengths `0..=max_len`.
/// Emits a zero-`sorry`, zero-axiom Lean 4 proof whenever no length in `[min_len, max_len]`
/// reaches an accepting state from `dfa.start`.
#[allow(clippy::too_many_arguments)]
fn build_single_cyclic_len_dp_proof(
    var: &str,
    i: usize,
    hi: &str,
    dfa: &CompiledPatternDfa,
    min_len: usize,
    max_len: usize,
    h_min_opt: Option<&str>,
    h_max: &str,
) -> Option<(String, String)> {
    let n = dfa.num_states;
    let mut adj: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    for (q, edges) in dfa.transitions.iter().enumerate() {
        for &(_, _, nxt) in edges {
            adj[q].insert(nxt);
        }
        // Sink transition for uncovered characters.
        adj[q].insert(dfa.sink);
    }
    let mut dp = vec![vec![false; n]; max_len + 1];
    dp[0][..n].copy_from_slice(&dfa.accept[..n]);
    for r in 1..=max_len {
        for (q, nexts) in adj.iter().enumerate() {
            dp[r][q] = nexts.iter().any(|&nxt| dp[r - 1][nxt]);
        }
    }
    if (min_len..=max_len).any(|l| dp[l][dfa.start]) {
        return None;
    }

    // Forward-reachability table `fwd[d][q]` = state `q` is reachable from `start` in `d` steps.
    let mut fwd = vec![vec![false; n]; max_len + 1];
    fwd[0][dfa.start] = true;
    for d in 0..max_len {
        for (q, nexts) in adj.iter().enumerate() {
            if fwd[d][q] {
                for &nxt in nexts {
                    fwd[d + 1][nxt] = true;
                }
            }
        }
    }
    let mut helper = String::new();
    let tag = format!("s{i}_{min_len}_{max_len}");
    let _ = writeln!(helper, "  private def dp_{tag} (q r : Nat) : Bool :=");
    let _ = writeln!(helper, "    match q, r with");
    for (r, row) in dp.iter().enumerate() {
        for (q, &ok) in row.iter().enumerate() {
            if ok {
                let _ = writeln!(helper, "    | {q}, {r} => true");
            }
        }
    }
    let _ = writeln!(helper, "    | _, _ => false");
    let _ = writeln!(
        helper,
        "  private theorem dp_{tag}_step (q r : Nat) (c : Char) (hr : r < {max_len}) (h : dp_{tag} (dfa_{i}_step q c) r = true) : dp_{tag} q (r + 1) = true := by"
    );
    let _ = writeln!(helper, "    match q with");
    for q in 0..n {
        let mut live_rs: Vec<usize> = (0..max_len).filter(|&r| !dp[r + 1][q]).collect();
        if live_rs.is_empty() {
            // Every r < max_len has dp[r+1][q] == true!
            let _ = writeln!(
                helper,
                "    | {q} => have hfin : ∀ k : Fin {max_len}, dp_{tag} {q} (k.val + 1) = true := by decide"
            );
            let _ = writeln!(helper, "      exact hfin ⟨r, hr⟩");
        } else {
            let _ = writeln!(helper, "    | {q} =>");
            let _ = writeln!(helper, "      match r, hr, h with");
            for r in 0..max_len {
                if dp[r + 1][q] {
                    let _ = writeln!(helper, "      | {r}, _, _ => rfl");
                } else if dfa.transitions[q].is_empty() {
                    let _ = writeln!(
                        helper,
                        "      | {r}, _, h => simp only [dfa_{i}_step] at h; exact absurd h (by decide)"
                    );
                } else {
                    let _ = writeln!(
                        helper,
                        "      | {r}, _, h => simp only [dfa_{i}_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))"
                    );
                }
            }
            live_rs.clear();
            let _ = writeln!(helper, "      | _ + {max_len}, hr, _ => omega");
        }
    }
    // Only emit if sink state 0 is non-accepting (guaranteed by compiler: dfa.sink == 0 and !dp[r][0]).
    if dp.iter().any(|row| row[0]) {
        return None;
    }
    let _ = writeln!(
        helper,
        "    | _ + {n} => simp only [dfa_{i}_step] at h; match r, hr, h with"
    );
    for r in 0..max_len {
        let _ = writeln!(helper, "      | {r}, _, h => exact absurd h (by decide)");
    }
    let _ = writeln!(helper, "      | _ + {max_len}, hr, _ => omega");

    let _ = writeln!(
        helper,
        "  private theorem dp_{tag}_run : ∀ (cs : List Char) (q : Nat), cs.length ≤ {max_len} → dfa_{i}_accept (dfa_{i}_run q cs) = true → dp_{tag} q cs.length = true"
    );
    let _ = writeln!(helper, "    | [], q, _, ha => by");
    let _ = writeln!(helper, "      unfold dfa_{i}_run dfa_{i}_accept at ha");
    let _ = writeln!(helper, "      split at ha");
    for &acc in &dfa.accept {
        if acc {
            let _ = writeln!(helper, "      · rfl");
        }
    }
    let _ = writeln!(helper, "      · cases ha");
    let _ = writeln!(helper, "    | c :: cs, q, hle, ha => by");
    let _ = writeln!(
        helper,
        "      have ih := dp_{tag}_run cs (dfa_{i}_step q c) (by simp only [List.length_cons] at hle; omega) ha"
    );
    let _ = writeln!(
        helper,
        "      exact dp_{tag}_step q cs.length c (by simp only [List.length_cons] at hle; omega) ih"
    );
    let _ = writeln!(
        helper,
        "  private theorem dp_{tag}_unsat : ∀ k : Fin {}, ({min_len} : Nat) ≤ k.val → dp_{tag} {} k.val = false := by decide",
        max_len + 1,
        dfa.start
    );

    let min_use = h_min_opt
        .map(|hm| format!("have h_min_len := {hm}; "))
        .unwrap_or_default();
    let closer = format!(
        "have h_eq : ({var}).toList.length = ({var}).length := String.length_toList; have h_max_len := {h_max}; {min_use}have h_can := dp_{tag}_run ({var}).toList {} (by omega) ({hi}); have h_no := dp_{tag}_unsat ⟨({var}).toList.length, by omega⟩ (by dsimp; omega); exact absurd h_can (by rw [h_no]; decide)",
        dfa.start
    );
    Some((helper, closer))
}

/// Exact DP over a pair of (possibly cyclic) DFAs `P_i ∩ P_j` for lengths `0..=max_len`.
/// Emits a zero-`sorry`, zero-axiom Lean 4 proof whenever no length in `[min_len, max_len]`
/// reaches a jointly accepting product state from `(dfa_i.start, dfa_j.start)`.
#[allow(clippy::too_many_arguments)]
fn build_pair_cyclic_len_dp_proof(
    var: &str,
    i: usize,
    hi: &str,
    dfa_i: &CompiledPatternDfa,
    j: usize,
    hj: &str,
    dfa_j: &CompiledPatternDfa,
    min_len: usize,
    max_len: usize,
    h_min_opt: Option<&str>,
    h_max: &str,
) -> Option<(String, String)> {
    // 1. Enumerate reachable product states (up to `MAX_PATTERN_PRODUCT_STATES`).
    let mut states: Vec<(usize, usize)> = Vec::new();
    let mut state_id: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut adj: Vec<BTreeSet<usize>> = Vec::new();
    let init = (dfa_i.start, dfa_j.start);
    state_id.insert(init, 0);
    states.push(init);
    adj.push(BTreeSet::new());

    let mut cursor = 0usize;
    while cursor < states.len() {
        let (q1, q2) = states[cursor];
        let mut bounds = vec![0u32, 0x11_0000];
        for &(lo, hi_c, _) in &dfa_i.transitions[q1] {
            bounds.push(lo);
            bounds.push(hi_c.saturating_add(1));
        }
        for &(lo, hi_c, _) in &dfa_j.transitions[q2] {
            bounds.push(lo);
            bounds.push(hi_c.saturating_add(1));
        }
        bounds.sort_unstable();
        bounds.dedup();
        let mut nexts = BTreeSet::new();
        for win in bounds.windows(2) {
            if win[0] >= win[1] {
                continue;
            }
            let nxt = (dfa_i.step(q1, win[0]), dfa_j.step(q2, win[0]));
            let nid = if let Some(&id) = state_id.get(&nxt) {
                id
            } else {
                if states.len() >= MAX_PATTERN_PRODUCT_STATES {
                    return None;
                }
                let id = states.len();
                state_id.insert(nxt, id);
                states.push(nxt);
                adj.push(BTreeSet::new());
                id
            };
            nexts.insert(nid);
        }
        adj[cursor] = nexts;
        cursor += 1;
    }

    // 2. DP over reachable product states: `dp[r][idx]` = can reach joint accept in `r` steps.
    let n = states.len();
    let mut dp = vec![vec![false; n]; max_len + 1];
    for (idx, &(q1, q2)) in states.iter().enumerate() {
        dp[0][idx] = dfa_i.accept[q1] && dfa_j.accept[q2];
    }
    for r in 1..=max_len {
        for (idx, nexts) in adj.iter().enumerate() {
            dp[r][idx] = nexts.iter().any(|&nid| dp[r - 1][nid]);
        }
    }
    if (min_len..=max_len).any(|l| dp[l][0]) {
        return None;
    }

    // 3. Emit pure Lean 4 reachable-product invariant + length DP induction!
    let tag = format!("p{i}_{j}_{min_len}_{max_len}");
    let mut helper = String::new();
    let _ = writeln!(helper, "  private def dp_{tag}_reach (q1 q2 : Nat) : Bool :=");
    let _ = writeln!(helper, "    match q1, q2 with");
    for &(q1, q2) in &states {
        let _ = writeln!(helper, "    | {q1}, {q2} => true");
    }
    let _ = writeln!(helper, "    | _, _ => false");

    let _ = writeln!(helper, "  private def dp_{tag}_ok (q1 q2 r : Nat) : Bool :=");
    let _ = writeln!(helper, "    match q1, q2, r with");
    for (r, row) in dp.iter().enumerate() {
        for (idx, &(q1, q2)) in states.iter().enumerate() {
            if row[idx] {
                let _ = writeln!(helper, "    | {q1}, {q2}, {r} => true");
            }
        }
    }
    let _ = writeln!(helper, "    | _, _, _ => false");

    let _ = writeln!(
        helper,
        "  private theorem dp_{tag}_rstep (q1 q2 : Nat) (c : Char) (h : dp_{tag}_reach q1 q2 = true) : dp_{tag}_reach (dfa_{i}_step q1 c) (dfa_{j}_step q2 c) = true := by"
    );
    let _ = writeln!(helper, "    unfold dp_{tag}_reach at h");
    let _ = writeln!(helper, "    split at h");
    for &(q1, q2) in &states {
        if dfa_i.transitions[q1].is_empty() && dfa_j.transitions[q2].is_empty() {
            let _ = writeln!(
                helper,
                "    · simp only [dfa_{i}_step, dfa_{j}_step]; decide"
            );
        } else {
            let _ = writeln!(
                helper,
                "    · simp only [dfa_{i}_step, dfa_{j}_step]; (repeat (split <;> try (first | decide | rfl | omega))); try (first | decide | rfl | omega)"
            );
        }
    }
    let _ = writeln!(helper, "    · cases h");

    let _ = writeln!(
        helper,
        "  private theorem dp_{tag}_step (q1 q2 r : Nat) (c : Char) (hreach : dp_{tag}_reach q1 q2 = true) (hr : r < {max_len}) (h : dp_{tag}_ok (dfa_{i}_step q1 c) (dfa_{j}_step q2 c) r = true) : dp_{tag}_ok q1 q2 (r + 1) = true := by"
    );
    let _ = writeln!(helper, "    unfold dp_{tag}_reach at hreach");
    let _ = writeln!(helper, "    split at hreach");
    for (idx, &(q1, q2)) in states.iter().enumerate() {
        let _ = writeln!(helper, "    · match r, hr, h with");
        for r in 0..max_len {
            if dp[r + 1][idx] {
                let _ = writeln!(helper, "      | {r}, _, _ => rfl");
            } else if dfa_i.transitions[q1].is_empty() && dfa_j.transitions[q2].is_empty() {
                let _ = writeln!(
                    helper,
                    "      | {r}, _, h => simp only [dfa_{i}_step, dfa_{j}_step] at h; exact absurd h (by decide)"
                );
            } else {
                let _ = writeln!(
                    helper,
                    "      | {r}, _, h => simp only [dfa_{i}_step, dfa_{j}_step] at h; (repeat (split at h <;> try (exact absurd h (by decide)))); try (exact absurd h (by decide))"
                );
            }
        }
        let _ = writeln!(helper, "      | _ + {max_len}, hr, _ => omega");
    }
    let _ = writeln!(helper, "    · cases hreach");

    let _ = writeln!(
        helper,
        "  private theorem dp_{tag}_run : ∀ (cs : List Char) (q1 q2 : Nat), dp_{tag}_reach q1 q2 = true → cs.length ≤ {max_len} → dfa_{i}_accept (dfa_{i}_run q1 cs) = true → dfa_{j}_accept (dfa_{j}_run q2 cs) = true → dp_{tag}_ok q1 q2 cs.length = true"
    );
    let _ = writeln!(helper, "    | [], q1, q2, hreach, _, ha1, ha2 => by");
    let _ = writeln!(helper, "      unfold dp_{tag}_reach at hreach");
    let _ = writeln!(helper, "      split at hreach");
    for (idx, _) in states.iter().enumerate() {
        if dp[0][idx] {
            let _ = writeln!(helper, "      · rfl");
        } else {
            let _ = writeln!(
                helper,
                "      · first | exact absurd ha1 (by decide) | exact absurd ha2 (by decide)"
            );
        }
    }
    let _ = writeln!(helper, "      · cases hreach");
    let _ = writeln!(helper, "    | c :: cs, q1, q2, hreach, hle, ha1, ha2 => by");
    let _ = writeln!(
        helper,
        "      have ih := dp_{tag}_run cs (dfa_{i}_step q1 c) (dfa_{j}_step q2 c) (dp_{tag}_rstep q1 q2 c hreach) (by simp only [List.length_cons] at hle; omega) ha1 ha2"
    );
    let _ = writeln!(
        helper,
        "      exact dp_{tag}_step q1 q2 cs.length c hreach (by simp only [List.length_cons] at hle; omega) ih"
    );
    let _ = writeln!(
        helper,
        "  private theorem dp_{tag}_unsat : ∀ k : Fin {}, ({min_len} : Nat) ≤ k.val → dp_{tag}_ok {} {} k.val = false := by decide",
        max_len + 1,
        dfa_i.start,
        dfa_j.start
    );

    let min_use = h_min_opt
        .map(|hm| format!("have h_min_len := {hm}; "))
        .unwrap_or_default();
    let closer = format!(
        "have h_eq : ({var}).toList.length = ({var}).length := String.length_toList; have h_max_len := {h_max}; {min_use}have h_can := dp_{tag}_run ({var}).toList {} {} rfl (by omega) ({hi}) ({hj}); have h_no := dp_{tag}_unsat ⟨({var}).toList.length, by omega⟩ (by dsimp; omega); exact absurd h_can (by rw [h_no]; decide)",
        dfa_i.start, dfa_j.start
    );
    Some((helper, closer))
}

/// Check if a conjunction of mixed/unzoned `xsd:dateTime` bounds is unsat across
/// BOTH `has_tz = true` (zoned) and `has_tz = false` (unzoned) interpretations
/// under W3C XSD 1.1 Part 2 §3.3.7.4 (`±14h` uncertainty).
fn datetime_partial_ranges_unsat(ranges: &[DataRange]) -> bool {
    let check_branch = |v_has_tz: bool| -> bool {
        let mut lo: Option<(i128, bool)> = None; // (val, inclusive)
        let mut hi: Option<(i128, bool)> = None;
        let mut impossible = false;

        fn tighten_lo(cur: &mut Option<(i128, bool)>, val: i128, inc: bool) {
            *cur = match *cur {
                None => Some((val, inc)),
                Some((cval, cinc)) => {
                    if val > cval {
                        Some((val, inc))
                    } else if val == cval {
                        Some((val, cinc && inc))
                    } else {
                        Some((cval, cinc))
                    }
                }
            };
        }

        fn tighten_hi(cur: &mut Option<(i128, bool)>, val: i128, inc: bool) {
            *cur = match *cur {
                None => Some((val, inc)),
                Some((cval, cinc)) => {
                    if val < cval {
                        Some((val, inc))
                    } else if val == cval {
                        Some((val, cinc && inc))
                    } else {
                        Some((cval, cinc))
                    }
                }
            };
        }

        fn collect(
            dr: &DataRange,
            v_has_tz: bool,
            lo: &mut Option<(i128, bool)>,
            hi: &mut Option<(i128, bool)>,
            impossible: &mut bool,
        ) {
            match dr {
                DataRange::Datatype(Datatype::DateTimeStamp) if !v_has_tz => {
                    *impossible = true;
                }
                DataRange::Restriction { base, facets }
                    if matches!(base, Datatype::DateTime | Datatype::DateTimeStamp) =>
                {
                    if *base == Datatype::DateTimeStamp && !v_has_tz {
                        *impossible = true;
                    }
                    for (facet, lit) in facets {
                        if let Some((b, tz_b)) = parse_datetime_partial_literal(lit) {
                            if v_has_tz == tz_b {
                                match facet {
                                    Facet::MinInclusive => tighten_lo(lo, b, true),
                                    Facet::MinExclusive => tighten_lo(lo, b, false),
                                    Facet::MaxInclusive => tighten_hi(hi, b, true),
                                    Facet::MaxExclusive => tighten_hi(hi, b, false),
                                    _ => {}
                                }
                            } else {
                                match facet {
                                    Facet::MinInclusive | Facet::MinExclusive => {
                                        tighten_lo(lo, b + XSD_TZ_UNCERTAINTY_NANOS, false);
                                    }
                                    Facet::MaxInclusive | Facet::MaxExclusive => {
                                        tighten_hi(hi, b - XSD_TZ_UNCERTAINTY_NANOS, false);
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                DataRange::Intersection(ds) => {
                    for d in ds {
                        collect(d, v_has_tz, lo, hi, impossible);
                    }
                }
                _ => {}
            }
        }

        for dr in ranges {
            collect(dr, v_has_tz, &mut lo, &mut hi, &mut impossible);
        }
        if impossible {
            return true;
        }
        if let (Some((a, a_inc)), Some((b, b_inc))) = (lo, hi) {
            let eff_a = if a_inc { a } else { a.saturating_add(1) };
            let eff_b = if b_inc { b } else { b.saturating_sub(1) };
            return eff_a > eff_b;
        }
        false
    };
    check_branch(true) && check_branch(false)
}

/// Check if a conjunction of `xsd:hexBinary` or `xsd:base64Binary` length facets
/// is unsat over `Nat` (discharged natively by Lean 4 `omega`).
fn binary_length_ranges_unsat(ranges: &[DataRange], sort: DataSort) -> bool {
    let mut lo: usize = 0;
    let mut hi: Option<usize> = None;

    fn collect(dr: &DataRange, sort: DataSort, lo: &mut usize, hi: &mut Option<usize>) {
        match dr {
            DataRange::Restriction { base, facets } if datatype_sort(base) == Some(sort) => {
                for (facet, lit) in facets {
                    if let Some(n) = parse_length_facet_literal(lit) {
                        match facet {
                            Facet::MinLength => *lo = (*lo).max(n),
                            Facet::MaxLength => *hi = Some(hi.map_or(n, |cur| cur.min(n))),
                            Facet::Length => {
                                *lo = (*lo).max(n);
                                *hi = Some(hi.map_or(n, |cur| cur.min(n)));
                            }
                            _ => {}
                        }
                    }
                }
            }
            DataRange::Intersection(ds) => {
                for d in ds {
                    collect(d, sort, lo, hi);
                }
            }
            _ => {}
        }
    }

    for dr in ranges {
        collect(dr, sort, &mut lo, &mut hi);
    }
    hi.is_some_and(|b| lo > b)
}

/// Check if a conjunction of `xsd:string` length facets (`minLength`/`maxLength`/`length`)
/// is unsat over `Nat` (discharged natively by Lean 4 `omega`).
fn string_length_ranges_unsat(ranges: &[DataRange]) -> bool {
    let mut lo: usize = 0;
    let mut hi: Option<usize> = None;

    fn collect(dr: &DataRange, lo: &mut usize, hi: &mut Option<usize>) {
        match dr {
            DataRange::Restriction { base, facets } if *base == Datatype::String => {
                for (facet, lit) in facets {
                    if let Some(n) = parse_length_facet_literal(lit) {
                        match facet {
                            Facet::MinLength => *lo = (*lo).max(n),
                            Facet::MaxLength => *hi = Some(hi.map_or(n, |cur| cur.min(n))),
                            Facet::Length => {
                                *lo = (*lo).max(n);
                                *hi = Some(hi.map_or(n, |cur| cur.min(n)));
                            }
                            _ => {}
                        }
                    }
                }
            }
            DataRange::Intersection(ds) => {
                for d in ds {
                    collect(d, lo, hi);
                }
            }
            _ => {}
        }
    }

    for dr in ranges {
        collect(dr, &mut lo, &mut hi);
    }
    hi.is_some_and(|b| lo > b)
}

fn render_role_app(interner: &Interner, role: Role, x: &str, y: &str) -> String {
    match role {
        Role::Atomic(r) => format!("({} {x} {y})", r_ident(interner, r)),
        Role::Inverse(r) => format!("({} {y} {x})", r_ident(interner, r)),
        Role::Top => "True".to_owned(),
    }
}

/// Fail-closed Lean 4 proposition renderer for exact source-level replay.
fn render_concept_exact(
    interner: &Interner,
    data_sorts: &DataSortMap,
    patterns: &PatternRegistry,
    concept: &Concept,
    x: &str,
    depth: usize,
) -> Option<String> {
    let y = format!("y{depth}");
    let z = format!("z{depth}");
    let v = format!("v{depth}");
    match concept {
        Concept::Top => Some("True".to_owned()),
        Concept::Bottom => Some("False".to_owned()),
        Concept::Named(c) => Some(format!("({} {x})", c_ident(interner, *c))),
        Concept::Nominal(i) => Some(format!("({x} = {})", ind_ident(interner, *i))),
        Concept::Not(inner) => Some(format!(
            "(¬ {})",
            render_concept_exact(interner, data_sorts, patterns, inner, x, depth + 1)?
        )),
        Concept::And(parts) => {
            if parts.is_empty() {
                Some("True".to_owned())
            } else if parts.len() == 1 {
                render_concept_exact(interner, data_sorts, patterns, &parts[0], x, depth + 1)
            } else {
                let mut rendered = Vec::with_capacity(parts.len());
                for p in parts {
                    rendered.push(render_concept_exact(
                        interner,
                        data_sorts,
                        patterns,
                        p,
                        x,
                        depth + 1,
                    )?);
                }
                Some(format!("({})", rendered.join(" ∧ ")))
            }
        }
        Concept::Or(parts) => {
            if parts.is_empty() {
                Some("False".to_owned())
            } else if parts.len() == 1 {
                render_concept_exact(interner, data_sorts, patterns, &parts[0], x, depth + 1)
            } else {
                let mut rendered = Vec::with_capacity(parts.len());
                for p in parts {
                    rendered.push(render_concept_exact(
                        interner,
                        data_sorts,
                        patterns,
                        p,
                        x,
                        depth + 1,
                    )?);
                }
                Some(format!("({})", rendered.join(" ∨ ")))
            }
        }
        Concept::Exists(r, filler) | Concept::AtLeast(1, r, filler) => Some(format!(
            "(∃ {y} : Dom, {} ∧ {})",
            render_role_app(interner, *r, x, &y),
            render_concept_exact(interner, data_sorts, patterns, filler, &y, depth + 1)?
        )),
        Concept::AtLeast(0, _, _) => Some("True".to_owned()),
        Concept::AtLeast(k, r, filler) if *k >= 2 && *k <= MAX_PAIRWISE_CARDINALITY => {
            let k = *k as usize;
            let vars: Vec<String> = (0..k).map(|i| format!("y{depth}_{i}")).collect();
            let mut conj = Vec::with_capacity(2 * k + k * (k - 1) / 2);
            for yi in &vars {
                conj.push(render_role_app(interner, *r, x, yi));
                conj.push(render_concept_exact(
                    interner,
                    data_sorts,
                    patterns,
                    filler,
                    yi,
                    depth + 1,
                )?);
            }
            for i in 0..k {
                for j in (i + 1)..k {
                    conj.push(format!("({} ≠ {})", vars[i], vars[j]));
                }
            }
            Some(format!("(∃ {} : Dom, {})", vars.join(" "), conj.join(" ∧ ")))
        }
        Concept::AtLeast(k, r, filler) if *k > MAX_PAIRWISE_CARDINALITY => {
            let ws = format!("ws{depth}");
            Some(format!(
                "(∃ {ws} : List Dom, {ws}.length = {k} ∧ {ws}.Nodup ∧ (∀ {y} ∈ {ws}, {} ∧ {}))",
                render_role_app(interner, *r, x, &y),
                render_concept_exact(interner, data_sorts, patterns, filler, &y, depth + 1)?
            ))
        }
        Concept::Forall(r, filler) => Some(format!(
            "(∀ {y} : Dom, {} → {})",
            render_role_app(interner, *r, x, &y),
            render_concept_exact(interner, data_sorts, patterns, filler, &y, depth + 1)?
        )),
        Concept::HasSelf(r) => Some(render_role_app(interner, *r, x, x)),
        Concept::AtMost(0, r, filler) => Some(format!(
            "(∀ {y} : Dom, {} → ¬ {})",
            render_role_app(interner, *r, x, &y),
            render_concept_exact(interner, data_sorts, patterns, filler, &y, depth + 1)?
        )),
        Concept::AtMost(1, r, filler) => Some(format!(
            "(∀ {y} {z} : Dom, {} → {} → {} → {} → {y} = {z})",
            render_role_app(interner, *r, x, &y),
            render_concept_exact(interner, data_sorts, patterns, filler, &y, depth + 1)?,
            render_role_app(interner, *r, x, &z),
            render_concept_exact(interner, data_sorts, patterns, filler, &z, depth + 1)?,
        )),
        Concept::AtMost(k, r, filler) if *k >= 2 && *k <= MAX_PAIRWISE_CARDINALITY => {
            let n = (*k as usize) + 1;
            let vars: Vec<String> = (0..n).map(|i| format!("y{depth}_{i}")).collect();
            let mut prems = Vec::with_capacity(2 * n);
            for yi in &vars {
                prems.push(render_role_app(interner, *r, x, yi));
                prems.push(render_concept_exact(
                    interner,
                    data_sorts,
                    patterns,
                    filler,
                    yi,
                    depth + 1,
                )?);
            }
            let mut eqs = Vec::with_capacity(n * (n - 1) / 2);
            for i in 0..n {
                for j in (i + 1)..n {
                    eqs.push(format!("({} = {})", vars[i], vars[j]));
                }
            }
            Some(format!(
                "(∀ {} : Dom, {} → ({}))",
                vars.join(" "),
                prems.join(" → "),
                eqs.join(" ∨ ")
            ))
        }
        Concept::AtMost(k, r, filler) if *k > MAX_PAIRWISE_CARDINALITY => {
            let ws = format!("ws{depth}");
            Some(format!(
                "(∀ {ws} : List Dom, {ws}.Nodup → (∀ {y} ∈ {ws}, {} ∧ {}) → {ws}.length ≤ {k})",
                render_role_app(interner, *r, x, &y),
                render_concept_exact(interner, data_sorts, patterns, filler, &y, depth + 1)?
            ))
        }
        Concept::DataSomeValuesFrom(dp, dr) | Concept::DataMinCardinality(1, dp, dr) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "(∃ {v} : {}, ({} {x} {v}) ∧ {})",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_datarange_prop(dr, &v, sort, patterns)?
            ))
        }
        Concept::DataAllValuesFrom(dp, dr) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "(∀ {v} : {}, ({} {x} {v}) → {})",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_datarange_prop(dr, &v, sort, patterns)?
            ))
        }
        Concept::DataHasValue(dp, lit) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            let val = parse_literal_for_sort(lit, sort)?;
            Some(format!(
                "({} {x} {})",
                dp_ident(interner, *dp),
                val.render()
            ))
        }
        Concept::DataMaxCardinality(0, dp, dr) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "(∀ {v} : {}, ({} {x} {v}) → ¬ {})",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_datarange_prop(dr, &v, sort, patterns)?
            ))
        }
        Concept::DataMaxCardinality(1, dp, dr) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "(∀ {v} {z} : {}, ({} {x} {v}) → {} → ({} {x} {z}) → {} → {v} = {z})",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_datarange_prop(dr, &v, sort, patterns)?,
                dp_ident(interner, *dp),
                render_datarange_prop(dr, &z, sort, patterns)?,
            ))
        }
        _ => None,
    }
}

fn render_axiom_exact(
    interner: &Interner,
    data_sorts: &DataSortMap,
    patterns: &PatternRegistry,
    axiom: &Axiom,
) -> Option<String> {
    match axiom {
        Axiom::SubClassOf(c, d) => Some(format!(
            "∀ x : Dom, {} → {}",
            render_concept_exact(interner, data_sorts, patterns, c, "x", 0)?,
            render_concept_exact(interner, data_sorts, patterns, d, "x", 0)?
        )),
        Axiom::EquivalentClasses(cs) if cs.len() >= 2 => {
            let mut clauses = Vec::new();
            for pair in cs.windows(2) {
                clauses.push(format!(
                    "(∀ x : Dom, {} ↔ {})",
                    render_concept_exact(interner, data_sorts, patterns, &pair[0], "x", 0)?,
                    render_concept_exact(interner, data_sorts, patterns, &pair[1], "x", 0)?
                ));
            }
            if clauses.len() == 1 {
                Some(clauses.remove(0))
            } else {
                Some(clauses.join(" ∧ "))
            }
        }
        Axiom::DisjointClasses(cs) if cs.len() >= 2 => {
            let mut clauses = Vec::new();
            for i in 0..cs.len() {
                for j in (i + 1)..cs.len() {
                    clauses.push(format!(
                        "(∀ x : Dom, {} → {} → False)",
                        render_concept_exact(interner, data_sorts, patterns, &cs[i], "x", 0)?,
                        render_concept_exact(interner, data_sorts, patterns, &cs[j], "x", 0)?
                    ));
                }
            }
            if clauses.len() == 1 {
                Some(clauses.remove(0))
            } else {
                Some(clauses.join(" ∧ "))
            }
        }
        Axiom::ClassAssertion(c, a) => {
            render_concept_exact(interner, data_sorts, patterns, c, &ind_ident(interner, *a), 0)
        }
        Axiom::ObjectPropertyAssertion(r, a, b) => Some(render_role_app(
            interner,
            *r,
            &ind_ident(interner, *a),
            &ind_ident(interner, *b),
        )),
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => Some(format!(
            "¬ {}",
            render_role_app(
                interner,
                *r,
                &ind_ident(interner, *a),
                &ind_ident(interner, *b)
            )
        )),
        Axiom::SameIndividual(inds) if inds.len() >= 2 => {
            let clauses: Vec<String> = inds
                .windows(2)
                .map(|w| format!("({} = {})", ind_ident(interner, w[0]), ind_ident(interner, w[1])))
                .collect();
            if clauses.len() == 1 {
                Some(clauses[0].clone())
            } else {
                Some(clauses.join(" ∧ "))
            }
        }
        Axiom::DifferentIndividuals(inds) if inds.len() >= 2 => {
            let mut clauses = Vec::new();
            for i in 0..inds.len() {
                for j in (i + 1)..inds.len() {
                    clauses.push(format!(
                        "({} ≠ {})",
                        ind_ident(interner, inds[i]),
                        ind_ident(interner, inds[j])
                    ));
                }
            }
            if clauses.len() == 1 {
                Some(clauses.remove(0))
            } else {
                Some(clauses.join(" ∧ "))
            }
        }
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s) => Some(format!(
            "∀ x y : Dom, {} → {}",
            render_role_app(interner, *r, "x", "y"),
            render_role_app(interner, *s, "x", "y")
        )),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), s) if !rs.is_empty() => {
            let vars: Vec<String> = (0..=rs.len()).map(|i| format!("x{i}")).collect();
            let mut prems = Vec::with_capacity(rs.len());
            for (i, &r) in rs.iter().enumerate() {
                prems.push(render_role_app(interner, r, &vars[i], &vars[i + 1]));
            }
            let head = render_role_app(interner, *s, &vars[0], vars.last()?);
            Some(format!(
                "∀ {} : Dom, {} → {head}",
                vars.join(" "),
                prems.join(" → ")
            ))
        }
        Axiom::EquivalentObjectProperties(rs) if rs.len() >= 2 => {
            let clauses: Vec<String> = rs
                .windows(2)
                .map(|w| {
                    format!(
                        "(∀ x y : Dom, {} ↔ {})",
                        render_role_app(interner, w[0], "x", "y"),
                        render_role_app(interner, w[1], "x", "y")
                    )
                })
                .collect();
            if clauses.len() == 1 {
                Some(clauses[0].clone())
            } else {
                Some(clauses.join(" ∧ "))
            }
        }
        Axiom::DisjointObjectProperties(rs) if rs.len() >= 2 => {
            let mut clauses = Vec::new();
            for i in 0..rs.len() {
                for j in (i + 1)..rs.len() {
                    clauses.push(format!(
                        "(∀ x y : Dom, {} → {} → False)",
                        render_role_app(interner, rs[i], "x", "y"),
                        render_role_app(interner, rs[j], "x", "y")
                    ));
                }
            }
            if clauses.len() == 1 {
                Some(clauses.remove(0))
            } else {
                Some(clauses.join(" ∧ "))
            }
        }
        Axiom::InverseObjectProperties(r1, r2) => Some(format!(
            "∀ x y : Dom, {} ↔ {}",
            render_role_app(interner, *r1, "x", "y"),
            render_role_app(interner, *r2, "y", "x")
        )),
        Axiom::ObjectPropertyDomain(r, c) => Some(format!(
            "∀ x y : Dom, {} → {}",
            render_role_app(interner, *r, "x", "y"),
            render_concept_exact(interner, data_sorts, patterns, c, "x", 0)?
        )),
        Axiom::ObjectPropertyRange(r, c) => Some(format!(
            "∀ x y : Dom, {} → {}",
            render_role_app(interner, *r, "x", "y"),
            render_concept_exact(interner, data_sorts, patterns, c, "y", 0)?
        )),
        Axiom::FunctionalObjectProperty(r) => Some(format!(
            "∀ x y z : Dom, {} → {} → y = z",
            render_role_app(interner, *r, "x", "y"),
            render_role_app(interner, *r, "x", "z")
        )),
        Axiom::InverseFunctionalObjectProperty(r) => Some(format!(
            "∀ x y z : Dom, {} → {} → x = y",
            render_role_app(interner, *r, "x", "z"),
            render_role_app(interner, *r, "y", "z")
        )),
        Axiom::ReflexiveObjectProperty(r) => Some(format!(
            "∀ x : Dom, {}",
            render_role_app(interner, *r, "x", "x")
        )),
        Axiom::IrreflexiveObjectProperty(r) => Some(format!(
            "∀ x : Dom, {} → False",
            render_role_app(interner, *r, "x", "x")
        )),
        Axiom::SymmetricObjectProperty(r) => Some(format!(
            "∀ x y : Dom, {} → {}",
            render_role_app(interner, *r, "x", "y"),
            render_role_app(interner, *r, "y", "x")
        )),
        Axiom::AsymmetricObjectProperty(r) => Some(format!(
            "∀ x y : Dom, {} → {} → False",
            render_role_app(interner, *r, "x", "y"),
            render_role_app(interner, *r, "y", "x")
        )),
        Axiom::TransitiveObjectProperty(r) => Some(format!(
            "∀ x y z : Dom, {} → {} → {}",
            render_role_app(interner, *r, "x", "y"),
            render_role_app(interner, *r, "y", "z"),
            render_role_app(interner, *r, "x", "z")
        )),
        Axiom::DataPropertyAssertion(dp, a, lit) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            let val = parse_literal_for_sort(lit, sort)?;
            Some(format!(
                "({} {} {})",
                dp_ident(interner, *dp),
                ind_ident(interner, *a),
                val.render()
            ))
        }
        Axiom::NegativeDataPropertyAssertion(dp, a, lit) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            let val = parse_literal_for_sort(lit, sort)?;
            Some(format!(
                "¬ ({} {} {})",
                dp_ident(interner, *dp),
                ind_ident(interner, *a),
                val.render()
            ))
        }
        Axiom::DataPropertyDomain(dp, c) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "∀ (x : Dom) (v : {}), ({} x v) → {}",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_concept_exact(interner, data_sorts, patterns, c, "x", 0)?
            ))
        }
        Axiom::DataPropertyRange(dp, dr) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "∀ (x : Dom) (v : {}), ({} x v) → {}",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_datarange_prop(dr, "v", sort, patterns)?
            ))
        }
        Axiom::FunctionalDataProperty(dp) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "∀ (x : Dom) (v1 v2 : {}), ({} x v1) → ({} x v2) → v1 = v2",
                sort.lean_type(),
                dp_ident(interner, *dp),
                dp_ident(interner, *dp)
            ))
        }
        Axiom::SubDataPropertyOf(dp1, dp2) => {
            let sort = data_sorts.get(dp1).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "∀ (x : Dom) (v : {}), ({} x v) → ({} x v)",
                sort.lean_type(),
                dp_ident(interner, *dp1),
                dp_ident(interner, *dp2)
            ))
        }
        _ => None,
    }
}

/// Extract a projection accessor into a right-associated Lean conjunction of length `total` at `idx`.
fn conj_proj(base: &str, idx: usize, total: usize) -> String {
    if total <= 1 {
        return base.to_owned();
    }
    let mut expr = base.to_owned();
    for _ in 0..idx {
        expr = format!("{expr}.2");
    }
    if idx + 1 < total {
        expr = format!("{expr}.1");
    }
    expr
}

/// Wrap `proof_expr` in right-associated `Or.inl`/`Or.inr` constructors for index `idx` of `total`.
fn disj_inj(proof_expr: &str, idx: usize, total: usize) -> String {
    if total <= 1 {
        return proof_expr.to_owned();
    }
    let mut expr = if idx + 1 < total {
        format!("Or.inl ({proof_expr})")
    } else {
        proof_expr.to_owned()
    };
    for _ in 0..idx {
        expr = format!("Or.inr ({expr})");
    }
    expr
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum DataVal {
    IntLit(i128),
    DateTimePartialLit(i128, bool),
    RatLit(RatVal),
    BoolLit(bool),
    StringLit(String),
    BytesLit(Vec<u8>),
    Var(String),
}

impl DataVal {
    fn is_lit(&self) -> bool {
        !matches!(self, Self::Var(_))
    }

    fn render(&self) -> String {
        match self {
            Self::IntLit(n) => render_int_lit(*n),
            Self::DateTimePartialLit(n, tz) => render_datetime_partial_lit(*n, *tz),
            Self::RatLit(r) => r.render(),
            Self::BoolLit(b) => render_bool_lit(*b),
            Self::StringLit(s) => render_string_lit(s).expect("validated on parse"),
            Self::BytesLit(bs) => render_bytes_lit(bs),
            Self::Var(v) => v.clone(),
        }
    }
}

#[derive(Clone, Debug)]
enum BranchStep {
    Line(String),
    CaseSplit {
        header: String,
        branches: Vec<Vec<BranchStep>>,
    },
}

fn render_steps(steps: &[BranchStep], indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    for step in steps {
        match step {
            BranchStep::Line(line) => {
                let _ = writeln!(out, "{pad}{line}");
            }
            BranchStep::CaseSplit { header, branches } => {
                let _ = writeln!(out, "{pad}{header}");
                for br in branches {
                    let _ = writeln!(out, "{pad}·");
                    render_steps(br, indent + 2, out);
                }
            }
        }
    }
}

/// Normalized representation of an axiom parameter available during proof replay.
#[derive(Clone, Debug)]
enum ReplayAxiom {
    SubClass {
        lhs: Concept,
        rhs: Concept,
        expr: String,
    },
    Disjoint {
        a: Concept,
        b: Concept,
        expr: String,
    },
    SubRole {
        sub: Role,
        sup: Role,
        expr: String,
    },
    RoleChain {
        chain: Vec<Role>,
        sup: Role,
        expr: String,
    },
    DisjointRoles {
        a: Role,
        b: Role,
        expr: String,
    },
    InverseRoles {
        a: Role,
        b: Role,
        expr: String,
    },
    Domain {
        role: Role,
        cls: Concept,
        expr: String,
    },
    Range {
        role: Role,
        cls: Concept,
        expr: String,
    },
    Functional {
        role: Role,
        expr: String,
    },
    InvFunctional {
        role: Role,
        expr: String,
    },
    Reflexive {
        role: Role,
        expr: String,
    },
    Irreflexive {
        role: Role,
        expr: String,
    },
    Symmetric {
        role: Role,
        expr: String,
    },
    Asymmetric {
        role: Role,
        expr: String,
    },
    Transitive {
        role: Role,
        expr: String,
    },
    NegRole {
        role: Role,
        a: String,
        b: String,
        expr: String,
    },
    DataDomain {
        dp: DataPropertyName,
        cls: Concept,
        expr: String,
    },
    DataRangeAx {
        dp: DataPropertyName,
        dr: DataRange,
        expr: String,
    },
    FunctionalData {
        dp: DataPropertyName,
        expr: String,
    },
    SubDataProp {
        sub: DataPropertyName,
        sup: DataPropertyName,
        expr: String,
    },
    NegData {
        dp: DataPropertyName,
        a: String,
        val: DataVal,
        expr: String,
    },
}

/// Canonical role key normalizing `(Role::Inverse(r), x, y)` to `(Role::Atomic(r), y, x)`.
fn canonical_role_fact(role: Role, from: &str, to: &str) -> (Role, String, String) {
    match role {
        Role::Inverse(r) => (Role::Atomic(r), to.to_owned(), from.to_owned()),
        other => (other, from.to_owned(), to.to_owned()),
    }
}

#[derive(Clone)]
struct ProofState<'a> {
    interner: &'a Interner,
    data_sorts: &'a DataSortMap,
    patterns: &'a PatternRegistry,
    helper_decls: &'a std::cell::RefCell<BTreeMap<String, String>>,
    axioms: &'a [ReplayAxiom],
    active_terms: BTreeSet<String>,
    /// `(term, concept) -> Lean hypothesis name`
    class_facts: FxMap<(String, Concept), String>,
    /// `(canonical_role, from, to) -> Lean hypothesis name`
    role_facts: BTreeMap<(Role, String, String), String>,
    /// `(u, v) -> Lean hypothesis proving u = v`
    eq_facts: BTreeMap<(String, String), String>,
    /// `(u, v) -> Lean hypothesis proving u ≠ v`
    neq_facts: BTreeMap<(String, String), String>,
    /// `(dp, from, val) -> Lean hypothesis proving D from val`
    data_facts: BTreeMap<(DataPropertyName, String, DataVal), String>,
    /// `data_var -> DataSort`
    data_var_sorts: BTreeMap<String, DataSort>,
    /// `data_var -> Vec<(DataRange, hyp)>`
    data_bounds: BTreeMap<String, Vec<(DataRange, String)>>,
    /// Data equalities `(v1, v2) -> hyp`
    data_eqs: BTreeMap<(DataVal, DataVal), String>,
    /// Track already-decomposed/branched class facts so we never loop.
    expanded_class: FxSet<(String, Concept)>,
    /// Track already-branched `(term, AtMost(k), witness_tuple)` pigeonhole splits.
    branched_at_most: BTreeSet<(String, Vec<String>)>,
    /// Track already-branched `(data_var, DataRange::OneOf)` splits.
    branched_data_one_of: BTreeSet<(String, String)>,
    next_id: usize,
    witness_count: usize,
    steps_used: usize,
}

impl<'a> ProofState<'a> {
    fn dp_sort(&self, dp: DataPropertyName) -> DataSort {
        self.data_sorts.get(&dp).copied().unwrap_or(DataSort::Int)
    }

    fn fresh_hyp(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("{prefix}_{id}")
    }

    fn fresh_witness(&mut self, prefix: &str) -> Option<String> {
        if self.witness_count >= MAX_WITNESS_NODES {
            return None;
        }
        self.witness_count += 1;
        let id = self.next_id;
        self.next_id += 1;
        Some(format!("{prefix}_{id}"))
    }

    fn add_class_fact(&mut self, term: String, concept: Concept, hyp: String) -> bool {
        self.active_terms.insert(term.clone());
        let key = (term, concept);
        if self.class_facts.contains_key(&key) {
            return false;
        }
        self.class_facts.insert(key, hyp);
        true
    }

    fn add_role_fact(&mut self, role: Role, from: String, to: String, hyp: String) -> bool {
        self.active_terms.insert(from.clone());
        self.active_terms.insert(to.clone());
        let key = canonical_role_fact(role, &from, &to);
        if self.role_facts.contains_key(&key) {
            return false;
        }
        self.role_facts.insert(key, hyp);
        true
    }

    fn get_role_fact(&self, role: Role, from: &str, to: &str) -> Option<&String> {
        let key = canonical_role_fact(role, from, to);
        self.role_facts.get(&key)
    }

    fn add_eq_fact(&mut self, u: String, v: String, hyp: String) -> bool {
        self.active_terms.insert(u.clone());
        self.active_terms.insert(v.clone());
        if u == v || self.eq_facts.contains_key(&(u.clone(), v.clone())) {
            return false;
        }
        self.eq_facts.insert((u.clone(), v.clone()), hyp.clone());
        self.eq_facts.insert((v, u), format!("({hyp}).symm"));
        true
    }

    fn add_neq_fact(&mut self, u: String, v: String, hyp: String) {
        self.active_terms.insert(u.clone());
        self.active_terms.insert(v.clone());
        self.neq_facts
            .entry((u.clone(), v.clone()))
            .or_insert_with(|| hyp.clone());
        self.neq_facts
            .entry((v, u))
            .or_insert_with(|| format!("Ne.symm ({hyp})"));
    }

    fn add_data_fact(
        &mut self,
        dp: DataPropertyName,
        from: String,
        val: DataVal,
        hyp: String,
    ) -> bool {
        self.active_terms.insert(from.clone());
        if let DataVal::Var(ref v) = val {
            self.data_var_sorts.insert(v.clone(), self.dp_sort(dp));
        }
        let key = (dp, from, val);
        if self.data_facts.contains_key(&key) {
            return false;
        }
        self.data_facts.insert(key, hyp);
        true
    }

    fn add_data_bound(&mut self, var: String, dr: DataRange, hyp: String) -> bool {
        let entry = self.data_bounds.entry(var).or_default();
        if entry.iter().any(|(existing, _)| existing == &dr) {
            return false;
        }
        entry.push((dr, hyp));
        true
    }

    /// Try to synthesize a direct Lean 4 proof term for `concept` at `term`
    /// from already-derived facts (used for LHS matching of `SubClassOf`).
    fn prove_concept(&self, term: &str, concept: &Concept) -> Option<String> {
        if let Some(h) = self.class_facts.get(&(term.to_owned(), concept.clone())) {
            return Some(h.clone());
        }
        match concept {
            Concept::Top | Concept::AtLeast(0, _, _) => Some("True.intro".to_owned()),
            Concept::Nominal(a) => {
                let target = ind_ident(self.interner, *a);
                if term == target {
                    Some("rfl".to_owned())
                } else {
                    self.eq_facts.get(&(term.to_owned(), target)).cloned()
                }
            }
            Concept::And(parts) => {
                if parts.is_empty() {
                    return Some("True.intro".to_owned());
                }
                let mut subproofs = Vec::with_capacity(parts.len());
                for p in parts {
                    subproofs.push(self.prove_concept(term, p)?);
                }
                if subproofs.len() == 1 {
                    Some(subproofs.remove(0))
                } else {
                    // Right-associated `And.intro`.
                    let mut acc = subproofs.pop().unwrap();
                    while let Some(prev) = subproofs.pop() {
                        acc = format!("And.intro ({prev}) ({acc})");
                    }
                    Some(acc)
                }
            }
            Concept::Or(parts) => {
                for (idx, p) in parts.iter().enumerate() {
                    if let Some(sp) = self.prove_concept(term, p) {
                        return Some(disj_inj(&sp, idx, parts.len()));
                    }
                }
                None
            }
            Concept::Exists(r, filler) | Concept::AtLeast(1, r, filler) => {
                for ((cr, u, v), r_hyp) in &self.role_facts {
                    let matched_to = match *r {
                        Role::Atomic(rn) if *cr == Role::Atomic(rn) && u == term => Some(v.as_str()),
                        Role::Inverse(rn) if *cr == Role::Atomic(rn) && v == term => {
                            Some(u.as_str())
                        }
                        _ => None,
                    };
                    if let Some(y) = matched_to
                        && let Some(f_proof) = self.prove_concept(y, filler)
                    {
                        return Some(format!("⟨{y}, {r_hyp}, {f_proof}⟩"));
                    }
                }
                None
            }
            Concept::AtLeast(k, r, filler) if *k >= 2 && *k <= MAX_PAIRWISE_CARDINALITY => {
                let k = *k as usize;
                let mut cands: Vec<(String, String, String)> = Vec::new();
                for ((cr, u, v), r_hyp) in &self.role_facts {
                    let matched_to = match *r {
                        Role::Atomic(rn) if *cr == Role::Atomic(rn) && u == term => Some(v.as_str()),
                        Role::Inverse(rn) if *cr == Role::Atomic(rn) && v == term => {
                            Some(u.as_str())
                        }
                        _ => None,
                    };
                    if let Some(y) = matched_to
                        && !cands.iter().any(|(w, _, _)| w == y)
                        && let Some(f_proof) = self.prove_concept(y, filler)
                    {
                        cands.push((y.to_owned(), r_hyp.clone(), f_proof));
                    }
                }
                if cands.len() < k {
                    return None;
                }
                let mut picked: Vec<usize> = Vec::with_capacity(k);
                fn find_distinct_clique(
                    cands: &[(String, String, String)],
                    neq_facts: &BTreeMap<(String, String), String>,
                    start: usize,
                    k: usize,
                    picked: &mut Vec<usize>,
                ) -> bool {
                    if picked.len() == k {
                        return true;
                    }
                    for idx in start..cands.len() {
                        if picked
                            .iter()
                            .all(|&p| neq_facts.contains_key(&(cands[p].0.clone(), cands[idx].0.clone())))
                        {
                            picked.push(idx);
                            if find_distinct_clique(cands, neq_facts, idx + 1, k, picked) {
                                return true;
                            }
                            picked.pop();
                        }
                    }
                    false
                }
                if !find_distinct_clique(&cands, &self.neq_facts, 0, k, &mut picked) {
                    return None;
                }
                let mut parts: Vec<String> = Vec::new();
                for &idx in &picked {
                    parts.push(cands[idx].0.clone());
                }
                for &idx in &picked {
                    parts.push(format!("({})", cands[idx].1));
                    parts.push(format!("({})", cands[idx].2));
                }
                for a in 0..k {
                    for b in (a + 1)..k {
                        let hne = &self.neq_facts
                            [&(cands[picked[a]].0.clone(), cands[picked[b]].0.clone())];
                        parts.push(format!("({hne})"));
                    }
                }
                Some(format!("⟨{}⟩", parts.join(", ")))
            }
            Concept::HasSelf(r) => self.get_role_fact(*r, term, term).cloned(),
            Concept::DataHasValue(dp, lit) => {
                let sort = self.dp_sort(*dp);
                let val = parse_literal_for_sort(lit, sort)?;
                self.data_facts.get(&(*dp, term.to_owned(), val)).cloned()
            }
            Concept::DataSomeValuesFrom(dp, dr) | Concept::DataMinCardinality(1, dp, dr) => {
                let sort = self.dp_sort(*dp);
                for ((d_prop, from, val), d_hyp) in &self.data_facts {
                    if *d_prop != *dp || from != term {
                        continue;
                    }
                    match val {
                        DataVal::Var(v) => {
                            if let Some(bounds) = self.data_bounds.get(v)
                                && let Some((_, b_hyp)) = bounds.iter().find(|(b, _)| b == dr)
                            {
                                return Some(format!("⟨{v}, {d_hyp}, {b_hyp}⟩"));
                            }
                        }
                        lit if eval_datarange(dr, lit, sort, self.patterns) == Some(true) => {
                            let tactic = if sort.is_int_backed() {
                                "by omega"
                            } else {
                                "by decide"
                            };
                            return Some(format!("⟨{}, {d_hyp}, {tactic}⟩", lit.render()));
                        }
                        _ => {}
                    }
                }
                None
            }
            _ => None,
        }
    }

    /// Check if the current branch already contains an immediately closable clash.
    fn find_clash(&self) -> Option<String> {
        // 1. Direct False / Bottom.
        for ((_, c), h) in &self.class_facts {
            if matches!(c, Concept::Bottom) {
                return Some(format!("exact {h}"));
            }
        }
        // 2. Complementary concepts `P` and `¬ P`.
        for ((t, c), h_neg) in &self.class_facts {
            if let Concept::Not(inner) = c
                && let Some(h_pos) = self.prove_concept(t, inner)
            {
                return Some(format!("exact ({h_neg}) ({h_pos})"));
            }
        }
        // 3. DisjointClasses.
        for ax in self.axioms {
            if let ReplayAxiom::Disjoint { a, b, expr } = ax {
                for t in &self.active_terms {
                    if let (Some(ha), Some(hb)) = (self.prove_concept(t, a), self.prove_concept(t, b))
                    {
                        return Some(format!("exact ({expr}) {t} ({ha}) ({hb})"));
                    }
                }
            }
        }
        // 4. Role clashes: DisjointRoles, Irreflexive, Asymmetric, NegRole, NegData.
        for ax in self.axioms {
            match ax {
                ReplayAxiom::DisjointRoles { a, b, expr } => {
                    for ((cr, u, v), ha) in &self.role_facts {
                        let matched = match *a {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) => Some((u.as_str(), v.as_str())),
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) => Some((v.as_str(), u.as_str())),
                            _ => None,
                        };
                        if let Some((x, y)) = matched
                            && let Some(hb) = self.get_role_fact(*b, x, y)
                        {
                            return Some(format!("exact ({expr}) {x} {y} ({ha}) ({hb})"));
                        }
                    }
                }
                ReplayAxiom::Irreflexive { role, expr } => {
                    for t in &self.active_terms {
                        if let Some(h) = self.get_role_fact(*role, t, t) {
                            return Some(format!("exact ({expr}) {t} ({h})"));
                        }
                    }
                }
                ReplayAxiom::Asymmetric { role, expr } => {
                    for ((cr, u, v), h1) in &self.role_facts {
                        if let Some(rn) = role.name()
                            && *cr == Role::Atomic(rn)
                            && let Some(h2) = self.get_role_fact(Role::Atomic(rn), v, u)
                        {
                            return Some(format!("exact ({expr}) {u} {v} ({h1}) ({h2})"));
                        }
                    }
                }
                ReplayAxiom::NegRole { role, a, b, expr } => {
                    if let Some(h) = self.get_role_fact(*role, a, b) {
                        return Some(format!("exact ({expr}) ({h})"));
                    }
                }
                ReplayAxiom::NegData { dp, a, val, expr } => {
                    if let Some(h) = self.data_facts.get(&(*dp, a.clone(), val.clone())) {
                        return Some(format!("exact ({expr}) ({h})"));
                    }
                }
                _ => {}
            }
        }
        // 5. Equality vs Inequality clash (`u = v` and `u ≠ v`, or `u ≠ u`).
        for ((u, v), hneq) in &self.neq_facts {
            if u == v {
                return Some(format!("exact ({hneq}) rfl"));
            }
            if let Some(heq) = self.eq_facts.get(&(u.clone(), v.clone())) {
                return Some(format!("exact ({hneq}) ({heq})"));
            }
        }
        // 5b. Arbitrary-k (`k > MAX_PAIRWISE_CARDINALITY`) `List.Nodup` cardinality clashes.
        // Case A: `AtLeast(m, r1, f1)` vs `AtMost(k, r2, f2)` with `m > k` (supports direct match
        // plus one-hop `SubRole` / `SubClass` lifting).
        for ((t1, c1), h_ge) in &self.class_facts {
            let Concept::AtLeast(m, r1, f1) = c1 else {
                continue;
            };
            if *m <= MAX_PAIRWISE_CARDINALITY {
                continue;
            }
            for ((t2, c2), h_le) in &self.class_facts {
                if t1 != t2 {
                    continue;
                }
                let Concept::AtMost(k, r2, f2) = c2 else {
                    continue;
                };
                if *m <= *k {
                    continue;
                }
                // Check role lifting `r1 ⊑ r2`.
                let role_lift = if r1 == r2 {
                    Some("(hmem y hy).1".to_owned())
                } else if *r2 == Role::Top {
                    Some("True.intro".to_owned())
                } else {
                    self.axioms.iter().find_map(|ax| match ax {
                        ReplayAxiom::SubRole { sub, sup, expr } if sub == r1 && sup == r2 => {
                            Some(format!("({expr}) {t1} y (hmem y hy).1"))
                        }
                        _ => None,
                    })
                };
                let Some(r_lift) = role_lift else {
                    continue;
                };
                // Check filler lifting `f1 ⊑ f2`.
                let filler_lift = if f1 == f2 {
                    Some("(hmem y hy).2".to_owned())
                } else if matches!(f2.as_ref(), Concept::Top) {
                    Some("True.intro".to_owned())
                } else {
                    self.axioms.iter().find_map(|ax| match ax {
                        ReplayAxiom::SubClass { lhs, rhs, expr }
                            if lhs == f1.as_ref() && rhs == f2.as_ref() =>
                        {
                            Some(format!("({expr}) y (hmem y hy).2"))
                        }
                        _ => None,
                    })
                };
                let Some(c_lift) = filler_lift else {
                    continue;
                };

                if *k > MAX_PAIRWISE_CARDINALITY {
                    let lift_arg = if r_lift == "(hmem y hy).1" && c_lift == "(hmem y hy).2" {
                        "hmem".to_owned()
                    } else {
                        format!("(fun y hy => ⟨{r_lift}, {c_lift}⟩)")
                    };
                    return Some(format!(
                        "rcases {h_ge} with ⟨ws, hlen, hnd, hmem⟩; have hle := {h_le} ws hnd {lift_arg}; omega"
                    ));
                }
                if *k == 0 {
                    let r0 = r_lift.replace("(hmem y hy)", "h0").replace(" y ", " (ws[0]'(by omega)) ");
                    let c0 = c_lift.replace("(hmem y hy)", "h0").replace(" y ", " (ws[0]'(by omega)) ");
                    return Some(format!(
                        "rcases {h_ge} with ⟨ws, hlen, _, hmem⟩; have h0 := hmem (ws[0]'(by omega)) (List.getElem_mem (by omega)); exact ({h_le}) (ws[0]'(by omega)) ({r0}) ({c0})"
                    ));
                }
                if *k == 1 {
                    let r0 = r_lift.replace("(hmem y hy)", "h0").replace(" y ", " (ws[0]'(by omega)) ");
                    let c0 = c_lift.replace("(hmem y hy)", "h0").replace(" y ", " (ws[0]'(by omega)) ");
                    let r1s = r_lift.replace("(hmem y hy)", "h1").replace(" y ", " (ws[1]'(by omega)) ");
                    let c1s = c_lift.replace("(hmem y hy)", "h1").replace(" y ", " (ws[1]'(by omega)) ");
                    return Some(format!(
                        "rcases {h_ge} with ⟨ws, hlen, hnd, hmem⟩; have h0 := hmem (ws[0]'(by omega)) (List.getElem_mem (by omega)); have h1 := hmem (ws[1]'(by omega)) (List.getElem_mem (by omega)); have hne := (List.pairwise_iff_getElem.mp hnd) 0 1 (by omega) (by omega) (by omega); exact hne (({h_le}) (ws[0]'(by omega)) (ws[1]'(by omega)) ({r0}) ({c0}) ({r1s}) ({c1s}))"
                    ));
                }
            }
        }
        // Case B: `AtMost(k, r, filler)` (`k > MAX_PAIRWISE_CARDINALITY`) with `k + 1`
        // explicit pairwise-distinct witnesses `w_0, ..., w_k`.
        for ((t, c), h_le) in &self.class_facts {
            let Concept::AtMost(k, r, filler) = c else {
                continue;
            };
            if *k <= MAX_PAIRWISE_CARDINALITY {
                continue;
            }
            let need = (*k as usize) + 1;
            let mut witnesses: Vec<(String, String, String)> = Vec::new();
            for ((cr, u, v), r_hyp) in &self.role_facts {
                let target = match *r {
                    Role::Atomic(rn) if *cr == Role::Atomic(rn) && u == t => Some(v),
                    Role::Inverse(rn) if *cr == Role::Atomic(rn) && v == t => Some(u),
                    _ => None,
                };
                if let Some(y) = target
                    && !witnesses.iter().any(|(w, _, _)| w == y)
                    && let Some(f_proof) = self.prove_concept(y, filler)
                {
                    witnesses.push((y.clone(), r_hyp.clone(), f_proof));
                }
            }
            if witnesses.len() < need {
                continue;
            }
            fn find_neq_clique(
                witnesses: &[(String, String, String)],
                neqs: &BTreeMap<(String, String), String>,
                start: usize,
                need: usize,
                picked: &mut Vec<usize>,
            ) -> bool {
                if picked.len() == need {
                    return true;
                }
                if witnesses.len() - start < need - picked.len() {
                    return false;
                }
                for idx in start..witnesses.len() {
                    if picked
                        .iter()
                        .all(|&p| neqs.contains_key(&(witnesses[p].0.clone(), witnesses[idx].0.clone())))
                    {
                        picked.push(idx);
                        if find_neq_clique(witnesses, neqs, idx + 1, need, picked) {
                            return true;
                        }
                        picked.pop();
                    }
                }
                false
            }
            let mut picked = Vec::with_capacity(need);
            if find_neq_clique(&witnesses, &self.neq_facts, 0, need, &mut picked) {
                let ws_terms: Vec<String> = picked.iter().map(|&i| witnesses[i].0.clone()).collect();
                let ws_lit = format!("[{}]", ws_terms.join(", "));
                // Build `List.Nodup` proof via nested `List.Pairwise.cons`.
                let mut nd_steps = Vec::with_capacity(need);
                for a in 0..need {
                    let mut cases_body = Vec::new();
                    for b in (a + 1)..need {
                        let hneq = &self.neq_facts
                            [&(ws_terms[a].clone(), ws_terms[b].clone())];
                        cases_body.push(format!("exact {hneq}"));
                    }
                    if cases_body.is_empty() {
                        nd_steps.push("List.Pairwise.cons (by simp) List.Pairwise.nil".to_owned());
                    } else {
                        let pats: Vec<&str> = (0..cases_body.len()).map(|_| "rfl").collect();
                        nd_steps.push(format!(
                            "List.Pairwise.cons (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with {}; {})",
                            pats.join(" | "),
                            cases_body.join("; ")
                        ));
                    }
                }
                let mut hnd_expr = nd_steps.pop().unwrap();
                while let Some(prefix) = nd_steps.pop() {
                    hnd_expr = format!("{prefix} ({hnd_expr})");
                }
                let mem_pats: Vec<&str> = (0..need).map(|_| "rfl").collect();
                let mem_branches: Vec<String> = picked
                    .iter()
                    .map(|&i| format!("exact ⟨{}, {}⟩", witnesses[i].1, witnesses[i].2))
                    .collect();
                return Some(format!(
                    "have hnd : ({ws_lit}).Nodup := {hnd_expr}; have hmem : ∀ y ∈ {ws_lit}, {} ∧ {} := (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with {}; {}); have hle := {h_le} {ws_lit} hnd hmem; simp only [List.length_cons, List.length_nil] at hle; omega",
                    render_role_app(self.interner, *r, t, "y"),
                    render_concept_exact(self.interner, self.data_sorts, self.patterns, filler, "y", 1)?,
                    mem_pats.join(" | "),
                    mem_branches.join("; ")
                ));
            }
        }
        // 6. Concrete datatype clashes (`Int`, `DateTime`, `Float`, `Double`, `Decimal`/`Rat`, `Bool`, `String`).
        for ((v1, v2), heq) in &self.data_eqs {
            if v1.is_lit() && v2.is_lit() && v1 != v2 {
                return match v1 {
                    DataVal::IntLit(_) => Some("omega".to_owned()),
                    DataVal::DateTimePartialLit(_, _)
                    | DataVal::RatLit(_)
                    | DataVal::BoolLit(_)
                    | DataVal::StringLit(_)
                    | DataVal::BytesLit(_) => Some(format!("exact absurd ({heq}) (by decide)")),
                    DataVal::Var(_) => unreachable!(),
                };
            }
        }
        for (var, bounds) in &self.data_bounds {
            let sort = self
                .data_var_sorts
                .get(var)
                .copied()
                .unwrap_or(DataSort::Int);
            let drs: Vec<DataRange> = bounds.iter().map(|(d, _)| d.clone()).collect();
            match sort {
                DataSort::Int | DataSort::DateTime | DataSort::Float | DataSort::Double => {
                    if ordered_int_ranges_unsat(&drs, sort, self.patterns) {
                        return Some("omega".to_owned());
                    }
                }
                DataSort::DateTimePartial => {
                    if datetime_partial_ranges_unsat(&drs) {
                        return Some(format!(
                            "cases htz : ({var}).2 <;> simp only [htz, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at * <;> first | omega | (exfalso; decide)"
                        ));
                    }
                }
                DataSort::Decimal => {
                    if let Some(closer) = find_decimal_bound_clash(bounds) {
                        return Some(closer);
                    }
                }
                DataSort::Bool => {
                    if let Some(closer) = find_bool_bound_clash(var, bounds, self.patterns) {
                        return Some(closer);
                    }
                }
                DataSort::String => {
                    if string_length_ranges_unsat(&drs) {
                        return Some("omega".to_owned());
                    }
                    if let Some((helper, closer)) =
                        find_string_pattern_clash(var, bounds, self.patterns)
                    {
                        self.helper_decls
                            .borrow_mut()
                            .insert(helper.clone(), helper);
                        return Some(closer);
                    }
                }
                DataSort::HexBinary | DataSort::Base64Binary => {
                    if binary_length_ranges_unsat(&drs, sort) {
                        return Some("omega".to_owned());
                    }
                }
            }
            // Check if `var` is equated to a concrete literal violating any bound.
            for ((v1, v2), heq) in &self.data_eqs {
                if let DataVal::Var(s) = v1
                    && s == var
                    && v2.is_lit()
                {
                    for (dr, hb) in bounds {
                        if eval_datarange(dr, v2, sort, self.patterns) == Some(false) {
                            return if sort.is_int_backed() {
                                Some("omega".to_owned())
                            } else {
                                Some(format!("rw [{heq}] at {hb}; exact absurd ({hb}) (by decide)"))
                            };
                        }
                    }
                }
            }
        }
        None
    }

    /// Drive deterministic closure + bounded branching to refute the branch.
    fn refute(&mut self, depth: usize) -> Option<Vec<BranchStep>> {
        let mut steps = Vec::new();
        loop {
            if let Some(closer) = self.find_clash() {
                steps.push(BranchStep::Line(closer));
                return Some(steps);
            }
            if self.steps_used >= MAX_PROOF_STEPS {
                return None;
            }
            if self.apply_one_deterministic_step(&mut steps)? {
                continue;
            }
            // No deterministic rule applicable — try a branching rule!
            if depth >= MAX_BRANCH_DEPTH {
                return None;
            }
            return self.apply_branching_step(depth, steps);
        }
    }

    /// Apply one deterministic tableau/FOL step. Returns `Some(true)` if progress
    /// was made, `Some(false)` if saturated deterministically, `None` on budget/unsupported.
    fn apply_one_deterministic_step(&mut self, steps: &mut Vec<BranchStep>) -> Option<bool> {
        // A. Structural decomposition of compound class facts.
        let class_snapshot: Vec<(String, Concept, String)> = self
            .class_facts
            .iter()
            .map(|((t, c), h)| (t.clone(), c.clone(), h.clone()))
            .collect();

        for (t, c, h) in &class_snapshot {
            let key = (t.clone(), c.clone());
            if self.expanded_class.contains(&key) {
                continue;
            }
            match c {
                Concept::And(parts) if parts.len() >= 2 => {
                    self.expanded_class.insert(key);
                    let names: Vec<String> = parts.iter().map(|_| self.fresh_hyp("h")).collect();
                    steps.push(BranchStep::Line(format!(
                        "rcases {h} with ⟨{}⟩",
                        names.join(", ")
                    )));
                    self.steps_used += 1;
                    for (p, hn) in parts.iter().zip(names) {
                        self.add_class_fact(t.clone(), p.clone(), hn);
                    }
                    return Some(true);
                }
                Concept::Exists(r, filler) | Concept::AtLeast(1, r, filler) => {
                    self.expanded_class.insert(key);
                    let w = self.fresh_witness("w")?;
                    let hr = self.fresh_hyp("hr");
                    let hf = self.fresh_hyp("hf");
                    steps.push(BranchStep::Line(format!(
                        "rcases {h} with ⟨{w}, {hr}, {hf}⟩"
                    )));
                    self.steps_used += 1;
                    self.add_role_fact(*r, t.clone(), w.clone(), hr);
                    self.add_class_fact(w, filler.as_ref().clone(), hf);
                    return Some(true);
                }
                Concept::AtLeast(k, r, filler) if *k >= 2 && *k <= MAX_PAIRWISE_CARDINALITY => {
                    self.expanded_class.insert(key);
                    let k = *k as usize;
                    let mut ws = Vec::with_capacity(k);
                    for _ in 0..k {
                        ws.push(self.fresh_witness("w")?);
                    }
                    let mut hrs = Vec::with_capacity(k);
                    let mut hfs = Vec::with_capacity(k);
                    for _ in 0..k {
                        hrs.push(self.fresh_hyp("hr"));
                        hfs.push(self.fresh_hyp("hf"));
                    }
                    let mut hnes = Vec::with_capacity(k * (k - 1) / 2);
                    for _ in 0..(k * (k - 1) / 2) {
                        hnes.push(self.fresh_hyp("hne"));
                    }
                    let mut binders = Vec::with_capacity(3 * k + hnes.len());
                    binders.extend(ws.iter().cloned());
                    for i in 0..k {
                        binders.push(hrs[i].clone());
                        binders.push(hfs[i].clone());
                    }
                    binders.extend(hnes.iter().cloned());
                    steps.push(BranchStep::Line(format!(
                        "rcases {h} with ⟨{}⟩",
                        binders.join(", ")
                    )));
                    self.steps_used += 1;
                    for i in 0..k {
                        self.add_role_fact(*r, t.clone(), ws[i].clone(), hrs[i].clone());
                        self.add_class_fact(ws[i].clone(), filler.as_ref().clone(), hfs[i].clone());
                    }
                    let mut idx = 0;
                    for i in 0..k {
                        for j in (i + 1)..k {
                            self.add_neq_fact(ws[i].clone(), ws[j].clone(), hnes[idx].clone());
                            idx += 1;
                        }
                    }
                    return Some(true);
                }
                Concept::HasSelf(r) => {
                    self.expanded_class.insert(key);
                    if self.add_role_fact(*r, t.clone(), t.clone(), h.clone()) {
                        return Some(true);
                    }
                }
                Concept::Nominal(a) => {
                    self.expanded_class.insert(key);
                    let target = ind_ident(self.interner, *a);
                    if self.add_eq_fact(t.clone(), target, h.clone()) {
                        return Some(true);
                    }
                }
                Concept::DataSomeValuesFrom(dp, dr) | Concept::DataMinCardinality(1, dp, dr) => {
                    self.expanded_class.insert(key);
                    let v = self.fresh_witness("dv")?;
                    let hd = self.fresh_hyp("hd");
                    let hrange = self.fresh_hyp("hdr");
                    steps.push(BranchStep::Line(format!(
                        "rcases {h} with ⟨{v}, {hd}, {hrange}⟩"
                    )));
                    self.steps_used += 1;
                    self.add_data_fact(*dp, t.clone(), DataVal::Var(v.clone()), hd);
                    self.add_data_bound(v, dr.clone(), hrange);
                    return Some(true);
                }
                Concept::DataHasValue(dp, lit) => {
                    self.expanded_class.insert(key);
                    let sort = self.dp_sort(*dp);
                    if let Some(val) = parse_literal_for_sort(lit, sort)
                        && self.add_data_fact(*dp, t.clone(), val, h.clone())
                    {
                        return Some(true);
                    }
                }
                Concept::Not(inner) => match inner.as_ref() {
                    Concept::Not(inner2) => {
                        self.expanded_class.insert(key);
                        let hp = self.fresh_hyp("h");
                        steps.push(BranchStep::Line(format!(
                            "have {hp} := Classical.byContradiction {h}"
                        )));
                        self.steps_used += 1;
                        self.add_class_fact(t.clone(), inner2.as_ref().clone(), hp);
                        return Some(true);
                    }
                    Concept::Or(parts) if parts.len() >= 2 => {
                        self.expanded_class.insert(key);
                        for (idx, p) in parts.iter().enumerate() {
                            let hn = self.fresh_hyp("h");
                            let inj = disj_inj("hc", idx, parts.len());
                            let p_prop = render_concept_exact(
                                self.interner,
                                self.data_sorts,
                                self.patterns,
                                p,
                                t,
                                0,
                            )?;
                            steps.push(BranchStep::Line(format!(
                                "have {hn} : ¬ {p_prop} := fun hc => {h} ({inj})"
                            )));
                            self.steps_used += 1;
                            self.add_class_fact(t.clone(), Concept::not(p.clone()), hn);
                        }
                        return Some(true);
                    }
                    Concept::Exists(r, filler) | Concept::AtLeast(1, r, filler) => {
                        self.expanded_class.insert(key);
                        let hall = self.fresh_hyp("hall");
                        let r_app = render_role_app(self.interner, *r, t, "y");
                        let f_prop = render_concept_exact(
                            self.interner,
                            self.data_sorts,
                            self.patterns,
                            filler,
                            "y",
                            1,
                        )?;
                        steps.push(BranchStep::Line(format!(
                            "have {hall} : ∀ y : Dom, {r_app} → ¬ {f_prop} := fun y hr hc => {h} ⟨y, hr, hc⟩"
                        )));
                        self.steps_used += 1;
                        self.add_class_fact(
                            t.clone(),
                            Concept::Forall(*r, Box::new(Concept::not(filler.as_ref().clone()))),
                            hall,
                        );
                        return Some(true);
                    }
                    Concept::Forall(r, filler) => {
                        self.expanded_class.insert(key);
                        let w = self.fresh_witness("w")?;
                        let hr = self.fresh_hyp("hr");
                        let hnf = self.fresh_hyp("hnf");
                        let r_app = render_role_app(self.interner, *r, t, "y");
                        let f_prop = render_concept_exact(
                            self.interner,
                            self.data_sorts,
                            self.patterns,
                            filler,
                            "y",
                            1,
                        )?;
                        steps.push(BranchStep::Line(format!(
                            "have ⟨{w}, {hr}, {hnf}⟩ : ∃ y : Dom, {r_app} ∧ ¬ {f_prop} := Classical.byContradiction (fun hne => {h} (fun y hry => Classical.byContradiction (fun hncy => hne ⟨y, hry, hncy⟩)))"
                        )));
                        self.steps_used += 1;
                        self.add_role_fact(*r, t.clone(), w.clone(), hr);
                        self.add_class_fact(w, Concept::not(filler.as_ref().clone()), hnf);
                        return Some(true);
                    }
                    Concept::Nominal(a) => {
                        self.expanded_class.insert(key);
                        let target = ind_ident(self.interner, *a);
                        self.add_neq_fact(t.clone(), target, h.clone());
                        return Some(true);
                    }
                    _ => {}
                },
                _ => {}
            }
        }

        // B. Universal & AtMost(0/1) instantiation against live role/data facts.
        let role_snapshot: Vec<(Role, String, String, String)> = self
            .role_facts
            .iter()
            .map(|((r, u, v), h)| (*r, u.clone(), v.clone(), h.clone()))
            .collect();
        let data_snapshot: Vec<(DataPropertyName, String, DataVal, String)> = self
            .data_facts
            .iter()
            .map(|((dp, u, v), h)| (*dp, u.clone(), v.clone(), h.clone()))
            .collect();

        for (t, c, h) in &class_snapshot {
            match c {
                Concept::Forall(r, filler) => {
                    for (cr, u, v, r_hyp) in &role_snapshot {
                        let target = match *r {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) && u == t => Some(v),
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) && v == t => Some(u),
                            _ => None,
                        };
                        if let Some(y) = target
                            && !self
                                .class_facts
                                .contains_key(&(y.clone(), filler.as_ref().clone()))
                        {
                            let hn = self.fresh_hyp("h");
                            steps.push(BranchStep::Line(format!("have {hn} := {h} {y} ({r_hyp})")));
                            self.steps_used += 1;
                            self.add_class_fact(y.clone(), filler.as_ref().clone(), hn);
                            return Some(true);
                        }
                    }
                }
                Concept::AtMost(0, r, filler) => {
                    let neg_filler = Concept::not(filler.as_ref().clone());
                    for (cr, u, v, r_hyp) in &role_snapshot {
                        let target = match *r {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) && u == t => Some(v),
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) && v == t => Some(u),
                            _ => None,
                        };
                        if let Some(y) = target
                            && !self.class_facts.contains_key(&(y.clone(), neg_filler.clone()))
                        {
                            let hn = self.fresh_hyp("h");
                            steps.push(BranchStep::Line(format!("have {hn} := {h} {y} ({r_hyp})")));
                            self.steps_used += 1;
                            self.add_class_fact(y.clone(), neg_filler, hn);
                            return Some(true);
                        }
                    }
                }
                Concept::AtMost(1, r, filler) => {
                    let mut witnesses: Vec<(String, String, String)> = Vec::new();
                    for (cr, u, v, r_hyp) in &role_snapshot {
                        let target = match *r {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) && u == t => Some(v),
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) && v == t => Some(u),
                            _ => None,
                        };
                        if let Some(y) = target
                            && let Some(f_proof) = self.prove_concept(y, filler)
                        {
                            witnesses.push((y.clone(), r_hyp.clone(), f_proof));
                        }
                    }
                    for i in 0..witnesses.len() {
                        for j in (i + 1)..witnesses.len() {
                            let (y, ry, fy) = &witnesses[i];
                            let (z, rz, fz) = &witnesses[j];
                            if y != z && !self.eq_facts.contains_key(&(y.clone(), z.clone())) {
                                let heq = self.fresh_hyp("heq");
                                steps.push(BranchStep::Line(format!(
                                    "have {heq} : {y} = {z} := {h} {y} {z} ({ry}) ({fy}) ({rz}) ({fz})"
                                )));
                                self.steps_used += 1;
                                self.add_eq_fact(y.clone(), z.clone(), heq);
                                return Some(true);
                            }
                        }
                    }
                }
                Concept::DataAllValuesFrom(dp, dr) => {
                    let sort = self.dp_sort(*dp);
                    for (d_prop, from, val, d_hyp) in &data_snapshot {
                        if d_prop != dp || from != t {
                            continue;
                        }
                        match val {
                            DataVal::Var(v) => {
                                let already = self
                                    .data_bounds
                                    .get(v)
                                    .is_some_and(|bs| bs.iter().any(|(b, _)| b == dr));
                                if !already {
                                    let hn = self.fresh_hyp("hdr");
                                    steps.push(BranchStep::Line(format!(
                                        "have {hn} := {h} {v} ({d_hyp})"
                                    )));
                                    self.steps_used += 1;
                                    self.add_data_bound(v.clone(), dr.clone(), hn);
                                    return Some(true);
                                }
                            }
                            lit if eval_datarange(dr, lit, sort, self.patterns) == Some(false) => {
                                let hn = self.fresh_hyp("hdr");
                                let hbot = self.fresh_hyp("hbot");
                                steps.push(BranchStep::Line(format!(
                                    "have {hn} := {h} {} ({d_hyp})",
                                    lit.render()
                                )));
                                let refuter = if sort.is_int_backed() {
                                    "by omega".to_owned()
                                } else {
                                    format!("absurd ({hn}) (by decide)")
                                };
                                steps.push(BranchStep::Line(format!(
                                    "have {hbot} : False := {refuter}"
                                )));
                                self.steps_used += 2;
                                self.add_class_fact(t.clone(), Concept::Bottom, hbot);
                                return Some(true);
                            }
                            _ => {}
                        }
                    }
                }
                _ => {}
            }
        }

        // C. RBox, Domain/Range, Functional/InvFunctional, Data Axioms.
        for ax in self.axioms {
            match ax {
                ReplayAxiom::SubRole { sub, sup, expr } => {
                    for (cr, u, v, r_hyp) in &role_snapshot {
                        let matched = match *sub {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) => Some((u.as_str(), v.as_str())),
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) => Some((v.as_str(), u.as_str())),
                            _ => None,
                        };
                        if let Some((x, y)) = matched
                            && self.get_role_fact(*sup, x, y).is_none()
                        {
                            let hn = self.fresh_hyp("hr");
                            steps.push(BranchStep::Line(format!(
                                "have {hn} := ({expr}) {x} {y} ({r_hyp})"
                            )));
                            self.steps_used += 1;
                            self.add_role_fact(*sup, x.to_owned(), y.to_owned(), hn);
                            return Some(true);
                        }
                    }
                }
                ReplayAxiom::InverseRoles { a, b, expr } => {
                    for (cr, u, v, r_hyp) in &role_snapshot {
                        let fwd = match *a {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) => Some((u.as_str(), v.as_str())),
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) => Some((v.as_str(), u.as_str())),
                            _ => None,
                        };
                        if let Some((x, y)) = fwd
                            && self.get_role_fact(*b, y, x).is_none()
                        {
                            let hn = self.fresh_hyp("hr");
                            steps.push(BranchStep::Line(format!(
                                "have {hn} := (({expr}) {x} {y}).mp ({r_hyp})"
                            )));
                            self.steps_used += 1;
                            self.add_role_fact(*b, y.to_owned(), x.to_owned(), hn);
                            return Some(true);
                        }
                        let rev = match *b {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) => Some((u.as_str(), v.as_str())),
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) => Some((v.as_str(), u.as_str())),
                            _ => None,
                        };
                        if let Some((y, x)) = rev
                            && self.get_role_fact(*a, x, y).is_none()
                        {
                            let hn = self.fresh_hyp("hr");
                            steps.push(BranchStep::Line(format!(
                                "have {hn} := (({expr}) {x} {y}).mpr ({r_hyp})"
                            )));
                            self.steps_used += 1;
                            self.add_role_fact(*a, x.to_owned(), y.to_owned(), hn);
                            return Some(true);
                        }
                    }
                }
                ReplayAxiom::Symmetric { role, expr } => {
                    for (cr, u, v, r_hyp) in &role_snapshot {
                        if let Some(rn) = role.name()
                            && *cr == Role::Atomic(rn)
                            && self.get_role_fact(*role, v, u).is_none()
                        {
                            let hn = self.fresh_hyp("hr");
                            steps.push(BranchStep::Line(format!(
                                "have {hn} := ({expr}) {u} {v} ({r_hyp})"
                            )));
                            self.steps_used += 1;
                            self.add_role_fact(*role, v.clone(), u.clone(), hn);
                            return Some(true);
                        }
                    }
                }
                ReplayAxiom::Transitive { role, expr } => {
                    if let Some(rn) = role.name() {
                        for (c1, x, y, h1) in &role_snapshot {
                            if *c1 != Role::Atomic(rn) {
                                continue;
                            }
                            for (c2, y2, z, h2) in &role_snapshot {
                                if *c2 == Role::Atomic(rn)
                                    && y == y2
                                    && self.get_role_fact(Role::Atomic(rn), x, z).is_none()
                                {
                                    let hn = self.fresh_hyp("hr");
                                    steps.push(BranchStep::Line(format!(
                                        "have {hn} := ({expr}) {x} {y} {z} ({h1}) ({h2})"
                                    )));
                                    self.steps_used += 1;
                                    self.add_role_fact(
                                        Role::Atomic(rn),
                                        x.clone(),
                                        z.clone(),
                                        hn,
                                    );
                                    return Some(true);
                                }
                            }
                        }
                    }
                }
                ReplayAxiom::RoleChain { chain, sup, expr } => {
                    if let Some((nodes, hyps)) = self.find_unclosed_chain(chain, *sup, &role_snapshot)
                    {
                        let hn = self.fresh_hyp("hr");
                        let node_args = nodes.join(" ");
                        let hyp_args: Vec<String> = hyps.iter().map(|h| format!("({h})")).collect();
                        steps.push(BranchStep::Line(format!(
                            "have {hn} := ({expr}) {node_args} {}",
                            hyp_args.join(" ")
                        )));
                        self.steps_used += 1;
                        self.add_role_fact(
                            *sup,
                            nodes[0].clone(),
                            nodes.last().unwrap().clone(),
                            hn,
                        );
                        return Some(true);
                    }
                }
                ReplayAxiom::Reflexive { role, expr } => {
                    let terms: Vec<String> = self.active_terms.iter().cloned().collect();
                    for t in terms {
                        if self.get_role_fact(*role, &t, &t).is_none() {
                            let hn = self.fresh_hyp("hr");
                            steps.push(BranchStep::Line(format!("have {hn} := ({expr}) {t}")));
                            self.steps_used += 1;
                            self.add_role_fact(*role, t.clone(), t, hn);
                            return Some(true);
                        }
                    }
                }
                ReplayAxiom::Domain { role, cls, expr } => {
                    for (cr, u, v, r_hyp) in &role_snapshot {
                        let matched = match *role {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) => Some((u, v)),
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) => Some((v, u)),
                            _ => None,
                        };
                        if let Some((x, y)) = matched
                            && !self.class_facts.contains_key(&(x.clone(), cls.clone()))
                        {
                            let hn = self.fresh_hyp("h");
                            steps.push(BranchStep::Line(format!(
                                "have {hn} := ({expr}) {x} {y} ({r_hyp})"
                            )));
                            self.steps_used += 1;
                            self.add_class_fact(x.clone(), cls.clone(), hn);
                            return Some(true);
                        }
                    }
                }
                ReplayAxiom::Range { role, cls, expr } => {
                    for (cr, u, v, r_hyp) in &role_snapshot {
                        let matched = match *role {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) => Some((u, v)),
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) => Some((v, u)),
                            _ => None,
                        };
                        if let Some((x, y)) = matched
                            && !self.class_facts.contains_key(&(y.clone(), cls.clone()))
                        {
                            let hn = self.fresh_hyp("h");
                            steps.push(BranchStep::Line(format!(
                                "have {hn} := ({expr}) {x} {y} ({r_hyp})"
                            )));
                            self.steps_used += 1;
                            self.add_class_fact(y.clone(), cls.clone(), hn);
                            return Some(true);
                        }
                    }
                }
                ReplayAxiom::Functional { role, expr } => {
                    let directed: Vec<(&str, &str, &str)> = role_snapshot
                        .iter()
                        .filter_map(|(cr, u, v, h)| match *role {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) => {
                                Some((u.as_str(), v.as_str(), h.as_str()))
                            }
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) => {
                                Some((v.as_str(), u.as_str(), h.as_str()))
                            }
                            _ => None,
                        })
                        .collect();
                    for i in 0..directed.len() {
                        for j in (i + 1)..directed.len() {
                            let (x1, y1, h1) = directed[i];
                            let (x2, y2, h2) = directed[j];
                            if x1 == x2
                                && y1 != y2
                                && !self.eq_facts.contains_key(&(y1.to_owned(), y2.to_owned()))
                            {
                                let heq = self.fresh_hyp("heq");
                                steps.push(BranchStep::Line(format!(
                                    "have {heq} : {y1} = {y2} := ({expr}) {x1} {y1} {y2} ({h1}) ({h2})"
                                )));
                                self.steps_used += 1;
                                self.add_eq_fact(y1.to_owned(), y2.to_owned(), heq);
                                return Some(true);
                            }
                        }
                    }
                }
                ReplayAxiom::InvFunctional { role, expr } => {
                    let directed: Vec<(&str, &str, &str)> = role_snapshot
                        .iter()
                        .filter_map(|(cr, u, v, h)| match *role {
                            Role::Atomic(rn) if *cr == Role::Atomic(rn) => {
                                Some((u.as_str(), v.as_str(), h.as_str()))
                            }
                            Role::Inverse(rn) if *cr == Role::Atomic(rn) => {
                                Some((v.as_str(), u.as_str(), h.as_str()))
                            }
                            _ => None,
                        })
                        .collect();
                    for i in 0..directed.len() {
                        for j in (i + 1)..directed.len() {
                            let (x1, z1, h1) = directed[i];
                            let (x2, z2, h2) = directed[j];
                            if z1 == z2
                                && x1 != x2
                                && !self.eq_facts.contains_key(&(x1.to_owned(), x2.to_owned()))
                            {
                                let heq = self.fresh_hyp("heq");
                                steps.push(BranchStep::Line(format!(
                                    "have {heq} : {x1} = {x2} := ({expr}) {x1} {x2} {z1} ({h1}) ({h2})"
                                )));
                                self.steps_used += 1;
                                self.add_eq_fact(x1.to_owned(), x2.to_owned(), heq);
                                return Some(true);
                            }
                        }
                    }
                }
                ReplayAxiom::DataDomain { dp, cls, expr } => {
                    for (d_prop, from, val, d_hyp) in &data_snapshot {
                        if d_prop == dp && !self.class_facts.contains_key(&(from.clone(), cls.clone()))
                        {
                            let hn = self.fresh_hyp("h");
                            steps.push(BranchStep::Line(format!(
                                "have {hn} := ({expr}) {from} {} ({d_hyp})",
                                val.render()
                            )));
                            self.steps_used += 1;
                            self.add_class_fact(from.clone(), cls.clone(), hn);
                            return Some(true);
                        }
                    }
                }
                ReplayAxiom::DataRangeAx { dp, dr, expr } => {
                    let sort = self.dp_sort(*dp);
                    for (d_prop, from, val, d_hyp) in &data_snapshot {
                        if d_prop != dp {
                            continue;
                        }
                        match val {
                            DataVal::Var(v) => {
                                let already = self
                                    .data_bounds
                                    .get(v)
                                    .is_some_and(|bs| bs.iter().any(|(b, _)| b == dr));
                                if !already {
                                    let hn = self.fresh_hyp("hdr");
                                    steps.push(BranchStep::Line(format!(
                                        "have {hn} := ({expr}) {from} {v} ({d_hyp})"
                                    )));
                                    self.steps_used += 1;
                                    self.add_data_bound(v.clone(), dr.clone(), hn);
                                    return Some(true);
                                }
                            }
                            lit if eval_datarange(dr, lit, sort, self.patterns) == Some(false) => {
                                let hn = self.fresh_hyp("hdr");
                                let hbot = self.fresh_hyp("hbot");
                                steps.push(BranchStep::Line(format!(
                                    "have {hn} := ({expr}) {from} {} ({d_hyp})",
                                    lit.render()
                                )));
                                let refuter = if sort.is_int_backed() {
                                    "by omega".to_owned()
                                } else {
                                    format!("absurd ({hn}) (by decide)")
                                };
                                steps.push(BranchStep::Line(format!(
                                    "have {hbot} : False := {refuter}"
                                )));
                                self.steps_used += 2;
                                self.add_class_fact(from.clone(), Concept::Bottom, hbot);
                                return Some(true);
                            }
                            _ => {}
                        }
                    }
                }
                ReplayAxiom::FunctionalData { dp, expr } => {
                    for i in 0..data_snapshot.len() {
                        for j in (i + 1)..data_snapshot.len() {
                            let (dp1, f1, v1, h1) = &data_snapshot[i];
                            let (dp2, f2, v2, h2) = &data_snapshot[j];
                            if dp1 == dp
                                && dp2 == dp
                                && f1 == f2
                                && v1 != v2
                                && !self.data_eqs.contains_key(&(v1.clone(), v2.clone()))
                            {
                                let heq = self.fresh_hyp("hdeq");
                                steps.push(BranchStep::Line(format!(
                                    "have {heq} : {} = {} := ({expr}) {f1} {} {} ({h1}) ({h2})",
                                    v1.render(),
                                    v2.render(),
                                    v1.render(),
                                    v2.render()
                                )));
                                self.steps_used += 1;
                                self.data_eqs.insert((v1.clone(), v2.clone()), heq.clone());
                                self.data_eqs
                                    .insert((v2.clone(), v1.clone()), format!("({heq}).symm"));
                                return Some(true);
                            }
                        }
                    }
                }
                ReplayAxiom::SubDataProp { sub, sup, expr } => {
                    for (d_prop, from, val, d_hyp) in &data_snapshot {
                        if d_prop == sub
                            && !self
                                .data_facts
                                .contains_key(&(*sup, from.clone(), val.clone()))
                        {
                            let hn = self.fresh_hyp("hd");
                            steps.push(BranchStep::Line(format!(
                                "have {hn} := ({expr}) {from} {} ({d_hyp})",
                                val.render()
                            )));
                            self.steps_used += 1;
                            self.add_data_fact(*sup, from.clone(), val.clone(), hn);
                            return Some(true);
                        }
                    }
                }
                _ => {}
            }
        }

        // D. Forward & contrapositive `SubClassOf` firing on active terms.
        let terms: Vec<String> = self.active_terms.iter().cloned().collect();
        for ax in self.axioms {
            let ReplayAxiom::SubClass { lhs, rhs, expr } = ax else {
                continue;
            };
            for t in &terms {
                // Forward: if LHS is provable at `t` and RHS not yet known at `t`.
                if !self.class_facts.contains_key(&(t.clone(), rhs.clone()))
                    && let Some(lhs_proof) = self.prove_concept(t, lhs)
                {
                    let hn = self.fresh_hyp("h");
                    steps.push(BranchStep::Line(format!(
                        "have {hn} := ({expr}) {t} ({lhs_proof})"
                    )));
                    self.steps_used += 1;
                    self.add_class_fact(t.clone(), rhs.clone(), hn);
                    return Some(true);
                }
                // Contrapositive: if `¬ RHS` is known at `t` and `¬ LHS` is not yet known.
                let neg_rhs = Concept::not(rhs.clone());
                let neg_lhs = Concept::not(lhs.clone());
                if let Some(h_nr) = self.class_facts.get(&(t.clone(), neg_rhs)).cloned()
                    && !self.class_facts.contains_key(&(t.clone(), neg_lhs.clone()))
                {
                    let lhs_prop = render_concept_exact(
                        self.interner,
                        self.data_sorts,
                        self.patterns,
                        lhs,
                        t,
                        0,
                    )?;
                    let hn = self.fresh_hyp("h");
                    steps.push(BranchStep::Line(format!(
                        "have {hn} : ¬ {lhs_prop} := fun hc => ({h_nr}) (({expr}) {t} hc)"
                    )));
                    self.steps_used += 1;
                    self.add_class_fact(t.clone(), neg_lhs, hn);
                    return Some(true);
                }
            }
        }

        // E. Equality transport (`Eq.subst` — safe even when both endpoints are parameters!).
        let eq_snapshot: Vec<(String, String, String)> = self
            .eq_facts
            .iter()
            .map(|((u, v), h)| (u.clone(), v.clone(), h.clone()))
            .collect();
        for (u, v, heq) in &eq_snapshot {
            // Transitivity of equality.
            for (u2, w, heq2) in &eq_snapshot {
                if u2 == v && u != w && !self.eq_facts.contains_key(&(u.clone(), w.clone())) {
                    let hn = self.fresh_hyp("heq");
                    steps.push(BranchStep::Line(format!(
                        "have {hn} : {u} = {w} := Eq.trans ({heq}) ({heq2})"
                    )));
                    self.steps_used += 1;
                    self.add_eq_fact(u.clone(), w.clone(), hn);
                    return Some(true);
                }
            }
            // Transport class facts from `u` to `v`.
            for (t, c, h) in &class_snapshot {
                if t == u && !self.class_facts.contains_key(&(v.clone(), c.clone())) {
                    let motive = render_concept_exact(
                        self.interner,
                        self.data_sorts,
                        self.patterns,
                        c,
                        "_t",
                        0,
                    )?;
                    let hn = self.fresh_hyp("h");
                    steps.push(BranchStep::Line(format!(
                        "have {hn} := Eq.subst (motive := fun _t => {motive}) ({heq}) ({h})"
                    )));
                    self.steps_used += 1;
                    self.add_class_fact(v.clone(), c.clone(), hn);
                    return Some(true);
                }
            }
            // Transport role facts across `u = v`.
            for (cr, a, b, rh) in &role_snapshot {
                if a == u && self.get_role_fact(*cr, v, b).is_none() {
                    let motive = render_role_app(self.interner, *cr, "_t", b);
                    let hn = self.fresh_hyp("hr");
                    steps.push(BranchStep::Line(format!(
                        "have {hn} := Eq.subst (motive := fun _t => {motive}) ({heq}) ({rh})"
                    )));
                    self.steps_used += 1;
                    self.add_role_fact(*cr, v.clone(), b.clone(), hn);
                    return Some(true);
                }
                if b == u && self.get_role_fact(*cr, a, v).is_none() {
                    let motive = render_role_app(self.interner, *cr, a, "_t");
                    let hn = self.fresh_hyp("hr");
                    steps.push(BranchStep::Line(format!(
                        "have {hn} := Eq.subst (motive := fun _t => {motive}) ({heq}) ({rh})"
                    )));
                    self.steps_used += 1;
                    self.add_role_fact(*cr, a.clone(), v.clone(), hn);
                    return Some(true);
                }
            }
            // Transport data facts across `u = v`.
            for (dp, from, val, dh) in &data_snapshot {
                if from == u && !self.data_facts.contains_key(&(*dp, v.clone(), val.clone())) {
                    let hn = self.fresh_hyp("hd");
                    steps.push(BranchStep::Line(format!(
                        "have {hn} := Eq.subst (motive := fun _t => {} _t {}) ({heq}) ({dh})",
                        dp_ident(self.interner, *dp),
                        val.render()
                    )));
                    self.steps_used += 1;
                    self.add_data_fact(*dp, v.clone(), val.clone(), hn);
                    return Some(true);
                }
            }
        }

        // E2. Decompose `DataRange::Intersection`, singleton `DataRange::OneOf([lit])`, & data-variable `Eq.subst` transport.
        let bounds_snapshot: Vec<(String, Vec<(DataRange, String)>)> = self
            .data_bounds
            .iter()
            .map(|(v, bs)| (v.clone(), bs.clone()))
            .collect();
        for (var, bs) in &bounds_snapshot {
            for (dr, hb) in bs {
                if let DataRange::Intersection(ds) = dr
                    && ds.len() >= 2
                {
                    let mut added = false;
                    for (idx, sub) in ds.iter().enumerate() {
                        let already = self
                            .data_bounds
                            .get(var)
                            .is_some_and(|existing| existing.iter().any(|(d, _)| d == sub));
                        if !already {
                            let hn = self.fresh_hyp("hdr");
                            let proj = conj_proj(hb, idx, ds.len());
                            steps.push(BranchStep::Line(format!("have {hn} := {proj}")));
                            self.steps_used += 1;
                            self.add_data_bound(var.clone(), sub.clone(), hn);
                            added = true;
                        }
                    }
                    if added {
                        return Some(true);
                    }
                }
            }
        }
        for (var, bs) in &bounds_snapshot {
            let sort = self
                .data_var_sorts
                .get(var)
                .copied()
                .unwrap_or(DataSort::Int);
            for (dr, hb) in bs {
                if let DataRange::OneOf(lits) = dr
                    && lits.len() == 1
                    && let Some(lit_val) = parse_literal_for_sort(&lits[0], sort)
                {
                    let key = (DataVal::Var(var.clone()), lit_val.clone());
                    if !self.data_eqs.contains_key(&key) {
                        self.data_eqs.insert(key, hb.clone());
                        self.data_eqs
                            .insert((lit_val, DataVal::Var(var.clone())), format!("({hb}).symm"));
                        return Some(true);
                    }
                }
            }
        }
        let deq_snapshot: Vec<(DataVal, DataVal, String)> = self
            .data_eqs
            .iter()
            .map(|((v1, v2), h)| (v1.clone(), v2.clone(), h.clone()))
            .collect();
        for (v1, v2, heq) in &deq_snapshot {
            if let (DataVal::Var(u), DataVal::Var(v)) = (v1, v2)
                && let Some(bs) = self.data_bounds.get(u).cloned()
            {
                let sort = self.data_var_sorts.get(u).copied().unwrap_or(DataSort::Int);
                for (dr, hb) in bs {
                    let already = self
                        .data_bounds
                        .get(v)
                        .is_some_and(|existing| existing.iter().any(|(d, _)| d == &dr));
                    if !already {
                        let motive = render_datarange_prop(&dr, "_v", sort, self.patterns)?;
                        let hn = self.fresh_hyp("hdr");
                        steps.push(BranchStep::Line(format!(
                            "have {hn} := Eq.subst (motive := fun _v => {motive}) ({heq}) ({hb})"
                        )));
                        self.steps_used += 1;
                        self.add_data_bound(v.clone(), dr, hn);
                        return Some(true);
                    }
                }
            }
        }

        Some(false)
    }

    fn find_unclosed_chain(
        &self,
        chain: &[Role],
        sup: Role,
        role_snapshot: &[(Role, String, String, String)],
    ) -> Option<(Vec<String>, Vec<String>)> {
        if chain.is_empty() {
            return None;
        }
        fn dfs(
            state: &ProofState<'_>,
            chain: &[Role],
            sup: Role,
            idx: usize,
            cur: &str,
            nodes: &mut Vec<String>,
            hyps: &mut Vec<String>,
            role_snapshot: &[(Role, String, String, String)],
        ) -> Option<(Vec<String>, Vec<String>)> {
            if idx == chain.len() {
                if state.get_role_fact(sup, &nodes[0], cur).is_none() {
                    return Some((nodes.clone(), hyps.clone()));
                }
                return None;
            }
            let r = chain[idx];
            for (cr, u, v, h) in role_snapshot {
                let next = match r {
                    Role::Atomic(rn) if *cr == Role::Atomic(rn) && u == cur => Some(v),
                    Role::Inverse(rn) if *cr == Role::Atomic(rn) && v == cur => Some(u),
                    _ => None,
                };
                if let Some(nxt) = next {
                    nodes.push(nxt.clone());
                    hyps.push(h.clone());
                    if let Some(res) = dfs(state, chain, sup, idx + 1, nxt, nodes, hyps, role_snapshot)
                    {
                        return Some(res);
                    }
                    nodes.pop();
                    hyps.pop();
                }
            }
            None
        }

        let r0 = chain[0];
        for (cr, u, v, h) in role_snapshot {
            let start = match r0 {
                Role::Atomic(rn) if *cr == Role::Atomic(rn) => Some((u, v)),
                Role::Inverse(rn) if *cr == Role::Atomic(rn) => Some((v, u)),
                _ => None,
            };
            if let Some((x0, x1)) = start {
                let mut nodes = vec![x0.clone(), x1.clone()];
                let mut hyps = vec![h.clone()];
                if let Some(res) = dfs(self, chain, sup, 1, x1, &mut nodes, &mut hyps, role_snapshot)
                {
                    return Some(res);
                }
            }
        }
        None
    }

    fn apply_branching_step(
        &mut self,
        depth: usize,
        mut prefix_steps: Vec<BranchStep>,
    ) -> Option<Vec<BranchStep>> {
        let class_snapshot: Vec<(String, Concept, String)> = self
            .class_facts
            .iter()
            .map(|((t, c), h)| (t.clone(), c.clone(), h.clone()))
            .collect();

        // 1. Disjunctive class fact `C₁ ∨ C₂ ∨ ...`
        for (t, c, h) in &class_snapshot {
            let key = (t.clone(), c.clone());
            if self.expanded_class.contains(&key) {
                continue;
            }
            if let Concept::Or(parts) = c
                && parts.len() >= 2
            {
                let mut branch_names = Vec::with_capacity(parts.len());
                for _ in parts {
                    branch_names.push(self.fresh_hyp("h"));
                }
                let mut sub_proofs = Vec::with_capacity(parts.len());
                for (p, bn) in parts.iter().zip(&branch_names) {
                    let mut child = self.clone();
                    child.expanded_class.insert(key.clone());
                    child.steps_used += 1;
                    child.add_class_fact(t.clone(), p.clone(), bn.clone());
                    let sub = child.refute(depth + 1)?;
                    sub_proofs.push(sub);
                }
                prefix_steps.push(BranchStep::CaseSplit {
                    header: format!("rcases {h} with {}", branch_names.join(" | ")),
                    branches: sub_proofs,
                });
                return Some(prefix_steps);
            }
        }

        // 2. Negated conjunction `¬(C₁ ∧ C₂ ∧ ...)` via `by_cases`.
        for (t, c, h) in &class_snapshot {
            let key = (t.clone(), c.clone());
            if self.expanded_class.contains(&key) {
                continue;
            }
            if let Concept::Not(inner) = c
                && let Concept::And(parts) = inner.as_ref()
                && parts.len() >= 2
            {
                let first = &parts[0];
                let rest = if parts.len() == 2 {
                    parts[1].clone()
                } else {
                    Concept::And(parts[1..].to_vec())
                };
                let first_prop = render_concept_exact(
                    self.interner,
                    self.data_sorts,
                    self.patterns,
                    first,
                    t,
                    0,
                )?;
                let rest_prop = render_concept_exact(
                    self.interner,
                    self.data_sorts,
                    self.patterns,
                    &rest,
                    t,
                    0,
                )?;
                let h_pos = self.fresh_hyp("h");
                let h_neg_rest = self.fresh_hyp("h");

                // Branch 1: `first` holds -> `¬ rest` holds.
                let mut child_pos = self.clone();
                child_pos.expanded_class.insert(key.clone());
                child_pos.steps_used += 2;
                child_pos.add_class_fact(t.clone(), first.clone(), h_pos.clone());
                child_pos.add_class_fact(t.clone(), Concept::not(rest), h_neg_rest.clone());
                let mut pos_steps = vec![BranchStep::Line(format!(
                    "have {h_neg_rest} : ¬ {rest_prop} := fun hrest => {h} (And.intro {h_pos} hrest)"
                ))];
                pos_steps.extend(child_pos.refute(depth + 1)?);

                // Branch 2: `¬ first` holds.
                let mut child_neg = self.clone();
                child_neg.expanded_class.insert(key);
                child_neg.steps_used += 1;
                child_neg.add_class_fact(t.clone(), Concept::not(first.clone()), h_pos.clone());
                let neg_steps = child_neg.refute(depth + 1)?;

                prefix_steps.push(BranchStep::CaseSplit {
                    header: format!("by_cases {h_pos} : {first_prop}"),
                    branches: vec![pos_steps, neg_steps],
                });
                return Some(prefix_steps);
            }
        }

        // 3. Qualified cardinality `AtMost(k, r, filler)` (2 <= k <= 6) pigeonhole case-split.
        let role_snapshot: Vec<(Role, String, String, String)> = self
            .role_facts
            .iter()
            .map(|((r, u, v), h)| (*r, u.clone(), v.clone(), h.clone()))
            .collect();
        for (t, c, h) in &class_snapshot {
            let Concept::AtMost(k, r, filler) = c else {
                continue;
            };
            if *k < 2 || *k > MAX_PAIRWISE_CARDINALITY {
                continue;
            }
            let need = (*k as usize) + 1;
            let mut witnesses: Vec<(String, String, String)> = Vec::new();
            for (cr, u, v, r_hyp) in &role_snapshot {
                let target = match *r {
                    Role::Atomic(rn) if *cr == Role::Atomic(rn) && u == t => Some(v),
                    Role::Inverse(rn) if *cr == Role::Atomic(rn) && v == t => Some(u),
                    _ => None,
                };
                if let Some(y) = target
                    && !witnesses.iter().any(|(w, _, _)| w == y)
                    && let Some(f_proof) = self.prove_concept(y, filler)
                {
                    witnesses.push((y.clone(), r_hyp.clone(), f_proof));
                }
            }
            if witnesses.len() < need {
                continue;
            }
            // Prefer a `(k + 1)`-tuple where all pairs are already distinct in `neq_facts`,
            // falling back to the first `(k + 1)`-tuple with no pair equated in `eq_facts`.
            fn find_tuple(
                state: &ProofState<'_>,
                witnesses: &[(String, String, String)],
                t: &str,
                need: usize,
                require_all_neq: bool,
                start: usize,
                picked: &mut Vec<usize>,
            ) -> bool {
                if picked.len() == need {
                    let key_names: Vec<String> =
                        picked.iter().map(|&idx| witnesses[idx].0.clone()).collect();
                    return !state.branched_at_most.contains(&(t.to_owned(), key_names));
                }
                for idx in start..witnesses.len() {
                    let ok = picked.iter().all(|&p| {
                        let pair = (witnesses[p].0.clone(), witnesses[idx].0.clone());
                        !state.eq_facts.contains_key(&pair)
                            && (!require_all_neq || state.neq_facts.contains_key(&pair))
                    });
                    if ok {
                        picked.push(idx);
                        if find_tuple(state, witnesses, t, need, require_all_neq, idx + 1, picked) {
                            return true;
                        }
                        picked.pop();
                    }
                }
                false
            }
            let mut picked = Vec::with_capacity(need);
            let found = find_tuple(self, &witnesses, t, need, true, 0, &mut picked)
                || find_tuple(self, &witnesses, t, need, false, 0, &mut picked);
            if !found {
                continue;
            }
            let tuple_names: Vec<String> =
                picked.iter().map(|&idx| witnesses[idx].0.clone()).collect();
            let branch_key = (t.clone(), tuple_names.clone());
            let hpig = self.fresh_hyp("hpig");
            let mut app_args = Vec::with_capacity(3 * need);
            for &idx in &picked {
                app_args.push(witnesses[idx].0.clone());
            }
            for &idx in &picked {
                app_args.push(format!("({})", witnesses[idx].1));
                app_args.push(format!("({})", witnesses[idx].2));
            }
            let pairs_count = need * (need - 1) / 2;
            let mut branch_names = Vec::with_capacity(pairs_count);
            for _ in 0..pairs_count {
                branch_names.push(self.fresh_hyp("heq"));
            }
            let mut sub_proofs = Vec::with_capacity(pairs_count);
            let mut b_idx = 0usize;
            for a in 0..need {
                for b in (a + 1)..need {
                    let u = &witnesses[picked[a]].0;
                    let v = &witnesses[picked[b]].0;
                    let heq = &branch_names[b_idx];
                    b_idx += 1;
                    if let Some(hneq) = self.neq_facts.get(&(u.clone(), v.clone())) {
                        sub_proofs.push(vec![BranchStep::Line(format!(
                            "exact ({hneq}) ({heq})"
                        ))]);
                    } else {
                        let mut child = self.clone();
                        child.branched_at_most.insert(branch_key.clone());
                        child.steps_used += 2;
                        child.add_eq_fact(u.clone(), v.clone(), heq.clone());
                        sub_proofs.push(child.refute(depth + 1)?);
                    }
                }
            }
            prefix_steps.push(BranchStep::Line(format!(
                "have {hpig} := {h} {}",
                app_args.join(" ")
            )));
            prefix_steps.push(BranchStep::CaseSplit {
                header: format!("rcases {hpig} with {}", branch_names.join(" | ")),
                branches: sub_proofs,
            });
            return Some(prefix_steps);
        }

        // 4. Enumerated concrete `DataRange::OneOf(lits)` (`lits.len() >= 2`) case-split.
        let bounds_snapshot: Vec<(String, Vec<(DataRange, String)>)> = self
            .data_bounds
            .iter()
            .map(|(v, bs)| (v.clone(), bs.clone()))
            .collect();
        for (var, bs) in &bounds_snapshot {
            let sort = self
                .data_var_sorts
                .get(var)
                .copied()
                .unwrap_or(DataSort::Int);
            for (dr, hb) in bs {
                if let DataRange::OneOf(lits) = dr
                    && lits.len() >= 2
                {
                    let branch_key = (var.clone(), hb.clone());
                    if self.branched_data_one_of.contains(&branch_key) {
                        continue;
                    }
                    let mut parsed_vals = Vec::with_capacity(lits.len());
                    let mut all_ok = true;
                    for l in lits {
                        if let Some(v) = parse_literal_for_sort(l, sort) {
                            parsed_vals.push(v);
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if !all_ok {
                        continue;
                    }
                    let mut branch_names = Vec::with_capacity(parsed_vals.len());
                    for _ in &parsed_vals {
                        branch_names.push(self.fresh_hyp("hdeq"));
                    }
                    let mut sub_proofs = Vec::with_capacity(parsed_vals.len());
                    for (lit_val, bn) in parsed_vals.into_iter().zip(&branch_names) {
                        let mut child = self.clone();
                        child.branched_data_one_of.insert(branch_key.clone());
                        child.steps_used += 1;
                        child
                            .data_eqs
                            .insert((DataVal::Var(var.clone()), lit_val.clone()), bn.clone());
                        child
                            .data_eqs
                            .insert((lit_val, DataVal::Var(var.clone())), format!("({bn}).symm"));
                        sub_proofs.push(child.refute(depth + 1)?);
                    }
                    prefix_steps.push(BranchStep::CaseSplit {
                        header: format!("rcases {hb} with {}", branch_names.join(" | ")),
                        branches: sub_proofs,
                    });
                    return Some(prefix_steps);
                }
            }
        }

        None
    }
}

/// Collect public vocabulary symbols referenced by the selected axioms + goal concepts/individuals.
struct UsedVocab {
    concepts: BTreeSet<ConceptName>,
    roles: BTreeSet<sroiq_syntax::RoleName>,
    data_props: BTreeSet<DataPropertyName>,
    individuals: BTreeSet<IndividualName>,
}

impl UsedVocab {
    fn new() -> Self {
        Self {
            concepts: BTreeSet::new(),
            roles: BTreeSet::new(),
            data_props: BTreeSet::new(),
            individuals: BTreeSet::new(),
        }
    }

    fn visit_role(&mut self, r: Role) {
        if let Some(rn) = r.name() {
            self.roles.insert(rn);
        }
    }

    fn visit_concept(&mut self, c: &Concept) {
        match c {
            Concept::Named(cn) => {
                self.concepts.insert(*cn);
            }
            Concept::Nominal(i) => {
                self.individuals.insert(*i);
            }
            Concept::Not(inner) => self.visit_concept(inner),
            Concept::And(ps) | Concept::Or(ps) => {
                for p in ps {
                    self.visit_concept(p);
                }
            }
            Concept::Exists(r, f)
            | Concept::Forall(r, f)
            | Concept::AtLeast(_, r, f)
            | Concept::AtMost(_, r, f) => {
                self.visit_role(*r);
                self.visit_concept(f);
            }
            Concept::HasSelf(r) => self.visit_role(*r),
            Concept::DataSomeValuesFrom(dp, _)
            | Concept::DataAllValuesFrom(dp, _)
            | Concept::DataHasValue(dp, _)
            | Concept::DataMinCardinality(_, dp, _)
            | Concept::DataMaxCardinality(_, dp, _) => {
                self.data_props.insert(*dp);
            }
            Concept::Top | Concept::Bottom => {}
        }
    }

    fn visit_axiom(&mut self, ax: &Axiom) {
        match ax {
            Axiom::SubClassOf(c, d) => {
                self.visit_concept(c);
                self.visit_concept(d);
            }
            Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                for c in cs {
                    self.visit_concept(c);
                }
            }
            Axiom::ClassAssertion(c, a) => {
                self.visit_concept(c);
                self.individuals.insert(*a);
            }
            Axiom::ObjectPropertyAssertion(r, a, b)
            | Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
                self.visit_role(*r);
                self.individuals.insert(*a);
                self.individuals.insert(*b);
            }
            Axiom::SameIndividual(inds) | Axiom::DifferentIndividuals(inds) => {
                for i in inds {
                    self.individuals.insert(*i);
                }
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s) => {
                self.visit_role(*r);
                self.visit_role(*s);
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), s) => {
                for r in rs {
                    self.visit_role(*r);
                }
                self.visit_role(*s);
            }
            Axiom::EquivalentObjectProperties(rs) | Axiom::DisjointObjectProperties(rs) => {
                for r in rs {
                    self.visit_role(*r);
                }
            }
            Axiom::InverseObjectProperties(a, b) => {
                self.visit_role(*a);
                self.visit_role(*b);
            }
            Axiom::ObjectPropertyDomain(r, c) | Axiom::ObjectPropertyRange(r, c) => {
                self.visit_role(*r);
                self.visit_concept(c);
            }
            Axiom::FunctionalObjectProperty(r)
            | Axiom::InverseFunctionalObjectProperty(r)
            | Axiom::ReflexiveObjectProperty(r)
            | Axiom::IrreflexiveObjectProperty(r)
            | Axiom::SymmetricObjectProperty(r)
            | Axiom::AsymmetricObjectProperty(r)
            | Axiom::TransitiveObjectProperty(r) => self.visit_role(*r),
            Axiom::DataPropertyAssertion(dp, a, _)
            | Axiom::NegativeDataPropertyAssertion(dp, a, _) => {
                self.data_props.insert(*dp);
                self.individuals.insert(*a);
            }
            Axiom::DataPropertyDomain(dp, c) => {
                self.data_props.insert(*dp);
                self.visit_concept(c);
            }
            Axiom::DataPropertyRange(dp, _) | Axiom::FunctionalDataProperty(dp) => {
                self.data_props.insert(*dp);
            }
            Axiom::SubDataPropertyOf(dp1, dp2) => {
                self.data_props.insert(*dp1);
                self.data_props.insert(*dp2);
            }
            _ => {}
        }
    }
}

type LoadedAxiomState = (Vec<ReplayAxiom>, Vec<(usize, String)>, ProofStateSeed);

/// Compile selected source axioms into replayable rules + initial ground facts.
fn load_axioms_into_state(
    interner: &Interner,
    data_sorts: &DataSortMap,
    patterns: &PatternRegistry,
    axioms: &[(usize, &Axiom)],
) -> Option<LoadedAxiomState> {
    let mut rendered_params = Vec::with_capacity(axioms.len());
    let mut replay = Vec::new();
    let mut seed = ProofStateSeed::default();

    for &(ax_idx, ax) in axioms {
        let prop = render_axiom_exact(interner, data_sorts, patterns, ax)?;
        let ax_name = format!("ax_{ax_idx}");
        rendered_params.push((ax_idx, prop));

        match ax {
            Axiom::SubClassOf(c, d) => {
                replay.push(ReplayAxiom::SubClass {
                    lhs: c.clone(),
                    rhs: d.clone(),
                    expr: ax_name,
                });
            }
            Axiom::EquivalentClasses(cs) if cs.len() >= 2 => {
                let total = cs.len() - 1;
                for (i, w) in cs.windows(2).enumerate() {
                    let p = conj_proj(&ax_name, i, total);
                    replay.push(ReplayAxiom::SubClass {
                        lhs: w[0].clone(),
                        rhs: w[1].clone(),
                        expr: format!("fun x hx => ({p} x).mp hx"),
                    });
                    replay.push(ReplayAxiom::SubClass {
                        lhs: w[1].clone(),
                        rhs: w[0].clone(),
                        expr: format!("fun x hx => ({p} x).mpr hx"),
                    });
                }
            }
            Axiom::DisjointClasses(cs) if cs.len() >= 2 => {
                let total = cs.len() * (cs.len() - 1) / 2;
                let mut k = 0;
                for i in 0..cs.len() {
                    for j in (i + 1)..cs.len() {
                        replay.push(ReplayAxiom::Disjoint {
                            a: cs[i].clone(),
                            b: cs[j].clone(),
                            expr: conj_proj(&ax_name, k, total),
                        });
                        k += 1;
                    }
                }
            }
            Axiom::ClassAssertion(c, a) => {
                seed.class_facts
                    .push((ind_ident(interner, *a), c.clone(), ax_name));
            }
            Axiom::ObjectPropertyAssertion(r, a, b) => {
                seed.role_facts.push((
                    *r,
                    ind_ident(interner, *a),
                    ind_ident(interner, *b),
                    ax_name,
                ));
            }
            Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
                replay.push(ReplayAxiom::NegRole {
                    role: *r,
                    a: ind_ident(interner, *a),
                    b: ind_ident(interner, *b),
                    expr: ax_name,
                });
            }
            Axiom::SameIndividual(inds) if inds.len() >= 2 => {
                let total = inds.len() - 1;
                for (i, w) in inds.windows(2).enumerate() {
                    seed.eq_facts.push((
                        ind_ident(interner, w[0]),
                        ind_ident(interner, w[1]),
                        conj_proj(&ax_name, i, total),
                    ));
                }
            }
            Axiom::DifferentIndividuals(inds) if inds.len() >= 2 => {
                let total = inds.len() * (inds.len() - 1) / 2;
                let mut k = 0;
                for i in 0..inds.len() {
                    for j in (i + 1)..inds.len() {
                        seed.neq_facts.push((
                            ind_ident(interner, inds[i]),
                            ind_ident(interner, inds[j]),
                            conj_proj(&ax_name, k, total),
                        ));
                        k += 1;
                    }
                }
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s) => {
                replay.push(ReplayAxiom::SubRole {
                    sub: *r,
                    sup: *s,
                    expr: ax_name,
                });
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), s) if !rs.is_empty() => {
                replay.push(ReplayAxiom::RoleChain {
                    chain: rs.clone(),
                    sup: *s,
                    expr: ax_name,
                });
            }
            Axiom::EquivalentObjectProperties(rs) if rs.len() >= 2 => {
                let total = rs.len() - 1;
                for (i, w) in rs.windows(2).enumerate() {
                    let p = conj_proj(&ax_name, i, total);
                    replay.push(ReplayAxiom::SubRole {
                        sub: w[0],
                        sup: w[1],
                        expr: format!("fun x y h => ({p} x y).mp h"),
                    });
                    replay.push(ReplayAxiom::SubRole {
                        sub: w[1],
                        sup: w[0],
                        expr: format!("fun x y h => ({p} x y).mpr h"),
                    });
                }
            }
            Axiom::DisjointObjectProperties(rs) if rs.len() >= 2 => {
                let total = rs.len() * (rs.len() - 1) / 2;
                let mut k = 0;
                for i in 0..rs.len() {
                    for j in (i + 1)..rs.len() {
                        replay.push(ReplayAxiom::DisjointRoles {
                            a: rs[i],
                            b: rs[j],
                            expr: conj_proj(&ax_name, k, total),
                        });
                        k += 1;
                    }
                }
            }
            Axiom::InverseObjectProperties(r1, r2) => {
                replay.push(ReplayAxiom::InverseRoles {
                    a: *r1,
                    b: *r2,
                    expr: ax_name,
                });
            }
            Axiom::ObjectPropertyDomain(r, c) => {
                replay.push(ReplayAxiom::Domain {
                    role: *r,
                    cls: c.clone(),
                    expr: ax_name,
                });
            }
            Axiom::ObjectPropertyRange(r, c) => {
                replay.push(ReplayAxiom::Range {
                    role: *r,
                    cls: c.clone(),
                    expr: ax_name,
                });
            }
            Axiom::FunctionalObjectProperty(r) => {
                replay.push(ReplayAxiom::Functional {
                    role: *r,
                    expr: ax_name,
                });
            }
            Axiom::InverseFunctionalObjectProperty(r) => {
                replay.push(ReplayAxiom::InvFunctional {
                    role: *r,
                    expr: ax_name,
                });
            }
            Axiom::ReflexiveObjectProperty(r) => {
                replay.push(ReplayAxiom::Reflexive {
                    role: *r,
                    expr: ax_name,
                });
            }
            Axiom::IrreflexiveObjectProperty(r) => {
                replay.push(ReplayAxiom::Irreflexive {
                    role: *r,
                    expr: ax_name,
                });
            }
            Axiom::SymmetricObjectProperty(r) => {
                replay.push(ReplayAxiom::Symmetric {
                    role: *r,
                    expr: ax_name,
                });
            }
            Axiom::AsymmetricObjectProperty(r) => {
                replay.push(ReplayAxiom::Asymmetric {
                    role: *r,
                    expr: ax_name,
                });
            }
            Axiom::TransitiveObjectProperty(r) => {
                replay.push(ReplayAxiom::Transitive {
                    role: *r,
                    expr: ax_name,
                });
            }
            Axiom::DataPropertyAssertion(dp, a, lit) => {
                let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
                let val = parse_literal_for_sort(lit, sort)?;
                seed.data_facts
                    .push((*dp, ind_ident(interner, *a), val, ax_name));
            }
            Axiom::NegativeDataPropertyAssertion(dp, a, lit) => {
                let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
                let val = parse_literal_for_sort(lit, sort)?;
                replay.push(ReplayAxiom::NegData {
                    dp: *dp,
                    a: ind_ident(interner, *a),
                    val,
                    expr: ax_name,
                });
            }
            Axiom::DataPropertyDomain(dp, c) => {
                replay.push(ReplayAxiom::DataDomain {
                    dp: *dp,
                    cls: c.clone(),
                    expr: ax_name,
                });
            }
            Axiom::DataPropertyRange(dp, dr) => {
                replay.push(ReplayAxiom::DataRangeAx {
                    dp: *dp,
                    dr: dr.clone(),
                    expr: ax_name,
                });
            }
            Axiom::FunctionalDataProperty(dp) => {
                replay.push(ReplayAxiom::FunctionalData {
                    dp: *dp,
                    expr: ax_name,
                });
            }
            Axiom::SubDataPropertyOf(dp1, dp2) => {
                replay.push(ReplayAxiom::SubDataProp {
                    sub: *dp1,
                    sup: *dp2,
                    expr: ax_name,
                });
            }
            _ => return None,
        }
    }

    Some((replay, rendered_params, seed))
}

#[derive(Default)]
struct ProofStateSeed {
    class_facts: Vec<(String, Concept, String)>,
    role_facts: Vec<(Role, String, String, String)>,
    eq_facts: Vec<(String, String, String)>,
    neq_facts: Vec<(String, String, String)>,
    data_facts: Vec<(DataPropertyName, String, DataVal, String)>,
}

#[allow(clippy::too_many_arguments)]
fn emit_lean_theorem(
    interner: &Interner,
    data_sorts: &DataSortMap,
    patterns: &PatternRegistry,
    helper_decls: &BTreeMap<String, String>,
    theorem_name: &str,
    vocab: &UsedVocab,
    axiom_params: &[(usize, String)],
    goal_type: &str,
    preamble: &[String],
    body: &[BranchStep],
) -> String {
    let mut out = String::with_capacity(4096);
    let _ = writeln!(
        out,
        "-- SROIQ Kernel-Replayed Proof Certificate (Lean 4 Core / Init-only)"
    );
    let _ = writeln!(out, "namespace SroiqKernel_{theorem_name}");
    if !patterns.dfas.is_empty() {
        emit_pattern_dfa_defs(patterns, &mut out);
    }
    for decl in helper_decls.values() {
        out.push_str(decl);
    }
    let _ = writeln!(out, "theorem {theorem_name}");
    let _ = writeln!(out, "    (Dom : Type)");
    for &c in &vocab.concepts {
        let _ = writeln!(out, "    ({} : Dom → Prop)", c_ident(interner, c));
    }
    for &r in &vocab.roles {
        let _ = writeln!(out, "    ({} : Dom → Dom → Prop)", r_ident(interner, r));
    }
    for &dp in &vocab.data_props {
        let sort = data_sorts.get(&dp).copied().unwrap_or(DataSort::Int);
        let _ = writeln!(
            out,
            "    ({} : Dom → {} → Prop)",
            dp_ident(interner, dp),
            sort.lean_type()
        );
    }
    for &i in &vocab.individuals {
        let _ = writeln!(out, "    ({} : Dom)", ind_ident(interner, i));
    }
    for (ax_idx, prop) in axiom_params {
        let _ = writeln!(out, "    (ax_{ax_idx} : {prop})");
    }
    let _ = writeln!(out, "    : {goal_type} := by");
    for line in preamble {
        let _ = writeln!(out, "  {line}");
    }
    render_steps(body, 2, &mut out);
    let _ = writeln!(out, "end SroiqKernel_{theorem_name}");
    out
}

#[allow(clippy::too_many_arguments)]
fn run_replay_for_axioms(
    interner: &Interner,
    selected: &[(usize, &Axiom)],
    extra_concepts: &[&Concept],
    extra_vocab: impl FnOnce(&mut UsedVocab),
    build_goal: impl FnOnce(&DataSortMap, &PatternRegistry) -> Option<String>,
    seed_goal: impl FnOnce(&mut ProofState<'_>),
    theorem_name: &str,
    preamble: &[String],
) -> Option<String> {
    let mut vocab = UsedVocab::new();
    for &(_, ax) in selected {
        vocab.visit_axiom(ax);
    }
    extra_vocab(&mut vocab);

    let (data_sorts, patterns) = infer_data_sorts(selected, extra_concepts, &vocab)?;
    let goal_type = build_goal(&data_sorts, &patterns)?;
    let (replay, axiom_params, seed) =
        load_axioms_into_state(interner, &data_sorts, &patterns, selected)?;
    let helper_decls = std::cell::RefCell::new(BTreeMap::new());
    let mut state = ProofState {
        interner,
        data_sorts: &data_sorts,
        patterns: &patterns,
        helper_decls: &helper_decls,
        axioms: &replay,
        active_terms: BTreeSet::new(),
        class_facts: FxMap::default(),
        role_facts: BTreeMap::new(),
        eq_facts: BTreeMap::new(),
        neq_facts: BTreeMap::new(),
        data_facts: BTreeMap::new(),
        data_var_sorts: BTreeMap::new(),
        data_bounds: BTreeMap::new(),
        data_eqs: BTreeMap::new(),
        expanded_class: FxSet::default(),
        branched_at_most: BTreeSet::new(),
        branched_data_one_of: BTreeSet::new(),
        next_id: 0,
        witness_count: 0,
        steps_used: 0,
    };

    for &i in &vocab.individuals {
        state.active_terms.insert(ind_ident(interner, i));
    }
    for (t, c, h) in seed.class_facts {
        state.add_class_fact(t, c, h);
    }
    for (r, u, v, h) in seed.role_facts {
        state.add_role_fact(r, u, v, h);
    }
    for (u, v, h) in seed.eq_facts {
        state.add_eq_fact(u, v, h);
    }
    for (u, v, h) in seed.neq_facts {
        state.add_neq_fact(u, v, h);
    }
    for (dp, u, v, h) in seed.data_facts {
        state.add_data_fact(dp, u, v, h);
    }
    seed_goal(&mut state);

    let body = state.refute(0)?;
    let helpers = helper_decls.into_inner();
    Some(emit_lean_theorem(
        interner,
        &data_sorts,
        &patterns,
        &helpers,
        theorem_name,
        &vocab,
        &axiom_params,
        &goal_type,
        preamble,
        &body,
    ))
}

/// Export a **zero-`sorry`, zero-custom-`axiom` kernel-replayed Lean 4**
/// inconsistency refutation (`: False`) for `ontology` (optionally restricted
/// to `subset_axioms` such as a minimal justification).
///
/// Fails closed (`None`) if the ontology falls outside the supported fragment
/// or cannot be refuted within the deterministic replay budget.
#[must_use]
pub fn export_verified_inconsistency_lean4(
    ontology: &Ontology,
    subset_axioms: Option<&[AxiomId]>,
    theorem_name: &str,
) -> Option<String> {
    let all = ontology.axioms_slice();
    let selected: Vec<(usize, &Axiom)> = match subset_axioms {
        Some(ids) => ids
            .iter()
            .filter_map(|id| {
                let idx = id.as_u32() as usize;
                all.get(idx).map(|ax| (idx, ax))
            })
            .collect(),
        None => all.iter().enumerate().collect(),
    };
    run_replay_for_axioms(
        ontology.interner(),
        &selected,
        &[],
        |_| {},
        |_, _| Some("False".to_owned()),
        |_| {},
        theorem_name,
        &[],
    )
}

/// Export a **zero-`sorry`, zero-custom-`axiom` kernel-replayed Lean 4** proof
/// of an arbitrary OWL 2 DL subsumption `sub ⊑ sup` (including disjunctions,
/// existentials, universals, role chains, functional roles, qualified
/// cardinalities `AtMost(k)` / `AtLeast(k)`, nominals, and concrete
/// `xsd:integer`, `xsd:decimal`, `xsd:boolean`, and `xsd:string` datatype
/// refutations).
#[must_use]
pub fn export_verified_subsumption_lean4(
    ontology: &Ontology,
    sub: &Concept,
    sup: &Concept,
    subset_axioms: Option<&[AxiomId]>,
    theorem_name: &str,
) -> Option<String> {
    let interner = ontology.interner();
    let all = ontology.axioms_slice();
    let selected: Vec<(usize, &Axiom)> = match subset_axioms {
        Some(ids) => ids
            .iter()
            .filter_map(|id| {
                let idx = id.as_u32() as usize;
                all.get(idx).map(|ax| (idx, ax))
            })
            .collect(),
        None => all.iter().enumerate().collect(),
    };

    let preamble = vec![
        "intro x0 h_sub".to_owned(),
        "apply Classical.byContradiction".to_owned(),
        "intro h_not_sup".to_owned(),
    ];

    run_replay_for_axioms(
        interner,
        &selected,
        &[sub, sup],
        |vocab| {
            vocab.visit_concept(sub);
            vocab.visit_concept(sup);
        },
        |data_sorts, patterns| {
            let sub_prop = render_concept_exact(interner, data_sorts, patterns, sub, "x0", 0)?;
            let sup_prop = render_concept_exact(interner, data_sorts, patterns, sup, "x0", 0)?;
            Some(format!("∀ x0 : Dom, {sub_prop} → {sup_prop}"))
        },
        |state| {
            state.add_class_fact("x0".to_owned(), sub.clone(), "h_sub".to_owned());
            state.add_class_fact(
                "x0".to_owned(),
                Concept::not(sup.clone()),
                "h_not_sup".to_owned(),
            );
        },
        theorem_name,
        &preamble,
    )
}

/// Export a **zero-`sorry`, zero-custom-`axiom` kernel-replayed Lean 4** proof
/// of an entailed class assertion `concept(ind)`.
#[must_use]
pub fn export_verified_class_assertion_lean4(
    ontology: &Ontology,
    ind: IndividualName,
    concept: &Concept,
    subset_axioms: Option<&[AxiomId]>,
    theorem_name: &str,
) -> Option<String> {
    let interner = ontology.interner();
    let ind_s = ind_ident(interner, ind);
    let all = ontology.axioms_slice();
    let selected: Vec<(usize, &Axiom)> = match subset_axioms {
        Some(ids) => ids
            .iter()
            .filter_map(|id| {
                let idx = id.as_u32() as usize;
                all.get(idx).map(|ax| (idx, ax))
            })
            .collect(),
        None => all.iter().enumerate().collect(),
    };
    let preamble = vec![
        "apply Classical.byContradiction".to_owned(),
        "intro h_not_goal".to_owned(),
    ];

    let ind_s_for_goal = ind_s.clone();
    run_replay_for_axioms(
        interner,
        &selected,
        &[concept],
        |vocab| {
            vocab.individuals.insert(ind);
            vocab.visit_concept(concept);
        },
        |data_sorts, patterns| {
            render_concept_exact(interner, data_sorts, patterns, concept, &ind_s_for_goal, 0)
        },
        |state| {
            state.add_class_fact(
                ind_s,
                Concept::not(concept.clone()),
                "h_not_goal".to_owned(),
            );
        },
        theorem_name,
        &preamble,
    )
}

/// Upgrade an existing hypertableau [`Proof`] (restricting automatically to its
/// `used_axioms()` justification slice) into a **zero-`sorry`, zero-custom-`axiom`**
/// kernel-replayed Lean 4 refutation certificate.
#[must_use]
pub fn export_verified_proof_lean4(proof: &Proof, theorem_name: &str) -> Option<String> {
    let used: Vec<AxiomId> = proof.used_axioms().into_iter().collect();
    if used.is_empty() {
        return None;
    }
    export_verified_inconsistency_lean4(&proof.ontology, Some(&used), theorem_name)
}

// ============================================================================
// Direct Lean 4 Certificate Export for Finite-Population Cancellation
// and Functional Fibre Divisibility (Track 12)
// ============================================================================

/// Render a source `Concept` using uniform `List.Nodup` semantics for all
/// `AtLeast(n)` / `AtMost(n)` (even `n <= 6`) so algebraic population and fibre
/// divisibility certificates replay uniformly at any degree `m, n`.
fn render_concept_nodup(interner: &Interner, concept: &Concept, x: &str, depth: usize) -> Option<String> {
    let y = format!("y{depth}");
    match concept {
        Concept::Top => Some("True".to_owned()),
        Concept::Bottom => Some("False".to_owned()),
        Concept::Named(c) => Some(format!("({} {x})", c_ident(interner, *c))),
        Concept::Nominal(a) => Some(format!("({x} = {})", ind_ident(interner, *a))),
        Concept::Not(c) => Some(format!("(¬ {})", render_concept_nodup(interner, c, x, depth)?)),
        Concept::And(parts) => {
            if parts.is_empty() {
                return Some("True".to_owned());
            }
            let mut out = Vec::with_capacity(parts.len());
            for p in parts {
                out.push(render_concept_nodup(interner, p, x, depth)?);
            }
            if out.len() == 1 {
                Some(out.remove(0))
            } else {
                Some(format!("({})", out.join(" ∧ ")))
            }
        }
        Concept::Or(parts) => {
            if parts.is_empty() {
                return Some("False".to_owned());
            }
            let mut out = Vec::with_capacity(parts.len());
            for p in parts {
                out.push(render_concept_nodup(interner, p, x, depth)?);
            }
            if out.len() == 1 {
                Some(out.remove(0))
            } else {
                Some(format!("({})", out.join(" ∨ ")))
            }
        }
        Concept::Exists(r, c) => {
            let r_app = render_role_app(interner, *r, x, &y);
            let f_app = render_concept_nodup(interner, c, &y, depth + 1)?;
            Some(format!("(∃ {y} : Dom, {r_app} ∧ {f_app})"))
        }
        Concept::Forall(r, c) => {
            let r_app = render_role_app(interner, *r, x, &y);
            let f_app = render_concept_nodup(interner, c, &y, depth + 1)?;
            Some(format!("(∀ {y} : Dom, {r_app} → {f_app})"))
        }
        Concept::AtLeast(k, r, c) => {
            let r_app = render_role_app(interner, *r, x, &y);
            let f_app = render_concept_nodup(interner, c, &y, depth + 1)?;
            let ls = format!("ws{depth}");
            Some(format!(
                "(∃ {ls} : List Dom, {ls}.Nodup ∧ {ls}.length ≥ {k} ∧ ∀ {y} ∈ {ls}, {r_app} ∧ {f_app})"
            ))
        }
        Concept::AtMost(k, r, c) => {
            let r_app = render_role_app(interner, *r, x, &y);
            let f_app = render_concept_nodup(interner, c, &y, depth + 1)?;
            let ls = format!("ws{depth}");
            Some(format!(
                "(∀ {ls} : List Dom, {ls}.Nodup → (∀ {y} ∈ {ls}, {r_app} ∧ {f_app}) → {ls}.length ≤ {k})"
            ))
        }
        _ => None,
    }
}

fn render_axiom_nodup(interner: &Interner, axiom: &Axiom) -> Option<String> {
    match axiom {
        Axiom::SubClassOf(a, b) => {
            let sa = render_concept_nodup(interner, a, "x", 0)?;
            let sb = render_concept_nodup(interner, b, "x", 0)?;
            Some(format!("∀ x : Dom, {sa} → {sb}"))
        }
        Axiom::EquivalentClasses(parts) if parts.len() >= 2 => {
            let mut clauses = Vec::new();
            for i in 0..parts.len() {
                for j in (i + 1)..parts.len() {
                    let si = render_concept_nodup(interner, &parts[i], "x", 0)?;
                    let sj = render_concept_nodup(interner, &parts[j], "x", 0)?;
                    clauses.push(format!("(∀ x : Dom, {si} ↔ {sj})"));
                }
            }
            if clauses.len() == 1 {
                Some(clauses.remove(0))
            } else {
                Some(format!("({})", clauses.join(" ∧ ")))
            }
        }
        Axiom::DisjointClasses(parts) if parts.len() >= 2 => {
            let mut clauses = Vec::new();
            for i in 0..parts.len() {
                for j in (i + 1)..parts.len() {
                    let si = render_concept_nodup(interner, &parts[i], "x", 0)?;
                    let sj = render_concept_nodup(interner, &parts[j], "x", 0)?;
                    clauses.push(format!("(∀ x : Dom, {si} → {sj} → False)"));
                }
            }
            if clauses.len() == 1 {
                Some(clauses.remove(0))
            } else {
                Some(format!("({})", clauses.join(" ∧ ")))
            }
        }
        Axiom::InverseObjectProperties(a, b) => {
            let sa = render_role_app(interner, *a, "x", "y");
            let sb = render_role_app(interner, *b, "y", "x");
            Some(format!("∀ x y : Dom, {sa} ↔ {sb}"))
        }
        Axiom::FunctionalObjectProperty(r) => {
            let s1 = render_role_app(interner, *r, "x", "y");
            let s2 = render_role_app(interner, *r, "x", "z");
            Some(format!("∀ x y z : Dom, {s1} → {s2} → y = z"))
        }
        Axiom::InverseFunctionalObjectProperty(r) => {
            let s1 = render_role_app(interner, *r, "x", "z");
            let s2 = render_role_app(interner, *r, "y", "z");
            Some(format!("∀ x y z : Dom, {s1} → {s2} → x = y"))
        }
        Axiom::ClassAssertion(c, a) => {
            render_concept_nodup(interner, c, &ind_ident(interner, *a), 0)
        }
        _ => None,
    }
}

/// Render a right-associated Lean 4 conjunction projection for a `conjuncts` path
/// into `Axiom::SubClassOf` / `Axiom::EquivalentClasses`.
fn project_conjunct_path(
    mut expr: String,
    mut current: &Concept,
    path: &[usize],
) -> Option<String> {
    for &idx in path {
        let Concept::And(parts) = current else {
            return None;
        };
        if idx >= parts.len() {
            return None;
        }
        if parts.len() > 1 {
            expr = conj_proj(&expr, idx, parts.len());
        }
        current = &parts[idx];
    }
    Some(expr)
}

/// Extract the Lean 4 term proving `rhs(x)` from `hx : lhs(x)` given a verified
/// `population::certificate::Implication`.
fn replay_implication_term(
    source: &Ontology,
    imp: &crate::population::certificate::Implication,
    ax_hyp: &str,
    x: &str,
    hx: &str,
) -> Option<String> {
    let ax = source.axiom(imp.axiom)?;
    let (base_term, rhs_root) = match (ax, imp.direction) {
        (Axiom::SubClassOf(_, rhs), crate::population::certificate::Direction::Forward) => {
            (format!("({ax_hyp} {x} {hx})"), rhs)
        }
        (Axiom::EquivalentClasses(parts), crate::population::certificate::Direction::Forward)
            if parts.len() == 2 =>
        {
            (format!("(({ax_hyp} {x}).mp {hx})"), &parts[1])
        }
        (Axiom::EquivalentClasses(parts), crate::population::certificate::Direction::Reverse)
            if parts.len() == 2 =>
        {
            (format!("(({ax_hyp} {x}).mpr {hx})"), &parts[0])
        }
        _ => return None,
    };
    project_conjunct_path(base_term, rhs_root, &imp.conjuncts)
}

/// Collect distinct nominal individuals from a union/nominal tree (in deterministic order).
fn collect_nominal_cover(concept: &Concept, out: &mut Vec<IndividualName>) -> Option<()> {
    match concept {
        Concept::Nominal(ind) => {
            if !out.contains(ind) {
                out.push(*ind);
            }
            Some(())
        }
        Concept::Or(parts) if !parts.is_empty() => {
            for p in parts {
                collect_nominal_cover(p, out)?;
            }
            Some(())
        }
        _ => None,
    }
}

/// Emit Lean 4 proof term turning `h : cover(x)` into `∃ i : Fin n, x = noms i`.
fn emit_nominal_cover_case(
    concept: &Concept,
    h: &str,
    noms: &[IndividualName],
) -> Option<String> {
    match concept {
        Concept::Nominal(ind) => {
            let pos = noms.iter().position(|n| n == ind)?;
            Some(format!("⟨⟨{pos}, by omega⟩, by simpa [noms] using {h}⟩"))
        }
        Concept::Or(parts) if !parts.is_empty() => {
            if parts.len() == 1 {
                return emit_nominal_cover_case(&parts[0], h, noms);
            }
            // Right-associated `Or.elim` chain matching `parts.join(" ∨ ")`.
            let mut acc = emit_nominal_cover_case(parts.last()?, "hr", noms)?;
            for part in parts[..parts.len() - 1].iter().rev() {
                let left = emit_nominal_cover_case(part, "hl", noms)?;
                acc = format!("(Or.elim {h} (fun hl => {left}) (fun hr => {acc}))");
            }
            // Wait: for >= 3 parts the inner `Or.elim` must bind the previous `hr`, not `h`.
            // Build properly from right to left using fresh names `h0`, `h1`, ...
            let mut cur = format!("({h})");
            let mut prefix = String::new();
            let mut close = 0usize;
            for (idx, part) in parts.iter().enumerate() {
                if idx + 1 == parts.len() {
                    let body = emit_nominal_cover_case(part, &cur, noms)?;
                    prefix.push_str(&body);
                } else {
                    let hl = format!("hl_{idx}");
                    let hr = format!("hr_{idx}");
                    let left = emit_nominal_cover_case(part, &hl, noms)?;
                    prefix.push_str(&format!("(Or.elim {cur} (fun {hl} => {left}) (fun {hr} => "));
                    cur = hr;
                    close += 1;
                }
            }
            for _ in 0..close {
                prefix.push_str("))");
            }
            Some(prefix)
        }
        _ => None,
    }
}

/// Export a **zero-`sorry`, zero-custom-`axiom` core-`Init` Lean 4** certificate
/// replaying a verified finite-population cancellation proof (`population::VerifiedEmpty`)
/// directly from the source ontology's axioms.
///
/// The emitted namespace embeds the finite Pigeonhole Principle and injection
/// cancellation lemma (`Init`-only, zero imports) and proves `∀ x : Dom, ¬ C_claim x`.
#[must_use]
pub fn export_verified_population_cancellation_lean4(
    verified: &crate::population::certificate::VerifiedEmpty,
    theorem_name: &str,
) -> Option<String> {
    let cert = verified.certificate();
    let source = &cert.source;
    let interner = source.interner();

    // Collect unique support axioms in deterministic order.
    let mut support_ids: Vec<AxiomId> = verified.support().to_vec();
    support_ids.sort_by_key(|id| id.as_u32());
    support_ids.dedup();
    let mut ax_hyp_name: BTreeMap<AxiomId, String> = BTreeMap::new();
    let mut selected: Vec<(AxiomId, &Axiom)> = Vec::with_capacity(support_ids.len());
    for (idx, id) in support_ids.iter().enumerate() {
        let ax = source.axiom(*id)?;
        ax_hyp_name.insert(*id, format!("ax_{idx}"));
        selected.push((*id, ax));
    }

    // Collect vocabulary symbols.
    let mut vocab = UsedVocab::new();
    for (_, ax) in &selected {
        vocab.visit_axiom(ax);
    }
    vocab.concepts.insert(cert.claim);
    if !vocab.data_props.is_empty() {
        return None;
    }

    // Resolve disjoint union member S (cancellation target) and E (empty member).
    let cancel = &cert.cancellation;
    let union = &cancel.union;
    let whole = union.whole;
    let empty_member = cancel.empty_member;
    let target_s = cancel
        .cancellation_path
        .last()
        .map_or(whole, |inj| inj.requirement.to);
    let idx_s = union.members.iter().position(|&m| m == target_s)?;
    let idx_e = union.members.iter().position(|&m| m == empty_member)?;
    if idx_s == idx_e {
        return None;
    }

    // Locate the exact DisjointClasses axiom for (S, E) in `union.disjointness`.
    let (lo_i, hi_i) = if idx_s < idx_e {
        (idx_s, idx_e)
    } else {
        (idx_e, idx_s)
    };
    let mut pair_idx = 0usize;
    let mut disj_se_id = None;
    for i in 0..union.members.len() {
        for j in (i + 1)..union.members.len() {
            if i == lo_i && j == hi_i {
                disj_se_id = union.disjointness.get(pair_idx).copied();
            }
            pair_idx += 1;
        }
    }
    let disj_se_id = disj_se_id?;
    let Axiom::DisjointClasses(disj_parts) = source.axiom(disj_se_id)? else {
        return None;
    };
    let pos_s_in_disj = disj_parts
        .iter()
        .position(|c| matches!(c, Concept::Named(n) if *n == target_s))?;
    let pos_e_in_disj = disj_parts
        .iter()
        .position(|c| matches!(c, Concept::Named(n) if *n == empty_member))?;
    let disj_pair_total = disj_parts.len() * (disj_parts.len() - 1) / 2;
    let (d_lo, d_hi, d_swapped) = if pos_s_in_disj < pos_e_in_disj {
        (pos_s_in_disj, pos_e_in_disj, false)
    } else {
        (pos_e_in_disj, pos_s_in_disj, true)
    };
    let mut d_pair_pos = 0usize;
    'outer: for i in 0..disj_parts.len() {
        for j in (i + 1)..disj_parts.len() {
            if i == d_lo && j == d_hi {
                break 'outer;
            }
            d_pair_pos += 1;
        }
    }

    // Determine union equivalence orientation (`W ≡ Or(members)` vs `Or(members) ≡ W`).
    let Axiom::EquivalentClasses(union_eq_parts) = source.axiom(union.axiom)? else {
        return None;
    };
    let union_whole_first = match union_eq_parts.as_slice() {
        [Concept::Named(w), Concept::Or(_)] if *w == whole => true,
        [Concept::Or(_), Concept::Named(w)] if *w == whole => false,
        _ => return None,
    };

    // Extract nominal cover from `cancel.finite_bound`.
    let bound_rhs = {
        let ax = source.axiom(cancel.finite_bound.implication.axiom)?;
        let mut cur = match (ax, cancel.finite_bound.implication.direction) {
            (Axiom::SubClassOf(_, rhs), crate::population::certificate::Direction::Forward) => rhs,
            (Axiom::EquivalentClasses(parts), crate::population::certificate::Direction::Forward)
                if parts.len() == 2 =>
            {
                &parts[1]
            }
            (Axiom::EquivalentClasses(parts), crate::population::certificate::Direction::Reverse)
                if parts.len() == 2 =>
            {
                &parts[0]
            }
            _ => return None,
        };
        for &cidx in &cancel.finite_bound.implication.conjuncts {
            let Concept::And(ps) = cur else {
                return None;
            };
            cur = ps.get(cidx)?;
        }
        cur
    };
    let mut cover_noms: Vec<IndividualName> = Vec::new();
    collect_nominal_cover(bound_rhs, &mut cover_noms)?;
    if cover_noms.is_empty() {
        return None;
    }

    // Build Lean 4 file.
    let ns = sanitize_ident("SroiqKernel", theorem_name, 0);
    let ns_clean = ns.strip_suffix("_0").unwrap_or(&ns);
    let thm_ident = sanitize_ident("", theorem_name, 0);
    let thm_clean = thm_ident
        .trim_start_matches('_')
        .strip_suffix("_0")
        .unwrap_or(&thm_ident);
    let thm_name = if thm_clean.is_empty() {
        "population_empty"
    } else {
        thm_clean
    };

    let mut out = String::new();
    let _ = writeln!(
        out,
        "-- Auto-generated by SROIQ kernel_cert (Track 12: Population Cancellation)"
    );
    let _ = writeln!(
        out,
        "-- Target: Lean 4 (core Init only, zero Mathlib, zero gaps, zero custom assumptions)"
    );
    let _ = writeln!(out, "namespace {ns_clean}");
    out.push_str(
        r#"  private theorem fin_pigeonhole :
      ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
        ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
    | 0, f => Fin.elim0 (f ⟨0, by omega⟩)
    | n + 1, f => by
        by_cases hlast : ∃ i : Fin (n + 1), f ⟨i.val, by omega⟩ = f ⟨n + 1, by omega⟩
        · rcases hlast with ⟨i, hi⟩
          exact ⟨⟨i.val, by omega⟩, ⟨n + 1, by omega⟩, i.isLt, hi⟩
        · have hne_last : ∀ i : Fin (n + 1), f ⟨i.val, by omega⟩ ≠ f ⟨n + 1, by omega⟩ :=
            fun i heq => hlast ⟨i, heq⟩
          let val0 := (f ⟨n + 1, by omega⟩).val
          let punch : Fin (n + 1) → Fin n := fun i =>
            let v := (f ⟨i.val, by omega⟩).val
            if hlt : v < val0 then
              ⟨v, by have hv0 : val0 ≤ n := Nat.lt_succ_iff.mp (f ⟨n + 1, by omega⟩).isLt; omega⟩
            else
              ⟨v - 1, by have hne : v ≠ val0 := fun heq => hne_last i (Fin.ext heq); have hv : v < n + 1 := (f ⟨i.val, by omega⟩).isLt; omega⟩
          rcases fin_pigeonhole n punch with ⟨i, j, hij, hpunch⟩
          refine ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, ?_⟩
          apply Fin.ext
          have hval := congrArg Fin.val hpunch
          dsimp only [punch] at hval
          have hnei : (f ⟨i.val, by omega⟩).val ≠ val0 := fun heq => hne_last i (Fin.ext heq)
          have hnej : (f ⟨j.val, by omega⟩).val ≠ val0 := fun heq => hne_last j (Fin.ext heq)
          split at hval <;> split at hval <;> dsimp only at hval <;> omega

  private def iterFn {α : Type} (h : α → α) : Nat → α → α
    | 0, x => x
    | k + 1, x => h (iterFn h k x)

  private theorem iterFn_add {α : Type} (h : α → α) (a b : Nat) (x : α) :
      iterFn h (a + b) x = iterFn h a (iterFn h b x) := by
    induction a with
    | zero => simp [iterFn]
    | succ a ih => simp [iterFn, Nat.succ_add, ih]

  private theorem iterFn_cancel {α : Type} {h : α → α} (hinj : Function.Injective h) :
      ∀ (k : Nat) {x y : α}, iterFn h k x = iterFn h k y → x = y
    | 0, _, _, heq => heq
    | k + 1, _, _, heq => iterFn_cancel hinj k (hinj heq)

  private theorem pop_cancel_empty {Dom : Type} {W S E : Dom → Prop}
      (hS : ∀ x, S x → W x) (hE : ∀ x, E x → W x) (hDisj : ∀ x, S x → E x → False)
      {n : Nat} (e : {x // W x} → Fin n) (he : Function.Injective e)
      (g : {x // W x} → {x // S x}) (hg : Function.Injective g) : ∀ x, ¬ E x := by
    intro x hxE
    let h : {y // W y} → {y // W y} := fun y => ⟨(g y).val, hS _ (g y).property⟩
    have hh : Function.Injective h := fun a b hab =>
      hg (Subtype.ext (congrArg (Subtype.val : {y // W y} → Dom) hab))
    rcases fin_pigeonhole n (fun k : Fin (n + 1) => e (iterFn h k.val ⟨x, hE x hxE⟩)) with ⟨i, j, hij, heq⟩
    have hiter : iterFn h i.val ⟨x, hE x hxE⟩ = iterFn h j.val ⟨x, hE x hxE⟩ := he heq
    have hsplit : j.val = i.val + (j.val - i.val) := by omega
    rw [hsplit, iterFn_add] at hiter
    have hfix := iterFn_cancel hh i.val hiter
    have hpos : ∃ d, j.val - i.val = d + 1 := ⟨j.val - i.val - 1, by omega⟩
    rcases hpos with ⟨d, hd⟩
    rw [hd] at hfix
    have hval : (g (iterFn h d ⟨x, hE x hxE⟩)).val = x :=
      (congrArg (Subtype.val : {y // W y} → Dom) hfix).symm
    exact hDisj x (hval ▸ (g (iterFn h d ⟨x, hE x hxE⟩)).property) hxE

  private theorem inj_of_inc {Dom : Type} {A B : Dom → Prop} (hsub : ∀ x, A x → B x) :
      ∃ f : {x // A x} → {x // B x}, Function.Injective f :=
    ⟨fun x => ⟨x.val, hsub x.val x.property⟩, fun _ _ h =>
      Subtype.ext (congrArg (Subtype.val : {x // B x} → Dom) h)⟩

  private theorem inj_of_rel {Dom : Type} {A B : Dom → Prop} {R : Dom → Dom → Prop}
      (htot : ∀ x, A x → ∃ y, R x y ∧ B y)
      (hinvf : ∀ x₁ x₂ y, R x₁ y → R x₂ y → x₁ = x₂) :
      ∃ f : {x // A x} → {x // B x}, Function.Injective f := by
    classical
    refine ⟨fun x => ⟨Classical.choose (htot x.val x.property), (Classical.choose_spec (htot x.val x.property)).2⟩, ?_⟩
    intro x₁ x₂ heq
    have hy : Classical.choose (htot x₁.val x₁.property) = Classical.choose (htot x₂.val x₂.property) :=
      congrArg (Subtype.val : {x // B x} → Dom) heq
    have hr₁ := (Classical.choose_spec (htot x₁.val x₁.property)).1
    have hr₂ := (Classical.choose_spec (htot x₂.val x₂.property)).1
    rw [← hy] at hr₂
    exact Subtype.ext (hinvf x₁.val x₂.val _ hr₁ hr₂)

  private theorem embed_of_noms {Dom : Type} {B : Dom → Prop} {n : Nat}
      (noms : Fin n → Dom) (hcov : ∀ x, B x → ∃ i : Fin n, x = noms i) :
      ∃ e : {x // B x} → Fin n, Function.Injective e := by
    classical
    refine ⟨fun x => Classical.choose (hcov x.val x.property), ?_⟩
    intro x₁ x₂ heq
    dsimp only at heq
    have h₁ := Classical.choose_spec (hcov x₁.val x₁.property)
    have h₂ := Classical.choose_spec (hcov x₂.val x₂.property)
    exact Subtype.ext (by rw [h₁, h₂, heq])
"#,
    );

    let _ = writeln!(out, "  theorem {thm_name}");
    let _ = writeln!(out, "      (Dom : Type)");
    for &c in &vocab.concepts {
        let _ = writeln!(out, "      ({} : Dom → Prop)", c_ident(interner, c));
    }
    for &r in &vocab.roles {
        let _ = writeln!(out, "      ({} : Dom → Dom → Prop)", r_ident(interner, r));
    }
    for &ind in &vocab.individuals {
        let _ = writeln!(out, "      ({} : Dom)", ind_ident(interner, ind));
    }
    for (id, ax) in &selected {
        let hname = &ax_hyp_name[id];
        let prop = render_axiom_nodup(interner, ax)?;
        let _ = writeln!(out, "      ({hname} : {prop})");
    }
    let _ = writeln!(
        out,
        "      : ∀ x : Dom, ¬ {} x := by",
        c_ident(interner, cert.claim)
    );

    // 1. Emit `hS : ∀ x, S x → W x`, `hE : ∀ x, E x → W x`, and `hDisj : ∀ x, S x → E x → False`.
    let ax_union = &ax_hyp_name[&union.axiom];
    let dir_fn = if union_whole_first { "mpr" } else { "mp" };
    let inj_s = disj_inj("hx", idx_s, union.members.len());
    let inj_e = disj_inj("hx", idx_e, union.members.len());
    let _ = writeln!(
        out,
        "    have hS : ∀ x : Dom, {} x → {} x := fun x hx => ({ax_union} x).{dir_fn} ({inj_s})",
        c_ident(interner, target_s),
        c_ident(interner, whole)
    );
    let _ = writeln!(
        out,
        "    have hE : ∀ x : Dom, {} x → {} x := fun x hx => ({ax_union} x).{dir_fn} ({inj_e})",
        c_ident(interner, empty_member),
        c_ident(interner, whole)
    );
    let ax_disj_proj = conj_proj(&ax_hyp_name[&disj_se_id], d_pair_pos, disj_pair_total);
    if d_swapped {
        let _ = writeln!(
            out,
            "    have hDisj : ∀ x : Dom, {} x → {} x → False := fun x hs he => ({ax_disj_proj}) x he hs",
            c_ident(interner, target_s),
            c_ident(interner, empty_member)
        );
    } else {
        let _ = writeln!(
            out,
            "    have hDisj : ∀ x : Dom, {} x → {} x → False := {ax_disj_proj}",
            c_ident(interner, target_s),
            c_ident(interner, empty_member)
        );
    }

    // Helper to replay a path of `Injection` edges into an injective function `fn_name`.
    let emit_injection_path =
        |out: &mut String,
         tag: &str,
         start: ConceptName,
         edges: &[crate::population::certificate::Injection]|
         -> Option<()> {
            let mut cur_fn = format!("(id : {{x // {} x}} → {{x // {} x}})", c_ident(interner, start), c_ident(interner, start));
            let mut cur_inj = "(@Function.injective_id _)".to_owned();
            for (step_idx, edge) in edges.iter().enumerate() {
                let req = &edge.requirement;
                let from_c = c_ident(interner, req.from);
                let to_c = c_ident(interner, req.to);
                let ax_imp = &ax_hyp_name[&req.implication.axiom];
                let step_f = format!("{tag}_f_{step_idx}");
                let step_hf = format!("{tag}_hf_{step_idx}");
                match (req.role, &edge.injectivity) {
                    (None, None) => {
                        let rhs_term =
                            replay_implication_term(source, &req.implication, ax_imp, "x", "hx")?;
                        let _ = writeln!(
                            out,
                            "    rcases inj_of_inc (fun x (hx : {from_c} x) => {rhs_term}) with ⟨{step_f}, {step_hf}⟩"
                        );
                    }
                    (Some(role), Some(ev)) => {
                        let rhs_term =
                            replay_implication_term(source, &req.implication, ax_imp, "x", "hx")?;
                        let r_app_xy = render_role_app(interner, role, "x", "y");
                        // Determine whether RHS is `Exists` or `AtLeast(k >= 1)`.
                        let rhs_concept = {
                            let ax = source.axiom(req.implication.axiom)?;
                            let mut cur = match (ax, req.implication.direction) {
                                (Axiom::SubClassOf(_, r), _) => r,
                                (Axiom::EquivalentClasses(ps), crate::population::certificate::Direction::Forward) if ps.len() == 2 => &ps[1],
                                (Axiom::EquivalentClasses(ps), crate::population::certificate::Direction::Reverse) if ps.len() == 2 => &ps[0],
                                _ => return None,
                            };
                            for &cidx in &req.implication.conjuncts {
                                let Concept::And(ps) = cur else { return None };
                                cur = ps.get(cidx)?;
                            }
                            cur
                        };
                        let tot_proof = match rhs_concept {
                            Concept::Exists(_, _) => {
                                format!("fun x (hx : {from_c} x) => {rhs_term}")
                            }
                            Concept::AtLeast(k, _, _) if *k >= 1 => {
                                format!(
                                    "fun x (hx : {from_c} x) => by rcases ({rhs_term}) with ⟨ws, _, hlen, hmem⟩; cases ws with | nil => simp at hlen | cons y _ => exact ⟨y, hmem y (by simp)⟩"
                                )
                            }
                            _ => return None,
                        };
                        let ax_char = &ax_hyp_name[&ev.characteristic];
                        // Build `hinvf : ∀ x₁ x₂ y, R(x₁, y) → R(x₂, y) → x₁ = x₂` from `ax_char` (+ optional `ev.inverse`).
                        let (r_norm, inv_conv_1, inv_conv_2) = if let Some(inv_id) = ev.inverse {
                            let ax_inv = &ax_hyp_name[&inv_id];
                            let Axiom::InverseObjectProperties(a, b) = source.axiom(inv_id)? else {
                                return None;
                            };
                            if role == *a {
                                (b.invert(), format!("({ax_inv} x₁ y).mp hr₁"), format!("({ax_inv} x₂ y).mp hr₂"))
                            } else if role == a.invert() {
                                (*b, format!("({ax_inv} y x₁).mp hr₁"), format!("({ax_inv} y x₂).mp hr₂"))
                            } else if role == *b {
                                (a.invert(), format!("({ax_inv} y x₁).mpr hr₁"), format!("({ax_inv} y x₂).mpr hr₂"))
                            } else if role == b.invert() {
                                (*a, format!("({ax_inv} x₁ y).mpr hr₁"), format!("({ax_inv} x₂ y).mpr hr₂"))
                            } else {
                                return None;
                            }
                        } else {
                            (role, "hr₁".to_owned(), "hr₂".to_owned())
                        };
                        let invf_body = match source.axiom(ev.characteristic)? {
                            Axiom::InverseFunctionalObjectProperty(actual) if r_norm == *actual => {
                                format!("{ax_char} x₁ x₂ y ({inv_conv_1}) ({inv_conv_2})")
                            }
                            Axiom::FunctionalObjectProperty(actual) if r_norm.invert() == *actual => {
                                format!("{ax_char} y x₁ x₂ ({inv_conv_1}) ({inv_conv_2})")
                            }
                            _ => return None,
                        };
                        let _ = writeln!(
                            out,
                            "    rcases inj_of_rel (R := fun x y => {r_app_xy}) (B := {to_c}) ({tot_proof}) (fun x₁ x₂ y hr₁ hr₂ => {invf_body}) with ⟨{step_f}, {step_hf}⟩"
                        );
                    }
                    _ => return None,
                }
                let next_f = format!("{tag}_comp_{step_idx}");
                let next_hf = format!("{tag}_hcomp_{step_idx}");
                let _ = writeln!(out, "    let {next_f} := fun x => {step_f} ({cur_fn} x)");
                let _ = writeln!(
                    out,
                    "    have {next_hf} : Function.Injective {next_f} := fun a b hab => {cur_inj} ({step_hf} hab)"
                );
                cur_fn = next_f;
                cur_inj = next_hf;
            }
            let _ = writeln!(out, "    let {tag}_path := {cur_fn}");
            let _ = writeln!(
                out,
                "    have {tag}_hpath : Function.Injective {tag}_path := {cur_inj}"
            );
            Some(())
        };

    // 2. Finite path `W ↪ B` and nominal cover `B ↪ Fin n`.
    emit_injection_path(&mut out, "fin", whole, &cancel.finite_path)?;
    let n_noms = cover_noms.len();
    let _ = writeln!(out, "    let noms : Fin {n_noms} → Dom := fun i => match i.val with");
    for (idx, &ind) in cover_noms.iter().enumerate() {
        let _ = writeln!(out, "      | {idx} => {}", ind_ident(interner, ind));
    }
    let _ = writeln!(out, "      | _ => {}", ind_ident(interner, cover_noms[0]));
    let ax_bound = &ax_hyp_name[&cancel.finite_bound.implication.axiom];
    let bound_term = replay_implication_term(
        source,
        &cancel.finite_bound.implication,
        ax_bound,
        "x",
        "hx",
    )?;
    let cover_case = emit_nominal_cover_case(bound_rhs, "hcov_raw", &cover_noms)?;
    let _ = writeln!(
        out,
        "    rcases embed_of_noms (B := {}) noms (fun x hx => let hcov_raw := {bound_term}; {cover_case}) with ⟨e_nom, he_nom⟩",
        c_ident(interner, cancel.finite_bound.class)
    );
    let _ = writeln!(out, "    let e_all := fun x => e_nom (fin_path x)");
    let _ = writeln!(
        out,
        "    have he_all : Function.Injective e_all := fun a b hab => fin_hpath (he_nom hab)"
    );

    // 3. Cancellation path `W ↪ S` and empty conclusion `∀ x, ¬ E x`.
    emit_injection_path(&mut out, "can", whole, &cancel.cancellation_path)?;
    let _ = writeln!(
        out,
        "    have h_empty_0 : ∀ x : Dom, ¬ {} x := pop_cancel_empty hS hE hDisj e_all he_all can_path can_hpath",
        c_ident(interner, empty_member)
    );

    // 4. Backward propagation chain from `empty_member` to `cert.claim`.
    let mut cur_empty = "h_empty_0".to_owned();
    for (pidx, req) in cert.propagation.iter().rev().enumerate() {
        let next_empty = format!("h_empty_{}", pidx + 1);
        let ax_imp = &ax_hyp_name[&req.implication.axiom];
        let rhs_term = replay_implication_term(source, &req.implication, ax_imp, "x", "hx")?;
        let from_c = c_ident(interner, req.from);
        match req.role {
            None => {
                let _ = writeln!(
                    out,
                    "    have {next_empty} : ∀ x : Dom, ¬ {from_c} x := fun x hx => {cur_empty} x ({rhs_term})"
                );
            }
            Some(_) => {
                let rhs_concept = {
                    let ax = source.axiom(req.implication.axiom)?;
                    let mut cur = match (ax, req.implication.direction) {
                        (Axiom::SubClassOf(_, r), _) => r,
                        (
                            Axiom::EquivalentClasses(ps),
                            crate::population::certificate::Direction::Forward,
                        ) if ps.len() == 2 => &ps[1],
                        (
                            Axiom::EquivalentClasses(ps),
                            crate::population::certificate::Direction::Reverse,
                        ) if ps.len() == 2 => &ps[0],
                        _ => return None,
                    };
                    for &cidx in &req.implication.conjuncts {
                        let Concept::And(ps) = cur else { return None };
                        cur = ps.get(cidx)?;
                    }
                    cur
                };
                match rhs_concept {
                    Concept::Exists(_, _) => {
                        let _ = writeln!(
                            out,
                            "    have {next_empty} : ∀ x : Dom, ¬ {from_c} x := fun x hx => let ⟨y, _, hy⟩ := {rhs_term}; {cur_empty} y hy"
                        );
                    }
                    Concept::AtLeast(k, _, _) if *k >= 1 => {
                        let _ = writeln!(
                            out,
                            "    have {next_empty} : ∀ x : Dom, ¬ {from_c} x := fun x hx => by rcases ({rhs_term}) with ⟨ws, _, hlen, hmem⟩; cases ws with | nil => simp at hlen | cons y _ => exact {cur_empty} y (hmem y (by simp)).2"
                        );
                    }
                    _ => return None,
                }
            }
        }
        cur_empty = next_empty;
    }

    let _ = writeln!(out, "    exact {cur_empty}");
    let _ = writeln!(out, "end {ns_clean}");
    Some(out)
}

/// Emit a Lean 4 proof of `∀ x : Dom, lhs(x) ↔ rhs(x)` from a verified
/// `fibres::certificate::EqualityPath`.
fn emit_fibre_eq_path(
    out: &mut String,
    source: &Ontology,
    ax_hyp_name: &BTreeMap<AxiomId, String>,
    path: &crate::population::fibres::certificate::EqualityPath,
    name: &str,
) -> Option<()> {
    let interner = source.interner();
    let lhs_s = render_concept_nodup(interner, &path.from, "x", 0)?;
    let rhs_s = render_concept_nodup(interner, &path.to, "x", 0)?;
    let _ = writeln!(out, "    have {name} : ∀ x : Dom, {lhs_s} ↔ {rhs_s} := by");
    let _ = writeln!(out, "      intro x");
    if path.steps.is_empty() {
        let _ = writeln!(out, "      exact Iff.rfl");
        return Some(());
    }
    let mut cur_name = String::new();
    for (sidx, step) in path.steps.iter().enumerate() {
        let s_lhs = render_concept_nodup(interner, &step.from, "x", 0)?;
        let s_rhs = render_concept_nodup(interner, &step.to, "x", 0)?;
        let step_h = format!("hs_{sidx}");
        match step.reason {
            crate::population::fibres::certificate::EqualityReason::UnaryBoolean => {
                let _ = writeln!(
                    out,
                    "      have {step_h} : {s_lhs} ↔ {s_rhs} := Iff.rfl"
                );
            }
            crate::population::fibres::certificate::EqualityReason::Source(id) => {
                let Axiom::EquivalentClasses(parts) = source.axiom(id)? else {
                    return None;
                };
                let p_from = parts.iter().position(|c| c == &step.from)?;
                let p_to = parts.iter().position(|c| c == &step.to)?;
                let total = parts.len() * (parts.len() - 1) / 2;
                let (lo, hi, swapped) = if p_from < p_to {
                    (p_from, p_to, false)
                } else {
                    (p_to, p_from, true)
                };
                let mut pair_pos = 0usize;
                'outer: for i in 0..parts.len() {
                    for j in (i + 1)..parts.len() {
                        if i == lo && j == hi {
                            break 'outer;
                        }
                        pair_pos += 1;
                    }
                }
                let proj = conj_proj(&ax_hyp_name[&id], pair_pos, total);
                if swapped {
                    let _ = writeln!(
                        out,
                        "      have {step_h} : {s_lhs} ↔ {s_rhs} := (({proj}) x).symm"
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "      have {step_h} : {s_lhs} ↔ {s_rhs} := ({proj}) x"
                    );
                }
            }
        }
        if sidx == 0 {
            cur_name = step_h;
        } else {
            let next_c = format!("hc_{sidx}");
            let _ = writeln!(out, "      have {next_c} := Iff.trans {cur_name} {step_h}");
            cur_name = next_c;
        }
    }
    let _ = writeln!(out, "      exact {cur_name}");
    Some(())
}

/// Emit a Lean 4 proof of `∀ x y : Dom, from(x, y) ↔ to(x, y)` from a verified
/// `fibres::certificate::RoleEquality`.
fn emit_fibre_role_eq(
    out: &mut String,
    source: &Ontology,
    ax_hyp_name: &BTreeMap<AxiomId, String>,
    req: &crate::population::fibres::certificate::RoleEquality,
    name: &str,
) -> Option<()> {
    let interner = source.interner();
    let s_from = render_role_app(interner, req.from, "x", "y");
    let s_to = render_role_app(interner, req.to, "x", "y");
    if let Some(inv_id) = req.inverse_axiom {
        let ax_inv = &ax_hyp_name[&inv_id];
        let Axiom::InverseObjectProperties(a, b) = source.axiom(inv_id)? else {
            return None;
        };
        let proof = if req.from == *a && req.to == b.invert() {
            format!("fun x y => {ax_inv} x y")
        } else if req.from == a.invert() && req.to == *b {
            format!("fun x y => {ax_inv} y x")
        } else if req.from == *b && req.to == a.invert() {
            format!("fun x y => ({ax_inv} y x).symm")
        } else if req.from == b.invert() && req.to == *a {
            format!("fun x y => ({ax_inv} x y).symm")
        } else {
            return None;
        };
        let _ = writeln!(
            out,
            "    have {name} : ∀ x y : Dom, {s_from} ↔ {s_to} := {proof}"
        );
    } else {
        let _ = writeln!(
            out,
            "    have {name} : ∀ x y : Dom, {s_from} ↔ {s_to} := fun _ _ => Iff.rfl"
        );
    }
    Some(())
}

/// Export a **zero-`sorry`, zero-custom-`axiom` core-`Init` Lean 4** inconsistency
/// certificate (`: False`) replaying a verified functional fibre divisibility proof
/// (`population::fibres::certificate::Verified`) directly from the source ontology's axioms.
#[must_use]
pub fn export_verified_fibre_divisibility_lean4(
    verified: &crate::population::fibres::certificate::Verified,
    theorem_name: &str,
) -> Option<String> {
    let cert = verified.certificate();
    let source = &cert.source;
    let interner = source.interner();

    let Concept::Nominal(point_ind) = cert.point_is_singleton.to else {
        return None;
    };
    let Concept::Exists(fibre_role_on_part, fibre_filler) = &cert.partition.from else {
        return None;
    };
    let Concept::Exists(group_q, group_g) = &cert.partition.to else {
        return None;
    };
    if cert.point_degree.filler != Concept::Top || cert.group_degree.filler != Concept::Top {
        return None;
    }
    if cert.divisor == 0 || cert.dividend % cert.divisor == 0 {
        return None;
    }
    let _ = fibre_filler;

    // Collect unique support axioms.
    let mut support_ids: Vec<AxiomId> = verified.support().to_vec();
    support_ids.sort_by_key(|id| id.as_u32());
    support_ids.dedup();
    let mut ax_hyp_name: BTreeMap<AxiomId, String> = BTreeMap::new();
    let mut selected: Vec<(AxiomId, &Axiom)> = Vec::with_capacity(support_ids.len());
    for (idx, id) in support_ids.iter().enumerate() {
        let ax = source.axiom(*id)?;
        ax_hyp_name.insert(*id, format!("ax_{idx}"));
        selected.push((*id, ax));
    }

    let mut vocab = UsedVocab::new();
    for (_, ax) in &selected {
        vocab.visit_axiom(ax);
    }
    vocab.individuals.insert(point_ind);
    if !vocab.data_props.is_empty() {
        return None;
    }

    let ns = sanitize_ident("SroiqKernel", theorem_name, 0);
    let ns_clean = ns.strip_suffix("_0").unwrap_or(&ns);
    let thm_ident = sanitize_ident("", theorem_name, 0);
    let thm_clean = thm_ident
        .trim_start_matches('_')
        .strip_suffix("_0")
        .unwrap_or(&thm_ident);
    let thm_name = if thm_clean.is_empty() {
        "fibre_divisibility_inconsistent"
    } else {
        thm_clean
    };

    let mut out = String::new();
    let _ = writeln!(
        out,
        "-- Auto-generated by SROIQ kernel_cert (Track 12: Functional Fibre Divisibility)"
    );
    let _ = writeln!(
        out,
        "-- Target: Lean 4 (core Init only, zero Mathlib, zero gaps, zero custom assumptions)"
    );
    let _ = writeln!(out, "namespace {ns_clean}");
    out.push_str(
        r#"  private theorem nodup_le_of_sub {α : Type} [DecidableEq α] :
      ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
    | [], _, _, _ => Nat.zero_le _
    | a :: xs, ys, hnd, hsub => by
        have ha : a ∈ ys := hsub a (by simp)
        have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
        have ha_not_xs : a ∉ xs := (List.nodup_cons.mp hnd).1
        have hsub_erase : ∀ x ∈ xs, x ∈ ys.erase a := by
          intro x hx
          have hne : x ≠ a := fun h => ha_not_xs (h ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr (hsub x (by simp [hx]))
        have ih := nodup_le_of_sub hnd_xs hsub_erase
        have herase_len : (ys.erase a).length + 1 = ys.length := by
          have hlen := List.length_erase_of_mem ha
          have hpos : 0 < ys.length := List.length_pos_of_mem ha
          omega
        simp only [List.length_cons]
        omega

  private theorem len_filter_add {α : Type} (p : α → Bool) :
      ∀ (xs : List α), (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length
    | [] => rfl
    | a :: xs => by
        have ih := len_filter_add p xs
        cases hp : p a <;> simp [List.filter, hp] <;> omega

  private theorem filter_len_exact {Dom : Type} [DecidableEq Dom]
      {L : List Dom} (hnd : L.Nodup) (P : Dom → Prop) [DecidablePred P] {n : Nat}
      (hcov : ∀ x, P x → x ∈ L)
      (hmin : ∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, P y)
      (hmax : ∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, P y) → ys.length ≤ n) :
      (L.filter (fun x => decide (P x))).length = n := by
    let F := L.filter (fun x => decide (P x))
    have hle : F.length ≤ n := hmax F (hnd.filter _) (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2)
    rcases hmin with ⟨ys, hys_nd, hys_ge, hys_P⟩
    have hsub : ∀ y ∈ ys, y ∈ F := fun y hy => List.mem_filter.mpr ⟨hcov y (hys_P y hy), decide_eq_true (hys_P y hy)⟩
    exact Nat.le_antisymm hle (Nat.le_trans hys_ge (nodup_le_of_sub hys_nd hsub))

  private theorem fibre_dvd_aux {Dom : Type} (n : Nat) (hn : 0 < n) (q : Dom → Dom → Prop)
      (hfunc : ∀ x g₁ g₂, q x g₁ → q x g₂ → g₁ = g₂) :
      ∀ (k : Nat) (L : List Dom) (G : Dom → Prop),
        L.length ≤ k → L.Nodup →
        (∀ x ∈ L, ∃ g, G g ∧ q x g) →
        (∀ x g, G g → q x g → x ∈ L) →
        (∀ g, G g →
          (∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, q y g) ∧
          (∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, q y g) → ys.length ≤ n)) →
        n ∣ L.length
    | 0, L, _, hlen, _, _, _, _ => by rw [Nat.eq_zero_of_le_zero hlen]; exact ⟨0, by simp⟩
    | k + 1, L, G, hlen, hnd, htot, hcov, hdeg => by
        classical
        cases L with
        | nil => exact ⟨0, by simp⟩
        | cons a rest =>
            rcases htot a (by simp) with ⟨g₀, hGg₀, _⟩
            let p : Dom → Bool := fun x => decide (q x g₀)
            let F := (a :: rest).filter p
            let L' := (a :: rest).filter (fun x => !p x)
            have hsplit : F.length + L'.length = (a :: rest).length := len_filter_add p (a :: rest)
            have hF_len : F.length = n := by
              rcases hdeg g₀ hGg₀ with ⟨hmin, hmax⟩
              exact filter_len_exact hnd (fun x => q x g₀) (fun x hx => hcov x g₀ hGg₀ hx) hmin hmax
            have hL'_len : L'.length ≤ k := by omega
            let G' : Dom → Prop := fun g => G g ∧ g ≠ g₀
            have htot' : ∀ x ∈ L', ∃ g, G' g ∧ q x g := by
              intro x hx
              have hx0 := (List.mem_filter.mp hx).1
              have hnotg₀ : ¬ q x g₀ := by
                have hbf := (List.mem_filter.mp hx).2
                simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hbf
                exact hbf
              rcases htot x hx0 with ⟨g, hGg, hqxg⟩
              exact ⟨g, ⟨hGg, fun heq => hnotg₀ (heq ▸ hqxg)⟩, hqxg⟩
            have hcov' : ∀ x g, G' g → q x g → x ∈ L' := by
              intro x g ⟨hGg, hne⟩ hqxg
              have hnotg₀ : ¬ q x g₀ := fun hq0 => hne (hfunc x g g₀ hqxg hq0)
              exact List.mem_filter.mpr ⟨hcov x g hGg hqxg, by simp [p, hnotg₀]⟩
            rcases fibre_dvd_aux n hn q hfunc k L' G' hL'_len (hnd.filter _) htot' hcov' (fun g ⟨hGg, _⟩ => hdeg g hGg) with ⟨qc, hqc⟩
            refine ⟨qc + 1, ?_⟩
            rw [Nat.mul_add, Nat.mul_one]
            omega

  private theorem fibre_div_contra {Dom : Type} {m n : Nat} (hn : 0 < n) (hrem : m % n ≠ 0)
      (p₀ : Dom) (G : Dom → Prop) (r q : Dom → Dom → Prop)
      (hfunc : ∀ x g₁ g₂, q x g₁ → q x g₂ → g₁ = g₂)
      (hpt_min : ∃ L : List Dom, L.Nodup ∧ L.length ≥ m ∧ ∀ x ∈ L, r x p₀)
      (hpt_max : ∀ L : List Dom, L.Nodup → (∀ x ∈ L, r x p₀) → L.length ≤ m)
      (hpart : ∀ x, r x p₀ ↔ ∃ g, G g ∧ q x g)
      (hgrp_deg : ∀ g, G g →
        (∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ n ∧ ∀ y ∈ ys, q y g) ∧
        (∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, q y g) → ys.length ≤ n)) : False := by
    rcases hpt_min with ⟨L, hnd, hge, hL_r⟩
    have hlen : L.length = m := Nat.le_antisymm (hpt_max L hnd hL_r) hge
    have hL_all : ∀ x, r x p₀ → x ∈ L := fun x hrx => Classical.byContradiction fun hnot => by
      have hsub' : ∀ y ∈ (x :: L), r y p₀ := fun y hy =>
        (List.mem_cons.mp hy).elim (fun h => h ▸ hrx) (hL_r y)
      have := hpt_max (x :: L) (List.nodup_cons.mpr ⟨hnot, hnd⟩) hsub'
      simp only [List.length_cons] at this
      omega
    have hdvd := fibre_dvd_aux n hn q hfunc L.length L G (Nat.le_refl _) hnd
      (fun x hx => (hpart x).mp (hL_r x hx))
      (fun x g hGg hqxg => hL_all x ((hpart x).mpr ⟨g, hGg, hqxg⟩)) hgrp_deg
    rw [hlen] at hdvd
    exact hrem (Nat.mod_eq_zero_of_dvd hdvd)
"#,
    );

    let _ = writeln!(out, "  theorem {thm_name}");
    let _ = writeln!(out, "      (Dom : Type)");
    for &c in &vocab.concepts {
        let _ = writeln!(out, "      ({} : Dom → Prop)", c_ident(interner, c));
    }
    for &r in &vocab.roles {
        let _ = writeln!(out, "      ({} : Dom → Dom → Prop)", r_ident(interner, r));
    }
    for &ind in &vocab.individuals {
        let _ = writeln!(out, "      ({} : Dom)", ind_ident(interner, ind));
    }
    for (id, ax) in &selected {
        let hname = &ax_hyp_name[id];
        let prop = render_axiom_nodup(interner, ax)?;
        let _ = writeln!(out, "      ({hname} : {prop})");
    }
    let _ = writeln!(out, "      : False := by");

    // 1. Replay the four concept equality paths and three role equalities.
    emit_fibre_eq_path(&mut out, source, &ax_hyp_name, &cert.point_is_singleton, "heq_pt")?;
    emit_fibre_eq_path(&mut out, source, &ax_hyp_name, &cert.partition, "heq_part")?;
    emit_fibre_eq_path(
        &mut out,
        source,
        &ax_hyp_name,
        &cert.fibre_filler_is_singleton,
        "heq_ff",
    )?;
    emit_fibre_eq_path(&mut out, source, &ax_hyp_name, &cert.group_equality, "heq_grp")?;
    emit_fibre_role_eq(&mut out, source, &ax_hyp_name, &cert.fibre_role, "hreq_fib")?;
    emit_fibre_role_eq(&mut out, source, &ax_hyp_name, &cert.group_role, "hreq_grp")?;
    emit_fibre_role_eq(
        &mut out,
        source,
        &ax_hyp_name,
        &cert.functionality.role_equality,
        "hreq_func",
    )?;

    // Helper to extract `(min_term, max_term)` from a `Degree` given a subject witness term `subj_x` and `h_subj`.
    let extract_degree_terms = |deg: &crate::population::fibres::certificate::Degree,
                                x_var: &str,
                                h_subj: &str|
     -> Option<(String, String)> {
        let ax_id = deg.axiom;
        let ax_h = &ax_hyp_name[&ax_id];
        let ax = source.axiom(ax_id)?;
        let (base_term, restriction) = match (ax, &deg.source) {
            (Axiom::SubClassOf(_, r), crate::population::fibres::certificate::DegreeSource::SubClass) => {
                (format!("({ax_h} {x_var} {h_subj})"), r)
            }
            (
                Axiom::EquivalentClasses(parts),
                crate::population::fibres::certificate::DegreeSource::Equivalent {
                    subject,
                    restriction,
                },
            ) => {
                let total = parts.len() * (parts.len() - 1) / 2;
                let (lo, hi, swapped) = if subject < restriction {
                    (*subject, *restriction, false)
                } else {
                    (*restriction, *subject, true)
                };
                let mut pair_pos = 0usize;
                'outer: for i in 0..parts.len() {
                    for j in (i + 1)..parts.len() {
                        if i == lo && j == hi {
                            break 'outer;
                        }
                        pair_pos += 1;
                    }
                }
                let proj = conj_proj(ax_h, pair_pos, total);
                let dir = if swapped { "mpr" } else { "mp" };
                (format!("((({proj}) {x_var}).{dir} {h_subj})"), parts.get(*restriction)?)
            }
            (Axiom::ClassAssertion(r, _), crate::population::fibres::certificate::DegreeSource::Assertion) => {
                (ax_h.clone(), r)
            }
            _ => return None,
        };
        let min_t = project_conjunct_path(base_term.clone(), restriction, &deg.minimum_path)?;
        let max_t = project_conjunct_path(base_term, restriction, &deg.maximum_path)?;
        Some((min_t, max_t))
    };

    let p0_s = ind_ident(interner, point_ind);
    let g_prop_g = render_concept_nodup(interner, group_g, "g", 0)?;
    let r_part_xp0 = render_role_app(interner, *fibre_role_on_part, "x", &p0_s);
    let r_part_xy = render_role_app(interner, *fibre_role_on_part, "x", "y");
    let q_xy = render_role_app(interner, *group_q, "x", "y");
    let m = cert.dividend;
    let n = cert.divisor;

    // 2. Point degree at `p0_s`: convert `point_degree` (over `point_degree.role` from `p0_s` to `x`)
    //    into `r x p0_s` where `r := fibre_role_on_part` (linked via `hreq_fib : point_degree.role.invert() ↔ fibre_role_on_part`!).
    let (pt_min_t, pt_max_t) =
        extract_degree_terms(&cert.point_degree, &p0_s, &format!("((heq_pt {p0_s}).mpr rfl)"))?;
    // Check orientation of `cert.fibre_role`: `from` is `point_degree.role.invert()`, `to` is `fibre_role_on_part`.
    let _ = writeln!(
        out,
        "    have hpt_min : ∃ L : List Dom, L.Nodup ∧ L.length ≥ {m} ∧ ∀ x ∈ L, {r_part_xp0} := by"
    );
    let _ = writeln!(out, "      rcases ({pt_min_t}) with ⟨L, hnd, hge, hmem⟩");
    let _ = writeln!(
        out,
        "      exact ⟨L, hnd, hge, fun x hx => (hreq_fib x {p0_s}).mp (hmem x hx).1⟩"
    );
    let _ = writeln!(
        out,
        "    have hpt_max : ∀ L : List Dom, L.Nodup → (∀ x ∈ L, {r_part_xp0}) → L.length ≤ {m} := fun L hnd hmem => ({pt_max_t}) L hnd (fun x hx => ⟨(hreq_fib x {p0_s}).mpr (hmem x hx), trivial⟩)"
    );

    // 3. Partition: `∀ x, r x p0 ↔ ∃ g, G g ∧ q x g`.
    let _ = writeln!(
        out,
        "    have hpart : ∀ x : Dom, {r_part_xp0} ↔ ∃ g : Dom, ({g_prop_g}) ∧ {} := by",
        render_role_app(interner, *group_q, "x", "g")
    );
    let _ = writeln!(out, "      intro x");
    let _ = writeln!(out, "      constructor");
    let _ = writeln!(out, "      · intro hrx");
    let _ = writeln!(
        out,
        "        rcases (heq_part x).mp ⟨{p0_s}, hrx, (heq_ff {p0_s}).mpr rfl⟩ with ⟨g, hq, hg⟩"
    );
    let _ = writeln!(out, "        exact ⟨g, hg, hq⟩");
    let _ = writeln!(out, "      · rintro ⟨g, hg, hq⟩");
    let _ = writeln!(
        out,
        "        rcases (heq_part x).mpr ⟨g, hq, hg⟩ with ⟨y, hry, hy⟩"
    );
    let _ = writeln!(out, "        have hyeq : y = {p0_s} := (heq_ff y).mp hy");
    let _ = writeln!(out, "        exact hyeq ▸ hry");

    // 4. Functionality of `q`: `∀ x g₁ g₂, q x g₁ → q x g₂ → g₁ = g₂`.
    let ax_func = &ax_hyp_name[&cert.functionality.axiom];
    let _ = writeln!(
        out,
        "    have hfunc : ∀ x g₁ g₂ : Dom, {} → {} → g₁ = g₂ := fun x g₁ g₂ h1 h2 => {ax_func} x g₁ g₂ ((hreq_func x g₁).mp h1) ((hreq_func x g₂).mp h2)",
        render_role_app(interner, *group_q, "x", "g₁"),
        render_role_app(interner, *group_q, "x", "g₂")
    );

    // 5. Group degree on `G`: every `g` with `G g` has exact `n` distinct `q`-predecessors.
    let (grp_min_t, grp_max_t) =
        extract_degree_terms(&cert.group_degree, "g", "((heq_grp g).mp hg)")?;
    let _ = writeln!(
        out,
        "    have hgrp_deg : ∀ g : Dom, ({g_prop_g}) → (∃ ys : List Dom, ys.Nodup ∧ ys.length ≥ {n} ∧ ∀ y ∈ ys, {}) ∧ (∀ ys : List Dom, ys.Nodup → (∀ y ∈ ys, {}) → ys.length ≤ {n}) := by",
        render_role_app(interner, *group_q, "y", "g"),
        render_role_app(interner, *group_q, "y", "g")
    );
    let _ = writeln!(out, "      intro g hg");
    let _ = writeln!(out, "      constructor");
    let _ = writeln!(out, "      · rcases ({grp_min_t}) with ⟨ys, hnd, hge, hmem⟩");
    let _ = writeln!(
        out,
        "        exact ⟨ys, hnd, hge, fun y hy => (hreq_grp y g).mp (hmem y hy).1⟩"
    );
    let _ = writeln!(
        out,
        "      · exact fun ys hnd hmem => ({grp_max_t}) ys hnd (fun y hy => ⟨(hreq_grp y g).mpr (hmem y hy), trivial⟩)"
    );

    // 6. Close with `fibre_div_contra`!
    let _ = writeln!(
        out,
        "    exact fibre_div_contra (m := {m}) (n := {n}) (by omega) (by omega) {p0_s} (fun g => {g_prop_g}) (fun x y => {r_part_xy}) (fun x y => {q_xy}) hfunc hpt_min hpt_max hpart hgrp_deg"
    );
    let _ = writeln!(out, "end {ns_clean}");
    Some(out)
}
