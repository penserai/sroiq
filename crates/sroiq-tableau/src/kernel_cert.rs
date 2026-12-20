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

use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, DataPropertyName, FxMap, FxSet, IndividualName, Interner,
    Ontology, Role, SubRoleExpression,
};

use crate::explanation::Proof;

const MAX_BRANCH_DEPTH: usize = 10;
const MAX_PROOF_STEPS: usize = 320;
const MAX_WITNESS_NODES: usize = 24;
const MAX_EXPORTED_CARDINALITY: u32 = 6;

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
    /// `xsd:string` (`String`, length facets via `omega` + `OneOf`/equality via `decide`).
    String,
}

impl DataSort {
    fn lean_type(self) -> &'static str {
        match self {
            Self::Int => "Int",
            Self::Decimal => "Rat",
            Self::Bool => "Bool",
            Self::String => "String",
        }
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

fn parse_literal_for_sort(lit: &Literal, sort: DataSort) -> Option<DataVal> {
    match sort {
        DataSort::Int => parse_int_literal(lit).map(DataVal::IntLit),
        DataSort::Decimal => parse_decimal_rat(lit).map(DataVal::RatLit),
        DataSort::Bool => parse_bool_literal(lit).map(DataVal::BoolLit),
        DataSort::String => parse_string_literal(lit).map(DataVal::StringLit),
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
        _ => None,
    }
}

fn infer_literal_sort(lit: &Literal) -> Option<DataSort> {
    let sort = datatype_sort(&lit.datatype)?;
    parse_literal_for_sort(lit, sort)?;
    Some(sort)
}

/// Infer the `DataSort` of a `DataRange`. Returns `None` if unsupported/mixed,
/// `Some(None)` for empty sort-agnostic ranges (`OneOf([])`, `Intersection([])`, `Union([])`),
/// and `Some(Some(sort))` when a concrete sort is implied.
fn infer_datarange_sort(dr: &DataRange) -> Option<Option<DataSort>> {
    match dr {
        DataRange::Datatype(dt) => Some(Some(datatype_sort(dt)?)),
        DataRange::Restriction { base, facets } => {
            let base_sort = datatype_sort(base)?;
            match base_sort {
                DataSort::Int => {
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
                        parse_int_literal(lit)?;
                    }
                    Some(Some(DataSort::Int))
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
                        if !matches!(f, Facet::MinLength | Facet::MaxLength | Facet::Length) {
                            return None;
                        }
                        parse_length_facet_literal(lit)?;
                    }
                    Some(Some(DataSort::String))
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
                if let Some(s) = infer_datarange_sort(d)? {
                    acc = match acc {
                        None => Some(s),
                        Some(prev) => Some(unify_data_sort(prev, s)?),
                    };
                }
            }
            Some(acc)
        }
        DataRange::Complement(inner) => infer_datarange_sort(inner),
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

fn infer_concept_data_sorts(c: &Concept, sorts: &mut DataSortMap) -> Option<()> {
    match c {
        Concept::Not(inner) => infer_concept_data_sorts(inner, sorts),
        Concept::And(ps) | Concept::Or(ps) => {
            for p in ps {
                infer_concept_data_sorts(p, sorts)?;
            }
            Some(())
        }
        Concept::Exists(_, f)
        | Concept::Forall(_, f)
        | Concept::AtLeast(_, _, f)
        | Concept::AtMost(_, _, f) => infer_concept_data_sorts(f, sorts),
        Concept::DataSomeValuesFrom(dp, dr)
        | Concept::DataAllValuesFrom(dp, dr)
        | Concept::DataMinCardinality(_, dp, dr)
        | Concept::DataMaxCardinality(_, dp, dr) => {
            if let Some(s) = infer_datarange_sort(dr)? {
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
) -> Option<DataSortMap> {
    let mut sorts = DataSortMap::new();
    let mut sub_edges: Vec<(DataPropertyName, DataPropertyName)> = Vec::new();

    for &(_, ax) in selected {
        match ax {
            Axiom::SubClassOf(c, d) => {
                infer_concept_data_sorts(c, &mut sorts)?;
                infer_concept_data_sorts(d, &mut sorts)?;
            }
            Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                for c in cs {
                    infer_concept_data_sorts(c, &mut sorts)?;
                }
            }
            Axiom::ClassAssertion(c, _)
            | Axiom::ObjectPropertyDomain(_, c)
            | Axiom::ObjectPropertyRange(_, c)
            | Axiom::DataPropertyDomain(_, c) => {
                infer_concept_data_sorts(c, &mut sorts)?;
            }
            Axiom::DataPropertyAssertion(dp, _, lit)
            | Axiom::NegativeDataPropertyAssertion(dp, _, lit) => {
                let s = infer_literal_sort(lit)?;
                record_dp_sort(&mut sorts, *dp, s)?;
            }
            Axiom::DataPropertyRange(dp, dr) => {
                if let Some(s) = infer_datarange_sort(dr)? {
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
        infer_concept_data_sorts(c, &mut sorts)?;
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

    Some(sorts)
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

fn render_datarange_prop(dr: &DataRange, v: &str, sort: DataSort) -> Option<String> {
    match dr {
        DataRange::Datatype(dt) => match sort {
            DataSort::Int => render_int_datatype_prop(dt, v),
            DataSort::Decimal => {
                if *dt == Datatype::Decimal {
                    Some("True".to_owned())
                } else {
                    None
                }
            }
            DataSort::Bool => {
                if *dt == Datatype::Boolean {
                    Some("True".to_owned())
                } else {
                    None
                }
            }
            DataSort::String => {
                if *dt == Datatype::String {
                    Some("True".to_owned())
                } else {
                    None
                }
            }
        },
        DataRange::Restriction { base, facets } => match sort {
            DataSort::Int => {
                let mut parts = Vec::new();
                let base_prop = render_int_datatype_prop(base, v)?;
                if base_prop != "True" {
                    parts.push(base_prop);
                }
                for (facet, lit) in facets {
                    let n = parse_int_literal(lit)?;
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
                    let len = parse_length_facet_literal(lit)?;
                    match facet {
                        Facet::MinLength => parts.push(format!("(({len} : Nat) ≤ ({v}).length)")),
                        Facet::MaxLength => parts.push(format!("(({v}).length ≤ ({len} : Nat))")),
                        Facet::Length => parts.push(format!("(({v}).length = ({len} : Nat))")),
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
                parts.push(render_datarange_prop(d, v, sort)?);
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
                parts.push(render_datarange_prop(d, v, sort)?);
            }
            if parts.len() == 1 {
                Some(parts.remove(0))
            } else {
                Some(format!("({})", parts.join(" ∨ ")))
            }
        }
        DataRange::Complement(inner) => {
            Some(format!("(¬ {})", render_datarange_prop(inner, v, sort)?))
        }
    }
}

/// Evaluate whether a `DataRange` holds for a concrete `DataVal` literal.
fn eval_datarange(dr: &DataRange, val: &DataVal, sort: DataSort) -> Option<bool> {
    match dr {
        DataRange::Datatype(dt) => match (sort, val) {
            (DataSort::Int, DataVal::IntLit(n)) => {
                let (lo, hi) = datatype_int_bounds(dt)?;
                Some(lo.is_none_or(|a| *n >= a) && hi.is_none_or(|b| *n <= b))
            }
            (DataSort::Decimal, DataVal::RatLit(_)) => (*dt == Datatype::Decimal).then_some(true),
            (DataSort::Bool, DataVal::BoolLit(_)) => (*dt == Datatype::Boolean).then_some(true),
            (DataSort::String, DataVal::StringLit(_)) => (*dt == Datatype::String).then_some(true),
            _ => None,
        },
        DataRange::Restriction { base, facets } => match (sort, val) {
            (DataSort::Int, DataVal::IntLit(n)) => {
                let (lo, hi) = datatype_int_bounds(base)?;
                if !(lo.is_none_or(|a| *n >= a) && hi.is_none_or(|b| *n <= b)) {
                    return Some(false);
                }
                for (facet, lit) in facets {
                    let b = parse_int_literal(lit)?;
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
                    let bound = parse_length_facet_literal(lit)?;
                    let ok = match facet {
                        Facet::MinLength => slen >= bound,
                        Facet::MaxLength => slen <= bound,
                        Facet::Length => slen == bound,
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
                if !eval_datarange(d, val, sort)? {
                    return Some(false);
                }
            }
            Some(true)
        }
        DataRange::Union(ds) => {
            for d in ds {
                if eval_datarange(d, val, sort)? {
                    return Some(true);
                }
            }
            Some(false)
        }
        DataRange::Complement(inner) => Some(!eval_datarange(inner, val, sort)?),
    }
}

/// Conservative check whether a conjunction of integer `DataRange`s over a
/// variable `v` is provably unsatisfiable by linear integer arithmetic (`omega`).
fn int_ranges_unsat(ranges: &[DataRange]) -> bool {
    let mut lo: Option<i128> = None;
    let mut hi: Option<i128> = None;
    let mut one_of_sets: Vec<BTreeSet<i128>> = Vec::new();
    let mut excluded: BTreeSet<i128> = BTreeSet::new();

    fn collect(
        dr: &DataRange,
        lo: &mut Option<i128>,
        hi: &mut Option<i128>,
        one_of_sets: &mut Vec<BTreeSet<i128>>,
        excluded: &mut BTreeSet<i128>,
    ) {
        match dr {
            DataRange::Datatype(dt) => {
                if let Some((a, b)) = datatype_int_bounds(dt) {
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
                    lo,
                    hi,
                    one_of_sets,
                    excluded,
                );
                for (facet, lit) in facets {
                    if let Some(n) = parse_int_literal(lit) {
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
                    if let Some(n) = parse_int_literal(l) {
                        set.insert(n);
                    } else {
                        return;
                    }
                }
                one_of_sets.push(set);
            }
            DataRange::Intersection(ds) => {
                for d in ds {
                    collect(d, lo, hi, one_of_sets, excluded);
                }
            }
            DataRange::Complement(inner) => {
                if let DataRange::OneOf(lits) = inner.as_ref() {
                    for l in lits {
                        if let Some(n) = parse_int_literal(l) {
                            excluded.insert(n);
                        }
                    }
                }
            }
            DataRange::Union(_) => {}
        }
    }

    for dr in ranges {
        collect(dr, &mut lo, &mut hi, &mut one_of_sets, &mut excluded);
    }

    if let (Some(a), Some(b)) = (lo, hi) {
        if a > b {
            return true;
        }
        // Small closed interval where every integer is excluded.
        if b.saturating_sub(a) <= 64 {
            let mut any_sat = false;
            for v in a..=b {
                if !excluded.contains(&v)
                    && ranges
                        .iter()
                        .all(|dr| eval_datarange(dr, &DataVal::IntLit(v), DataSort::Int) == Some(true))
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
                && ranges
                    .iter()
                    .all(|dr| eval_datarange(dr, &DataVal::IntLit(*v), DataSort::Int) == Some(true))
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
fn find_bool_bound_clash(var: &str, bounds: &[(DataRange, String)]) -> Option<String> {
    let (_, h_false) = bounds
        .iter()
        .find(|(dr, _)| eval_datarange(dr, &DataVal::BoolLit(false), DataSort::Bool) == Some(false))?;
    let (_, h_true) = bounds
        .iter()
        .find(|(dr, _)| eval_datarange(dr, &DataVal::BoolLit(true), DataSort::Bool) == Some(false))?;
    Some(format!(
        "cases {var} with | false => exact absurd ({h_false}) (by decide) | true => exact absurd ({h_true}) (by decide)"
    ))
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
            render_concept_exact(interner, data_sorts, inner, x, depth + 1)?
        )),
        Concept::And(parts) => {
            if parts.is_empty() {
                Some("True".to_owned())
            } else if parts.len() == 1 {
                render_concept_exact(interner, data_sorts, &parts[0], x, depth + 1)
            } else {
                let mut rendered = Vec::with_capacity(parts.len());
                for p in parts {
                    rendered.push(render_concept_exact(interner, data_sorts, p, x, depth + 1)?);
                }
                Some(format!("({})", rendered.join(" ∧ ")))
            }
        }
        Concept::Or(parts) => {
            if parts.is_empty() {
                Some("False".to_owned())
            } else if parts.len() == 1 {
                render_concept_exact(interner, data_sorts, &parts[0], x, depth + 1)
            } else {
                let mut rendered = Vec::with_capacity(parts.len());
                for p in parts {
                    rendered.push(render_concept_exact(interner, data_sorts, p, x, depth + 1)?);
                }
                Some(format!("({})", rendered.join(" ∨ ")))
            }
        }
        Concept::Exists(r, filler) | Concept::AtLeast(1, r, filler) => Some(format!(
            "(∃ {y} : Dom, {} ∧ {})",
            render_role_app(interner, *r, x, &y),
            render_concept_exact(interner, data_sorts, filler, &y, depth + 1)?
        )),
        Concept::AtLeast(0, _, _) => Some("True".to_owned()),
        Concept::AtLeast(k, r, filler) if *k >= 2 && *k <= MAX_EXPORTED_CARDINALITY => {
            let k = *k as usize;
            let vars: Vec<String> = (0..k).map(|i| format!("y{depth}_{i}")).collect();
            let mut conj = Vec::with_capacity(2 * k + k * (k - 1) / 2);
            for yi in &vars {
                conj.push(render_role_app(interner, *r, x, yi));
                conj.push(render_concept_exact(
                    interner,
                    data_sorts,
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
        Concept::Forall(r, filler) => Some(format!(
            "(∀ {y} : Dom, {} → {})",
            render_role_app(interner, *r, x, &y),
            render_concept_exact(interner, data_sorts, filler, &y, depth + 1)?
        )),
        Concept::HasSelf(r) => Some(render_role_app(interner, *r, x, x)),
        Concept::AtMost(0, r, filler) => Some(format!(
            "(∀ {y} : Dom, {} → ¬ {})",
            render_role_app(interner, *r, x, &y),
            render_concept_exact(interner, data_sorts, filler, &y, depth + 1)?
        )),
        Concept::AtMost(1, r, filler) => Some(format!(
            "(∀ {y} {z} : Dom, {} → {} → {} → {} → {y} = {z})",
            render_role_app(interner, *r, x, &y),
            render_concept_exact(interner, data_sorts, filler, &y, depth + 1)?,
            render_role_app(interner, *r, x, &z),
            render_concept_exact(interner, data_sorts, filler, &z, depth + 1)?,
        )),
        Concept::AtMost(k, r, filler) if *k >= 2 && *k <= MAX_EXPORTED_CARDINALITY => {
            let n = (*k as usize) + 1;
            let vars: Vec<String> = (0..n).map(|i| format!("y{depth}_{i}")).collect();
            let mut prems = Vec::with_capacity(2 * n);
            for yi in &vars {
                prems.push(render_role_app(interner, *r, x, yi));
                prems.push(render_concept_exact(
                    interner,
                    data_sorts,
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
        Concept::DataSomeValuesFrom(dp, dr) | Concept::DataMinCardinality(1, dp, dr) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "(∃ {v} : {}, ({} {x} {v}) ∧ {})",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_datarange_prop(dr, &v, sort)?
            ))
        }
        Concept::DataAllValuesFrom(dp, dr) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "(∀ {v} : {}, ({} {x} {v}) → {})",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_datarange_prop(dr, &v, sort)?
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
                render_datarange_prop(dr, &v, sort)?
            ))
        }
        Concept::DataMaxCardinality(1, dp, dr) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "(∀ {v} {z} : {}, ({} {x} {v}) → {} → ({} {x} {z}) → {} → {v} = {z})",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_datarange_prop(dr, &v, sort)?,
                dp_ident(interner, *dp),
                render_datarange_prop(dr, &z, sort)?,
            ))
        }
        _ => None,
    }
}

fn render_axiom_exact(
    interner: &Interner,
    data_sorts: &DataSortMap,
    axiom: &Axiom,
) -> Option<String> {
    match axiom {
        Axiom::SubClassOf(c, d) => Some(format!(
            "∀ x : Dom, {} → {}",
            render_concept_exact(interner, data_sorts, c, "x", 0)?,
            render_concept_exact(interner, data_sorts, d, "x", 0)?
        )),
        Axiom::EquivalentClasses(cs) if cs.len() >= 2 => {
            let mut clauses = Vec::new();
            for pair in cs.windows(2) {
                clauses.push(format!(
                    "(∀ x : Dom, {} ↔ {})",
                    render_concept_exact(interner, data_sorts, &pair[0], "x", 0)?,
                    render_concept_exact(interner, data_sorts, &pair[1], "x", 0)?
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
                        render_concept_exact(interner, data_sorts, &cs[i], "x", 0)?,
                        render_concept_exact(interner, data_sorts, &cs[j], "x", 0)?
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
            render_concept_exact(interner, data_sorts, c, &ind_ident(interner, *a), 0)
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
            render_concept_exact(interner, data_sorts, c, "x", 0)?
        )),
        Axiom::ObjectPropertyRange(r, c) => Some(format!(
            "∀ x y : Dom, {} → {}",
            render_role_app(interner, *r, "x", "y"),
            render_concept_exact(interner, data_sorts, c, "y", 0)?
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
                render_concept_exact(interner, data_sorts, c, "x", 0)?
            ))
        }
        Axiom::DataPropertyRange(dp, dr) => {
            let sort = data_sorts.get(dp).copied().unwrap_or(DataSort::Int);
            Some(format!(
                "∀ (x : Dom) (v : {}), ({} x v) → {}",
                sort.lean_type(),
                dp_ident(interner, *dp),
                render_datarange_prop(dr, "v", sort)?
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
    RatLit(RatVal),
    BoolLit(bool),
    StringLit(String),
    Var(String),
}

impl DataVal {
    fn is_lit(&self) -> bool {
        !matches!(self, Self::Var(_))
    }

    fn render(&self) -> String {
        match self {
            Self::IntLit(n) => render_int_lit(*n),
            Self::RatLit(r) => r.render(),
            Self::BoolLit(b) => render_bool_lit(*b),
            Self::StringLit(s) => render_string_lit(s).expect("validated on parse"),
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
            Concept::AtLeast(k, r, filler) if *k >= 2 && *k <= MAX_EXPORTED_CARDINALITY => {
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
                        lit if eval_datarange(dr, lit, sort) == Some(true) => {
                            let tactic = if sort == DataSort::Int {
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
        // 6. Concrete datatype clashes (`Int`, `Decimal`/`Rat`, `Bool`, `String`).
        for ((v1, v2), heq) in &self.data_eqs {
            if v1.is_lit() && v2.is_lit() && v1 != v2 {
                return match v1 {
                    DataVal::IntLit(_) => Some("omega".to_owned()),
                    DataVal::RatLit(_) | DataVal::BoolLit(_) | DataVal::StringLit(_) => {
                        Some(format!("exact absurd ({heq}) (by decide)"))
                    }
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
                DataSort::Int => {
                    if int_ranges_unsat(&drs) {
                        return Some("omega".to_owned());
                    }
                }
                DataSort::Decimal => {
                    if let Some(closer) = find_decimal_bound_clash(bounds) {
                        return Some(closer);
                    }
                }
                DataSort::Bool => {
                    if let Some(closer) = find_bool_bound_clash(var, bounds) {
                        return Some(closer);
                    }
                }
                DataSort::String => {
                    if string_length_ranges_unsat(&drs) {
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
                        if eval_datarange(dr, v2, sort) == Some(false) {
                            return if sort == DataSort::Int {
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
                Concept::AtLeast(k, r, filler) if *k >= 2 && *k <= MAX_EXPORTED_CARDINALITY => {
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
                            let p_prop =
                                render_concept_exact(self.interner, self.data_sorts, p, t, 0)?;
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
                        let f_prop =
                            render_concept_exact(self.interner, self.data_sorts, filler, "y", 1)?;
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
                        let f_prop =
                            render_concept_exact(self.interner, self.data_sorts, filler, "y", 1)?;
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
                            lit if eval_datarange(dr, lit, sort) == Some(false) => {
                                let hn = self.fresh_hyp("hdr");
                                let hbot = self.fresh_hyp("hbot");
                                steps.push(BranchStep::Line(format!(
                                    "have {hn} := {h} {} ({d_hyp})",
                                    lit.render()
                                )));
                                let refuter = if sort == DataSort::Int {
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
                            lit if eval_datarange(dr, lit, sort) == Some(false) => {
                                let hn = self.fresh_hyp("hdr");
                                let hbot = self.fresh_hyp("hbot");
                                steps.push(BranchStep::Line(format!(
                                    "have {hn} := ({expr}) {from} {} ({d_hyp})",
                                    lit.render()
                                )));
                                let refuter = if sort == DataSort::Int {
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
                    let lhs_prop =
                        render_concept_exact(self.interner, self.data_sorts, lhs, t, 0)?;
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
                    let motive = render_concept_exact(self.interner, self.data_sorts, c, "_t", 0)?;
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

        // E2. Singleton `DataRange::OneOf([lit])` extraction & data-variable `Eq.subst` transport.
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
                        let motive = render_datarange_prop(&dr, "_v", sort)?;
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
                let first_prop = render_concept_exact(self.interner, self.data_sorts, first, t, 0)?;
                let rest_prop = render_concept_exact(self.interner, self.data_sorts, &rest, t, 0)?;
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
            if *k < 2 || *k > MAX_EXPORTED_CARDINALITY {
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
    axioms: &[(usize, &Axiom)],
) -> Option<LoadedAxiomState> {
    let mut rendered_params = Vec::with_capacity(axioms.len());
    let mut replay = Vec::new();
    let mut seed = ProofStateSeed::default();

    for &(ax_idx, ax) in axioms {
        let prop = render_axiom_exact(interner, data_sorts, ax)?;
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

fn emit_lean_theorem(
    interner: &Interner,
    data_sorts: &DataSortMap,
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
    build_goal: impl FnOnce(&DataSortMap) -> Option<String>,
    seed_goal: impl FnOnce(&mut ProofState<'_>),
    theorem_name: &str,
    preamble: &[String],
) -> Option<String> {
    let mut vocab = UsedVocab::new();
    for &(_, ax) in selected {
        vocab.visit_axiom(ax);
    }
    extra_vocab(&mut vocab);

    let data_sorts = infer_data_sorts(selected, extra_concepts, &vocab)?;
    let goal_type = build_goal(&data_sorts)?;
    let (replay, axiom_params, seed) = load_axioms_into_state(interner, &data_sorts, selected)?;
    let mut state = ProofState {
        interner,
        data_sorts: &data_sorts,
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
    Some(emit_lean_theorem(
        interner,
        &data_sorts,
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
        |_| Some("False".to_owned()),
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
        |data_sorts| {
            let sub_prop = render_concept_exact(interner, data_sorts, sub, "x0", 0)?;
            let sup_prop = render_concept_exact(interner, data_sorts, sup, "x0", 0)?;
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
        |data_sorts| render_concept_exact(interner, data_sorts, concept, &ind_s_for_goal, 0),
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
