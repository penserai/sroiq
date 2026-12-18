//! Unified Stratified Datalog + OWL 2 SWRL (`Axiom::DlSafeRule`) Engine
//! layered directly over Phase 2's packed columnar/CSR [`crate::rl::RlProgram`].
//!
//! # Architecture
//!
//! 1. **Tarjan SCC Stratification Analyzer** ([`StratifiedProgram::compile`]):
//!    builds the predicate dependency graph with positive (`weight = 0`) and
//!    negative/aggregate (`weight = 1`) edges, runs deterministic Tarjan
//!    strongly-connected-components analysis, rejects any unstratifiable cycle
//!    with [`StratifiedError::UnstratifiableCycle`], validates range-restriction
//!    (safety), and assigns minimum topological stratum indices `0..S`.
//! 2. **Rich Rule Language**:
//!    - Positive relational atoms, live OWL 2 RL class/role atoms reading
//!      directly from [`RlProgram`]'s packed `u32` columnar & CSR indexes
//!      (honoring `owl:sameAs`), and indexed data-property assertions.
//!    - Stratified negation-as-failure (`NOT`).
//!    - Grouped aggregates (`COUNT`, `COUNT DISTINCT`, `SUM`, `MIN`, `MAX`,
//!      `AVG`) with optional empty-group emission (enabling exact `minCount`
//!      compilation).
//!    - Built-in evaluators: arithmetic (`+`, `-`, `*`, `/`, `%`, `abs`),
//!      semantic comparisons (`=`, `!=`, `<`, `<=`, `>`, `>=`), XSD strings
//!      (`strlen`, `lower`, `upper`, `concat`, `contains`, `startsWith`,
//!      `endsWith`), linear-time NFA regex (`RegexMatch` with flags), XSD
//!      temporal (`DateBefore`, `DateAfter`, `DateEquals`, `DateDiffDays`),
//!      and RDF/SHACL type guards.
//!    - OWL 2 SWRL (`Axiom::DlSafeRule`) compilation directly into Stratum 0.
//! 3. **Stratum-by-Stratum Incremental FBF Maintenance**
//!    ([`StratifiedProgram::apply_delta`]):
//!    - Feeds OWL 2 RL ABox edits through Phase 2's `RlProgram::apply_delta`
//!      (microsecond FBF).
//!    - Propagates exact `(added, removed)` diffs stratum-by-stratum:
//!      - Unchanged strata are skipped in `O(1)`.
//!      - Pure positive strata run incremental semi-naive (add-only) or full
//!        DRed/FBF (D-step over-deletion, B-step 1-step backward re-derivation,
//!        F-step forward re-saturation).
//!      - Key-local NAF / aggregate strata (including all compiled SHACL Core
//!        violation rules) re-evaluate ONLY the `touched` key values in
//!        `O(|Δ_affected|)` time while preserving 100% parity with cold
//!        stratified evaluation.
//!
//! # Determinism
//!
//! Zero `std::collections::HashMap`/`HashSet`, zero `unsafe`: all relations
//! store canonical `BTreeSet`s and rules/strata execute in fixed index order.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::hash::{Hash, Hasher};

use smallvec::SmallVec;
use sroiq_syntax::datatype::{
    parse_temporal_bound, plain_literal_parts, regex_matches,
};
use sroiq_syntax::{
    Atom, Axiom, Concept, ConceptName, DataPropertyName, Datatype, DlSafeRule, FxMap, FxSet,
    IndividualName, Interner, Literal, Ontology, Polarity, Role, RoleName, Term,
};

use crate::rl::{RlDeltaOutcome, RlProgram};

#[path = "datalog_snapshot.rs"]
mod snapshot;

// ===================================================================== Values

/// Total-ordered, hashable finite `f64` wrapper (`-0.0` canonicalized to `0.0`).
#[derive(Copy, Clone, Debug)]
pub struct OrderedF64(f64);

impl OrderedF64 {
    /// Construct a finite canonical `OrderedF64`. Returns `None` for `NaN` or `±inf`.
    #[inline]
    #[must_use]
    pub fn new(v: f64) -> Option<Self> {
        if !v.is_finite() {
            return None;
        }
        Some(Self(if v == 0.0 { 0.0 } else { v }))
    }

    #[inline]
    #[must_use]
    pub fn get(self) -> f64 {
        self.0
    }
}

impl PartialEq for OrderedF64 {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.0.to_bits() == other.0.to_bits()
    }
}

impl Eq for OrderedF64 {}

impl Hash for OrderedF64 {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.to_bits().hash(state);
    }
}

impl PartialOrd for OrderedF64 {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OrderedF64 {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

/// A ground value flowing through Datalog tuples, aggregates, and built-ins.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DatalogValue {
    /// An interned OWL/RDF named (or anonymous) individual.
    Individual(IndividualName),
    /// Exact 64-bit signed integer.
    Int(i64),
    /// Canonical finite IEEE-754 double.
    Float(OrderedF64),
    /// Plain UTF-8 string.
    Str(String),
    /// Boolean value.
    Bool(bool),
    /// Full typed or language-tagged RDF literal.
    Literal(Literal),
}

fn cmp_literal_canonical(a: &Literal, b: &Literal) -> Ordering {
    (a.datatype.iri(), &a.lexical, &a.lang).cmp(&(b.datatype.iri(), &b.lexical, &b.lang))
}

impl Ord for DatalogValue {
    fn cmp(&self, other: &Self) -> Ordering {
        let rank = |v: &Self| -> u8 {
            match v {
                Self::Individual(_) => 0,
                Self::Int(_) => 1,
                Self::Float(_) => 2,
                Self::Str(_) => 3,
                Self::Bool(_) => 4,
                Self::Literal(_) => 5,
            }
        };
        match (self, other) {
            (Self::Individual(a), Self::Individual(b)) => a.cmp(b),
            (Self::Int(a), Self::Int(b)) => a.cmp(b),
            (Self::Float(a), Self::Float(b)) => a.cmp(b),
            (Self::Str(a), Self::Str(b)) => a.cmp(b),
            (Self::Bool(a), Self::Bool(b)) => a.cmp(b),
            (Self::Literal(a), Self::Literal(b)) => cmp_literal_canonical(a, b),
            _ => rank(self).cmp(&rank(other)),
        }
    }
}

impl PartialOrd for DatalogValue {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl DatalogValue {
    /// Construct a `DatalogValue::Float` if finite.
    #[must_use]
    pub fn float(v: f64) -> Option<Self> {
        OrderedF64::new(v).map(Self::Float)
    }

    /// Extract exact integer representation if integral (`Int` or integer-typed `Literal`).
    #[must_use]
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Int(n) => Some(*n),
            Self::Literal(lit) if lit.datatype.is_integer_family() => {
                lit.lexical.trim().parse::<i64>().ok()
            }
            _ => None,
        }
    }

    /// Extract numeric `f64` representation (`Int`, `Float`, or numeric XSD `Literal`).
    #[must_use]
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Self::Int(n) => Some(*n as f64),
            Self::Float(f) => Some(f.get()),
            Self::Literal(lit)
                if lit.datatype.is_integer_family()
                    || matches!(
                        lit.datatype,
                        Datatype::Decimal
                            | Datatype::Double
                            | Datatype::Float
                            | Datatype::OwlReal
                    ) =>
            {
                lit.lexical.trim().parse::<f64>().ok().filter(|v| v.is_finite())
            }
            _ => None,
        }
    }

    /// Extract lexical string form (resolving individual IRIs via `interner` when present).
    #[must_use]
    pub fn as_str_value(&self, interner: Option<&Interner>) -> String {
        match self {
            Self::Str(s) => s.clone(),
            Self::Int(n) => n.to_string(),
            Self::Float(f) => f.get().to_string(),
            Self::Bool(b) => b.to_string(),
            Self::Individual(ind) => interner
                .and_then(|i| i.resolve_individual(*ind))
                .map(str::to_owned)
                .unwrap_or_else(|| format!("ind:{}", ind.as_u32())),
            Self::Literal(lit) => {
                if lit.datatype == Datatype::PlainLiteral
                    && let Some((lex, _)) = plain_literal_parts(&lit.lexical)
                {
                    lex.to_owned()
                } else {
                    lit.lexical.clone()
                }
            }
        }
    }

    /// Extract RDF language tag if this is a language-tagged literal.
    #[must_use]
    pub fn lang_tag(&self) -> Option<String> {
        let Self::Literal(lit) = self else {
            return None;
        };
        if let Some(tag) = &lit.lang {
            return Some(tag.clone());
        }
        if lit.datatype == Datatype::PlainLiteral
            && let Some((_, Some(tag))) = plain_literal_parts(&lit.lexical)
        {
            return Some(tag.to_owned());
        }
        None
    }

    /// Parse temporal epoch-seconds (UTC) for `xsd:date`, `xsd:dateTime`, `xsd:dateTimeStamp`,
    /// or ISO-8601 string values (`YYYY-MM-DD` / `YYYY-MM-DDTHH:MM:SS[Z|±HH:MM]`).
    #[must_use]
    pub fn as_temporal_seconds(&self) -> Option<i64> {
        let raw = match self {
            Self::Str(s) => s.trim(),
            Self::Literal(lit) => lit.lexical.trim(),
            _ => return None,
        };
        parse_iso_temporal_seconds(raw)
    }

    /// Semantic ordering supporting cross-type numeric comparison (`Int` vs `Float` vs
    /// numeric `Literal`), temporal comparison (`xsd:date`/`xsd:dateTime`), and strings.
    #[must_use]
    pub fn cmp_semantic(&self, other: &Self, interner: Option<&Interner>) -> Option<Ordering> {
        // Exact integer fast path
        if let (Some(a), Some(b)) = (self.as_i64(), other.as_i64()) {
            return Some(a.cmp(&b));
        }
        // Numeric promotion
        if let (Some(a), Some(b)) = (self.as_f64(), other.as_f64()) {
            return a.partial_cmp(&b);
        }
        // Temporal comparison if both are temporal literals or parseable ISO dates
        let is_temporal_lit = |v: &Self| match v {
            Self::Literal(lit) => matches!(
                lit.datatype,
                Datatype::DateTime | Datatype::DateTimeStamp
            ) || matches!(&lit.datatype, Datatype::Custom(iri) if iri.ends_with("#date")),
            _ => false,
        };
        if is_temporal_lit(self) && is_temporal_lit(other) {
            if let (Some(ta), Some(tb)) = (self.as_temporal_seconds(), other.as_temporal_seconds()) {
                return Some(ta.cmp(&tb));
            }
        }
        // Same-kind fallback
        match (self, other) {
            (Self::Individual(a), Self::Individual(b)) => Some(a.cmp(b)),
            (Self::Bool(a), Self::Bool(b)) => Some(a.cmp(b)),
            (Self::Str(a), Self::Str(b)) => Some(a.cmp(b)),
            (Self::Str(a), Self::Literal(b)) => {
                Some(a.as_str().cmp(&Self::Literal(b.clone()).as_str_value(interner)))
            }
            (Self::Literal(a), Self::Str(b)) => {
                Some(Self::Literal(a.clone()).as_str_value(interner).as_str().cmp(b.as_str()))
            }
            (Self::Literal(a), Self::Literal(b)) => {
                if a.datatype == b.datatype {
                    Some(a.lexical.cmp(&b.lexical).then_with(|| a.lang.cmp(&b.lang)))
                } else {
                    Some(cmp_literal_canonical(a, b))
                }
            }
            _ => None,
        }
    }
}

/// Parse `YYYY-MM-DD` or full `xsd:dateTime`/`xsd:dateTimeStamp` into whole UTC seconds.
fn parse_iso_temporal_seconds(raw: &str) -> Option<i64> {
    // Handle `xsd:date` (`YYYY-MM-DD` with optional `Z` or `±HH:MM`) by promoting to midnight.
    if let Some(secs) = parse_ymd_date_seconds(raw) {
        return Some(secs);
    }
    // Try `sroiq_syntax`'s exact XSD dateTime parser first to validate lexical grammar.
    if let Some((coord, _)) = parse_temporal_bound(raw, false) {
        // Parse integer seconds from `TemporalCoordinate` debug/decimal or ISO fields.
        if let Some(secs) = parse_iso_datetime_seconds(raw) {
            return Some(secs);
        }
        let _ = coord;
    }
    parse_iso_datetime_seconds(raw)
}

fn parse_ymd_date_seconds(raw: &str) -> Option<i64> {
    if raw.contains('T') {
        return None;
    }
    let date_part = raw.strip_suffix('Z').unwrap_or(raw);
    let mut parts = date_part.split('-');
    let year: i64 = parts.next()?.parse().ok()?;
    let month: u32 = parts.next()?.parse().ok()?;
    let day: u32 = parts.next()?.parse().ok()?;
    if parts.next().is_some() || !(1..=12).contains(&month) || !(1..=31).contains(&day) {
        return None;
    }
    Some(days_from_civil(year, month, day) * 86_400)
}

fn parse_iso_datetime_seconds(raw: &str) -> Option<i64> {
    let (date_s, time_tz) = raw.split_once('T')?;
    let mut dparts = date_s.split('-');
    let year: i64 = dparts.next()?.parse().ok()?;
    let month: u32 = dparts.next()?.parse().ok()?;
    let day: u32 = dparts.next()?.parse().ok()?;
    if dparts.next().is_some() || !(1..=12).contains(&month) || !(1..=31).contains(&day) {
        return None;
    }

    let (time_part, tz_offset_secs) = if let Some(t) = time_tz.strip_suffix('Z') {
        (t, 0i64)
    } else if let Some(idx) = time_tz.rfind(['+', '-']) {
        let tz = &time_tz[idx..];
        let sign = if tz.starts_with('-') { -1i64 } else { 1i64 };
        let (th, tm) = tz[1..].split_once(':')?;
        let hh: i64 = th.parse().ok()?;
        let mm: i64 = tm.parse().ok()?;
        (&time_tz[..idx], sign * (hh * 3600 + mm * 60))
    } else {
        (time_tz, 0i64)
    };

    let mut tparts = time_part.split(':');
    let hour: i64 = tparts.next()?.parse().ok()?;
    let minute: i64 = tparts.next()?.parse().ok()?;
    let sec_str = tparts.next()?;
    if tparts.next().is_some() {
        return None;
    }
    let sec_whole = sec_str.split('.').next()?.parse::<i64>().ok()?;
    if !(0..=24).contains(&hour) || !(0..=59).contains(&minute) || !(0..=60).contains(&sec_whole) {
        return None;
    }
    let days = days_from_civil(year, month, day);
    Some(days * 86_400 + hour * 3600 + minute * 60 + sec_whole - tz_offset_secs)
}

/// Howard Hinnant's proleptic Gregorian days-since-1970-01-01 algorithm.
fn days_from_civil(y: i64, m: u32, d: u32) -> i64 {
    let y = y - i64::from(m <= 2);
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = (y - era * 400) as u64;
    let mp = if m > 2 { m - 3 } else { m + 9 } as u64;
    let doy = (153 * mp + 2) / 5 + u64::from(d) - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + (doe as i64) - 719_468
}

// ====================================================================== Rules

/// Interned relational predicate identifier inside a [`StratifiedProgram`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PredicateId(pub u32);

/// A variable or ground constant in a Datalog atom or built-in.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DatalogTerm {
    Var(u16),
    Const(DatalogValue),
}

impl DatalogTerm {
    #[inline]
    #[must_use]
    pub const fn var(id: u16) -> Self {
        Self::Var(id)
    }

    #[inline]
    #[must_use]
    pub const fn ind(ind: IndividualName) -> Self {
        Self::Const(DatalogValue::Individual(ind))
    }

    #[inline]
    #[must_use]
    pub const fn int(n: i64) -> Self {
        Self::Const(DatalogValue::Int(n))
    }

    #[inline]
    #[must_use]
    pub fn string(s: impl Into<String>) -> Self {
        Self::Const(DatalogValue::Str(s.into()))
    }

    #[inline]
    #[must_use]
    pub const fn literal(lit: Literal) -> Self {
        Self::Const(DatalogValue::Literal(lit))
    }
}

/// A ground tuple stored in a relational predicate.
pub type Tuple = SmallVec<[DatalogValue; 3]>;

/// A queryable positive or negated source atom referencing either a Datalog
/// relation, Phase 2's [`RlProgram`] class/role store, or the data-property store.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SourceAtom {
    /// Relational EDB/IDB predicate `P(t_1, ..., t_k)`.
    Rel(PredicateId, Vec<DatalogTerm>),
    /// Live OWL 2 RL class membership `C(x)` (reads Phase 2 `CompactClassStore`).
    RlClass(ConceptName, DatalogTerm),
    /// Live OWL 2 RL object-property edge `R(x, y)` (reads Phase 2 `CompactRoleStore`).
    RlRole(Role, DatalogTerm, DatalogTerm),
    /// Indexed RDF/OWL data-property assertion `P(x, lit)`.
    DataProp(DataPropertyName, DatalogTerm, DatalogTerm),
}

impl SourceAtom {
    fn vars(&self, out: &mut Vec<u16>) {
        let mut push_t = |t: &DatalogTerm| {
            if let DatalogTerm::Var(v) = t {
                out.push(*v);
            }
        };
        match self {
            Self::Rel(_, args) => {
                for a in args {
                    push_t(a);
                }
            }
            Self::RlClass(_, x) => push_t(x),
            Self::RlRole(_, x, y) | Self::DataProp(_, x, y) => {
                push_t(x);
                push_t(y);
            }
        }
    }

    fn contains_var(&self, target: u16) -> bool {
        let is_v = |t: &DatalogTerm| matches!(t, DatalogTerm::Var(v) if *v == target);
        match self {
            Self::Rel(_, args) => args.iter().any(is_v),
            Self::RlClass(_, x) => is_v(x),
            Self::RlRole(_, x, y) | Self::DataProp(_, x, y) => is_v(x) || is_v(y),
        }
    }
}

/// Supported grouped aggregate operators.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum DatalogAggregate {
    /// Count of all matching source tuples in the group (emits `Int(0)` if empty when `emit_on_empty`).
    Count,
    /// Count of distinct values of `agg_var` in the group.
    CountDistinct,
    /// Numeric sum of `agg_var` (`Int` if all integral, else `Float`).
    Sum,
    /// Minimum value of `agg_var` under semantic ordering.
    Min,
    /// Maximum value of `agg_var` under semantic ordering.
    Max,
    /// Arithmetic mean (`Float`) of `agg_var`.
    Avg,
}

/// Grouped aggregate body literal:
/// `target = op(agg_var : source) GROUP BY (group_by...)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct AggregateAtom {
    pub op: DatalogAggregate,
    pub source: SourceAtom,
    /// Variables that must already be bound before evaluating this aggregate.
    pub group_by: Vec<u16>,
    /// Variable inside `source` being aggregated (`None` allowed for `Count`).
    pub agg_var: Option<u16>,
    /// Output variable bound to the computed aggregate value.
    pub target: u16,
    /// If `true` and `op` is `Count`/`CountDistinct`/`Sum`, emit `Int(0)` when
    /// zero source tuples match the bound group key (used by SHACL `sh:minCount`).
    pub emit_on_empty: bool,
}

/// Declarative built-in guards and scalar computations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BuiltinOp {
    // ---- Arithmetic (binds `out`) ----
    Add(DatalogTerm, DatalogTerm, u16),
    Sub(DatalogTerm, DatalogTerm, u16),
    Mul(DatalogTerm, DatalogTerm, u16),
    Div(DatalogTerm, DatalogTerm, u16),
    Mod(DatalogTerm, DatalogTerm, u16),
    Abs(DatalogTerm, u16),

    // ---- Semantic comparisons (boolean guards) ----
    Eq(DatalogTerm, DatalogTerm),
    Neq(DatalogTerm, DatalogTerm),
    Lt(DatalogTerm, DatalogTerm),
    Le(DatalogTerm, DatalogTerm),
    Gt(DatalogTerm, DatalogTerm),
    Ge(DatalogTerm, DatalogTerm),

    // ---- String & regex ----
    StrLen(DatalogTerm, u16),
    ToLower(DatalogTerm, u16),
    ToUpper(DatalogTerm, u16),
    Concat(DatalogTerm, DatalogTerm, u16),
    Contains(DatalogTerm, DatalogTerm),
    StartsWith(DatalogTerm, DatalogTerm),
    EndsWith(DatalogTerm, DatalogTerm),
    RegexMatch {
        input: DatalogTerm,
        pattern: String,
        flags: Option<String>,
        negated: bool,
    },

    // ---- XSD temporal ----
    DateBefore(DatalogTerm, DatalogTerm),
    DateAfter(DatalogTerm, DatalogTerm),
    DateEquals(DatalogTerm, DatalogTerm),
    DateDiffDays(DatalogTerm, DatalogTerm, u16),

    // ---- RDF / SHACL type & value-set guards ----
    HasDatatype(DatalogTerm, Datatype),
    NotHasDatatype(DatalogTerm, Datatype),
    IsIndividual(DatalogTerm),
    IsLiteral(DatalogTerm),
    LangMatches(DatalogTerm, String),
    LangTag(DatalogTerm, u16),
    ValueIn(DatalogTerm, Vec<DatalogValue>),
    NotValueIn(DatalogTerm, Vec<DatalogValue>),
}

impl BuiltinOp {
    fn input_vars(&self) -> SmallVec<[u16; 3]> {
        let mut out = SmallVec::new();
        let mut add = |t: &DatalogTerm| {
            if let DatalogTerm::Var(v) = t {
                out.push(*v);
            }
        };
        match self {
            Self::Add(a, b, _)
            | Self::Sub(a, b, _)
            | Self::Mul(a, b, _)
            | Self::Div(a, b, _)
            | Self::Mod(a, b, _)
            | Self::Eq(a, b)
            | Self::Neq(a, b)
            | Self::Lt(a, b)
            | Self::Le(a, b)
            | Self::Gt(a, b)
            | Self::Ge(a, b)
            | Self::Concat(a, b, _)
            | Self::Contains(a, b)
            | Self::StartsWith(a, b)
            | Self::EndsWith(a, b)
            | Self::DateBefore(a, b)
            | Self::DateAfter(a, b)
            | Self::DateEquals(a, b)
            | Self::DateDiffDays(a, b, _) => {
                add(a);
                add(b);
            }
            Self::Abs(a, _)
            | Self::StrLen(a, _)
            | Self::ToLower(a, _)
            | Self::ToUpper(a, _)
            | Self::RegexMatch { input: a, .. }
            | Self::HasDatatype(a, _)
            | Self::NotHasDatatype(a, _)
            | Self::IsIndividual(a)
            | Self::IsLiteral(a)
            | Self::LangMatches(a, _)
            | Self::LangTag(a, _)
            | Self::ValueIn(a, _)
            | Self::NotValueIn(a, _) => add(a),
        }
        out
    }

    fn output_var(&self) -> Option<u16> {
        match self {
            Self::Add(_, _, o)
            | Self::Sub(_, _, o)
            | Self::Mul(_, _, o)
            | Self::Div(_, _, o)
            | Self::Mod(_, _, o)
            | Self::Abs(_, o)
            | Self::StrLen(_, o)
            | Self::ToLower(_, o)
            | Self::ToUpper(_, o)
            | Self::Concat(_, _, o)
            | Self::DateDiffDays(_, _, o)
            | Self::LangTag(_, o) => Some(*o),
            _ => None,
        }
    }
}

/// A body literal in a [`DatalogRule`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BodyLiteral {
    /// Positive atom.
    Pos(SourceAtom),
    /// Stratified negation-as-failure (`NOT atom`).
    Not(SourceAtom),
    /// Stratified grouped aggregate.
    Aggregate(AggregateAtom),
    /// Built-in guard or scalar function.
    Builtin(BuiltinOp),
}

/// Head atom derived by a [`DatalogRule`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DatalogHead {
    /// Relational IDB predicate tuple.
    Rel(PredicateId, Vec<DatalogTerm>),
    /// OWL 2 RL / SWRL class derivation (fed into Stratum 0 `RlProgram`).
    RlClass(ConceptName, DatalogTerm),
    /// OWL 2 RL / SWRL object-property derivation (fed into Stratum 0 `RlProgram`).
    RlRole(RoleName, DatalogTerm, DatalogTerm),
    /// OWL 2 RL / SWRL equality derivation (`owl:sameAs`).
    SameAs(DatalogTerm, DatalogTerm),
}

impl DatalogHead {
    fn vars(&self) -> SmallVec<[u16; 4]> {
        let mut out = SmallVec::new();
        let mut add = |t: &DatalogTerm| {
            if let DatalogTerm::Var(v) = t {
                out.push(*v);
            }
        };
        match self {
            Self::Rel(_, args) => {
                for a in args {
                    add(a);
                }
            }
            Self::RlClass(_, x) => add(x),
            Self::RlRole(_, x, y) | Self::SameAs(x, y) => {
                add(x);
                add(y);
            }
        }
        out
    }

    fn key_var(&self) -> Option<u16> {
        match self {
            Self::Rel(_, args) => match args.first() {
                Some(DatalogTerm::Var(v)) => Some(*v),
                _ => None,
            },
            Self::RlClass(_, DatalogTerm::Var(v))
            | Self::RlRole(_, DatalogTerm::Var(v), _)
            | Self::SameAs(DatalogTerm::Var(v), _) => Some(*v),
            _ => None,
        }
    }
}

/// A declarative stratified Datalog / SWRL rule.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DatalogRule {
    pub name: Option<String>,
    pub head: DatalogHead,
    pub body: Vec<BodyLiteral>,
}

// ===================================================================== Errors

/// Errors raised during stratification, safety validation, or execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StratifiedError {
    /// A cycle containing a `NOT` or `Aggregate` edge was detected by Tarjan SCC.
    UnstratifiableCycle { predicates: Vec<PredicateId> },
    /// A rule head, `NOT`, `group_by`, or built-in input variable is not range-restricted.
    UnsafeRule { rule_index: usize, unbound_var: u16 },
    /// A predicate was referenced with an arity different from its declaration.
    ArityMismatch {
        predicate: PredicateId,
        expected: usize,
        actual: usize,
    },
    /// Unknown predicate ID.
    UnknownPredicate(PredicateId),
    /// An RL/SWRL head rule attempted to depend negatively on an upper stratum.
    NonMonotonicRlHead { rule_index: usize },
    /// Underlying RL compilation failure.
    RlError(String),
}

impl fmt::Display for StratifiedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnstratifiableCycle { predicates } => {
                write!(f, "unstratifiable negative/aggregate cycle over {predicates:?}")
            }
            Self::UnsafeRule {
                rule_index,
                unbound_var,
            } => write!(
                f,
                "rule #{rule_index} is not range-restricted: variable v{unbound_var} is unbound"
            ),
            Self::ArityMismatch {
                predicate,
                expected,
                actual,
            } => write!(
                f,
                "predicate {predicate:?} expects arity {expected}, got {actual}"
            ),
            Self::UnknownPredicate(p) => write!(f, "unknown predicate {p:?}"),
            Self::NonMonotonicRlHead { rule_index } => write!(
                f,
                "rule #{rule_index} derives an OWL RL head from a negative/aggregate dependency"
            ),
            Self::RlError(msg) => write!(f, "RL engine error: {msg}"),
        }
    }
}

impl std::error::Error for StratifiedError {}

// =========================================================== Indexed Storage

#[derive(Clone, Debug)]
struct RelationMeta {
    name: String,
    arity: usize,
}

#[derive(Clone, Debug, Default)]
struct RelationStore {
    explicit: FxMap<Tuple, usize>,
    live: BTreeSet<Tuple>,
    by_col0: FxMap<DatalogValue, BTreeSet<Tuple>>,
    by_col1: FxMap<DatalogValue, BTreeSet<Tuple>>,
}

impl RelationStore {
    fn insert_live(&mut self, tuple: Tuple) -> bool {
        if !self.live.insert(tuple.clone()) {
            return false;
        }
        if let Some(v0) = tuple.first() {
            self.by_col0
                .entry(v0.clone())
                .or_default()
                .insert(tuple.clone());
        }
        if let Some(v1) = tuple.get(1) {
            self.by_col1.entry(v1.clone()).or_default().insert(tuple);
        }
        true
    }

    fn remove_live(&mut self, tuple: &Tuple) -> bool {
        if !self.live.remove(tuple) {
            return false;
        }
        if let Some(v0) = tuple.first()
            && let Some(set) = self.by_col0.get_mut(v0)
        {
            set.remove(tuple);
            if set.is_empty() {
                self.by_col0.swap_remove(v0);
            }
        }
        if let Some(v1) = tuple.get(1)
            && let Some(set) = self.by_col1.get_mut(v1)
        {
            set.remove(tuple);
            if set.is_empty() {
                self.by_col1.swap_remove(v1);
            }
        }
        true
    }

    fn clear_live(&mut self) {
        self.live.clear();
        self.by_col0.clear();
        self.by_col1.clear();
    }

    fn explicit_count(&self, tuple: &Tuple) -> usize {
        self.explicit.get(tuple).copied().unwrap_or(0)
    }

    fn add_explicit(&mut self, tuple: Tuple) -> bool {
        let cnt = self.explicit.entry(tuple).or_insert(0);
        *cnt += 1;
        *cnt == 1
    }

    fn matches_pattern(
        &self,
        args: &[DatalogTerm],
        env: &FxMap<u16, DatalogValue>,
        out: &mut Vec<Tuple>,
    ) {
        // Choose most selective index: col0 bound, else col1 bound, else full scan.
        let bound0 = args.first().and_then(|t| resolve_term(t, env));
        let bound1 = args.get(1).and_then(|t| resolve_term(t, env));

        let iter_slice: Option<&BTreeSet<Tuple>> = match (bound0, bound1) {
            (Some(v0), Some(v1)) => {
                let s0 = self.by_col0.get(&v0);
                let s1 = self.by_col1.get(&v1);
                match (s0, s1) {
                    (Some(a), Some(b)) => Some(if a.len() <= b.len() { a } else { b }),
                    _ => return,
                }
            }
            (Some(v0), None) => match self.by_col0.get(&v0) {
                Some(s) => Some(s),
                None => return,
            },
            (None, Some(v1)) => match self.by_col1.get(&v1) {
                Some(s) => Some(s),
                None => return,
            },
            (None, None) => Some(&self.live),
        };

        if let Some(candidates) = iter_slice {
            for t in candidates {
                if tuple_matches_terms(t, args, env) {
                    out.push(t.clone());
                }
            }
        }
    }

    fn contains_bound(&self, tuple: &Tuple) -> bool {
        self.live.contains(tuple)
    }
}

/// Compact multiset store for RDF/OWL `DataPropertyAssertion(p, s, lit)` facts.
#[derive(Clone, Debug, Default)]
pub struct DataPropertyStore {
    explicit: FxMap<(DataPropertyName, IndividualName, Literal), usize>,
    by_prop_subj: FxMap<(DataPropertyName, IndividualName), FxSet<Literal>>,
    by_prop: FxMap<DataPropertyName, FxSet<(IndividualName, Literal)>>,
    by_subj: FxMap<IndividualName, FxSet<(DataPropertyName, Literal)>>,
}

impl DataPropertyStore {
    /// Insert one explicit occurrence; returns `true` iff this fact became newly live.
    pub fn add(&mut self, prop: DataPropertyName, subj: IndividualName, lit: Literal) -> bool {
        let key = (prop, subj, lit.clone());
        let cnt = self.explicit.entry(key).or_insert(0);
        *cnt += 1;
        if *cnt == 1 {
            self.by_prop_subj
                .entry((prop, subj))
                .or_default()
                .insert(lit.clone());
            self.by_prop
                .entry(prop)
                .or_default()
                .insert((subj, lit.clone()));
            self.by_subj.entry(subj).or_default().insert((prop, lit));
            true
        } else {
            false
        }
    }

    /// Remove one explicit occurrence; returns `true` iff this fact dropped to count 0.
    pub fn remove(&mut self, prop: DataPropertyName, subj: IndividualName, lit: &Literal) -> bool {
        let key = (prop, subj, lit.clone());
        let Some(cnt) = self.explicit.get_mut(&key) else {
            return false;
        };
        if *cnt > 1 {
            *cnt -= 1;
            return false;
        }
        self.explicit.swap_remove(&key);
        if let Some(s) = self.by_prop_subj.get_mut(&(prop, subj)) {
            s.swap_remove(lit);
            if s.is_empty() {
                self.by_prop_subj.swap_remove(&(prop, subj));
            }
        }
        if let Some(s) = self.by_prop.get_mut(&prop) {
            s.swap_remove(&(subj, lit.clone()));
            if s.is_empty() {
                self.by_prop.swap_remove(&prop);
            }
        }
        if let Some(s) = self.by_subj.get_mut(&subj) {
            s.swap_remove(&(prop, lit.clone()));
            if s.is_empty() {
                self.by_subj.swap_remove(&subj);
            }
        }
        true
    }

    #[must_use]
    pub fn contains(&self, prop: DataPropertyName, subj: IndividualName, lit: &Literal) -> bool {
        self.by_prop_subj
            .get(&(prop, subj))
            .is_some_and(|s| s.contains(lit))
    }

    pub fn values_of(&self, prop: DataPropertyName, subj: IndividualName) -> impl Iterator<Item = &Literal> {
        self.by_prop_subj
            .get(&(prop, subj))
            .into_iter()
            .flat_map(|s| s.iter())
    }

    pub fn pairs_of(&self, prop: DataPropertyName) -> impl Iterator<Item = &(IndividualName, Literal)> {
        self.by_prop.get(&prop).into_iter().flat_map(|s| s.iter())
    }

    pub fn all_for_subject(
        &self,
        subj: IndividualName,
    ) -> impl Iterator<Item = &(DataPropertyName, Literal)> {
        self.by_subj.get(&subj).into_iter().flat_map(|s| s.iter())
    }

    pub fn all_properties(&self) -> impl Iterator<Item = DataPropertyName> + '_ {
        self.by_prop.keys().copied()
    }
}

// =========================================================== Stratification

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum DepEdgeKind {
    Positive,
    NegOrAgg,
}

/// Compiled execution plan for one stratum.
#[derive(Clone, Debug)]
pub struct StratumPlan {
    /// Stratum rank (`0` = lowest).
    pub index: usize,
    /// Predicates computed in this stratum.
    pub predicates: Vec<PredicateId>,
    /// Indices into `StratifiedProgram::rules` belonging to this stratum.
    pub rule_indices: Vec<usize>,
    /// `true` iff any rule in this stratum uses `Not` or `Aggregate`.
    pub has_non_monotonic: bool,
    /// `true` iff any rule in this stratum reads a predicate computed in this same stratum.
    pub is_recursive: bool,
    /// `true` iff EVERY rule in this stratum is non-recursive and key-local on
    /// head argument 0 (enables exact `O(|Δ_affected|)` localized re-evaluation!).
    pub is_key_local: bool,
    /// Dependency sets for O(1) skip when a delta does not touch this stratum.
    pub dep_preds: FxSet<PredicateId>,
    pub dep_rl_classes: FxSet<ConceptName>,
    pub dep_rl_roles: FxSet<RoleName>,
    pub dep_data_props: FxSet<DataPropertyName>,
}

/// Complete compiled stratification plan produced by Tarjan SCC analysis.
#[derive(Clone, Debug)]
pub struct StratificationPlan {
    pub strata: Vec<StratumPlan>,
    pub predicate_stratum: Vec<usize>,
    /// Indices of SWRL / RL-head rules operating in Stratum 0 alongside `RlProgram`.
    pub rl_head_rules: Vec<usize>,
}

// ================================================================ Delta I/O

/// Input delta batch for [`StratifiedProgram::apply_delta`].
#[derive(Clone, Debug, Default)]
pub struct DatalogDeltaInput {
    pub rl_adds: Vec<Axiom>,
    pub rl_removes: Vec<Axiom>,
    pub data_adds: Vec<(DataPropertyName, IndividualName, Literal)>,
    pub data_removes: Vec<(DataPropertyName, IndividualName, Literal)>,
    pub edb_adds: Vec<(PredicateId, Tuple)>,
    pub edb_removes: Vec<(PredicateId, Tuple)>,
}

/// Exact incremental diff produced by [`StratifiedProgram::apply_delta`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DatalogDeltaOutcome {
    pub rl_outcome: RlDeltaOutcome,
    pub added_tuples: BTreeMap<PredicateId, BTreeSet<Tuple>>,
    pub removed_tuples: BTreeMap<PredicateId, BTreeSet<Tuple>>,
    pub strata_evaluated: usize,
    pub strata_skipped: usize,
    pub localized_key_evals: usize,
}

// ======================================================== StratifiedProgram

/// Unified Stratified Datalog + OWL 2 RL + SWRL incremental reasoning engine.
#[derive(Clone, Debug)]
pub struct StratifiedProgram {
    rl: RlProgram,
    data_props: DataPropertyStore,
    interner: Option<Interner>,
    predicates: Vec<RelationMeta>,
    pred_by_name: FxMap<String, PredicateId>,
    relations: Vec<RelationStore>,
    rules: Vec<DatalogRule>,
    plan: Option<StratificationPlan>,
    evaluated: bool,
    /// Track RL facts derived by SWRL rules so deletions can cleanly retract them.
    swrl_derived_classes: BTreeSet<(ConceptName, IndividualName)>,
    swrl_derived_roles: BTreeSet<(RoleName, IndividualName, IndividualName)>,
    swrl_derived_same: BTreeSet<(IndividualName, IndividualName)>,
}

impl Default for StratifiedProgram {
    fn default() -> Self {
        Self::new()
    }
}

impl StratifiedProgram {
    /// Create an empty stratified program with an empty OWL 2 RL store.
    #[must_use]
    pub fn new() -> Self {
        Self {
            rl: RlProgram::default(),
            data_props: DataPropertyStore::default(),
            interner: None,
            predicates: Vec::new(),
            pred_by_name: FxMap::default(),
            relations: Vec::new(),
            rules: Vec::new(),
            plan: None,
            evaluated: false,
            swrl_derived_classes: BTreeSet::new(),
            swrl_derived_roles: BTreeSet::new(),
            swrl_derived_same: BTreeSet::new(),
        }
    }

    /// Build a [`StratifiedProgram`] from an OWL 2 RL + SWRL (`Axiom::DlSafeRule`)
    /// + data-property [`Ontology`].
    ///
    /// - All RL-compatible axioms populate the Phase 2 columnar/CSR `RlProgram`.
    /// - All `DataPropertyAssertion` axioms populate the indexed `DataPropertyStore`.
    /// - All `Axiom::DlSafeRule` (SWRL) axioms compile directly into Stratum 0
    ///   Datalog rules that feed seamlessly into `RlProgram`.
    pub fn from_ontology(ontology: &Ontology) -> Result<Self, StratifiedError> {
        // Partition out DataPropertyAssertion & DlSafeRule so `RlProgram` sees
        // the pure RL subset without rejecting SWRL or data assertions.
        let mut rl_ont = Ontology::with_interner(ontology.interner().clone());
        let mut data_props = DataPropertyStore::default();
        let mut swrl_rules: Vec<DlSafeRule> = Vec::new();
        let mut data_subprops: Vec<(DataPropertyName, DataPropertyName)> = Vec::new();

        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::DataPropertyAssertion(p, s, lit) => {
                    data_props.add(*p, *s, lit.clone());
                }
                Axiom::SubDataPropertyOf(sub, sup) => {
                    data_subprops.push((*sub, *sup));
                }
                Axiom::EquivalentDataProperties(ps) => {
                    for w in ps.windows(2) {
                        data_subprops.push((w[0], w[1]));
                        data_subprops.push((w[1], w[0]));
                    }
                }
                Axiom::DlSafeRule(rule) => {
                    swrl_rules.push(rule.clone());
                }
                Axiom::DataPropertyDomain(_, _)
                | Axiom::DataPropertyRange(_, _)
                | Axiom::FunctionalDataProperty(_)
                | Axiom::DisjointDataProperties(_)
                | Axiom::NegativeDataPropertyAssertion(_, _, _)
                | Axiom::DatatypeDefinition(_, _) => {
                    // Tracked at the ontology/SHACL/DL layer; skip in pure object RL.
                }
                other => {
                    rl_ont.add_axiom(other.clone());
                }
            }
        }

        // Propagate simple SubDataPropertyOf hierarchy into `data_props`.
        if !data_subprops.is_empty() {
            let mut changed = true;
            while changed {
                changed = false;
                let mut to_add = Vec::new();
                for &(sub, sup) in &data_subprops {
                    for (subj, lit) in data_props.pairs_of(sub) {
                        if !data_props.contains(sup, *subj, lit) {
                            to_add.push((sup, *subj, lit.clone()));
                        }
                    }
                }
                for (sup, subj, lit) in to_add {
                    if data_props.add(sup, subj, lit) {
                        changed = true;
                    }
                }
            }
        }

        let rl = RlProgram::from_ontology(&rl_ont)
            .map_err(|e| StratifiedError::RlError(e.to_string()))?;

        let mut prog = Self {
            rl,
            data_props,
            interner: Some(ontology.interner().clone()),
            predicates: Vec::new(),
            pred_by_name: FxMap::default(),
            relations: Vec::new(),
            rules: Vec::new(),
            plan: None,
            evaluated: false,
            swrl_derived_classes: BTreeSet::new(),
            swrl_derived_roles: BTreeSet::new(),
            swrl_derived_same: BTreeSet::new(),
        };

        for (idx, swrl) in swrl_rules.iter().enumerate() {
            prog.compile_swrl_rule(swrl, Some(format!("swrl_{idx}")))?;
        }
        Ok(prog)
    }

    /// Wrap an already-built (and optionally already-saturated) Phase 2 [`RlProgram`].
    #[must_use]
    pub fn from_rl_program(rl: RlProgram, interner: Option<Interner>) -> Self {
        Self {
            rl,
            data_props: DataPropertyStore::default(),
            interner,
            predicates: Vec::new(),
            pred_by_name: FxMap::default(),
            relations: Vec::new(),
            rules: Vec::new(),
            plan: None,
            evaluated: false,
            swrl_derived_classes: BTreeSet::new(),
            swrl_derived_roles: BTreeSet::new(),
            swrl_derived_same: BTreeSet::new(),
        }
    }

    /// Attach or update the [`Interner`] used for IRI resolution in string built-ins.
    pub fn set_interner(&mut self, interner: Interner) {
        self.interner = Some(interner);
    }

    /// Read-only access to the underlying Phase 2 [`RlProgram`].
    #[inline]
    #[must_use]
    pub fn rl(&self) -> &RlProgram {
        &self.rl
    }

    /// Mutable access to the underlying Phase 2 [`RlProgram`] (invalidates cached evaluation).
    #[inline]
    pub fn rl_mut(&mut self) -> &mut RlProgram {
        self.evaluated = false;
        &mut self.rl
    }

    /// Read-only access to the indexed [`DataPropertyStore`].
    #[inline]
    #[must_use]
    pub fn data_props(&self) -> &DataPropertyStore {
        &self.data_props
    }

    /// Read-only access to the optional [`Interner`].
    #[inline]
    #[must_use]
    pub fn interner(&self) -> Option<&Interner> {
        self.interner.as_ref()
    }

    /// Intern (or fetch) a relational predicate with fixed `arity`.
    pub fn intern_predicate(
        &mut self,
        name: impl Into<String>,
        arity: usize,
    ) -> Result<PredicateId, StratifiedError> {
        let name = name.into();
        if let Some(&id) = self.pred_by_name.get(&name) {
            let expected = self.predicates[id.0 as usize].arity;
            if expected != arity {
                return Err(StratifiedError::ArityMismatch {
                    predicate: id,
                    expected,
                    actual: arity,
                });
            }
            return Ok(id);
        }
        let id = PredicateId(u32::try_from(self.predicates.len()).expect("predicate overflow"));
        self.predicates.push(RelationMeta {
            name: name.clone(),
            arity,
        });
        self.pred_by_name.insert(name, id);
        self.relations.push(RelationStore::default());
        self.plan = None;
        self.evaluated = false;
        Ok(id)
    }

    /// Look up a predicate ID by name.
    #[must_use]
    pub fn predicate_id(&self, name: &str) -> Option<PredicateId> {
        self.pred_by_name.get(name).copied()
    }

    /// Return the human-readable name of a predicate.
    #[must_use]
    pub fn predicate_name(&self, id: PredicateId) -> Option<&str> {
        self.predicates.get(id.0 as usize).map(|m| m.name.as_str())
    }

    /// Add an explicit EDB ground fact to predicate `pred`.
    pub fn add_fact(&mut self, pred: PredicateId, tuple: Tuple) -> Result<(), StratifiedError> {
        let meta = self
            .predicates
            .get(pred.0 as usize)
            .ok_or(StratifiedError::UnknownPredicate(pred))?;
        if tuple.len() != meta.arity {
            return Err(StratifiedError::ArityMismatch {
                predicate: pred,
                expected: meta.arity,
                actual: tuple.len(),
            });
        }
        self.relations[pred.0 as usize].add_explicit(tuple);
        self.evaluated = false;
        Ok(())
    }

    /// Add an explicit data-property assertion before evaluation.
    pub fn add_data_assertion(
        &mut self,
        prop: DataPropertyName,
        subj: IndividualName,
        lit: Literal,
    ) {
        self.data_props.add(prop, subj, lit);
        self.evaluated = false;
    }

    /// Add a declarative Datalog / SWRL rule.
    pub fn add_rule(&mut self, rule: DatalogRule) {
        self.rules.push(rule);
        self.plan = None;
        self.evaluated = false;
    }

    /// Compile an OWL 2 SWRL [`DlSafeRule`] into Stratum 0 [`DatalogRule`]s.
    pub fn compile_swrl_rule(
        &mut self,
        swrl: &DlSafeRule,
        name: Option<String>,
    ) -> Result<(), StratifiedError> {
        let mut body_lits: Vec<BodyLiteral> = Vec::with_capacity(swrl.body.len());
        let mut extra_eqs: Vec<BodyLiteral> = Vec::new();
        for atom in &swrl.body {
            match atom {
                Atom::Concept {
                    c,
                    polarity: Polarity::Pos,
                    x,
                } => {
                    body_lits.push(BodyLiteral::Pos(SourceAtom::RlClass(
                        *c,
                        lower_swrl_term(*x, self.interner.as_ref()),
                    )));
                }
                Atom::Role { r, x, y } => {
                    body_lits.push(BodyLiteral::Pos(SourceAtom::RlRole(
                        *r,
                        lower_swrl_term(*x, self.interner.as_ref()),
                        lower_swrl_term(*y, self.interner.as_ref()),
                    )));
                }
                Atom::DataProperty { p, x, y } => {
                    body_lits.push(BodyLiteral::Pos(SourceAtom::DataProp(
                        *p,
                        lower_swrl_term(*x, self.interner.as_ref()),
                        lower_swrl_term(*y, self.interner.as_ref()),
                    )));
                }
                Atom::Equal { x, y } => {
                    extra_eqs.push(BodyLiteral::Builtin(BuiltinOp::Eq(
                        lower_swrl_term(*x, self.interner.as_ref()),
                        lower_swrl_term(*y, self.interner.as_ref()),
                    )));
                }
                Atom::Nominal {
                    o,
                    polarity: Polarity::Pos,
                    x,
                } => {
                    extra_eqs.push(BodyLiteral::Builtin(BuiltinOp::Eq(
                        lower_swrl_term(*x, self.interner.as_ref()),
                        DatalogTerm::ind(*o),
                    )));
                }
                _ => {
                    return Err(StratifiedError::RlError(format!(
                        "unsupported SWRL body atom: {atom:?}"
                    )));
                }
            }
        }
        body_lits.extend(extra_eqs);

        for (h_idx, head_atom) in swrl.head.iter().enumerate() {
            let head = match head_atom {
                Atom::Concept {
                    c,
                    polarity: Polarity::Pos,
                    x,
                } => DatalogHead::RlClass(*c, lower_swrl_term(*x, self.interner.as_ref())),
                Atom::Role {
                    r: Role::Atomic(rn),
                    x,
                    y,
                } => DatalogHead::RlRole(
                    *rn,
                    lower_swrl_term(*x, self.interner.as_ref()),
                    lower_swrl_term(*y, self.interner.as_ref()),
                ),
                Atom::Role {
                    r: Role::Inverse(rn),
                    x,
                    y,
                } => DatalogHead::RlRole(
                    *rn,
                    lower_swrl_term(*y, self.interner.as_ref()),
                    lower_swrl_term(*x, self.interner.as_ref()),
                ),
                Atom::Equal { x, y } => DatalogHead::SameAs(
                    lower_swrl_term(*x, self.interner.as_ref()),
                    lower_swrl_term(*y, self.interner.as_ref()),
                ),
                _ => {
                    return Err(StratifiedError::RlError(format!(
                        "unsupported SWRL head atom: {head_atom:?}"
                    )));
                }
            };
            self.add_rule(DatalogRule {
                name: name.as_ref().map(|n| format!("{n}_h{h_idx}")),
                head,
                body: body_lits.clone(),
            });
        }
        Ok(())
    }

    // --------------------------------------------------------- Stratification

    /// Compile and stratify the rules via Tarjan SCC analysis, verifying
    /// range-restriction (safety) and absence of negative/aggregate cycles.
    pub fn compile(&mut self) -> Result<&StratificationPlan, StratifiedError> {
        let num_preds = self.predicates.len();

        // 1. Validate arities and range-restriction (safety) for every rule.
        let mut rl_head_rules = Vec::new();
        let mut deps: Vec<Vec<(usize, DepEdgeKind)>> = vec![Vec::new(); num_preds];
        let mut rules_by_head: Vec<Vec<usize>> = vec![Vec::new(); num_preds];

        for (rule_idx, rule) in self.rules.iter().enumerate() {
            // Validate arities and collect bound variables.
            let mut bound: FxSet<u16> = FxSet::default();
            // Positive body atoms bind all their variables first.
            for lit in &rule.body {
                if let BodyLiteral::Pos(src) = lit {
                    self.validate_source_arity(src)?;
                    let mut vs = Vec::new();
                    src.vars(&mut vs);
                    bound.extend(vs);
                }
            }
            // Validate and bind outputs of aggregates & built-ins in order.
            for lit in &rule.body {
                match lit {
                    BodyLiteral::Pos(_) => {}
                    BodyLiteral::Not(src) => {
                        self.validate_source_arity(src)?;
                        let mut vs = Vec::new();
                        src.vars(&mut vs);
                        for v in vs {
                            if !bound.contains(&v) {
                                return Err(StratifiedError::UnsafeRule {
                                    rule_index: rule_idx,
                                    unbound_var: v,
                                });
                            }
                        }
                    }
                    BodyLiteral::Aggregate(agg) => {
                        self.validate_source_arity(&agg.source)?;
                        for &gv in &agg.group_by {
                            if !bound.contains(&gv) {
                                return Err(StratifiedError::UnsafeRule {
                                    rule_index: rule_idx,
                                    unbound_var: gv,
                                });
                            }
                        }
                        bound.insert(agg.target);
                    }
                    BodyLiteral::Builtin(op) => {
                        for iv in op.input_vars() {
                            if !bound.contains(&iv) {
                                return Err(StratifiedError::UnsafeRule {
                                    rule_index: rule_idx,
                                    unbound_var: iv,
                                });
                            }
                        }
                        if let Some(ov) = op.output_var() {
                            bound.insert(ov);
                        }
                    }
                }
            }
            // Head arity & safety.
            if let DatalogHead::Rel(pid, args) = &rule.head {
                let meta = self
                    .predicates
                    .get(pid.0 as usize)
                    .ok_or(StratifiedError::UnknownPredicate(*pid))?;
                if args.len() != meta.arity {
                    return Err(StratifiedError::ArityMismatch {
                        predicate: *pid,
                        expected: meta.arity,
                        actual: args.len(),
                    });
                }
            }
            for hv in rule.head.vars() {
                if !bound.contains(&hv) {
                    return Err(StratifiedError::UnsafeRule {
                        rule_index: rule_idx,
                        unbound_var: hv,
                    });
                }
            }

            // Record dependency edges.
            match &rule.head {
                DatalogHead::Rel(head_pid, _) => {
                    let h = head_pid.0 as usize;
                    rules_by_head[h].push(rule_idx);
                    for lit in &rule.body {
                        match lit {
                            BodyLiteral::Pos(SourceAtom::Rel(b, _)) => {
                                deps[h].push((b.0 as usize, DepEdgeKind::Positive));
                            }
                            BodyLiteral::Not(SourceAtom::Rel(b, _)) => {
                                deps[h].push((b.0 as usize, DepEdgeKind::NegOrAgg));
                            }
                            BodyLiteral::Aggregate(agg) => {
                                if let SourceAtom::Rel(b, _) = &agg.source {
                                    deps[h].push((b.0 as usize, DepEdgeKind::NegOrAgg));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                DatalogHead::RlClass(_, _)
                | DatalogHead::RlRole(_, _, _)
                | DatalogHead::SameAs(_, _) => {
                    if rule
                        .body
                        .iter()
                        .any(|l| matches!(l, BodyLiteral::Not(_) | BodyLiteral::Aggregate(_)))
                    {
                        return Err(StratifiedError::NonMonotonicRlHead {
                            rule_index: rule_idx,
                        });
                    }
                    rl_head_rules.push(rule_idx);
                }
            }
        }

        // 2. Run deterministic Tarjan's SCC algorithm over `0..num_preds`.
        let sccs = tarjan_scc(num_preds, &deps);

        // Map each predicate to its SCC ID.
        let mut scc_of = vec![0usize; num_preds];
        for (scc_id, comp) in sccs.iter().enumerate() {
            for &node in comp {
                scc_of[node] = scc_id;
            }
        }

        // 3. Reject any SCC that contains a negative/aggregate internal edge.
        for comp in &sccs {
            let cid = scc_of[comp[0]];
            for &u in comp {
                for &(v, kind) in &deps[u] {
                    if scc_of[v] == cid && kind == DepEdgeKind::NegOrAgg {
                        let mut cycle_preds: Vec<PredicateId> =
                            comp.iter().map(|&n| PredicateId(n as u32)).collect();
                        cycle_preds.sort_unstable();
                        return Err(StratifiedError::UnstratifiableCycle {
                            predicates: cycle_preds,
                        });
                    }
                }
            }
        }

        // 4. Compute minimum valid stratum rank for each SCC.
        // Tarjan emits SCCs in reverse topological order of outgoing edges:
        // since edge `u -> v` means `u` depends on `v`, `v`'s SCC is emitted
        // BEFORE `u`'s SCC!
        let mut scc_rank = vec![0usize; sccs.len()];
        for (scc_id, comp) in sccs.iter().enumerate() {
            let mut rank = 0usize;
            for &u in comp {
                for &(v, kind) in &deps[u] {
                    let dep_scc = scc_of[v];
                    if dep_scc != scc_id {
                        let needed = match kind {
                            DepEdgeKind::Positive => scc_rank[dep_scc],
                            DepEdgeKind::NegOrAgg => scc_rank[dep_scc] + 1,
                        };
                        rank = rank.max(needed);
                    }
                }
                // If a rule depends negatively/aggregately on RL/DataProp
                // (Stratum 0), keep it at rank >= 0 (RL is saturated before
                // Stratum 0 relational rules run, so RL/DataProp act as
                // Stratum -1 EDB!).
            }
            scc_rank[scc_id] = rank;
        }

        let max_rank = scc_rank.iter().copied().max().unwrap_or(0);
        let num_strata = if sccs.is_empty() { 0 } else { max_rank + 1 };

        // Group predicates by stratum rank.
        let mut strata_preds: Vec<Vec<PredicateId>> = vec![Vec::new(); num_strata];
        let mut predicate_stratum = vec![0usize; num_preds];
        for (scc_id, comp) in sccs.iter().enumerate() {
            let r = scc_rank[scc_id];
            for &node in comp {
                predicate_stratum[node] = r;
                strata_preds[r].push(PredicateId(node as u32));
            }
        }

        let mut strata = Vec::with_capacity(num_strata);
        for (rank, mut preds) in strata_preds.into_iter().enumerate() {
            preds.sort_unstable();
            let pred_set: FxSet<PredicateId> = preds.iter().copied().collect();
            let mut rule_indices = Vec::new();
            for &p in &preds {
                rule_indices.extend_from_slice(&rules_by_head[p.0 as usize]);
            }
            rule_indices.sort_unstable();

            let mut has_non_monotonic = false;
            let mut is_recursive = false;
            let mut dep_preds: FxSet<PredicateId> = FxSet::default();
            let mut dep_rl_classes: FxSet<ConceptName> = FxSet::default();
            let mut dep_rl_roles: FxSet<RoleName> = FxSet::default();
            let mut dep_data_props: FxSet<DataPropertyName> = FxSet::default();

            for &ri in &rule_indices {
                let rule = &self.rules[ri];
                for lit in &rule.body {
                    let src = match lit {
                        BodyLiteral::Pos(s) => Some(s),
                        BodyLiteral::Not(s) => {
                            has_non_monotonic = true;
                            Some(s)
                        }
                        BodyLiteral::Aggregate(a) => {
                            has_non_monotonic = true;
                            Some(&a.source)
                        }
                        BodyLiteral::Builtin(_) => None,
                    };
                    if let Some(s) = src {
                        match s {
                            SourceAtom::Rel(p, _) => {
                                if pred_set.contains(p) {
                                    is_recursive = true;
                                } else {
                                    dep_preds.insert(*p);
                                }
                            }
                            SourceAtom::RlClass(c, _) => {
                                dep_rl_classes.insert(*c);
                            }
                            SourceAtom::RlRole(r, _, _) => {
                                if let Some(rn) = r.name() {
                                    dep_rl_roles.insert(rn);
                                }
                            }
                            SourceAtom::DataProp(dp, _, _) => {
                                dep_data_props.insert(*dp);
                            }
                        }
                    }
                }
            }

            // A stratum is `key_local` iff it is non-recursive and EVERY rule
            // has a key variable `k` at head arg 0 AND every relational / RL /
            // data-prop body atom (positive, negative, and aggregate source)
            // directly mentions `k`. Under this invariant, a change to tuples
            // not mentioning `v` CANNOT alter any derivation with `k = v`.
            let is_key_local = !is_recursive
                && !rule_indices.is_empty()
                && rule_indices.iter().all(|&ri| {
                    let rule = &self.rules[ri];
                    let Some(k) = rule.head.key_var() else {
                        return false;
                    };
                    rule.body.iter().all(|lit| match lit {
                        BodyLiteral::Pos(s) | BodyLiteral::Not(s) => s.contains_var(k),
                        BodyLiteral::Aggregate(agg) => {
                            agg.group_by.contains(&k) && agg.source.contains_var(k)
                        }
                        BodyLiteral::Builtin(_) => true,
                    })
                });

            strata.push(StratumPlan {
                index: rank,
                predicates: preds,
                rule_indices,
                has_non_monotonic,
                is_recursive,
                is_key_local,
                dep_preds,
                dep_rl_classes,
                dep_rl_roles,
                dep_data_props,
            });
        }

        self.plan = Some(StratificationPlan {
            strata,
            predicate_stratum,
            rl_head_rules,
        });
        Ok(self.plan.as_ref().expect("plan set"))
    }

    fn validate_source_arity(&self, src: &SourceAtom) -> Result<(), StratifiedError> {
        if let SourceAtom::Rel(pid, args) = src {
            let meta = self
                .predicates
                .get(pid.0 as usize)
                .ok_or(StratifiedError::UnknownPredicate(*pid))?;
            if args.len() != meta.arity {
                return Err(StratifiedError::ArityMismatch {
                    predicate: *pid,
                    expected: meta.arity,
                    actual: args.len(),
                });
            }
        }
        Ok(())
    }

    /// Return the compiled [`StratificationPlan`], if compiled.
    #[must_use]
    pub fn plan(&self) -> Option<&StratificationPlan> {
        self.plan.as_ref()
    }

    // -------------------------------------------------------- Cold Evaluation

    /// Run cold stratified evaluation (saturating OWL 2 RL + SWRL Stratum 0,
    /// then evaluating every relational stratum `0..S` to fixpoint).
    pub fn evaluate(&mut self) -> Result<(), StratifiedError> {
        if self.plan.is_none() {
            self.compile()?;
        }

        // Clear any prior live state and re-seed explicit EDB facts.
        for rel in &mut self.relations {
            rel.clear_live();
            let keys: Vec<Tuple> = rel.explicit.keys().cloned().collect();
            for t in keys {
                rel.insert_live(t);
            }
        }

        // 1. Saturate OWL 2 RL + Stratum 0 SWRL rules to fixpoint.
        if !self.rl.is_saturated() {
            self.rl.saturate();
        }
        self.swrl_derived_classes.clear();
        self.swrl_derived_roles.clear();
        self.swrl_derived_same.clear();
        self.saturate_swrl_rl_fixpoint();

        // 2. Evaluate each relational stratum `0..S` in topological order.
        let num_strata = self.plan.as_ref().map_or(0, |p| p.strata.len());
        for s_idx in 0..num_strata {
            self.evaluate_stratum_cold(s_idx);
        }

        self.evaluated = true;
        Ok(())
    }

    fn saturate_swrl_rl_fixpoint(&mut self) {
        let rl_head_rules = match &self.plan {
            Some(p) if !p.rl_head_rules.is_empty() => p.rl_head_rules.clone(),
            _ => return,
        };
        loop {
            let mut add_axioms: Vec<Axiom> = Vec::new();
            for &ri in &rl_head_rules {
                let rule = self.rules[ri].clone();
                let mut envs = Vec::new();
                self.eval_rule_body(&rule.body, None, &mut envs);
                for env in envs {
                    match &rule.head {
                        DatalogHead::RlClass(c, t) => {
                            if let Some(DatalogValue::Individual(ind)) = resolve_term(t, &env)
                                && !self.rl.has_class_membership(*c, ind)
                                && self.swrl_derived_classes.insert((*c, ind))
                            {
                                add_axioms.push(Axiom::ClassAssertion(Concept::Named(*c), ind));
                            }
                        }
                        DatalogHead::RlRole(r, s, o) => {
                            if let (
                                Some(DatalogValue::Individual(a)),
                                Some(DatalogValue::Individual(b)),
                            ) = (resolve_term(s, &env), resolve_term(o, &env))
                                && !self.rl.has_role_assertion(*r, a, b)
                                && self.swrl_derived_roles.insert((*r, a, b))
                            {
                                add_axioms.push(Axiom::ObjectPropertyAssertion(
                                    Role::Atomic(*r),
                                    a,
                                    b,
                                ));
                            }
                        }
                        DatalogHead::SameAs(a, b) => {
                            if let (
                                Some(DatalogValue::Individual(ia)),
                                Some(DatalogValue::Individual(ib)),
                            ) = (resolve_term(a, &env), resolve_term(b, &env))
                                && !self.rl.are_same_individual(ia, ib)
                            {
                                let pair = if ia < ib { (ia, ib) } else { (ib, ia) };
                                if self.swrl_derived_same.insert(pair) {
                                    add_axioms.push(Axiom::SameIndividual(vec![pair.0, pair.1]));
                                }
                            }
                        }
                        DatalogHead::Rel(_, _) => {}
                    }
                }
            }
            if add_axioms.is_empty() {
                break;
            }
            let _ = self.rl.apply_delta(&add_axioms, &[]);
        }
    }

    fn evaluate_stratum_cold(&mut self, stratum_idx: usize) {
        let (rule_indices, is_recursive) = {
            let sp = &self.plan.as_ref().expect("compiled").strata[stratum_idx];
            (sp.rule_indices.clone(), sp.is_recursive)
        };
        if rule_indices.is_empty() {
            return;
        }
        loop {
            let mut derived: Vec<(PredicateId, Tuple)> = Vec::new();
            for &ri in &rule_indices {
                let rule = self.rules[ri].clone();
                let DatalogHead::Rel(head_pid, ref head_args) = rule.head else {
                    continue;
                };
                let mut envs = Vec::new();
                self.eval_rule_body(&rule.body, None, &mut envs);
                for env in envs {
                    if let Some(tuple) = instantiate_tuple(head_args, &env)
                        && !self.relations[head_pid.0 as usize].contains_bound(&tuple)
                    {
                        derived.push((head_pid, tuple));
                    }
                }
            }
            let mut any_new = false;
            for (pid, tuple) in derived {
                if self.relations[pid.0 as usize].insert_live(tuple) {
                    any_new = true;
                }
            }
            if !is_recursive || !any_new {
                break;
            }
        }
    }

    // ----------------------------------------- Stratum-by-Stratum Incremental

    /// Incrementally apply RL ABox edits, data-property edits, and/or relational
    /// EDB edits, propagating exact diffs stratum-by-stratum via FBF.
    pub fn apply_delta(
        &mut self,
        delta: &DatalogDeltaInput,
    ) -> Result<DatalogDeltaOutcome, StratifiedError> {
        if !self.evaluated {
            self.evaluate()?;
        }

        let mut outcome = DatalogDeltaOutcome::default();

        // 1. Apply RL delta via Phase 2 FBF (handling SWRL RL-head rules if present).
        let has_swrl = self
            .plan
            .as_ref()
            .is_some_and(|p| !p.rl_head_rules.is_empty());

        let (rl_added_classes, rl_removed_classes, rl_added_roles, rl_removed_roles) =
            if !has_swrl {
                let rl_out = self.rl.apply_delta(&delta.rl_adds, &delta.rl_removes);
                let ac = rl_out.net_added_class.clone();
                let rc = rl_out.net_removed_class.clone();
                let ar = rl_out.net_added_role.clone();
                let rr = rl_out.net_removed_role.clone();
                outcome.rl_outcome = rl_out;
                (ac, rc, ar, rr)
            } else {
                // When SWRL rules feed into `RlProgram`, snapshot pre-delta RL
                // facts only if deletions occur; pure adds saturate monotonically.
                if delta.rl_removes.is_empty() && delta.data_removes.is_empty() {
                    let rl_out = self.rl.apply_delta(&delta.rl_adds, &[]);
                    let mut ac = rl_out.net_added_class.clone();
                    let mut ar = rl_out.net_added_role.clone();
                    // Apply data adds before running SWRL loop
                    for (p, s, l) in &delta.data_adds {
                        self.data_props.add(*p, *s, l.clone());
                    }
                    let pre_c = self.swrl_derived_classes.len();
                    let pre_r = self.swrl_derived_roles.len();
                    let pre_s = self.swrl_derived_same.len();
                    // Snapshot RL diffs if SWRL derives anything new
                    let before_c = self.rl.class_membership_btree();
                    let before_r = self.rl.role_assertions_btree();
                    self.saturate_swrl_rl_fixpoint();
                    if self.swrl_derived_classes.len() > pre_c
                        || self.swrl_derived_roles.len() > pre_r
                        || self.swrl_derived_same.len() > pre_s
                    {
                        let after_c = self.rl.class_membership_btree();
                        let after_r = self.rl.role_assertions_btree();
                        for fact in after_c.difference(&before_c) {
                            ac.push(*fact);
                        }
                        for (r, pairs) in &after_r {
                            let old_p = before_r.get(r);
                            for &(a, b) in pairs {
                                if !old_p.is_some_and(|s| s.contains(&(a, b))) {
                                    ar.push((*r, a, b));
                                }
                            }
                        }
                        ac.sort_unstable();
                        ac.dedup();
                        ar.sort_unstable();
                        ar.dedup();
                    }
                    outcome.rl_outcome = rl_out;
                    (ac, Vec::new(), ar, Vec::new())
                } else {
                    // Retract previous SWRL-injected axioms, apply user delta,
                    // then re-run SWRL fixpoint to exact parity.
                    let before_c = self.rl.class_membership_btree();
                    let before_r = self.rl.role_assertions_btree();
                    let mut all_removes = delta.rl_removes.clone();
                    for &(c, ind) in &self.swrl_derived_classes {
                        all_removes.push(Axiom::ClassAssertion(Concept::Named(c), ind));
                    }
                    for &(r, a, b) in &self.swrl_derived_roles {
                        all_removes.push(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
                    }
                    for &(a, b) in &self.swrl_derived_same {
                        all_removes.push(Axiom::SameIndividual(vec![a, b]));
                    }
                    self.swrl_derived_classes.clear();
                    self.swrl_derived_roles.clear();
                    self.swrl_derived_same.clear();
                    let rl_out = self.rl.apply_delta(&delta.rl_adds, &all_removes);
                    for (p, s, l) in &delta.data_adds {
                        self.data_props.add(*p, *s, l.clone());
                    }
                    for (p, s, l) in &delta.data_removes {
                        self.data_props.remove(*p, *s, l);
                    }
                    self.saturate_swrl_rl_fixpoint();
                    let after_c = self.rl.class_membership_btree();
                    let after_r = self.rl.role_assertions_btree();
                    let ac: Vec<_> = after_c.difference(&before_c).copied().collect();
                    let rc: Vec<_> = before_c.difference(&after_c).copied().collect();
                    let mut ar = Vec::new();
                    let mut rr = Vec::new();
                    for (r, pairs) in &after_r {
                        let old_p = before_r.get(r);
                        for &(a, b) in pairs {
                            if !old_p.is_some_and(|s| s.contains(&(a, b))) {
                                ar.push((*r, a, b));
                            }
                        }
                    }
                    for (r, pairs) in &before_r {
                        let new_p = after_r.get(r);
                        for &(a, b) in pairs {
                            if !new_p.is_some_and(|s| s.contains(&(a, b))) {
                                rr.push((*r, a, b));
                            }
                        }
                    }
                    outcome.rl_outcome = rl_out;
                    (ac, rc, ar, rr)
                }
            };

        // 2. Apply data-property deltas with net multiset aggregation.
        let mut dp_added: Vec<(DataPropertyName, IndividualName, Literal)> = Vec::new();
        let mut dp_removed: Vec<(DataPropertyName, IndividualName, Literal)> = Vec::new();
        if !has_swrl {
            let mut dp_net: FxMap<(DataPropertyName, IndividualName, Literal), isize> =
                FxMap::default();
            for (p, s, l) in &delta.data_adds {
                *dp_net.entry((*p, *s, l.clone())).or_insert(0) += 1;
            }
            for (p, s, l) in &delta.data_removes {
                *dp_net.entry((*p, *s, l.clone())).or_insert(0) -= 1;
            }
            for ((p, s, l), net) in dp_net {
                if net > 0 {
                    let mut newly_live = false;
                    for _ in 0..net {
                        if self.data_props.add(p, s, l.clone()) {
                            newly_live = true;
                        }
                    }
                    if newly_live {
                        dp_added.push((p, s, l));
                    }
                } else if net < 0 {
                    let mut became_dead = false;
                    for _ in 0..(-net) {
                        if self.data_props.remove(p, s, &l) {
                            became_dead = true;
                        }
                    }
                    if became_dead {
                        dp_removed.push((p, s, l));
                    }
                }
            }
        } else {
            dp_added.extend(delta.data_adds.iter().cloned());
            dp_removed.extend(delta.data_removes.iter().cloned());
        }

        // 3. Apply relational EDB explicit count deltas with net multiset
        //    aggregation (exact semantics when same tuple appears in both adds
        //    and removes within a single batch!).
        let mut edb_net: FxMap<(PredicateId, Tuple), isize> = FxMap::default();
        for (pid, tuple) in &delta.edb_adds {
            let idx = pid.0 as usize;
            let meta = self
                .predicates
                .get(idx)
                .ok_or(StratifiedError::UnknownPredicate(*pid))?;
            if tuple.len() != meta.arity {
                return Err(StratifiedError::ArityMismatch {
                    predicate: *pid,
                    expected: meta.arity,
                    actual: tuple.len(),
                });
            }
            *edb_net.entry((*pid, tuple.clone())).or_insert(0) += 1;
        }
        for (pid, tuple) in &delta.edb_removes {
            let idx = pid.0 as usize;
            let meta = self
                .predicates
                .get(idx)
                .ok_or(StratifiedError::UnknownPredicate(*pid))?;
            if tuple.len() != meta.arity {
                return Err(StratifiedError::ArityMismatch {
                    predicate: *pid,
                    expected: meta.arity,
                    actual: tuple.len(),
                });
            }
            *edb_net.entry((*pid, tuple.clone())).or_insert(0) -= 1;
        }
        let mut edb_added_by_stratum: BTreeMap<usize, Vec<(PredicateId, Tuple)>> = BTreeMap::new();
        let mut edb_removed_by_stratum: BTreeMap<usize, Vec<(PredicateId, Tuple)>> =
            BTreeMap::new();
        for ((pid, tuple), net) in edb_net {
            if net == 0 {
                continue;
            }
            let idx = pid.0 as usize;
            let old = self.relations[idx].explicit_count(&tuple);
            let new = old.saturating_add_signed(net);
            if old == new {
                continue;
            }
            if new == 0 {
                self.relations[idx].explicit.swap_remove(&tuple);
            } else {
                self.relations[idx].explicit.insert(tuple.clone(), new);
            }
            let s = self.plan.as_ref().expect("plan").predicate_stratum[idx];
            if old == 0 && new > 0 {
                edb_added_by_stratum.entry(s).or_default().push((pid, tuple));
            } else if old > 0 && new == 0 {
                edb_removed_by_stratum
                    .entry(s)
                    .or_default()
                    .push((pid, tuple));
            }
        }

        // Collect fast-lookup changed RL & DataProp sets for O(1) stratum skipping.
        let mut changed_rl_classes: FxSet<ConceptName> = FxSet::default();
        let mut rl_class_had_rem = false;
        for &(c, _) in &rl_added_classes {
            changed_rl_classes.insert(c);
        }
        for &(c, _) in &rl_removed_classes {
            changed_rl_classes.insert(c);
            rl_class_had_rem = true;
        }
        let mut changed_rl_roles: FxSet<RoleName> = FxSet::default();
        let mut rl_role_had_rem = false;
        for &(r, _, _) in &rl_added_roles {
            changed_rl_roles.insert(r);
        }
        for &(r, _, _) in &rl_removed_roles {
            changed_rl_roles.insert(r);
            rl_role_had_rem = true;
        }
        let mut changed_data_props: FxSet<DataPropertyName> = FxSet::default();
        let mut dp_had_rem = false;
        for (p, _, _) in &dp_added {
            changed_data_props.insert(*p);
        }
        for (p, _, _) in &dp_removed {
            changed_data_props.insert(*p);
            dp_had_rem = true;
        }

        // Track exact net diffs of relational predicates from all earlier strata.
        let mut pred_added: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();
        let mut pred_removed: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();

        let num_strata = self.plan.as_ref().map_or(0, |p| p.strata.len());
        for s_idx in 0..num_strata {
            let sp = self.plan.as_ref().expect("plan").strata[s_idx].clone();
            let s_edb_adds = edb_added_by_stratum.remove(&s_idx).unwrap_or_default();
            let s_edb_rems = edb_removed_by_stratum.remove(&s_idx).unwrap_or_default();

            let dep_pred_changed = sp
                .dep_preds
                .iter()
                .any(|p| pred_added.contains_key(p) || pred_removed.contains_key(p));
            let dep_rl_c_changed = sp
                .dep_rl_classes
                .iter()
                .any(|c| changed_rl_classes.contains(c));
            let dep_rl_r_changed = sp
                .dep_rl_roles
                .iter()
                .any(|r| changed_rl_roles.contains(r));
            let dep_dp_changed = sp
                .dep_data_props
                .iter()
                .any(|p| changed_data_props.contains(p));

            if s_edb_adds.is_empty()
                && s_edb_rems.is_empty()
                && !dep_pred_changed
                && !dep_rl_c_changed
                && !dep_rl_r_changed
                && !dep_dp_changed
            {
                outcome.strata_skipped += 1;
                continue;
            }
            outcome.strata_evaluated += 1;

            // Pure EDB stratum (no rules): directly apply live insert/remove!
            if sp.rule_indices.is_empty() {
                for (pid, tuple) in s_edb_adds {
                    if self.relations[pid.0 as usize].insert_live(tuple.clone()) {
                        pred_added.entry(pid).or_default().insert(tuple.clone());
                        outcome.added_tuples.entry(pid).or_default().insert(tuple);
                    }
                }
                for (pid, tuple) in s_edb_rems {
                    if self.relations[pid.0 as usize].remove_live(&tuple) {
                        pred_removed.entry(pid).or_default().insert(tuple.clone());
                        outcome.removed_tuples.entry(pid).or_default().insert(tuple);
                    }
                }
                continue;
            }

            let dep_had_removal = !s_edb_rems.is_empty()
                || (dep_rl_c_changed && rl_class_had_rem)
                || (dep_rl_r_changed && rl_role_had_rem)
                || (dep_dp_changed && dp_had_rem)
                || sp.dep_preds.iter().any(|p| pred_removed.contains_key(p));

            // Strategy 1: Key-local stratum (exact O(|Δ_affected|) localized re-eval!).
            // Works for BOTH positive non-recursive and NAF/aggregate strata (incl. SHACL!).
            if sp.is_key_local {
                let mut touched_keys: BTreeSet<DatalogValue> = BTreeSet::new();
                for (_, t) in s_edb_adds.iter().chain(s_edb_rems.iter()) {
                    if let Some(k) = t.first() {
                        touched_keys.insert(k.clone());
                    }
                }
                for &p in &sp.dep_preds {
                    if let Some(set) = pred_added.get(&p) {
                        for t in set {
                            for v in t {
                                touched_keys.insert(v.clone());
                            }
                        }
                    }
                    if let Some(set) = pred_removed.get(&p) {
                        for t in set {
                            for v in t {
                                touched_keys.insert(v.clone());
                            }
                        }
                    }
                }
                if dep_rl_c_changed {
                    for &(c, ind) in rl_added_classes.iter().chain(rl_removed_classes.iter()) {
                        if sp.dep_rl_classes.contains(&c) {
                            touched_keys.insert(DatalogValue::Individual(ind));
                        }
                    }
                }
                if dep_rl_r_changed {
                    for &(r, a, b) in rl_added_roles.iter().chain(rl_removed_roles.iter()) {
                        if sp.dep_rl_roles.contains(&r) {
                            touched_keys.insert(DatalogValue::Individual(a));
                            touched_keys.insert(DatalogValue::Individual(b));
                        }
                    }
                }
                if dep_dp_changed {
                    for (p, s, _) in dp_added.iter().chain(dp_removed.iter()) {
                        if sp.dep_data_props.contains(p) {
                            touched_keys.insert(DatalogValue::Individual(*s));
                        }
                    }
                }

                outcome.localized_key_evals += touched_keys.len();

                // Compute new tuples ONLY for `touched_keys`, diffing against existing
                // `by_col0[k]` entries in O(|touched_keys|)!
                let mut new_for_keys: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();
                for &p in &sp.predicates {
                    let rel = &self.relations[p.0 as usize];
                    for k in &touched_keys {
                        // Keep explicit facts anchored at `k`
                        if let Some(existing) = rel.by_col0.get(k) {
                            for t in existing {
                                if rel.explicit_count(t) > 0 {
                                    new_for_keys.entry(p).or_default().insert(t.clone());
                                }
                            }
                        }
                    }
                }
                for (p, t) in &s_edb_adds {
                    new_for_keys.entry(*p).or_default().insert(t.clone());
                }

                for &ri in &sp.rule_indices {
                    let rule = self.rules[ri].clone();
                    let DatalogHead::Rel(head_pid, ref head_args) = rule.head else {
                        continue;
                    };
                    let key_var = rule.head.key_var().expect("key_local guarantees key_var");
                    for k in &touched_keys {
                        let mut seed = FxMap::default();
                        seed.insert(key_var, k.clone());
                        let mut envs = Vec::new();
                        self.eval_rule_body(&rule.body, Some(&seed), &mut envs);
                        for env in envs {
                            if let Some(tuple) = instantiate_tuple(head_args, &env) {
                                new_for_keys.entry(head_pid).or_default().insert(tuple);
                            }
                        }
                    }
                }

                for &pid in &sp.predicates {
                    let mut old_tuples: BTreeSet<Tuple> = BTreeSet::new();
                    for k in &touched_keys {
                        if let Some(set) = self.relations[pid.0 as usize].by_col0.get(k) {
                            old_tuples.extend(set.iter().cloned());
                        }
                    }
                    let new_tuples = new_for_keys.swap_remove(&pid).unwrap_or_default();
                    for t in old_tuples.difference(&new_tuples) {
                        if self.relations[pid.0 as usize].remove_live(t) {
                            pred_removed.entry(pid).or_default().insert(t.clone());
                            outcome
                                .removed_tuples
                                .entry(pid)
                                .or_default()
                                .insert(t.clone());
                        }
                    }
                    for t in new_tuples.difference(&old_tuples) {
                        if self.relations[pid.0 as usize].insert_live(t.clone()) {
                            pred_added.entry(pid).or_default().insert(t.clone());
                            outcome
                                .added_tuples
                                .entry(pid)
                                .or_default()
                                .insert(t.clone());
                        }
                    }
                }
                continue;
            }

            // Strategy 2: Pure positive stratum (including recursive transitive/IDB rules!).
            if !sp.has_non_monotonic {
                if !dep_had_removal {
                    // Pure monotonic addition: semi-naive F-step!
                    let mut pending: VecDeque<(PredicateId, Tuple)> = VecDeque::new();
                    let mut inserted: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();
                    for (pid, t) in s_edb_adds {
                        if self.relations[pid.0 as usize].insert_live(t.clone()) {
                            inserted.entry(pid).or_default().insert(t.clone());
                            pending.push_back((pid, t));
                        }
                    }
                    // Seed from added lower-stratum/RL/data_prop facts.
                    self.seed_positive_stratum_from_lower_adds(
                        &sp,
                        &pred_added,
                        &rl_added_classes,
                        &rl_added_roles,
                        &dp_added,
                        &mut inserted,
                        &mut pending,
                    );
                    // Semi-naive loop over newly added stratum tuples.
                    self.saturate_positive_stratum_seminaive(&sp, &mut pending, &mut inserted);

                    for (pid, set) in inserted {
                        for t in set {
                            pred_added.entry(pid).or_default().insert(t.clone());
                            outcome.added_tuples.entry(pid).or_default().insert(t);
                        }
                    }
                } else {
                    // Deletions / mixed batch: Exact DRed / FBF on stratum `s`!
                    let (s_added, s_removed) = self.apply_fbf_positive_stratum(
                        &sp,
                        &s_edb_adds,
                        &s_edb_rems,
                        &pred_added,
                        &pred_removed,
                        &rl_added_classes,
                        &rl_removed_classes,
                        &rl_added_roles,
                        &rl_removed_roles,
                        &dp_added,
                        &dp_removed,
                        &mut outcome,
                    );
                    for (pid, set) in s_added {
                        pred_added.entry(pid).or_default().extend(set);
                    }
                    for (pid, set) in s_removed {
                        pred_removed.entry(pid).or_default().extend(set);
                    }
                }
                continue;
            }

            // Strategy 3: General non-key-local NAF/aggregate stratum (e.g., global
            // unkeyed `TotalCount(c)`) — exact full stratum recompute + exact diff.
            let mut old_snapshot: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();
            for &pid in &sp.predicates {
                let rel = &mut self.relations[pid.0 as usize];
                old_snapshot.insert(pid, rel.live.clone());
                rel.clear_live();
                let exp_keys: Vec<Tuple> = rel.explicit.keys().cloned().collect();
                for t in exp_keys {
                    rel.insert_live(t);
                }
            }
            self.evaluate_stratum_cold(s_idx);
            for &pid in &sp.predicates {
                let old_set = old_snapshot.swap_remove(&pid).unwrap_or_default();
                let new_set = &self.relations[pid.0 as usize].live;
                for t in old_set.difference(new_set) {
                    pred_removed.entry(pid).or_default().insert(t.clone());
                    outcome
                        .removed_tuples
                        .entry(pid)
                        .or_default()
                        .insert(t.clone());
                }
                for t in new_set.difference(&old_set) {
                    pred_added.entry(pid).or_default().insert(t.clone());
                    outcome
                        .added_tuples
                        .entry(pid)
                        .or_default()
                        .insert(t.clone());
                }
            }
        }

        Ok(outcome)
    }

    /// Incrementally add and/or remove [`DatalogRule`]s (including SWRL
    /// RL-head rules) with atomic stratification rollback and stratum-selective
    /// re-evaluation: strata unaffected by modified rules or upstream diffs are
    /// skipped completely (`0` recomputation).
    pub fn apply_rule_delta(
        &mut self,
        adds: &[DatalogRule],
        removes: &[DatalogRule],
    ) -> Result<DatalogDeltaOutcome, StratifiedError> {
        if !self.evaluated {
            self.evaluate()?;
        }
        if adds.is_empty() && removes.is_empty() {
            return Ok(DatalogDeltaOutcome::default());
        }

        let old_rules = self.rules.clone();
        let old_plan = self.plan.clone();

        // Apply multiset removals and additions to `self.rules`.
        let mut removed_flags = vec![false; removes.len()];
        let mut actual_removes: Vec<DatalogRule> = Vec::new();
        let mut next_rules = Vec::with_capacity(self.rules.len() + adds.len());
        for r in &self.rules {
            if let Some(pos) = removes
                .iter()
                .enumerate()
                .position(|(i, target)| !removed_flags[i] && target == r)
            {
                removed_flags[pos] = true;
                actual_removes.push(r.clone());
                continue;
            }
            next_rules.push(r.clone());
        }
        next_rules.extend(adds.iter().cloned());

        self.rules = next_rules;
        if let Err(err) = self.compile() {
            // Atomic rollback on invalid / unstratifiable rule delta.
            self.rules = old_rules;
            self.plan = old_plan;
            return Err(err);
        }

        let mut outcome = DatalogDeltaOutcome::default();
        let mut directly_dirty_preds: FxSet<PredicateId> = FxSet::default();
        let mut rl_head_changed = false;

        for rule in adds.iter().chain(actual_removes.iter()) {
            match &rule.head {
                DatalogHead::Rel(pid, _) => {
                    directly_dirty_preds.insert(*pid);
                }
                DatalogHead::RlClass(_, _)
                | DatalogHead::RlRole(_, _, _)
                | DatalogHead::SameAs(_, _) => {
                    rl_head_changed = true;
                }
            }
        }

        // If any RL-head (SWRL) rule changed, refresh SWRL->RL fixpoint and
        // capture changed RL classes/roles for downstream relational strata.
        let mut changed_rl_classes: FxSet<ConceptName> = FxSet::default();
        let mut changed_rl_roles: FxSet<RoleName> = FxSet::default();
        if rl_head_changed {
            let before_c = self.rl.class_membership_btree();
            let before_r = self.rl.role_assertions_btree();

            if !self.swrl_derived_classes.is_empty()
                || !self.swrl_derived_roles.is_empty()
                || !self.swrl_derived_same.is_empty()
            {
                let mut retract = Vec::new();
                for &(c, ind) in &self.swrl_derived_classes {
                    retract.push(Axiom::ClassAssertion(Concept::Named(c), ind));
                }
                for &(r, a, b) in &self.swrl_derived_roles {
                    retract.push(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
                }
                for &(a, b) in &self.swrl_derived_same {
                    retract.push(Axiom::SameIndividual(vec![a, b]));
                }
                self.swrl_derived_classes.clear();
                self.swrl_derived_roles.clear();
                self.swrl_derived_same.clear();
                let _ = self.rl.apply_delta(&[], &retract);
            }

            self.saturate_swrl_rl_fixpoint();

            let after_c = self.rl.class_membership_btree();
            let after_r = self.rl.role_assertions_btree();
            for &(c, _) in after_c.symmetric_difference(&before_c) {
                changed_rl_classes.insert(c);
            }
            for (r, pairs) in &after_r {
                let old_p = before_r.get(r);
                if pairs
                    .iter()
                    .any(|p| !old_p.is_some_and(|s| s.contains(p)))
                {
                    changed_rl_roles.insert(*r);
                }
            }
            for (r, pairs) in &before_r {
                let new_p = after_r.get(r);
                if pairs
                    .iter()
                    .any(|p| !new_p.is_some_and(|s| s.contains(p)))
                {
                    changed_rl_roles.insert(*r);
                }
            }
        }

        // Propagate stratum-by-stratum: skip every stratum whose head
        // predicates and upstream dependencies did not change.
        let mut pred_changed: FxSet<PredicateId> = FxSet::default();
        let num_strata = self.plan.as_ref().map_or(0, |p| p.strata.len());
        for s_idx in 0..num_strata {
            let sp = self.plan.as_ref().expect("plan").strata[s_idx].clone();
            let head_modified = sp
                .predicates
                .iter()
                .any(|p| directly_dirty_preds.contains(p));
            let dep_pred_modified = sp.dep_preds.iter().any(|p| pred_changed.contains(p));
            let dep_rl_c_modified = sp
                .dep_rl_classes
                .iter()
                .any(|c| changed_rl_classes.contains(c));
            let dep_rl_r_modified = sp
                .dep_rl_roles
                .iter()
                .any(|r| changed_rl_roles.contains(r));

            if !head_modified && !dep_pred_modified && !dep_rl_c_modified && !dep_rl_r_modified {
                outcome.strata_skipped += 1;
                continue;
            }

            outcome.strata_evaluated += 1;
            let mut old_snapshot: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();
            for &pid in &sp.predicates {
                let idx = pid.0 as usize;
                old_snapshot.insert(pid, self.relations[idx].live.clone());
                self.relations[idx].clear_live();
                let exp: Vec<Tuple> = self.relations[idx].explicit.keys().cloned().collect();
                for t in exp {
                    self.relations[idx].insert_live(t);
                }
            }
            self.evaluate_stratum_cold(s_idx);

            for &pid in &sp.predicates {
                let old_set = old_snapshot.swap_remove(&pid).unwrap_or_default();
                let new_set = &self.relations[pid.0 as usize].live;
                let mut changed = false;
                for t in old_set.difference(new_set) {
                    changed = true;
                    outcome
                        .removed_tuples
                        .entry(pid)
                        .or_default()
                        .insert(t.clone());
                }
                for t in new_set.difference(&old_set) {
                    changed = true;
                    outcome
                        .added_tuples
                        .entry(pid)
                        .or_default()
                        .insert(t.clone());
                }
                if changed {
                    pred_changed.insert(pid);
                }
            }
        }

        Ok(outcome)
    }

    /// Incrementally apply OWL 2 RL TBox/RBox additions and removals directly
    /// to the embedded [`RlProgram`] via [`RlProgram::apply_tbox_delta`] and
    /// propagate exact diffs only to dependent Datalog strata.
    pub fn apply_rl_tbox_delta(
        &mut self,
        adds: &[Axiom],
        removes: &[Axiom],
    ) -> Result<DatalogDeltaOutcome, StratifiedError> {
        if !self.evaluated {
            self.evaluate()?;
        }
        if adds.is_empty() && removes.is_empty() {
            return Ok(DatalogDeltaOutcome::default());
        }

        if let Some(int) = &self.interner {
            self.rl.sync_vocabulary(int);
        }

        let has_swrl = self
            .plan
            .as_ref()
            .is_some_and(|p| !p.rl_head_rules.is_empty());

        let mut outcome = DatalogDeltaOutcome::default();
        let mut changed_rl_classes: FxSet<ConceptName> = FxSet::default();
        let mut changed_rl_roles: FxSet<RoleName> = FxSet::default();

        if !has_swrl {
            let rl_out = self
                .rl
                .apply_tbox_delta(adds, removes)
                .map_err(|e| StratifiedError::RlError(e.to_string()))?;
            for &(c, _) in rl_out
                .net_added_class
                .iter()
                .chain(rl_out.net_removed_class.iter())
            {
                changed_rl_classes.insert(c);
            }
            for &(r, _, _) in rl_out
                .net_added_role
                .iter()
                .chain(rl_out.net_removed_role.iter())
            {
                changed_rl_roles.insert(r);
            }
            outcome.rl_outcome = rl_out;
        } else {
            let before_c = self.rl.class_membership_btree();
            let before_r = self.rl.role_assertions_btree();
            if !self.swrl_derived_classes.is_empty()
                || !self.swrl_derived_roles.is_empty()
                || !self.swrl_derived_same.is_empty()
            {
                let mut retract = Vec::new();
                for &(c, ind) in &self.swrl_derived_classes {
                    retract.push(Axiom::ClassAssertion(Concept::Named(c), ind));
                }
                for &(r, a, b) in &self.swrl_derived_roles {
                    retract.push(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
                }
                for &(a, b) in &self.swrl_derived_same {
                    retract.push(Axiom::SameIndividual(vec![a, b]));
                }
                self.swrl_derived_classes.clear();
                self.swrl_derived_roles.clear();
                self.swrl_derived_same.clear();
                let _ = self.rl.apply_delta(&[], &retract);
            }
            let rl_out = self
                .rl
                .apply_tbox_delta(adds, removes)
                .map_err(|e| StratifiedError::RlError(e.to_string()))?;
            self.saturate_swrl_rl_fixpoint();
            let after_c = self.rl.class_membership_btree();
            let after_r = self.rl.role_assertions_btree();
            for &(c, _) in after_c.symmetric_difference(&before_c) {
                changed_rl_classes.insert(c);
            }
            for (r, pairs) in &after_r {
                let old_p = before_r.get(r);
                if pairs
                    .iter()
                    .any(|p| !old_p.is_some_and(|s| s.contains(p)))
                {
                    changed_rl_roles.insert(*r);
                }
            }
            for (r, pairs) in &before_r {
                let new_p = after_r.get(r);
                if pairs
                    .iter()
                    .any(|p| !new_p.is_some_and(|s| s.contains(p)))
                {
                    changed_rl_roles.insert(*r);
                }
            }
            outcome.rl_outcome = rl_out;
        }

        if changed_rl_classes.is_empty() && changed_rl_roles.is_empty() {
            return Ok(outcome);
        }

        let mut pred_changed: FxSet<PredicateId> = FxSet::default();
        let num_strata = self.plan.as_ref().map_or(0, |p| p.strata.len());
        for s_idx in 0..num_strata {
            let sp = self.plan.as_ref().expect("plan").strata[s_idx].clone();
            let dep_pred_modified = sp.dep_preds.iter().any(|p| pred_changed.contains(p));
            let dep_rl_c_modified = sp
                .dep_rl_classes
                .iter()
                .any(|c| changed_rl_classes.contains(c));
            let dep_rl_r_modified = sp
                .dep_rl_roles
                .iter()
                .any(|r| changed_rl_roles.contains(r));

            if !dep_pred_modified && !dep_rl_c_modified && !dep_rl_r_modified {
                outcome.strata_skipped += 1;
                continue;
            }

            outcome.strata_evaluated += 1;
            let mut old_snapshot: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();
            for &pid in &sp.predicates {
                let idx = pid.0 as usize;
                old_snapshot.insert(pid, self.relations[idx].live.clone());
                self.relations[idx].clear_live();
                let exp: Vec<Tuple> = self.relations[idx].explicit.keys().cloned().collect();
                for t in exp {
                    self.relations[idx].insert_live(t);
                }
            }
            self.evaluate_stratum_cold(s_idx);

            for &pid in &sp.predicates {
                let old_set = old_snapshot.swap_remove(&pid).unwrap_or_default();
                let new_set = &self.relations[pid.0 as usize].live;
                let mut changed = false;
                for t in old_set.difference(new_set) {
                    changed = true;
                    outcome
                        .removed_tuples
                        .entry(pid)
                        .or_default()
                        .insert(t.clone());
                }
                for t in new_set.difference(&old_set) {
                    changed = true;
                    outcome
                        .added_tuples
                        .entry(pid)
                        .or_default()
                        .insert(t.clone());
                }
                if changed {
                    pred_changed.insert(pid);
                }
            }
        }

        Ok(outcome)
    }

    #[allow(clippy::too_many_arguments)]
    fn seed_positive_stratum_from_lower_adds(
        &mut self,
        sp: &StratumPlan,
        pred_added: &FxMap<PredicateId, BTreeSet<Tuple>>,
        rl_added_classes: &[(ConceptName, IndividualName)],
        rl_added_roles: &[(RoleName, IndividualName, IndividualName)],
        dp_added: &[(DataPropertyName, IndividualName, Literal)],
        inserted: &mut FxMap<PredicateId, BTreeSet<Tuple>>,
        pending: &mut VecDeque<(PredicateId, Tuple)>,
    ) {
        for &ri in &sp.rule_indices {
            let rule = self.rules[ri].clone();
            let DatalogHead::Rel(head_pid, ref head_args) = rule.head else {
                continue;
            };
            // For each positive body atom reading a changed lower-stratum source,
            // seed partial bindings from ONLY the added tuples of that atom!
            for (atom_idx, lit) in rule.body.iter().enumerate() {
                let BodyLiteral::Pos(src) = lit else {
                    continue;
                };
                let mut seed_envs: Vec<FxMap<u16, DatalogValue>> = Vec::new();
                match src {
                    SourceAtom::Rel(pid, args) => {
                        if let Some(added) = pred_added.get(pid) {
                            for tuple in added {
                                let mut env = FxMap::default();
                                if bind_terms_from_tuple(args, tuple, &mut env) {
                                    seed_envs.push(env);
                                }
                            }
                        }
                    }
                    SourceAtom::RlClass(c, x) => {
                        for &(ac, ind) in rl_added_classes {
                            if ac == *c {
                                let mut env = FxMap::default();
                                if bind_term(x, &DatalogValue::Individual(ind), &mut env) {
                                    seed_envs.push(env);
                                }
                            }
                        }
                    }
                    SourceAtom::RlRole(r, s, o) => {
                        for &(ar, a, b) in rl_added_roles {
                            let matched = match *r {
                                Role::Atomic(rn) if rn == ar => Some((a, b)),
                                Role::Inverse(rn) if rn == ar => Some((b, a)),
                                _ => None,
                            };
                            if let Some((sa, ob)) = matched {
                                let mut env = FxMap::default();
                                if bind_term(s, &DatalogValue::Individual(sa), &mut env)
                                    && bind_term(o, &DatalogValue::Individual(ob), &mut env)
                                {
                                    seed_envs.push(env);
                                }
                            }
                        }
                    }
                    SourceAtom::DataProp(dp, s, v) => {
                        for (ap, ind, lit_val) in dp_added {
                            if ap == dp {
                                let mut env = FxMap::default();
                                if bind_term(s, &DatalogValue::Individual(*ind), &mut env)
                                    && bind_term(
                                        v,
                                        &DatalogValue::Literal(lit_val.clone()),
                                        &mut env,
                                    )
                                {
                                    seed_envs.push(env);
                                }
                            }
                        }
                    }
                }
                if seed_envs.is_empty() {
                    continue;
                }
                let remaining: Vec<BodyLiteral> = rule
                    .body
                    .iter()
                    .enumerate()
                    .filter(|&(i, _)| i != atom_idx)
                    .map(|(_, l)| l.clone())
                    .collect();
                for seed in seed_envs {
                    let mut envs = Vec::new();
                    self.eval_rule_body(&remaining, Some(&seed), &mut envs);
                    for env in envs {
                        if let Some(tuple) = instantiate_tuple(head_args, &env)
                            && self.relations[head_pid.0 as usize].insert_live(tuple.clone())
                        {
                            inserted
                                .entry(head_pid)
                                .or_default()
                                .insert(tuple.clone());
                            pending.push_back((head_pid, tuple));
                        }
                    }
                }
            }
        }
    }

    fn saturate_positive_stratum_seminaive(
        &mut self,
        sp: &StratumPlan,
        pending: &mut VecDeque<(PredicateId, Tuple)>,
        inserted: &mut FxMap<PredicateId, BTreeSet<Tuple>>,
    ) {
        if !sp.is_recursive {
            return;
        }
        while let Some((delta_pid, delta_tuple)) = pending.pop_front() {
            for &ri in &sp.rule_indices {
                let rule = self.rules[ri].clone();
                let DatalogHead::Rel(head_pid, ref head_args) = rule.head else {
                    continue;
                };
                for (atom_idx, lit) in rule.body.iter().enumerate() {
                    let BodyLiteral::Pos(SourceAtom::Rel(pid, args)) = lit else {
                        continue;
                    };
                    if *pid != delta_pid {
                        continue;
                    }
                    let mut seed = FxMap::default();
                    if !bind_terms_from_tuple(args, &delta_tuple, &mut seed) {
                        continue;
                    }
                    let remaining: Vec<BodyLiteral> = rule
                        .body
                        .iter()
                        .enumerate()
                        .filter(|&(i, _)| i != atom_idx)
                    .map(|(_, l)| l.clone())
                        .collect();
                    let mut envs = Vec::new();
                    self.eval_rule_body(&remaining, Some(&seed), &mut envs);
                    for env in envs {
                        if let Some(tuple) = instantiate_tuple(head_args, &env)
                            && self.relations[head_pid.0 as usize].insert_live(tuple.clone())
                        {
                            inserted
                                .entry(head_pid)
                                .or_default()
                                .insert(tuple.clone());
                            pending.push_back((head_pid, tuple));
                        }
                    }
                }
            }
        }
    }

    /// Exact DRed / FBF (D-step over-deletion, B-step backward 1-step re-derivation,
    /// F-step forward re-saturation) on a purely positive relational stratum.
    #[allow(clippy::too_many_arguments)]
    fn apply_fbf_positive_stratum(
        &mut self,
        sp: &StratumPlan,
        s_edb_adds: &[(PredicateId, Tuple)],
        s_edb_rems: &[(PredicateId, Tuple)],
        lower_pred_added: &FxMap<PredicateId, BTreeSet<Tuple>>,
        lower_pred_removed: &FxMap<PredicateId, BTreeSet<Tuple>>,
        rl_added_classes: &[(ConceptName, IndividualName)],
        rl_removed_classes: &[(ConceptName, IndividualName)],
        rl_added_roles: &[(RoleName, IndividualName, IndividualName)],
        rl_removed_roles: &[(RoleName, IndividualName, IndividualName)],
        dp_added: &[(DataPropertyName, IndividualName, Literal)],
        dp_removed: &[(DataPropertyName, IndividualName, Literal)],
        outcome: &mut DatalogDeltaOutcome,
    ) -> (
        FxMap<PredicateId, BTreeSet<Tuple>>,
        FxMap<PredicateId, BTreeSet<Tuple>>,
    ) {
        // ---- D-step (Over-deletion) ----
        // Seed over-deletions from removed EDB tuples + rules whose body matched
        // a removed lower-stratum/RL/data_prop tuple.
        // Note: lower strata / RL / data_props are already at post-delta state,
        // so when matching a removed lower-stratum atom `A`, we seed `A` with
        // the removed tuple and match remaining atoms against current state ∪
        // removed lower-stratum tuples!
        let mut overdeleted: BTreeSet<(PredicateId, Tuple)> = BTreeSet::new();
        let mut del_q: VecDeque<(PredicateId, Tuple)> = VecDeque::new();

        for (pid, tuple) in s_edb_rems {
            if self.relations[pid.0 as usize].contains_bound(tuple)
                && overdeleted.insert((*pid, tuple.clone()))
            {
                del_q.push_back((*pid, tuple.clone()));
            }
        }

        // Seed over-deletions from lower-stratum / RL / data_prop removals.
        for &ri in &sp.rule_indices {
            let rule = self.rules[ri].clone();
            let DatalogHead::Rel(head_pid, ref head_args) = rule.head else {
                continue;
            };
            for (atom_idx, lit) in rule.body.iter().enumerate() {
                let BodyLiteral::Pos(src) = lit else {
                    continue;
                };
                let mut seed_envs: Vec<FxMap<u16, DatalogValue>> = Vec::new();
                match src {
                    SourceAtom::Rel(pid, args) => {
                        if let Some(rems) = lower_pred_removed.get(pid) {
                            for tuple in rems {
                                let mut env = FxMap::default();
                                if bind_terms_from_tuple(args, tuple, &mut env) {
                                    seed_envs.push(env);
                                }
                            }
                        }
                    }
                    SourceAtom::RlClass(c, x) => {
                        for &(rc, ind) in rl_removed_classes {
                            if rc == *c {
                                let mut env = FxMap::default();
                                if bind_term(x, &DatalogValue::Individual(ind), &mut env) {
                                    seed_envs.push(env);
                                }
                            }
                        }
                    }
                    SourceAtom::RlRole(r, s, o) => {
                        for &(rr, a, b) in rl_removed_roles {
                            let matched = match *r {
                                Role::Atomic(rn) if rn == rr => Some((a, b)),
                                Role::Inverse(rn) if rn == rr => Some((b, a)),
                                _ => None,
                            };
                            if let Some((sa, ob)) = matched {
                                let mut env = FxMap::default();
                                if bind_term(s, &DatalogValue::Individual(sa), &mut env)
                                    && bind_term(o, &DatalogValue::Individual(ob), &mut env)
                                {
                                    seed_envs.push(env);
                                }
                            }
                        }
                    }
                    SourceAtom::DataProp(dp, s, v) => {
                        for (rp, ind, lit_val) in dp_removed {
                            if rp == dp {
                                let mut env = FxMap::default();
                                if bind_term(s, &DatalogValue::Individual(*ind), &mut env)
                                    && bind_term(
                                        v,
                                        &DatalogValue::Literal(lit_val.clone()),
                                        &mut env,
                                    )
                                {
                                    seed_envs.push(env);
                                }
                            }
                        }
                    }
                }
                if seed_envs.is_empty() {
                    continue;
                }
                let remaining: Vec<BodyLiteral> = rule
                    .body
                    .iter()
                    .enumerate()
                    .filter(|&(i, _)| i != atom_idx)
                    .map(|(_, l)| l.clone())
                    .collect();
                for seed in seed_envs {
                    let mut envs = Vec::new();
                    self.eval_rule_body_with_extra_removed(
                        &remaining,
                        Some(&seed),
                        lower_pred_removed,
                        rl_removed_classes,
                        rl_removed_roles,
                        dp_removed,
                        &mut envs,
                    );
                    for env in envs {
                        if let Some(tuple) = instantiate_tuple(head_args, &env)
                            && self.relations[head_pid.0 as usize].contains_bound(&tuple)
                            && overdeleted.insert((head_pid, tuple.clone()))
                        {
                            del_q.push_back((head_pid, tuple));
                        }
                    }
                }
            }
        }

        // Forward-propagate over-deletions through stratum `s` rules over pre-delta M_s!
        while let Some((del_pid, del_tuple)) = del_q.pop_front() {
            for &ri in &sp.rule_indices {
                let rule = self.rules[ri].clone();
                let DatalogHead::Rel(head_pid, ref head_args) = rule.head else {
                    continue;
                };
                for (atom_idx, lit) in rule.body.iter().enumerate() {
                    let BodyLiteral::Pos(SourceAtom::Rel(pid, args)) = lit else {
                        continue;
                    };
                    if *pid != del_pid {
                        continue;
                    }
                    let mut seed = FxMap::default();
                    if !bind_terms_from_tuple(args, &del_tuple, &mut seed) {
                        continue;
                    }
                    let remaining: Vec<BodyLiteral> = rule
                        .body
                        .iter()
                        .enumerate()
                        .filter(|&(i, _)| i != atom_idx)
                    .map(|(_, l)| l.clone())
                        .collect();
                    let mut envs = Vec::new();
                    self.eval_rule_body_with_extra_removed(
                        &remaining,
                        Some(&seed),
                        lower_pred_removed,
                        rl_removed_classes,
                        rl_removed_roles,
                        dp_removed,
                        &mut envs,
                    );
                    for env in envs {
                        if let Some(tuple) = instantiate_tuple(head_args, &env)
                            && self.relations[head_pid.0 as usize].contains_bound(&tuple)
                            && overdeleted.insert((head_pid, tuple.clone()))
                        {
                            del_q.push_back((head_pid, tuple));
                        }
                    }
                }
            }
        }

        // Strip `D_s` from live relations (`M_s \ D_s`).
        for (pid, tuple) in &overdeleted {
            self.relations[pid.0 as usize].remove_live(tuple);
        }

        // ---- B-step (One-step Backward Re-derivation) ----
        // Check every over-deleted `(pid, tuple)` against surviving explicit
        // counts AND 1-step derivations over `M_s \ D_s` (and post-delta lower strata).
        let mut to_restore: Vec<(PredicateId, Tuple)> = Vec::new();
        for (pid, tuple) in &overdeleted {
            if self.relations[pid.0 as usize].explicit_count(tuple) > 0 {
                to_restore.push((*pid, tuple.clone()));
                continue;
            }
            let mut rederived = false;
            for &ri in &sp.rule_indices {
                let rule = &self.rules[ri];
                let DatalogHead::Rel(head_pid, ref head_args) = rule.head else {
                    continue;
                };
                if head_pid != *pid {
                    continue;
                }
                let mut seed = FxMap::default();
                if !bind_terms_from_tuple(head_args, tuple, &mut seed) {
                    continue;
                }
                if self.rule_body_has_any_match(&rule.body, Some(&seed)) {
                    rederived = true;
                    break;
                }
            }
            if rederived {
                to_restore.push((*pid, tuple.clone()));
            }
        }

        // ---- F-step (Forward Re-saturation) ----
        let mut pending: VecDeque<(PredicateId, Tuple)> = VecDeque::new();
        let mut inserted: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();
        for (pid, tuple) in to_restore {
            if self.relations[pid.0 as usize].insert_live(tuple.clone()) {
                inserted.entry(pid).or_default().insert(tuple.clone());
                pending.push_back((pid, tuple));
            }
        }
        for (pid, tuple) in s_edb_adds {
            if self.relations[pid.0 as usize].insert_live(tuple.clone()) {
                inserted.entry(*pid).or_default().insert(tuple.clone());
                pending.push_back((*pid, tuple.clone()));
            }
        }
        self.seed_positive_stratum_from_lower_adds(
            sp,
            lower_pred_added,
            rl_added_classes,
            rl_added_roles,
            dp_added,
            &mut inserted,
            &mut pending,
        );
        self.saturate_positive_stratum_seminaive(sp, &mut pending, &mut inserted);

        // Compute exact net `(added, removed)` = `(inserted \ overdeleted, overdeleted \ inserted)`.
        let mut out_pred_added: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();
        let mut out_pred_removed: FxMap<PredicateId, BTreeSet<Tuple>> = FxMap::default();
        for (pid, tuple) in &overdeleted {
            let restored = inserted.get(pid).is_some_and(|s| s.contains(tuple));
            if !restored {
                out_pred_removed
                    .entry(*pid)
                    .or_default()
                    .insert(tuple.clone());
                outcome
                    .removed_tuples
                    .entry(*pid)
                    .or_default()
                    .insert(tuple.clone());
            }
        }
        for (pid, set) in inserted {
            for tuple in set {
                if !overdeleted.contains(&(pid, tuple.clone())) {
                    out_pred_added.entry(pid).or_default().insert(tuple.clone());
                    outcome.added_tuples.entry(pid).or_default().insert(tuple);
                }
            }
        }
        (out_pred_added, out_pred_removed)
    }

    // --------------------------------------------------------- Body Evaluator

    fn rule_body_has_any_match(
        &self,
        body: &[BodyLiteral],
        seed: Option<&FxMap<u16, DatalogValue>>,
    ) -> bool {
        let mut envs = Vec::new();
        self.eval_rule_body_inner(body, seed, None, true, &mut envs);
        !envs.is_empty()
    }

    fn eval_rule_body(
        &self,
        body: &[BodyLiteral],
        seed: Option<&FxMap<u16, DatalogValue>>,
        out: &mut Vec<FxMap<u16, DatalogValue>>,
    ) {
        self.eval_rule_body_inner(body, seed, None, false, out);
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_rule_body_with_extra_removed(
        &self,
        body: &[BodyLiteral],
        seed: Option<&FxMap<u16, DatalogValue>>,
        removed_preds: &FxMap<PredicateId, BTreeSet<Tuple>>,
        removed_rl_classes: &[(ConceptName, IndividualName)],
        removed_rl_roles: &[(RoleName, IndividualName, IndividualName)],
        removed_data_props: &[(DataPropertyName, IndividualName, Literal)],
        out: &mut Vec<FxMap<u16, DatalogValue>>,
    ) {
        let extra = ExtraRemoved {
            preds: removed_preds,
            rl_classes: removed_rl_classes,
            rl_roles: removed_rl_roles,
            data_props: removed_data_props,
        };
        self.eval_rule_body_inner(body, seed, Some(&extra), false, out);
    }

    fn eval_rule_body_inner(
        &self,
        body: &[BodyLiteral],
        seed: Option<&FxMap<u16, DatalogValue>>,
        extra_removed: Option<&ExtraRemoved<'_>>,
        stop_after_first: bool,
        out: &mut Vec<FxMap<u16, DatalogValue>>,
    ) {
        // Partition body into:
        // 1. Positive atoms (joined greedily in bound-first order),
        // 2. Non-positive literals (Not, Aggregate, Builtin) evaluated in original
        //    declaration order once positive atoms bind all safe variables.
        let mut pos_atoms: Vec<&SourceAtom> = Vec::new();
        let mut post_lits: Vec<&BodyLiteral> = Vec::new();
        for lit in body {
            match lit {
                BodyLiteral::Pos(s) => pos_atoms.push(s),
                other => post_lits.push(other),
            }
        }

        let mut env = seed.cloned().unwrap_or_default();
        let mut used = vec![false; pos_atoms.len()];
        self.join_positive_atoms(
            &pos_atoms,
            &post_lits,
            &mut used,
            0,
            &mut env,
            extra_removed,
            stop_after_first,
            out,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn join_positive_atoms(
        &self,
        pos_atoms: &[&SourceAtom],
        post_lits: &[&BodyLiteral],
        used: &mut [bool],
        matched_count: usize,
        env: &mut FxMap<u16, DatalogValue>,
        extra_removed: Option<&ExtraRemoved<'_>>,
        stop_after_first: bool,
        out: &mut Vec<FxMap<u16, DatalogValue>>,
    ) {
        if stop_after_first && !out.is_empty() {
            return;
        }
        if matched_count == pos_atoms.len() {
            self.eval_post_literals(post_lits, 0, env, stop_after_first, out);
            return;
        }

        // Pick next unused positive atom with fewest unbound variables (most selective!).
        let next_idx = (0..pos_atoms.len())
            .filter(|&i| !used[i])
            .min_by_key(|&i| (count_unbound(pos_atoms[i], env), i))
            .expect("matched_count < pos_atoms.len()");

        used[next_idx] = true;
        let atom = pos_atoms[next_idx];
        let mut matches: Vec<FxMap<u16, DatalogValue>> = Vec::new();
        self.match_source_atom(atom, env, extra_removed, &mut matches);

        for new_bindings in matches {
            let mut added_keys: SmallVec<[u16; 3]> = SmallVec::new();
            for (k, v) in new_bindings {
                if !env.contains_key(&k) {
                    env.insert(k, v);
                    added_keys.push(k);
                }
            }
            self.join_positive_atoms(
                pos_atoms,
                post_lits,
                used,
                matched_count + 1,
                env,
                extra_removed,
                stop_after_first,
                out,
            );
            for k in added_keys {
                env.swap_remove(&k);
            }
            if stop_after_first && !out.is_empty() {
                break;
            }
        }
        used[next_idx] = false;
    }

    fn eval_post_literals(
        &self,
        post_lits: &[&BodyLiteral],
        idx: usize,
        env: &mut FxMap<u16, DatalogValue>,
        stop_after_first: bool,
        out: &mut Vec<FxMap<u16, DatalogValue>>,
    ) {
        if stop_after_first && !out.is_empty() {
            return;
        }
        if idx == post_lits.len() {
            out.push(env.clone());
            return;
        }
        match post_lits[idx] {
            BodyLiteral::Not(src) => {
                let mut tmp = Vec::new();
                self.match_source_atom(src, env, None, &mut tmp);
                if tmp.is_empty() {
                    self.eval_post_literals(post_lits, idx + 1, env, stop_after_first, out);
                }
            }
            BodyLiteral::Aggregate(agg) => {
                if let Some(val) = self.eval_aggregate(agg, env) {
                    if let Some(existing) = env.get(&agg.target) {
                        if existing == &val {
                            self.eval_post_literals(post_lits, idx + 1, env, stop_after_first, out);
                        }
                    } else {
                        env.insert(agg.target, val);
                        self.eval_post_literals(post_lits, idx + 1, env, stop_after_first, out);
                        env.swap_remove(&agg.target);
                    }
                }
            }
            BodyLiteral::Builtin(op) => {
                match self.eval_builtin(op, env) {
                    BuiltinResult::Guard(true) => {
                        self.eval_post_literals(post_lits, idx + 1, env, stop_after_first, out);
                    }
                    BuiltinResult::Guard(false) | BuiltinResult::Fail => {}
                    BuiltinResult::Bind(var, val) => {
                        if let Some(existing) = env.get(&var) {
                            if existing == &val {
                                self.eval_post_literals(
                                    post_lits,
                                    idx + 1,
                                    env,
                                    stop_after_first,
                                    out,
                                );
                            }
                        } else {
                            env.insert(var, val);
                            self.eval_post_literals(post_lits, idx + 1, env, stop_after_first, out);
                            env.swap_remove(&var);
                        }
                    }
                }
            }
            BodyLiteral::Pos(_) => unreachable!("positive literals handled earlier"),
        }
    }

    fn match_source_atom(
        &self,
        atom: &SourceAtom,
        env: &FxMap<u16, DatalogValue>,
        extra_removed: Option<&ExtraRemoved<'_>>,
        out: &mut Vec<FxMap<u16, DatalogValue>>,
    ) {
        match atom {
            SourceAtom::Rel(pid, args) => {
                let mut tuples = Vec::new();
                self.relations[pid.0 as usize].matches_pattern(args, env, &mut tuples);
                if let Some(extra) = extra_removed
                    && let Some(rems) = extra.preds.get(pid)
                {
                    for t in rems {
                        if tuple_matches_terms(t, args, env) {
                            tuples.push(t.clone());
                        }
                    }
                }
                for t in tuples {
                    let mut b = FxMap::default();
                    if bind_terms_from_tuple(args, &t, &mut b) {
                        out.push(b);
                    }
                }
            }
            SourceAtom::RlClass(c, x) => {
                if let Some(val) = resolve_term(x, env) {
                    if let DatalogValue::Individual(ind) = val {
                        let hit = self.rl.has_class_membership(*c, ind)
                            || extra_removed.is_some_and(|e| {
                                e.rl_classes.iter().any(|&(rc, ri)| rc == *c && ri == ind)
                            });
                        if hit {
                            out.push(FxMap::default());
                        }
                    }
                } else if let DatalogTerm::Var(v) = x {
                    let mut seen: BTreeSet<IndividualName> = BTreeSet::new();
                    self.rl.for_each_concept_member(*c, |ind| {
                        seen.insert(ind);
                    });
                    if let Some(extra) = extra_removed {
                        for &(rc, ri) in extra.rl_classes {
                            if rc == *c {
                                seen.insert(ri);
                            }
                        }
                    }
                    for ind in seen {
                        let mut b = FxMap::default();
                        b.insert(*v, DatalogValue::Individual(ind));
                        out.push(b);
                    }
                }
            }
            SourceAtom::RlRole(role, s, o) => {
                let s_val = resolve_term(s, env);
                let o_val = resolve_term(o, env);
                let check_extra = |sa: IndividualName, ob: IndividualName| -> bool {
                    extra_removed.is_some_and(|e| {
                        e.rl_roles.iter().any(|&(rr, a, b)| match *role {
                            Role::Atomic(rn) => rn == rr && a == sa && b == ob,
                            Role::Inverse(rn) => rn == rr && b == sa && a == ob,
                            Role::Top => false,
                        })
                    })
                };
                match (s_val, o_val) {
                    (Some(DatalogValue::Individual(a)), Some(DatalogValue::Individual(b))) => {
                        let hit = match *role {
                            Role::Atomic(rn) => self.rl.has_role_assertion(rn, a, b),
                            Role::Inverse(rn) => self.rl.has_role_assertion(rn, b, a),
                            Role::Top => false,
                        } || check_extra(a, b);
                        if hit {
                            out.push(FxMap::default());
                        }
                    }
                    (Some(DatalogValue::Individual(a)), None) => {
                        if let DatalogTerm::Var(vo) = o {
                            let mut seen: BTreeSet<IndividualName> = BTreeSet::new();
                            self.rl.for_each_role_target(*role, a, |b| {
                                seen.insert(b);
                            });
                            if let Some(extra) = extra_removed {
                                for &(rr, ea, eb) in extra.rl_roles {
                                    match *role {
                                        Role::Atomic(rn) if rn == rr && ea == a => {
                                            seen.insert(eb);
                                        }
                                        Role::Inverse(rn) if rn == rr && eb == a => {
                                            seen.insert(ea);
                                        }
                                        _ => {}
                                    }
                                }
                            }
                            for b in seen {
                                let mut bnd = FxMap::default();
                                bnd.insert(*vo, DatalogValue::Individual(b));
                                out.push(bnd);
                            }
                        }
                    }
                    (None, Some(DatalogValue::Individual(b))) => {
                        if let DatalogTerm::Var(vs) = s {
                            let mut seen: BTreeSet<IndividualName> = BTreeSet::new();
                            self.rl.for_each_role_source(*role, b, |a| {
                                seen.insert(a);
                            });
                            if let Some(extra) = extra_removed {
                                for &(rr, ea, eb) in extra.rl_roles {
                                    match *role {
                                        Role::Atomic(rn) if rn == rr && eb == b => {
                                            seen.insert(ea);
                                        }
                                        Role::Inverse(rn) if rn == rr && ea == b => {
                                            seen.insert(eb);
                                        }
                                        _ => {}
                                    }
                                }
                            }
                            for a in seen {
                                let mut bnd = FxMap::default();
                                bnd.insert(*vs, DatalogValue::Individual(a));
                                out.push(bnd);
                            }
                        }
                    }
                    (None, None) => {
                        let mut seen: BTreeSet<(IndividualName, IndividualName)> = BTreeSet::new();
                        self.rl.for_each_role_pair(*role, |a, b| {
                            seen.insert((a, b));
                        });
                        if let Some(extra) = extra_removed {
                            for &(rr, ea, eb) in extra.rl_roles {
                                match *role {
                                    Role::Atomic(rn) if rn == rr => {
                                        seen.insert((ea, eb));
                                    }
                                    Role::Inverse(rn) if rn == rr => {
                                        seen.insert((eb, ea));
                                    }
                                    _ => {}
                                }
                            }
                        }
                        for (a, b) in seen {
                            let mut bnd = FxMap::default();
                            if bind_term(s, &DatalogValue::Individual(a), &mut bnd)
                                && bind_term(o, &DatalogValue::Individual(b), &mut bnd)
                            {
                                out.push(bnd);
                            }
                        }
                    }
                    _ => {}
                }
            }
            SourceAtom::DataProp(dp, s, v) => {
                let s_val = resolve_term(s, env);
                let v_val = resolve_term(v, env);
                match (s_val, v_val) {
                    (Some(DatalogValue::Individual(ind)), Some(DatalogValue::Literal(lit))) => {
                        let hit = self.data_props.contains(*dp, ind, &lit)
                            || extra_removed.is_some_and(|e| {
                                e.data_props
                                    .iter()
                                    .any(|(rp, ri, rl)| rp == dp && *ri == ind && rl == &lit)
                            });
                        if hit {
                            out.push(FxMap::default());
                        }
                    }
                    (Some(DatalogValue::Individual(ind)), None) => {
                        if let DatalogTerm::Var(vv) = v {
                            let mut seen: BTreeSet<DatalogValue> = BTreeSet::new();
                            for lit in self.data_props.values_of(*dp, ind) {
                                seen.insert(DatalogValue::Literal(lit.clone()));
                            }
                            if let Some(extra) = extra_removed {
                                for (rp, ri, rl) in extra.data_props {
                                    if rp == dp && *ri == ind {
                                        seen.insert(DatalogValue::Literal(rl.clone()));
                                    }
                                }
                            }
                            for lit_val in seen {
                                let mut bnd = FxMap::default();
                                bnd.insert(*vv, lit_val);
                                out.push(bnd);
                            }
                        }
                    }
                    (None, Some(DatalogValue::Literal(lit))) => {
                        if let DatalogTerm::Var(vs) = s {
                            let mut seen: BTreeSet<IndividualName> = BTreeSet::new();
                            for (ind, l) in self.data_props.pairs_of(*dp) {
                                if l == &lit {
                                    seen.insert(*ind);
                                }
                            }
                            if let Some(extra) = extra_removed {
                                for (rp, ri, rl) in extra.data_props {
                                    if rp == dp && rl == &lit {
                                        seen.insert(*ri);
                                    }
                                }
                            }
                            for ind in seen {
                                let mut bnd = FxMap::default();
                                bnd.insert(*vs, DatalogValue::Individual(ind));
                                out.push(bnd);
                            }
                        }
                    }
                    (None, None) => {
                        let mut seen: BTreeSet<(IndividualName, DatalogValue)> = BTreeSet::new();
                        for (ind, lit) in self.data_props.pairs_of(*dp) {
                            seen.insert((*ind, DatalogValue::Literal(lit.clone())));
                        }
                        if let Some(extra) = extra_removed {
                            for (rp, ri, rl) in extra.data_props {
                                if rp == dp {
                                    seen.insert((*ri, DatalogValue::Literal(rl.clone())));
                                }
                            }
                        }
                        for (ind, lit_val) in seen {
                            let mut bnd = FxMap::default();
                            if bind_term(s, &DatalogValue::Individual(ind), &mut bnd)
                                && bind_term(v, &lit_val, &mut bnd)
                            {
                                out.push(bnd);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    fn eval_aggregate(
        &self,
        agg: &AggregateAtom,
        env: &FxMap<u16, DatalogValue>,
    ) -> Option<DatalogValue> {
        // Project `env` strictly onto `agg.group_by` so unrelated body variables
        // do not accidentally over-constrain the aggregate source atom!
        let mut group_env: FxMap<u16, DatalogValue> = FxMap::default();
        for &gv in &agg.group_by {
            group_env.insert(gv, env.get(&gv)?.clone());
        }
        let mut matches = Vec::new();
        self.match_source_atom(&agg.source, &group_env, None, &mut matches);

        if matches.is_empty() {
            return if agg.emit_on_empty {
                match agg.op {
                    DatalogAggregate::Count
                    | DatalogAggregate::CountDistinct
                    | DatalogAggregate::Sum => Some(DatalogValue::Int(0)),
                    DatalogAggregate::Min | DatalogAggregate::Max | DatalogAggregate::Avg => None,
                }
            } else {
                None
            };
        }

        let extract_vals = |agg_var: u16| -> Vec<DatalogValue> {
            matches
                .iter()
                .filter_map(|m| m.get(&agg_var).or_else(|| group_env.get(&agg_var)).cloned())
                .collect()
        };

        match agg.op {
            DatalogAggregate::Count => Some(DatalogValue::Int(matches.len() as i64)),
            DatalogAggregate::CountDistinct => {
                let v = agg.agg_var?;
                let uniq: BTreeSet<DatalogValue> = extract_vals(v).into_iter().collect();
                Some(DatalogValue::Int(uniq.len() as i64))
            }
            DatalogAggregate::Sum => {
                let v = agg.agg_var?;
                let vals = extract_vals(v);
                if vals.is_empty() {
                    return agg.emit_on_empty.then_some(DatalogValue::Int(0));
                }
                let mut int_sum: Option<i64> = Some(0);
                let mut float_sum = 0.0f64;
                for val in &vals {
                    if let (Some(acc), Some(n)) = (int_sum, val.as_i64()) {
                        int_sum = acc.checked_add(n);
                        float_sum += n as f64;
                    } else if let Some(f) = val.as_f64() {
                        int_sum = None;
                        float_sum += f;
                    } else {
                        return None;
                    }
                }
                match int_sum {
                    Some(n) => Some(DatalogValue::Int(n)),
                    None => DatalogValue::float(float_sum),
                }
            }
            DatalogAggregate::Avg => {
                let v = agg.agg_var?;
                let vals = extract_vals(v);
                if vals.is_empty() {
                    return None;
                }
                let mut sum = 0.0f64;
                for val in &vals {
                    sum += val.as_f64()?;
                }
                DatalogValue::float(sum / vals.len() as f64)
            }
            DatalogAggregate::Min => {
                let v = agg.agg_var?;
                let vals = extract_vals(v);
                vals.into_iter().min_by(|a, b| {
                    a.cmp_semantic(b, self.interner.as_ref())
                        .unwrap_or_else(|| a.cmp(b))
                })
            }
            DatalogAggregate::Max => {
                let v = agg.agg_var?;
                let vals = extract_vals(v);
                vals.into_iter().max_by(|a, b| {
                    a.cmp_semantic(b, self.interner.as_ref())
                        .unwrap_or_else(|| a.cmp(b))
                })
            }
        }
    }

    fn eval_builtin(&self, op: &BuiltinOp, env: &FxMap<u16, DatalogValue>) -> BuiltinResult {
        let interner = self.interner.as_ref();
        match op {
            BuiltinOp::Add(a, b, out) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Fail;
                };
                if let (Some(ia), Some(ib)) = (va.as_i64(), vb.as_i64())
                    && let Some(sum) = ia.checked_add(ib)
                {
                    return BuiltinResult::Bind(*out, DatalogValue::Int(sum));
                }
                match (va.as_f64(), vb.as_f64()).map_f64(|x, y| x + y) {
                    Some(v) => BuiltinResult::Bind(*out, v),
                    None => BuiltinResult::Fail,
                }
            }
            BuiltinOp::Sub(a, b, out) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Fail;
                };
                if let (Some(ia), Some(ib)) = (va.as_i64(), vb.as_i64())
                    && let Some(diff) = ia.checked_sub(ib)
                {
                    return BuiltinResult::Bind(*out, DatalogValue::Int(diff));
                }
                match (va.as_f64(), vb.as_f64()).map_f64(|x, y| x - y) {
                    Some(v) => BuiltinResult::Bind(*out, v),
                    None => BuiltinResult::Fail,
                }
            }
            BuiltinOp::Mul(a, b, out) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Fail;
                };
                if let (Some(ia), Some(ib)) = (va.as_i64(), vb.as_i64())
                    && let Some(prod) = ia.checked_mul(ib)
                {
                    return BuiltinResult::Bind(*out, DatalogValue::Int(prod));
                }
                match (va.as_f64(), vb.as_f64()).map_f64(|x, y| x * y) {
                    Some(v) => BuiltinResult::Bind(*out, v),
                    None => BuiltinResult::Fail,
                }
            }
            BuiltinOp::Div(a, b, out) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Fail;
                };
                let (Some(fa), Some(fb)) = (va.as_f64(), vb.as_f64()) else {
                    return BuiltinResult::Fail;
                };
                if fb == 0.0 {
                    return BuiltinResult::Fail;
                }
                match DatalogValue::float(fa / fb) {
                    Some(v) => BuiltinResult::Bind(*out, v),
                    None => BuiltinResult::Fail,
                }
            }
            BuiltinOp::Mod(a, b, out) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Fail;
                };
                let (Some(ia), Some(ib)) = (va.as_i64(), vb.as_i64()) else {
                    return BuiltinResult::Fail;
                };
                if ib == 0 {
                    return BuiltinResult::Fail;
                }
                match ia.checked_rem(ib) {
                    Some(r) => BuiltinResult::Bind(*out, DatalogValue::Int(r)),
                    None => BuiltinResult::Fail,
                }
            }
            BuiltinOp::Abs(a, out) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Fail;
                };
                if let Some(ia) = va.as_i64()
                    && let Some(ab) = ia.checked_abs()
                {
                    return BuiltinResult::Bind(*out, DatalogValue::Int(ab));
                }
                match va.as_f64().and_then(|f| DatalogValue::float(f.abs())) {
                    Some(v) => BuiltinResult::Bind(*out, v),
                    None => BuiltinResult::Fail,
                }
            }
            BuiltinOp::Eq(a, b) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(va.cmp_semantic(&vb, interner) == Some(Ordering::Equal))
            }
            BuiltinOp::Neq(a, b) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(va.cmp_semantic(&vb, interner) != Some(Ordering::Equal))
            }
            BuiltinOp::Lt(a, b) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(va.cmp_semantic(&vb, interner) == Some(Ordering::Less))
            }
            BuiltinOp::Le(a, b) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(matches!(
                    va.cmp_semantic(&vb, interner),
                    Some(Ordering::Less | Ordering::Equal)
                ))
            }
            BuiltinOp::Gt(a, b) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(va.cmp_semantic(&vb, interner) == Some(Ordering::Greater))
            }
            BuiltinOp::Ge(a, b) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(matches!(
                    va.cmp_semantic(&vb, interner),
                    Some(Ordering::Greater | Ordering::Equal)
                ))
            }
            BuiltinOp::StrLen(a, out) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Fail;
                };
                let len = va.as_str_value(interner).chars().count() as i64;
                BuiltinResult::Bind(*out, DatalogValue::Int(len))
            }
            BuiltinOp::ToLower(a, out) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Fail;
                };
                BuiltinResult::Bind(*out, DatalogValue::Str(va.as_str_value(interner).to_lowercase()))
            }
            BuiltinOp::ToUpper(a, out) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Fail;
                };
                BuiltinResult::Bind(*out, DatalogValue::Str(va.as_str_value(interner).to_uppercase()))
            }
            BuiltinOp::Concat(a, b, out) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Fail;
                };
                let mut s = va.as_str_value(interner);
                s.push_str(&vb.as_str_value(interner));
                BuiltinResult::Bind(*out, DatalogValue::Str(s))
            }
            BuiltinOp::Contains(a, b) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(va.as_str_value(interner).contains(&vb.as_str_value(interner)))
            }
            BuiltinOp::StartsWith(a, b) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(
                    va.as_str_value(interner)
                        .starts_with(&vb.as_str_value(interner)),
                )
            }
            BuiltinOp::EndsWith(a, b) => {
                let (Some(va), Some(vb)) = (resolve_term(a, env), resolve_term(b, env)) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(
                    va.as_str_value(interner)
                        .ends_with(&vb.as_str_value(interner)),
                )
            }
            BuiltinOp::RegexMatch {
                input,
                pattern,
                flags,
                negated,
            } => {
                let Some(va) = resolve_term(input, env) else {
                    return BuiltinResult::Guard(false);
                };
                let s = va.as_str_value(interner);
                let matched = regex_matches(pattern, &s, flags.as_deref()).unwrap_or(false);
                BuiltinResult::Guard(if *negated { !matched } else { matched })
            }
            BuiltinOp::DateBefore(a, b) => {
                let (Some(ta), Some(tb)) = (
                    resolve_term(a, env).and_then(|v| v.as_temporal_seconds()),
                    resolve_term(b, env).and_then(|v| v.as_temporal_seconds()),
                ) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(ta < tb)
            }
            BuiltinOp::DateAfter(a, b) => {
                let (Some(ta), Some(tb)) = (
                    resolve_term(a, env).and_then(|v| v.as_temporal_seconds()),
                    resolve_term(b, env).and_then(|v| v.as_temporal_seconds()),
                ) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(ta > tb)
            }
            BuiltinOp::DateEquals(a, b) => {
                let (Some(ta), Some(tb)) = (
                    resolve_term(a, env).and_then(|v| v.as_temporal_seconds()),
                    resolve_term(b, env).and_then(|v| v.as_temporal_seconds()),
                ) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(ta == tb)
            }
            BuiltinOp::DateDiffDays(a, b, out) => {
                let (Some(ta), Some(tb)) = (
                    resolve_term(a, env).and_then(|v| v.as_temporal_seconds()),
                    resolve_term(b, env).and_then(|v| v.as_temporal_seconds()),
                ) else {
                    return BuiltinResult::Fail;
                };
                BuiltinResult::Bind(*out, DatalogValue::Int((ta - tb) / 86_400))
            }
            BuiltinOp::HasDatatype(a, dt) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(value_matches_datatype(&va, dt))
            }
            BuiltinOp::NotHasDatatype(a, dt) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(!value_matches_datatype(&va, dt))
            }
            BuiltinOp::IsIndividual(a) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(matches!(va, DatalogValue::Individual(_)))
            }
            BuiltinOp::IsLiteral(a) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(!matches!(va, DatalogValue::Individual(_)))
            }
            BuiltinOp::LangMatches(a, tag) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Guard(false);
                };
                let Some(lang) = va.lang_tag() else {
                    return BuiltinResult::Guard(false);
                };
                let ok = if tag == "*" {
                    !lang.is_empty()
                } else {
                    let ll = lang.to_ascii_lowercase();
                    let tl = tag.to_ascii_lowercase();
                    ll == tl || ll.starts_with(&format!("{tl}-"))
                };
                BuiltinResult::Guard(ok)
            }
            BuiltinOp::LangTag(a, out) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Fail;
                };
                match va.lang_tag() {
                    Some(tag) => BuiltinResult::Bind(*out, DatalogValue::Str(tag.to_ascii_lowercase())),
                    None => BuiltinResult::Fail,
                }
            }
            BuiltinOp::ValueIn(a, allowed) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(
                    allowed
                        .iter()
                        .any(|c| va.cmp_semantic(c, interner) == Some(Ordering::Equal)),
                )
            }
            BuiltinOp::NotValueIn(a, allowed) => {
                let Some(va) = resolve_term(a, env) else {
                    return BuiltinResult::Guard(false);
                };
                BuiltinResult::Guard(
                    !allowed
                        .iter()
                        .any(|c| va.cmp_semantic(c, interner) == Some(Ordering::Equal)),
                )
            }
        }
    }

    // --------------------------------------------------------- Query Helpers

    /// Return the canonical sorted live tuple set for relational predicate `pred`.
    #[must_use]
    pub fn relation_tuples(&self, pred: PredicateId) -> Option<&BTreeSet<Tuple>> {
        self.relations.get(pred.0 as usize).map(|r| &r.live)
    }

    /// `true` iff `tuple` is currently live in relational predicate `pred`.
    #[must_use]
    pub fn contains_tuple(&self, pred: PredicateId, tuple: &Tuple) -> bool {
        self.relations
            .get(pred.0 as usize)
            .is_some_and(|r| r.contains_bound(tuple))
    }

    /// Total live tuples across all relational predicates (excluding `RlProgram`).
    #[must_use]
    pub fn total_relation_tuples(&self) -> usize {
        self.relations.iter().map(|r| r.live.len()).sum()
    }
}

// =========================================================== Internal Helpers

struct ExtraRemoved<'a> {
    preds: &'a FxMap<PredicateId, BTreeSet<Tuple>>,
    rl_classes: &'a [(ConceptName, IndividualName)],
    rl_roles: &'a [(RoleName, IndividualName, IndividualName)],
    data_props: &'a [(DataPropertyName, IndividualName, Literal)],
}

enum BuiltinResult {
    Guard(bool),
    Bind(u16, DatalogValue),
    Fail,
}

trait PairF64Ext {
    fn map_f64(self, f: impl FnOnce(f64, f64) -> f64) -> Option<DatalogValue>;
}

impl PairF64Ext for (Option<f64>, Option<f64>) {
    fn map_f64(self, f: impl FnOnce(f64, f64) -> f64) -> Option<DatalogValue> {
        let (Some(a), Some(b)) = self else {
            return None;
        };
        DatalogValue::float(f(a, b))
    }
}

fn value_matches_datatype(val: &DatalogValue, expected: &Datatype) -> bool {
    match val {
        DatalogValue::Literal(lit) => {
            if &lit.datatype == expected || *expected == Datatype::RdfsLiteral {
                return is_well_formed_literal(lit);
            }
            // Subtype compatibility for XSD integer hierarchy when expected is `xsd:integer`
            if *expected == Datatype::Integer && lit.datatype.is_integer_family() {
                return is_well_formed_literal(lit);
            }
            false
        }
        DatalogValue::Int(_) => *expected == Datatype::Integer || expected.is_integer_family(),
        DatalogValue::Float(_) => {
            matches!(
                expected,
                Datatype::Double | Datatype::Float | Datatype::Decimal
            )
        }
        DatalogValue::Str(_) => *expected == Datatype::String,
        DatalogValue::Bool(_) => *expected == Datatype::Boolean,
        DatalogValue::Individual(_) => false,
    }
}

fn is_well_formed_literal(lit: &Literal) -> bool {
    let lex = lit.lexical.trim();
    match &lit.datatype {
        Datatype::Integer => lex.parse::<i128>().is_ok(),
        Datatype::Int => lex.parse::<i32>().is_ok(),
        Datatype::Long => lex.parse::<i64>().is_ok(),
        Datatype::Short => lex.parse::<i16>().is_ok(),
        Datatype::Byte => lex.parse::<i8>().is_ok(),
        Datatype::NonNegativeInteger => lex.parse::<u128>().is_ok(),
        Datatype::PositiveInteger => lex.parse::<u128>().is_ok_and(|n| n > 0),
        Datatype::NonPositiveInteger => lex.parse::<i128>().is_ok_and(|n| n <= 0),
        Datatype::NegativeInteger => lex.parse::<i128>().is_ok_and(|n| n < 0),
        Datatype::UnsignedLong => lex.parse::<u64>().is_ok(),
        Datatype::UnsignedInt => lex.parse::<u32>().is_ok(),
        Datatype::UnsignedShort => lex.parse::<u16>().is_ok(),
        Datatype::UnsignedByte => lex.parse::<u8>().is_ok(),
        Datatype::Decimal | Datatype::Double | Datatype::Float => lex.parse::<f64>().is_ok(),
        Datatype::Boolean => matches!(lex, "true" | "false" | "1" | "0"),
        Datatype::DateTime => parse_temporal_bound(lex, false).is_some(),
        Datatype::DateTimeStamp => parse_temporal_bound(lex, true).is_some(),
        Datatype::Custom(iri) if iri.ends_with("#date") => parse_ymd_date_seconds(lex).is_some(),
        _ => true,
    }
}

fn lower_swrl_term(term: Term, interner: Option<&Interner>) -> DatalogTerm {
    match term {
        Term::Var(v) => DatalogTerm::Var(u16::from(v)),
        Term::Ind(ind) => DatalogTerm::Const(DatalogValue::Individual(ind)),
        Term::Literal(lit_id) => {
            if let Some(lit) = interner.and_then(|i| i.resolve_literal(lit_id)) {
                DatalogTerm::Const(DatalogValue::Literal(lit.clone()))
            } else {
                DatalogTerm::Const(DatalogValue::Str(format!("lit:{}", lit_id.as_u32())))
            }
        }
    }
}

#[inline]
fn resolve_term(term: &DatalogTerm, env: &FxMap<u16, DatalogValue>) -> Option<DatalogValue> {
    match term {
        DatalogTerm::Const(v) => Some(v.clone()),
        DatalogTerm::Var(v) => env.get(v).cloned(),
    }
}

fn tuple_matches_terms(tuple: &Tuple, args: &[DatalogTerm], env: &FxMap<u16, DatalogValue>) -> bool {
    if tuple.len() != args.len() {
        return false;
    }
    let mut local_vars: SmallVec<[(u16, &DatalogValue); 4]> = SmallVec::new();
    for (val, term) in tuple.iter().zip(args.iter()) {
        match term {
            DatalogTerm::Const(c) => {
                if val != c {
                    return false;
                }
            }
            DatalogTerm::Var(v) => {
                if let Some(bound) = env.get(v) {
                    if bound != val {
                        return false;
                    }
                } else if let Some((_, prev)) = local_vars.iter().find(|(lv, _)| lv == v) {
                    if *prev != val {
                        return false;
                    }
                } else {
                    local_vars.push((*v, val));
                }
            }
        }
    }
    true
}

fn bind_term(term: &DatalogTerm, val: &DatalogValue, env: &mut FxMap<u16, DatalogValue>) -> bool {
    match term {
        DatalogTerm::Const(c) => c == val,
        DatalogTerm::Var(v) => match env.get(v) {
            Some(existing) => existing == val,
            None => {
                env.insert(*v, val.clone());
                true
            }
        },
    }
}

fn bind_terms_from_tuple(
    args: &[DatalogTerm],
    tuple: &Tuple,
    env: &mut FxMap<u16, DatalogValue>,
) -> bool {
    if args.len() != tuple.len() {
        return false;
    }
    for (term, val) in args.iter().zip(tuple.iter()) {
        if !bind_term(term, val, env) {
            return false;
        }
    }
    true
}

fn instantiate_tuple(args: &[DatalogTerm], env: &FxMap<u16, DatalogValue>) -> Option<Tuple> {
    let mut out = Tuple::with_capacity(args.len());
    for arg in args {
        out.push(resolve_term(arg, env)?);
    }
    Some(out)
}

fn count_unbound(atom: &SourceAtom, env: &FxMap<u16, DatalogValue>) -> usize {
    let mut vs = Vec::new();
    atom.vars(&mut vs);
    vs.sort_unstable();
    vs.dedup();
    vs.into_iter().filter(|v| !env.contains_key(v)).count()
}

/// Deterministic Tarjan Strongly Connected Components over `0..n`.
/// Emits components in reverse topological order of outgoing edges: for any edge
/// `u -> v` crossing two SCCs, `v`'s SCC appears BEFORE `u`'s SCC.
fn tarjan_scc(n: usize, edges: &[Vec<(usize, DepEdgeKind)>]) -> Vec<Vec<usize>> {
    struct State<'a> {
        edges: &'a [Vec<(usize, DepEdgeKind)>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<usize>>,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        st.indices[v] = Some(st.index);
        st.lowlink[v] = st.index;
        st.index += 1;
        st.stack.push(v);
        st.on_stack[v] = true;

        for &(w, _) in &st.edges[v] {
            if st.indices[w].is_none() {
                strongconnect(w, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w] {
                st.lowlink[v] = st.lowlink[v].min(st.indices[w].expect("indexed"));
            }
        }

        if st.lowlink[v] == st.indices[v].expect("indexed") {
            let mut comp = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort_unstable();
            st.sccs.push(comp);
        }
    }

    let mut st = State {
        edges,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if st.indices[v].is_none() {
            strongconnect(v, &mut st);
        }
    }
    st.sccs
}

// ====================================================================== Tests

#[cfg(test)]
mod tests {
    use super::*;
    use smallvec::smallvec;

    #[test]
    fn tarjan_scc_detects_unstratifiable_negative_and_aggregate_cycles() {
        let mut prog = StratifiedProgram::new();
        let p = prog.intern_predicate("p", 1).unwrap();
        let q = prog.intern_predicate("q", 1).unwrap();
        let base = prog.intern_predicate("base", 1).unwrap();
        // p(x) :- base(x), not q(x).  q(x) :- base(x), not p(x).
        prog.add_rule(DatalogRule {
            name: Some("r1".into()),
            head: DatalogHead::Rel(p, vec![DatalogTerm::var(0)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(base, vec![DatalogTerm::var(0)])),
                BodyLiteral::Not(SourceAtom::Rel(q, vec![DatalogTerm::var(0)])),
            ],
        });
        prog.add_rule(DatalogRule {
            name: Some("r2".into()),
            head: DatalogHead::Rel(q, vec![DatalogTerm::var(0)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(base, vec![DatalogTerm::var(0)])),
                BodyLiteral::Not(SourceAtom::Rel(p, vec![DatalogTerm::var(0)])),
            ],
        });
        let err = prog.compile().unwrap_err();
        assert!(matches!(
            err,
            StratifiedError::UnstratifiableCycle { predicates } if predicates == vec![p, q]
        ));

        // Aggregate cycle: agg_p(x, c) :- base(x), COUNT(y : agg_p(x, y)) = c
        let mut prog2 = StratifiedProgram::new();
        let base2 = prog2.intern_predicate("base", 1).unwrap();
        let agg_p = prog2.intern_predicate("agg_p", 2).unwrap();
        prog2.add_rule(DatalogRule {
            name: None,
            head: DatalogHead::Rel(agg_p, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(base2, vec![DatalogTerm::var(0)])),
                BodyLiteral::Aggregate(AggregateAtom {
                    op: DatalogAggregate::Count,
                    source: SourceAtom::Rel(agg_p, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    group_by: vec![0],
                    agg_var: Some(1),
                    target: 2,
                    emit_on_empty: true,
                }),
            ],
        });
        assert!(matches!(
            prog2.compile().unwrap_err(),
            StratifiedError::UnstratifiableCycle { .. }
        ));
    }

    #[test]
    fn stratified_naf_aggregates_builtins_and_incremental_fbf_parity() {
        let mut prog = StratifiedProgram::new();
        let edge = prog.intern_predicate("edge", 2).unwrap();
        let reach = prog.intern_predicate("reach", 2).unwrap();
        let node = prog.intern_predicate("node", 1).unwrap();
        let isolated = prog.intern_predicate("isolated", 1).unwrap();
        let out_deg = prog.intern_predicate("out_deg", 2).unwrap();
        let high_deg = prog.intern_predicate("high_deg", 2).unwrap();

        // Stratum 0 (positive recursive): reach(x,y) :- edge(x,y); reach(x,z) :- edge(x,y), reach(y,z)
        prog.add_rule(DatalogRule {
            name: Some("reach_base".into()),
            head: DatalogHead::Rel(reach, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
            body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                edge,
                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
            ))],
        });
        prog.add_rule(DatalogRule {
            name: Some("reach_rec".into()),
            head: DatalogHead::Rel(reach, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(
                    edge,
                    vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                )),
                BodyLiteral::Pos(SourceAtom::Rel(
                    reach,
                    vec![DatalogTerm::var(1), DatalogTerm::var(2)],
                )),
            ],
        });

        // Stratum 1 (grouped COUNT over reach, key-local on x!)
        prog.add_rule(DatalogRule {
            name: Some("out_deg".into()),
            head: DatalogHead::Rel(out_deg, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(node, vec![DatalogTerm::var(0)])),
                BodyLiteral::Aggregate(AggregateAtom {
                    op: DatalogAggregate::Count,
                    source: SourceAtom::Rel(reach, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    group_by: vec![0],
                    agg_var: Some(1),
                    target: 2,
                    emit_on_empty: true,
                }),
            ],
        });

        // Stratum 2 (NAF over out_deg + arithmetic built-in comparison)
        prog.add_rule(DatalogRule {
            name: Some("isolated".into()),
            head: DatalogHead::Rel(isolated, vec![DatalogTerm::var(0)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(
                    out_deg,
                    vec![DatalogTerm::var(0), DatalogTerm::int(0)],
                )),
            ],
        });
        prog.add_rule(DatalogRule {
            name: Some("high_deg".into()),
            head: DatalogHead::Rel(high_deg, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(
                    out_deg,
                    vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                )),
                BodyLiteral::Builtin(BuiltinOp::Ge(DatalogTerm::var(1), DatalogTerm::int(2))),
                BodyLiteral::Not(SourceAtom::Rel(isolated, vec![DatalogTerm::var(0)])),
            ],
        });

        for i in 1..=4 {
            prog.add_fact(node, smallvec![DatalogValue::Int(i)]).unwrap();
        }
        // Diamond + cycle: 1->2, 2->3, 1->3, 3->2
        for (a, b) in [(1, 2), (2, 3), (1, 3), (3, 2)] {
            prog.add_fact(edge, smallvec![DatalogValue::Int(a), DatalogValue::Int(b)])
                .unwrap();
        }

        prog.evaluate().unwrap();
        // Verify stratification ranks: reach(0) < out_deg(1) < high_deg(2)
        let plan = prog.plan().unwrap();
        assert!(plan.predicate_stratum[reach.0 as usize] < plan.predicate_stratum[out_deg.0 as usize]);
        assert!(plan.predicate_stratum[out_deg.0 as usize] < plan.predicate_stratum[high_deg.0 as usize]);

        // Node 4 is isolated (out_deg = 0); nodes 1, 2, 3 all reach >= 2 nodes!
        assert!(prog.contains_tuple(isolated, &smallvec![DatalogValue::Int(4)]));
        assert!(prog.contains_tuple(
            high_deg,
            &smallvec![DatalogValue::Int(1), DatalogValue::Int(2)]
        ));

        // Incremental FBF deletion: break cycle 3->2 and remove 1->3!
        // Still have 1->2->3 so reach(1,3) must be B-step rederived, while reach(3,2) & reach(2,2) vanish!
        let d1 = prog
            .apply_delta(&DatalogDeltaInput {
                edb_removes: vec![
                    (edge, smallvec![DatalogValue::Int(3), DatalogValue::Int(2)]),
                    (edge, smallvec![DatalogValue::Int(1), DatalogValue::Int(3)]),
                ],
                ..Default::default()
            })
            .unwrap();
        assert!(
            d1.removed_tuples
                .get(&reach)
                .is_some_and(|s| s.contains(&smallvec![DatalogValue::Int(3), DatalogValue::Int(2)]))
        );
        // 3 is now isolated! 1 still reaches {2, 3} -> out_deg(1, 2) preserved!
        assert!(prog.contains_tuple(isolated, &smallvec![DatalogValue::Int(3)]));
        assert!(prog.contains_tuple(
            reach,
            &smallvec![DatalogValue::Int(1), DatalogValue::Int(3)]
        ));
        assert!(prog.contains_tuple(
            high_deg,
            &smallvec![DatalogValue::Int(1), DatalogValue::Int(2)]
        ));

        // Differential parity check against fresh cold evaluation!
        let mut cold = prog.clone();
        cold.evaluate().unwrap();
        for pid in [edge, reach, node, isolated, out_deg, high_deg] {
            assert_eq!(
                prog.relation_tuples(pid),
                cold.relation_tuples(pid),
                "mismatch on predicate {:?}",
                prog.predicate_name(pid)
            );
        }
    }

    #[test]
    fn swrl_dl_safe_rule_and_temporal_string_regex_builtins() {
        let mut ont = Ontology::new();
        let person = ont.interner_mut().intern_concept("http://ex/Person");
        let uncle_cls = ont.interner_mut().intern_concept("http://ex/HasUncle");
        let has_parent = ont.interner_mut().intern_role("http://ex/hasParent");
        let has_brother = ont.interner_mut().intern_role("http://ex/hasBrother");
        let has_uncle = ont.interner_mut().intern_role("http://ex/hasUncle");
        let birth_date = ont
            .interner_mut()
            .intern_data_property("http://ex/birthDate");
        let email = ont.interner_mut().intern_data_property("http://ex/email");
        let score = ont.interner_mut().intern_data_property("http://ex/score");
        let alice = ont.interner_mut().intern_individual("http://ex/alice");
        let bob = ont.interner_mut().intern_individual("http://ex/bob");
        let carl = ont.interner_mut().intern_individual("http://ex/carl");

        // SWRL rule: hasParent(?x, ?y) ∧ hasBrother(?y, ?z) → hasUncle(?x, ?z) ∧ HasUncle(?x)
        ont.extend_axioms([
            Axiom::ClassAssertion(Concept::named(person), alice),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_parent), alice, bob),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_brother), bob, carl),
            Axiom::DataPropertyAssertion(
                birth_date,
                alice,
                Literal::typed("2000-01-10", Datatype::Custom("http://www.w3.org/2001/XMLSchema#date".into())),
            ),
            Axiom::DataPropertyAssertion(
                birth_date,
                carl,
                Literal::typed("1970-01-10", Datatype::Custom("http://www.w3.org/2001/XMLSchema#date".into())),
            ),
            Axiom::DataPropertyAssertion(
                email,
                alice,
                Literal::string_literal("Alice@Example.ORG"),
            ),
            Axiom::DataPropertyAssertion(score, alice, Literal::int_literal("80")),
            Axiom::DataPropertyAssertion(score, alice, Literal::int_literal("100")),
            Axiom::DlSafeRule(DlSafeRule {
                body: vec![
                    Atom::Role {
                        r: Role::Atomic(has_parent),
                        x: Term::Var(0),
                        y: Term::Var(1),
                    },
                    Atom::Role {
                        r: Role::Atomic(has_brother),
                        x: Term::Var(1),
                        y: Term::Var(2),
                    },
                ],
                head: vec![
                    Atom::Role {
                        r: Role::Atomic(has_uncle),
                        x: Term::Var(0),
                        y: Term::Var(2),
                    },
                    Atom::Concept {
                        c: uncle_cls,
                        polarity: Polarity::Pos,
                        x: Term::Var(0),
                    },
                ],
                num_vars: 3,
            }),
        ]);

        let mut prog = StratifiedProgram::from_ontology(&ont).unwrap();
        let older_uncle = prog.intern_predicate("older_uncle", 3).unwrap();
        let valid_email = prog.intern_predicate("valid_email", 2).unwrap();
        let stats = prog.intern_predicate("stats", 5).unwrap();

        // Temporal built-in: uncle born before niece + DateDiffDays
        prog.add_rule(DatalogRule {
            name: Some("older_uncle".into()),
            head: DatalogHead::Rel(
                older_uncle,
                vec![DatalogTerm::var(0), DatalogTerm::var(1), DatalogTerm::var(4)],
            ),
            body: vec![
                BodyLiteral::Pos(SourceAtom::RlRole(
                    Role::Atomic(has_uncle),
                    DatalogTerm::var(0),
                    DatalogTerm::var(1),
                )),
                BodyLiteral::Pos(SourceAtom::DataProp(
                    birth_date,
                    DatalogTerm::var(0),
                    DatalogTerm::var(2),
                )),
                BodyLiteral::Pos(SourceAtom::DataProp(
                    birth_date,
                    DatalogTerm::var(1),
                    DatalogTerm::var(3),
                )),
                BodyLiteral::Builtin(BuiltinOp::DateBefore(
                    DatalogTerm::var(3),
                    DatalogTerm::var(2),
                )),
                BodyLiteral::Builtin(BuiltinOp::DateDiffDays(
                    DatalogTerm::var(2),
                    DatalogTerm::var(3),
                    4,
                )),
            ],
        });

        // Regex + ToLower built-ins
        prog.add_rule(DatalogRule {
            name: Some("valid_email".into()),
            head: DatalogHead::Rel(
                valid_email,
                vec![DatalogTerm::var(0), DatalogTerm::var(2)],
            ),
            body: vec![
                BodyLiteral::Pos(SourceAtom::DataProp(
                    email,
                    DatalogTerm::var(0),
                    DatalogTerm::var(1),
                )),
                BodyLiteral::Builtin(BuiltinOp::RegexMatch {
                    input: DatalogTerm::var(1),
                    pattern: "^[a-z]+@[a-z]+\\.org$".into(),
                    flags: Some("i".into()),
                    negated: false,
                }),
                BodyLiteral::Builtin(BuiltinOp::ToLower(DatalogTerm::var(1), 2)),
            ],
        });

        // Grouped SUM + MIN + MAX + AVG aggregates
        prog.add_rule(DatalogRule {
            name: Some("score_stats".into()),
            head: DatalogHead::Rel(
                stats,
                vec![
                    DatalogTerm::var(0),
                    DatalogTerm::var(2),
                    DatalogTerm::var(3),
                    DatalogTerm::var(4),
                    DatalogTerm::var(5),
                ],
            ),
            body: vec![
                BodyLiteral::Pos(SourceAtom::RlClass(person, DatalogTerm::var(0))),
                BodyLiteral::Aggregate(AggregateAtom {
                    op: DatalogAggregate::Sum,
                    source: SourceAtom::DataProp(score, DatalogTerm::var(0), DatalogTerm::var(1)),
                    group_by: vec![0],
                    agg_var: Some(1),
                    target: 2,
                    emit_on_empty: false,
                }),
                BodyLiteral::Aggregate(AggregateAtom {
                    op: DatalogAggregate::Min,
                    source: SourceAtom::DataProp(score, DatalogTerm::var(0), DatalogTerm::var(1)),
                    group_by: vec![0],
                    agg_var: Some(1),
                    target: 3,
                    emit_on_empty: false,
                }),
                BodyLiteral::Aggregate(AggregateAtom {
                    op: DatalogAggregate::Max,
                    source: SourceAtom::DataProp(score, DatalogTerm::var(0), DatalogTerm::var(1)),
                    group_by: vec![0],
                    agg_var: Some(1),
                    target: 4,
                    emit_on_empty: false,
                }),
                BodyLiteral::Aggregate(AggregateAtom {
                    op: DatalogAggregate::Avg,
                    source: SourceAtom::DataProp(score, DatalogTerm::var(0), DatalogTerm::var(1)),
                    group_by: vec![0],
                    agg_var: Some(1),
                    target: 5,
                    emit_on_empty: false,
                }),
            ],
        });

        prog.evaluate().unwrap();
        assert!(prog.rl().has_role_assertion(has_uncle, alice, carl));
        assert!(prog.rl().has_class_membership(uncle_cls, alice));

        let ou = prog.relation_tuples(older_uncle).unwrap();
        assert_eq!(ou.len(), 1);
        let row = ou.iter().next().unwrap();
        assert_eq!(row[0], DatalogValue::Individual(alice));
        assert_eq!(row[1], DatalogValue::Individual(carl));
        // 30 years = 10957 days (1972, 76, 80, 84, 88, 92, 96 = 7 leap days)
        assert_eq!(row[2], DatalogValue::Int(10_957));

        let ve = prog.relation_tuples(valid_email).unwrap();
        assert!(ve.contains(&smallvec![
            DatalogValue::Individual(alice),
            DatalogValue::Str("alice@example.org".into()),
        ]));

        let st = prog.relation_tuples(stats).unwrap();
        assert_eq!(st.len(), 1);
        let srow = st.iter().next().unwrap();
        assert_eq!(srow[1], DatalogValue::Int(180));
        assert_eq!(srow[2], DatalogValue::Literal(Literal::int_literal("80")));
        assert_eq!(srow[3], DatalogValue::Literal(Literal::int_literal("100")));
        assert_eq!(srow[4], DatalogValue::float(90.0).unwrap());

        // Incremental SWRL retraction: removing hasBrother(bob, carl) retracts
        // hasUncle(alice, carl), HasUncle(alice), AND older_uncle(alice, carl, 10957)!
        let d = prog
            .apply_delta(&DatalogDeltaInput {
                rl_removes: vec![Axiom::ObjectPropertyAssertion(
                    Role::Atomic(has_brother),
                    bob,
                    carl,
                )],
                ..Default::default()
            })
            .unwrap();
        assert!(!prog.rl().has_role_assertion(has_uncle, alice, carl));
        assert!(!prog.rl().has_class_membership(uncle_cls, alice));
        assert!(prog.relation_tuples(older_uncle).unwrap().is_empty());
        assert_eq!(d.removed_tuples.get(&older_uncle).map(BTreeSet::len), Some(1));
    }

    #[test]
    fn randomized_50_step_stateful_stratified_fbf_differential_parity() {
        let mut prog = StratifiedProgram::new();
        let node = prog.intern_predicate("node", 1).unwrap();
        let e = prog.intern_predicate("e", 2).unwrap();
        let tc = prog.intern_predicate("tc", 2).unwrap();
        let deg = prog.intern_predicate("deg", 2).unwrap();
        let sink = prog.intern_predicate("sink", 1).unwrap();

        prog.add_rule(DatalogRule {
            name: None,
            head: DatalogHead::Rel(tc, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
            body: vec![BodyLiteral::Pos(SourceAtom::Rel(
                e,
                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
            ))],
        });
        prog.add_rule(DatalogRule {
            name: None,
            head: DatalogHead::Rel(tc, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(
                    e,
                    vec![DatalogTerm::var(0), DatalogTerm::var(1)],
                )),
                BodyLiteral::Pos(SourceAtom::Rel(
                    tc,
                    vec![DatalogTerm::var(1), DatalogTerm::var(2)],
                )),
            ],
        });
        prog.add_rule(DatalogRule {
            name: None,
            head: DatalogHead::Rel(deg, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(node, vec![DatalogTerm::var(0)])),
                BodyLiteral::Aggregate(AggregateAtom {
                    op: DatalogAggregate::Count,
                    source: SourceAtom::Rel(tc, vec![DatalogTerm::var(0), DatalogTerm::var(1)]),
                    group_by: vec![0],
                    agg_var: Some(1),
                    target: 2,
                    emit_on_empty: true,
                }),
            ],
        });
        prog.add_rule(DatalogRule {
            name: None,
            head: DatalogHead::Rel(sink, vec![DatalogTerm::var(0)]),
            body: vec![
                BodyLiteral::Pos(SourceAtom::Rel(node, vec![DatalogTerm::var(0)])),
                BodyLiteral::Not(SourceAtom::Rel(
                    deg,
                    vec![DatalogTerm::var(0), DatalogTerm::int(0)],
                )),
            ],
        });

        for i in 0..8 {
            prog.add_fact(node, smallvec![DatalogValue::Int(i)]).unwrap();
        }
        prog.evaluate().unwrap();

        // Deterministic PRNG (xorshift64) over 50 mixed add/remove rounds.
        let mut seed: u64 = 0x5EED_CAFE_BABE_1234;
        let mut next_u64 = || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };

        let mut active_edges: Vec<(i64, i64)> = Vec::new();
        for step in 0..50 {
            let mut input = DatalogDeltaInput::default();
            for _ in 0..3 {
                let u = (next_u64() % 8) as i64;
                let v = (next_u64() % 8) as i64;
                if next_u64() % 2 == 0 || active_edges.is_empty() {
                    active_edges.push((u, v));
                    input
                        .edb_adds
                        .push((e, smallvec![DatalogValue::Int(u), DatalogValue::Int(v)]));
                } else {
                    let idx = (next_u64() as usize) % active_edges.len();
                    let (ru, rv) = active_edges.swap_remove(idx);
                    input
                        .edb_removes
                        .push((e, smallvec![DatalogValue::Int(ru), DatalogValue::Int(rv)]));
                }
            }
            let _ = prog.apply_delta(&input).unwrap();

            let mut cold = prog.clone();
            cold.evaluate().unwrap();
            for pid in [e, tc, deg, sink] {
                assert_eq!(
                    prog.relation_tuples(pid),
                    cold.relation_tuples(pid),
                    "step {step} parity mismatch on {:?}",
                    prog.predicate_name(pid)
                );
            }
        }
    }
}
