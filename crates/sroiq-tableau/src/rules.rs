//! Tableau expansion rules.
//!
//! Each function fires when its trigger condition is met (some fresh
//! concept name `Q(n)` whose [`Definition`] matches the rule's shape) and
//! mutates the [`Tableau`] through [`Tableau::assert_ground`] — never
//! around it. That keeps proof attribution centralised.
//!
//! Phase 3 covers:
//!
//! - [`fire_existential`] — ∃-rule with reuse check (PLAN §3 Phase 3).
//! - [`fire_at_least`] — ≥-rule introducing `n` distinct successors.
//! - [`fire_at_most_zero`] — trivial ≤₀ clash detector.
//! - [`fire_universal`] — ∀-rule via [`RoleDfas`] product traversal
//!   (consumes Phase 2's automata).
//!
//! The full ≤-rule with merging, blocking, and the NI-rule are Phase 4.

use crate::blocking::blocked_by_cached;
use crate::engine::{NiMintError, Tableau};
use crate::ground::GroundAtom;
use crate::proof::{ClashKind, Justification, ProofConclusion};
use crate::trail::{ForallTokenKey, TrailEntry};
use slotmap::Key;
use sroiq_rbox::{CompiledRBox, StateId};
use sroiq_syntax::{
    AxiomId, Concept, DependencySet, FxSet, IndividualName, LiteralId, NodeId, Polarity,
    ProofNodeId, Role,
};
use std::collections::VecDeque;

// ---------------------------------------------------------------- helpers

/// Translate a literal [`Concept`] (atomic, primitive negation, nominal,
/// self) into a [`GroundAtom`] over `n`.
///
/// Returns `None` for non-literal concepts — those should not appear in
/// definitions after structural transformation, so a `None` here is a
/// normalisation bug, but we silently skip rather than panic to keep the
/// rule firings tolerant during incremental development.
pub(crate) fn literal_to_ground_atom(c: &Concept, n: NodeId) -> Option<GroundAtom> {
    match c {
        Concept::Named(name) => Some(GroundAtom::Concept {
            c: *name,
            polarity: Polarity::Pos,
            n,
        }),
        Concept::Not(inner) => match inner.as_ref() {
            Concept::Named(name) => Some(GroundAtom::Concept {
                c: *name,
                polarity: Polarity::Neg,
                n,
            }),
            Concept::Nominal(o) => Some(GroundAtom::Nominal {
                o: *o,
                polarity: Polarity::Neg,
                n,
            }),
            Concept::HasSelf(r) => Some(GroundAtom::SelfRole {
                r: *r,
                polarity: Polarity::Neg,
                n,
            }),
            _ => None,
        },
        Concept::Nominal(o) => Some(GroundAtom::Nominal {
            o: *o,
            polarity: Polarity::Pos,
            n,
        }),
        Concept::HasSelf(r) => Some(GroundAtom::SelfRole {
            r: *r,
            polarity: Polarity::Pos,
            n,
        }),
        _ => None,
    }
}

/// `true` iff `n` already holds the literal `c` in the [`Tableau`]'s
/// [`GroundIndex`](crate::ground::GroundIndex).
pub(crate) fn node_holds_literal(t: &Tableau, n: NodeId, c: &Concept) -> bool {
    let n = t.abox.canonical(n);
    match c {
        // ⊤ is universally satisfied. Surfacing this here closes a
        // soundness gap on the ≤₀ rule: `≤0 R.⊤` (the unqualified
        // form) used to no-op because no successor was recorded as
        // "holding Top" — every successor would clash.
        Concept::Top => true,
        // ⊥ is never satisfied (the converse).
        Concept::Bottom => false,
        Concept::Named(name) => t.index.contains_concept(n, *name, Polarity::Pos),
        Concept::Not(inner) => match inner.as_ref() {
            Concept::Named(name) => t.index.contains_concept(n, *name, Polarity::Neg),
            Concept::Nominal(o) => t.index.contains_nominal(n, *o, Polarity::Neg),
            Concept::HasSelf(r) => t.index.contains_self(n, *r, Polarity::Neg),
            Concept::Top => false,   // ¬⊤ ≡ ⊥, never held.
            Concept::Bottom => true, // ¬⊥ ≡ ⊤, always held.
            _ => false,
        },
        Concept::Nominal(o) => t.index.contains_nominal(n, *o, Polarity::Pos),
        Concept::HasSelf(r) => t.index.contains_self(n, *r, Polarity::Pos),
        _ => false,
    }
}

// --------------------------------------------------------------- datatypes

/// `P hasValue v` rule: when `Q(n)` holds and `Q ≡ P hasValue v`, ensure
/// `n` carries the data property assertion `P(n, v)`.
///
/// Calls `Tableau::assert_ground` directly (not the AlchReasoner-level
/// `assert_and_propagate_ground`), so neither the matcher nor the
/// data-clash reactive hook fires from inside this function. The
/// reactive chain is closed by the caller's
/// `AlchReasoner::propagate_atoms_added_since`, which walks the trail
/// after each rule firing and routes new atoms through
/// `fire_matcher_for` + the data-property reactive hook. Any new
/// callsite for this rule MUST run inside that trail-walk path or
/// reactive coverage is lost.
/// Phase 10 chunk 7C — pick a fresh literal value satisfying `dr`.
/// Returns `None` if no witness can be synthesised (complement of
/// the universe, custom datatype with unknown lexical structure,
/// inconsistent facet bounds, etc.).
///
/// Integer ranges use exact interval algebra. For other ranges the
/// picker produces candidate witnesses for common shapes (bare numeric,
/// string, and boolean datatypes,
/// numeric DatatypeRestriction with min/max bounds, DataOneOf,
/// shallow DataUnionOf) and falls back to `None` for anything more
/// adversarial. The validator (`dr.satisfies`) checks the picked
/// value before returning, so any picker bug surfaces as `None`
/// rather than an unsound assertion.
pub fn pick_witness(
    dr: &sroiq_syntax::datatype::DataRange,
    registry: &sroiq_syntax::datatype::CheckerRegistry,
) -> Option<sroiq_syntax::datatype::Literal> {
    pick_witness_distinct(dr, registry, &[])
}

/// Pick a witness distinct from `excluded` by value. Integer and dense numeric
/// ranges use their specialized interval solvers; represented nonnumeric
/// ranges use the checked joint solver before the historical bounded lexical
/// candidates. Failure to find a witness is not a proof of emptiness.
pub fn pick_witness_distinct(
    dr: &sroiq_syntax::datatype::DataRange,
    registry: &sroiq_syntax::datatype::CheckerRegistry,
    excluded: &[sroiq_syntax::datatype::Literal],
) -> Option<sroiq_syntax::datatype::Literal> {
    use sroiq_syntax::datatype::{DataRange, Literal};
    let try_lit =
        |lit: Literal, registry: &sroiq_syntax::datatype::CheckerRegistry| -> Option<Literal> {
            if excluded
                .iter()
                .any(|excluded| literals_value_equal(excluded, &lit, registry))
            {
                return None;
            }
            if dr.satisfies(&lit, registry).ok()? {
                Some(lit)
            } else {
                None
            }
        };
    if let Ok(domain) = sroiq_syntax::datatype::integer::solve_integer_range(
        dr,
        registry,
        sroiq_syntax::datatype::integer::DEFAULT_INTEGER_INTERVAL_LIMIT,
    ) {
        return domain
            .pick_value(excluded, registry)
            .ok()
            .flatten()
            .and_then(|value| try_lit(value, registry));
    }
    if let Ok(domain) = sroiq_syntax::datatype::dense::solve_dense_range(
        dr,
        registry,
        sroiq_syntax::datatype::dense::DEFAULT_DENSE_INTERVAL_LIMIT,
    ) {
        return domain
            .pick_value(excluded, registry)
            .ok()
            .flatten()
            .and_then(|value| try_lit(value, registry));
    }
    // Delegate represented nonnumeric carriers to the same checked symbolic
    // domain used by joint datatype completion.  The historical lexical
    // guesses below cannot synthesize values for restrictions such as
    // `xsd:anyURI[length 6, pattern "urn:[0-9]{2}"]`; treating that bounded
    // search miss as a checker error makes an otherwise satisfiable branch
    // retry every retained witness alternative.  Excluding prior values in
    // the range itself preserves OWL value equality across lexical forms, and
    // the final `try_lit` remains an independent membership check.
    let symbolic_range = if excluded.is_empty() {
        dr.clone()
    } else {
        DataRange::Intersection(vec![
            dr.clone(),
            DataRange::Complement(Box::new(DataRange::OneOf(excluded.to_vec()))),
        ])
    };
    if let sroiq_syntax::datatype::joint::JointDataOutcome::Satisfiable(solution) =
        sroiq_syntax::datatype::joint::solve_data_constraints(
            &[symbolic_range],
            &[],
            &[],
            registry,
            sroiq_syntax::datatype::joint::JointDataLimits::default(),
        )
        && let Some(value) = solution.values.into_iter().next()
        && let Some(value) = try_lit(value, registry)
    {
        return Some(value);
    }
    match dr {
        DataRange::Datatype(dt) => {
            // Try the datatype default, then small increments to
            // distinguish from `excluded`.
            for candidate in datatype_candidates(dt, excluded.len() + 4) {
                if let Some(lit) = try_lit(candidate, registry) {
                    return Some(lit);
                }
            }
            None
        }
        DataRange::Restriction { base, facets } => {
            // A facet bound can itself be an exact witness for an inclusive
            // interval, including dateTime. The full validator below rejects
            // it when another or exclusive facet removes that boundary.
            for (_, bound) in facets {
                let candidate = Literal::typed(bound.lexical.clone(), base.clone());
                if let Some(lit) = try_lit(candidate, registry) {
                    return Some(lit);
                }
            }
            // Numeric: respect minInclusive / minExclusive / maxInclusive
            // / maxExclusive when present. For non-numeric: fall back
            // to the bare-datatype candidates and let `satisfies`
            // filter.
            let candidates = if base.is_numeric() {
                numeric_facet_candidates(base, facets, excluded.len() + 4)
            } else {
                datatype_candidates(base, excluded.len() + 4)
            };
            for candidate in candidates {
                if let Some(lit) = try_lit(candidate, registry) {
                    return Some(lit);
                }
            }
            None
        }
        DataRange::OneOf(literals) => {
            for lit in literals {
                if let Some(picked) = try_lit(lit.clone(), registry) {
                    return Some(picked);
                }
            }
            None
        }
        DataRange::Union(parts) => {
            // Pick a witness satisfying ANY part. Recurse into each
            // part with a fresh excluded list (the outer `try_lit`
            // re-checks against `excluded` and the full `dr`).
            for part in parts {
                if let Some(lit) = pick_witness_distinct(part, registry, excluded)
                    && try_lit(lit.clone(), registry).is_some()
                {
                    return Some(lit);
                }
            }
            None
        }
        DataRange::Intersection(parts) => {
            // Pick a witness from the FIRST part, validated against
            // every part via the outer `dr.satisfies` check. Sound
            // for cases where parts share a base datatype with
            // narrower facets; otherwise returns None.
            for part in parts {
                if let Some(lit) = pick_witness_distinct(part, registry, excluded)
                    && try_lit(lit.clone(), registry).is_some()
                {
                    return Some(lit);
                }
            }
            None
        }
        DataRange::Complement(_) => {
            // Punt — the universe of the negated range is too large to
            // search blindly. Soundness preserved: fresh-literal
            // synthesis falls back to the chunk-7B clash-only cut.
            None
        }
    }
}

/// Default candidate values for a datatype, ordered by simplicity.
fn datatype_candidates(
    dt: &sroiq_syntax::datatype::Datatype,
    count: usize,
) -> Vec<sroiq_syntax::datatype::Literal> {
    use sroiq_syntax::datatype::{Datatype, Literal};
    let mut out = Vec::with_capacity(count);
    match dt {
        Datatype::Integer
        | Datatype::Long
        | Datatype::Int
        | Datatype::Short
        | Datatype::Byte
        | Datatype::UnsignedLong
        | Datatype::UnsignedInt
        | Datatype::UnsignedShort
        | Datatype::UnsignedByte
        | Datatype::Decimal
        | Datatype::OwlReal
        | Datatype::OwlRational => {
            for i in 0..count {
                out.push(Literal::typed(format!("{i}"), dt.clone()));
            }
        }
        Datatype::NonNegativeInteger | Datatype::PositiveInteger => {
            let start = if matches!(dt, Datatype::PositiveInteger) {
                1
            } else {
                0
            };
            for i in 0..count {
                out.push(Literal::typed(format!("{}", start + i), dt.clone()));
            }
        }
        Datatype::NonPositiveInteger | Datatype::NegativeInteger => {
            let start: i64 = if matches!(dt, Datatype::NegativeInteger) {
                -1
            } else {
                0
            };
            for i in 0..count {
                let v = start - i as i64;
                out.push(Literal::typed(format!("{v}"), dt.clone()));
            }
        }
        Datatype::Double | Datatype::Float => {
            for i in 0..count {
                out.push(Literal::typed(format!("{i}.0"), dt.clone()));
            }
        }
        Datatype::Boolean => {
            out.push(Literal::typed("true", dt.clone()));
            if count > 1 {
                out.push(Literal::typed("false", dt.clone()));
            }
        }
        Datatype::String
        | Datatype::NormalizedString
        | Datatype::Token
        | Datatype::Name
        | Datatype::NcName
        | Datatype::NmToken
        | Datatype::Language
        | Datatype::PlainLiteral
        | Datatype::RdfsLiteral => {
            for i in 0..count {
                let lex = if i == 0 {
                    "x".to_string()
                } else {
                    format!("x{i}")
                };
                out.push(Literal::typed(lex, dt.clone()));
            }
        }
        Datatype::AnyUri => {
            for i in 0..count {
                out.push(Literal::typed(
                    format!("http://example.org/x{i}"),
                    dt.clone(),
                ));
            }
        }
        Datatype::HexBinary => {
            for i in 0..count {
                out.push(Literal::typed(format!("{i:02x}"), dt.clone()));
            }
        }
        Datatype::Base64Binary => {
            // Very simple: reuse hex padding-padded.
            out.push(Literal::typed("AA==", dt.clone()));
            out.push(Literal::typed("AQ==", dt.clone()));
        }
        Datatype::DateTime | Datatype::DateTimeStamp => {
            // Generate distinct seconds.
            for i in 0..count {
                out.push(Literal::typed(
                    format!("1970-01-01T00:00:{:02}Z", i % 60),
                    dt.clone(),
                ));
            }
        }
        Datatype::XmlLiteral => {
            out.push(Literal::typed("<x/>", dt.clone()));
        }
        Datatype::Custom(_) => {} // Unknown lexical structure.
    }
    out
}

/// Numeric DatatypeRestriction picker. Honours `minInclusive`,
/// `minExclusive`, `maxInclusive`, `maxExclusive` when the values
/// are integer-shaped lexicals. Falls back to the base datatype
/// candidates if the facets aren't recognisable.
/// Machine arithmetic limits exhaust this candidate search; they do not
/// establish that the data range is empty.
fn numeric_facet_candidates(
    base: &sroiq_syntax::datatype::Datatype,
    facets: &[(
        sroiq_syntax::datatype::Facet,
        sroiq_syntax::datatype::Literal,
    )],
    count: usize,
) -> Vec<sroiq_syntax::datatype::Literal> {
    use sroiq_syntax::datatype::{Facet, Literal};
    let mut min: Option<i128> = None;
    let mut max: Option<i128> = None;
    for (facet, lit) in facets {
        let Ok(v) = lit.lexical.parse::<i128>() else {
            return datatype_candidates(base, count);
        };
        match facet {
            Facet::MinInclusive => {
                min = Some(min.map_or(v, |m| m.max(v)));
            }
            Facet::MinExclusive => {
                let Some(bumped) = v.checked_add(1) else {
                    return Vec::new();
                };
                min = Some(min.map_or(bumped, |m| m.max(bumped)));
            }
            Facet::MaxInclusive => {
                max = Some(max.map_or(v, |m| m.min(v)));
            }
            Facet::MaxExclusive => {
                let Some(bumped) = v.checked_sub(1) else {
                    return Vec::new();
                };
                max = Some(max.map_or(bumped, |m| m.min(bumped)));
            }
            _ => {} // Length / Pattern / etc — not applicable.
        }
    }
    let start = min.unwrap_or(0);
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let Some(v) = start.checked_add(i as i128) else {
            break;
        };
        if let Some(upper) = max
            && v > upper
        {
            break;
        }
        out.push(Literal::typed(format!("{v}"), base.clone()));
    }
    out
}

/// Phase 10 chunk 7C — `∃P.D` data rule. When `Q(n)` holds and
/// `Q ≡ ∃P.D`, ensure `n` has a `P`-value satisfying `D`. Reuse
/// existing values if any qualify; otherwise synthesise a fresh
/// witness via [`pick_witness`].
///
/// Returns `Ok(true)` if a fresh value was asserted and `Ok(false)` if reuse
/// covered it. An unsuccessful search records an inconclusive checker result.
/// Existing-value scans use bounded cooperative polling and every clash or
/// witness publication has a final token boundary.
pub fn fire_data_exists(
    t: &mut Tableau,
    on_node: NodeId,
    p: sroiq_syntax::DataPropertyName,
    dr: &sroiq_syntax::datatype::DataRange,
    source_proof: ProofNodeId,
    registry: &sroiq_syntax::datatype::CheckerRegistry,
    synth_axiom: AxiomId,
    cancel_token: Option<&crate::CancellationToken>,
) -> Result<bool, crate::cancel::Cancelled> {
    let mut budget = RuleCancellationBudget::new(cancel_token);
    if !budget.checkpoint() {
        return Err(crate::cancel::Cancelled);
    }
    let on_node = t.abox.canonical(on_node);
    // Reuse: any existing P-value satisfying D?
    let mut snapshot = Vec::new();
    for (value, proof) in t.index.data_values_for(on_node, p) {
        if !budget.charge() {
            return Err(crate::cancel::Cancelled);
        }
        snapshot.push((*value, proof));
    }
    for (v_id, _) in &snapshot {
        if !budget.charge() {
            return Err(crate::cancel::Cancelled);
        }
        if let Some(v) = t.interner.resolve_literal(*v_id)
            && dr.satisfies(v, registry).unwrap_or(false)
        {
            return Ok(false); // Reuse — no synthesis needed.
        }
    }
    // Provably-empty range: `∃P.D` with `D = ∅` is unsatisfiable — a
    // real clash, not a silent no-witness no-op (the pre-fix behaviour
    // reported `∃P.(xsd:integer[≥5 ≤3])` consistent).
    if dr.known_max_cardinality() == Some(0) {
        if !budget.checkpoint() {
            return Err(crate::cancel::Cancelled);
        }
        let deps = t.proof.deps_of(source_proof);
        t.record_clash(
            ClashKind::Other("data ∃ over a provably empty data range".into()),
            smallvec::smallvec![source_proof],
            deps,
            Justification::Asserted { axiom: synth_axiom },
        );
        return Ok(false);
    }
    // A concrete witness proves satisfiability, but an arbitrary choice
    // cannot be used to refute untried values on a later clash.
    let witness = pick_witness(dr, registry);
    if !budget.checkpoint() {
        return Err(crate::cancel::Cancelled);
    }
    let Some(witness) = witness else {
        t.record_clash(
            ClashKind::CheckerError("could not establish a data existential witness".into()),
            smallvec::smallvec![source_proof],
            t.proof.deps_of(source_proof),
            Justification::Asserted { axiom: synth_axiom },
        );
        return Ok(false);
    };
    let choice = dr.known_max_cardinality() != Some(1);
    t.had_datatype_choice |= choice;
    // This legacy rule commits one sample without retaining an exhaustive
    // alternative network. A later refutation therefore remains incomplete.
    t.had_incomplete_datatype_refutation |= choice;
    let lit_id = t.interner.intern_literal(witness);
    let deps = t.proof.deps_of(source_proof);
    t.assert_ground(
        GroundAtom::DataProperty {
            p,
            from: on_node,
            to: lit_id,
        },
        deps,
        Justification::Asserted { axiom: synth_axiom },
    );
    Ok(true)
}

/// Phase 10 chunk 7C — `≥k P.D` data rule. When `Q(n)` holds and
/// `Q ≡ ≥k P.D`, ensure `n` has at least `k` distinct `P`-values
/// satisfying `D`. Existing matching values count toward `k`.
///
/// Returns the number of fresh witnesses asserted (0 if reuse
/// covered the lower bound or the picker couldn't produce enough
/// distinct witnesses). A projected proof-node breach is returned before
/// cloning the witness exclusion set or synthesising any fresh literal. Every
/// fresh value necessarily creates one proof node, so the request-scoped proof
/// ceiling also bounds this attacker-controlled single-rule allocation.
/// Cancellation uses bounded polling while snapshotting and value-deduplicating
/// existing assertions, then checks around every witness selection. Once batch
/// publication starts, cancellation restores the trail, proof DAG, literal
/// interner, data index, and datatype-completeness flags to their pre-firing
/// checkpoint.
#[derive(Debug)]
pub struct DataAtLeastContext<'a> {
    pub registry: &'a sroiq_syntax::datatype::CheckerRegistry,
    pub synth_axiom: AxiomId,
    pub max_proof_nodes: usize,
    pub cancel_token: Option<&'a crate::cancel::CancellationToken>,
}

pub fn fire_data_at_least(
    t: &mut Tableau,
    on_node: NodeId,
    k: u32,
    p: sroiq_syntax::DataPropertyName,
    dr: &sroiq_syntax::datatype::DataRange,
    source_proof: ProofNodeId,
    context: DataAtLeastContext<'_>,
) -> Result<u32, BulkRuleError<ProofNodeLimitExceeded>> {
    let mut budget = RuleCancellationBudget::new(context.cancel_token);
    if !budget.checkpoint() {
        return Err(BulkRuleError::Cancelled);
    }
    let on_node = t.abox.canonical(on_node);
    let mut snapshot = Vec::new();
    for (value, proof) in t.index.data_values_for(on_node, p) {
        if !budget.charge() {
            return Err(BulkRuleError::Cancelled);
        }
        snapshot.push((*value, proof));
    }
    let mut deduped: Vec<(LiteralId, ProofNodeId)> = Vec::with_capacity(snapshot.len());
    for (value, proof) in snapshot {
        if !budget.charge() {
            return Err(BulkRuleError::Cancelled);
        }
        let Some(literal) = t.interner.resolve_literal(value) else {
            continue;
        };
        let mut duplicate = false;
        for &(other, _) in &deduped {
            if !budget.charge() {
                return Err(BulkRuleError::Cancelled);
            }
            let Some(other) = t.interner.resolve_literal(other) else {
                continue;
            };
            if literals_value_equal(other, literal, context.registry) {
                duplicate = true;
                break;
            }
        }
        if !duplicate {
            deduped.push((value, proof));
        }
    }
    let mut existing: Vec<sroiq_syntax::datatype::Literal> = Vec::new();
    for (v_id, _) in deduped {
        if !budget.charge() {
            return Err(BulkRuleError::Cancelled);
        }
        if let Some(v) = t.interner.resolve_literal(v_id)
            && dr.satisfies(v, context.registry).unwrap_or(false)
        {
            existing.push(v.clone());
        }
    }
    let needed = (k as usize).saturating_sub(existing.len());
    if needed == 0 {
        return Ok(0);
    }
    // Provably-too-small range: `≥k P.D` cannot be satisfied when `D`
    // has fewer than `k` values — a real clash, not a silent
    // break-out-of-the-picker-loop (the pre-fix behaviour reported
    // `≥3 P.xsd:boolean`-style restrictions consistent).
    if let Some(max) = dr.known_max_cardinality()
        && max < u128::from(k)
    {
        if !budget.checkpoint() {
            return Err(BulkRuleError::Cancelled);
        }
        let deps = t.proof.deps_of(source_proof);
        t.record_clash(
            ClashKind::Other("data ≥k over a data range with fewer than k values".into()),
            smallvec::smallvec![source_proof],
            deps,
            Justification::Asserted {
                axiom: context.synth_axiom,
            },
        );
        return Ok(0);
    }
    let projected_count = t
        .proof
        .len()
        .checked_add(needed)
        .ok_or(BulkRuleError::Limit(ProofNodeLimitExceeded {
            projected_count: usize::MAX,
        }))?;
    if projected_count > context.max_proof_nodes {
        return Err(BulkRuleError::Limit(ProofNodeLimitExceeded {
            projected_count,
        }));
    }
    let deps = t.proof.deps_of(source_proof);
    let mut asserted = 0u32;
    let mut excluded = existing.clone();
    if !budget.checkpoint() {
        return Err(BulkRuleError::Cancelled);
    }
    let checkpoint = BulkRuleCheckpoint::capture(t, true);
    for _ in 0..needed {
        if !budget.checkpoint() {
            checkpoint.rollback(t);
            return Err(BulkRuleError::Cancelled);
        }
        let witness = pick_witness_distinct(dr, context.registry, &excluded);
        if !budget.checkpoint() {
            checkpoint.rollback(t);
            return Err(BulkRuleError::Cancelled);
        }
        let Some(witness) = witness else {
            t.record_clash(
                ClashKind::CheckerError(
                    "could not establish enough distinct data witnesses".into(),
                ),
                smallvec::smallvec![source_proof],
                deps.clone(),
                Justification::Asserted {
                    axiom: context.synth_axiom,
                },
            );
            break;
        };
        let choice = dr.known_max_cardinality() != Some(1);
        t.had_datatype_choice |= choice;
        // Unlike the joint retained-network path, this picker cannot prove
        // that every remaining value has been rejected.
        t.had_incomplete_datatype_refutation |= choice;
        excluded.push(witness.clone());
        let lit_id = t.interner.intern_literal(witness);
        t.assert_ground(
            GroundAtom::DataProperty {
                p,
                from: on_node,
                to: lit_id,
            },
            deps.clone(),
            Justification::Asserted {
                axiom: context.synth_axiom,
            },
        );
        asserted += 1;
    }
    if !budget.checkpoint() {
        checkpoint.rollback(t);
        return Err(BulkRuleError::Cancelled);
    }
    Ok(asserted)
}

pub fn fire_data_has_value(
    t: &mut Tableau,
    on_node: NodeId,
    p: sroiq_syntax::DataPropertyName,
    v: sroiq_syntax::LiteralId,
    source_proof: ProofNodeId,
    _synth_axiom: AxiomId,
) {
    let on_node = t.abox.canonical(on_node);
    let deps = t.proof.deps_of(source_proof);

    t.assert_ground(
        GroundAtom::DataProperty {
            p,
            from: on_node,
            to: v,
        },
        deps,
        Justification::ExistentialIntro {
            on_node,
            triggering: source_proof,
        },
    );
}

/// OWL value-space equality shared by reactive ground rules.
///
/// The exact certified identity handles aliases across sibling datatypes,
/// including numeric, binary and date/time representations. The checker
/// fallback preserves behavior for literal families outside that fragment.
pub(crate) fn literals_value_equal(
    left: &sroiq_syntax::datatype::Literal,
    right: &sroiq_syntax::datatype::Literal,
    registry: &sroiq_syntax::datatype::CheckerRegistry,
) -> bool {
    if let Ok(equal) = sroiq_syntax::datatype::constraints::finite_value_eq(left, right, registry) {
        return equal;
    }
    left == right
        || sroiq_syntax::datatype::cross_type_value_eq(left, right) == Some(true)
        || (left.datatype == right.datatype
            && registry
                .checker_for(&left.datatype)
                .is_some_and(|checker| checker.value_eq(&left.lexical, &right.lexical)))
}

const RULE_CANCELLATION_POLL_CHARGES: u16 = 256;

struct RuleCancellationBudget<'a> {
    token: Option<&'a crate::CancellationToken>,
    charges_until_poll: u16,
    cancelled: bool,
}

impl<'a> RuleCancellationBudget<'a> {
    fn new(token: Option<&'a crate::CancellationToken>) -> Self {
        Self {
            token,
            charges_until_poll: RULE_CANCELLATION_POLL_CHARGES,
            cancelled: false,
        }
    }

    fn checkpoint(&mut self) -> bool {
        if self.cancelled {
            return false;
        }
        if self
            .token
            .is_some_and(crate::CancellationToken::is_cancelled)
        {
            self.cancelled = true;
            false
        } else {
            true
        }
    }

    fn charge(&mut self) -> bool {
        if self.cancelled {
            return false;
        }
        if self.charges_until_poll == 0 {
            if !self.checkpoint() {
                return false;
            }
            self.charges_until_poll = RULE_CANCELLATION_POLL_CHARGES;
        }
        self.charges_until_poll -= 1;
        true
    }
}

fn semantic_successors_with_budget(
    t: &Tableau,
    node: NodeId,
    role: Role,
    budget: &mut RuleCancellationBudget<'_>,
) -> Result<Vec<NodeId>, crate::cancel::Cancelled> {
    let mut successors = Vec::new();
    if role == Role::Top {
        for (candidate, _) in t.abox.nodes() {
            if !budget.charge() {
                return Err(crate::cancel::Cancelled);
            }
            if t.abox.canonical(candidate) == candidate {
                successors.push(candidate);
            }
        }
        return Ok(successors);
    }
    for successor in t.abox.successors(node, role) {
        if !budget.charge() {
            return Err(crate::cancel::Cancelled);
        }
        successors.push(successor);
    }
    for predecessor in t.abox.predecessors(node, role.invert()) {
        if !budget.charge() {
            return Err(crate::cancel::Cancelled);
        }
        successors.push(predecessor);
    }
    Ok(successors)
}

fn has_semantic_successor_with_literal(
    t: &Tableau,
    node: NodeId,
    role: Role,
    target: &Concept,
    budget: &mut RuleCancellationBudget<'_>,
) -> Result<bool, crate::cancel::Cancelled> {
    if role == Role::Top {
        for (candidate, _) in t.abox.nodes() {
            if !budget.charge() {
                return Err(crate::cancel::Cancelled);
            }
            if t.abox.canonical(candidate) == candidate && node_holds_literal(t, candidate, target)
            {
                return Ok(true);
            }
        }
        return Ok(false);
    }
    for successor in t.abox.successors(node, role) {
        if !budget.charge() {
            return Err(crate::cancel::Cancelled);
        }
        if node_holds_literal(t, successor, target) {
            return Ok(true);
        }
    }
    for predecessor in t.abox.predecessors(node, role.invert()) {
        if !budget.charge() {
            return Err(crate::cancel::Cancelled);
        }
        if node_holds_literal(t, predecessor, target) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// ∃-rule: when `Q(on_node)` holds and `Q ≡ ∃R.A`, ensure `on_node` has an
/// `R`-successor labelled `A`. Reuse check skips if any existing
/// `R`-successor of `on_node` already carries `A`.
///
/// Returns `Ok(Some(succ_node))` if a fresh successor was introduced and
/// `Ok(None)` if the reuse or blocking check fired. Successor collection and
/// reuse testing poll at a bounded cadence, with a final token boundary before
/// creating the witness.
pub fn fire_existential(
    t: &mut Tableau,
    on_node: NodeId,
    role: Role,
    target: &Concept,
    source_proof: ProofNodeId,
    cancel_token: Option<&crate::CancellationToken>,
) -> Result<Option<NodeId>, crate::cancel::Cancelled> {
    let mut budget = RuleCancellationBudget::new(cancel_token);
    if !budget.checkpoint() {
        return Err(crate::cancel::Cancelled);
    }
    let on_node = t.abox.canonical(on_node);

    // Blocking: only blockable nodes can ever be blocked (named individuals
    // never block). Skip cache lookup / signature computation on nominals.
    if t.abox.get(on_node).is_some_and(|n| n.is_blockable()) {
        let blocked = blocked_by_cached(t, on_node).is_some();
        if !budget.checkpoint() {
            return Err(crate::cancel::Cancelled);
        }
        if blocked {
            return Ok(None);
        }
    }

    // Reuse: any existing R-successor already carrying the target literal?
    // Checked inline without allocating a Vec<NodeId>, short-circuiting on
    // the first matching successor.
    if has_semantic_successor_with_literal(t, on_node, role, target, &mut budget)? {
        return Ok(None);
    }

    if !budget.checkpoint() {
        return Err(crate::cancel::Cancelled);
    }

    // Fast path for `Exists(R, {o})` (`ObjectHasValue`): when `o`'s nominal
    // node already exists in the ABox, connect directly to its canonical
    // representative instead of minting a temporary blockable child that would
    // immediately trigger a nominal merge and re-propagate every incident atom
    // and edge on `o`.
    let succ = if let Concept::Nominal(ind) = target
        && let Some(nominal_node) = t.abox.node_for_individual(*ind)
    {
        t.abox.canonical(nominal_node)
    } else {
        // Mint fresh blockable successor.
        t.create_blockable_child(on_node)
    };
    t.add_edge(on_node, role, succ);

    let deps = t.proof.deps_of(source_proof);

    t.assert_ground(
        GroundAtom::Role {
            r: role,
            from: on_node,
            to: succ,
        },
        deps.clone(),
        Justification::ExistentialIntro {
            on_node,
            triggering: source_proof,
        },
    );

    if let Some(target_atom) = literal_to_ground_atom(target, succ) {
        t.assert_ground(
            target_atom,
            deps,
            Justification::ExistentialIntro {
                on_node: succ,
                triggering: source_proof,
            },
        );
    }

    Ok(Some(succ))
}

/// SEMANTIC `role`-successors of `node`: stored `node --role--> y`
/// edges plus stored `y --role⁻--> node` edges (an `R⁻(y, n)` edge IS
/// an `R(n, y)` edge). The ≤/≥ rules must count both orientations —
/// counting only the stored direction left `≤n R⁻.C` blind to the
/// ordinary forward edges pointing at the node (the O+I+Q pattern;
/// evaluation §2.6 adjunct).
pub(crate) fn semantic_successors(t: &Tableau, node: NodeId, role: Role) -> Vec<NodeId> {
    if role == Role::Top {
        return t
            .abox
            .nodes()
            .map(|(n, _)| n)
            .filter(|&n| t.abox.canonical(n) == n)
            .collect();
    }
    let mut out: Vec<NodeId> = t.abox.successors(node, role).collect();
    for y in t.abox.predecessors(node, role.invert()) {
        out.push(y);
    }
    out
}

/// All facts used to count a neighbour. Cardinality choices and clashes
/// depend on the restriction, the edge, and the filler (including facts
/// introduced by an enclosing branch).
pub(crate) fn cardinality_premises(
    t: &Tableau,
    node: NodeId,
    role: Role,
    target: &Concept,
    successors: &[NodeId],
    source: ProofNodeId,
) -> smallvec::SmallVec<[ProofNodeId; 4]> {
    let mut premises = smallvec::smallvec![source];
    for &succ in successors {
        if let Some(edge) = t
            .index
            .edge_proof(node, succ, role)
            .or_else(|| t.index.edge_proof(succ, node, role.invert()))
        {
            premises.push(edge);
        }
        let literal = literal_to_ground_atom(target, succ);
        let proof = match literal {
            Some(GroundAtom::Concept { c, polarity, n }) => t.index.concept_proof(n, c, polarity),
            Some(GroundAtom::Nominal { o, polarity, n }) => t.index.nominal_proof(n, o, polarity),
            Some(GroundAtom::SelfRole { r, polarity, n }) => t.index.self_proof(n, r, polarity),
            _ => None,
        };
        if let Some(proof) = proof {
            premises.push(proof);
        }
    }
    premises
}

// ---------------------------------------------------------------- ≥-rule

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct NodeLimitExceeded {
    pub projected_count: usize,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct ProofNodeLimitExceeded {
    pub projected_count: usize,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct RetainedWorkLimitExceeded {
    pub additional_records: usize,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum AtLeastLimitExceeded {
    Nodes(NodeLimitExceeded),
    ProofNodes(ProofNodeLimitExceeded),
    RetainedWork(RetainedWorkLimitExceeded),
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum BulkRuleError<L> {
    Limit(L),
    Cancelled,
}

#[derive(Copy, Clone, Debug)]
pub struct AtLeastContext<'a> {
    pub max_nodes: usize,
    pub max_proof_nodes: usize,
    /// Records this firing may add without crossing the caller's combined
    /// retained-work ceiling.
    pub max_additional_retained_records: usize,
    pub cancel_token: Option<&'a crate::cancel::CancellationToken>,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
struct BulkRuleCheckpoint {
    trail: usize,
    proof: usize,
    literal_count: Option<usize>,
    had_atom_removal: bool,
    had_datatype_choice: bool,
    had_incomplete_datatype_refutation: bool,
}

impl BulkRuleCheckpoint {
    fn capture(t: &Tableau, track_literals: bool) -> Self {
        Self {
            trail: t.trail.len(),
            proof: t.proof.checkpoint(),
            literal_count: track_literals.then(|| t.interner.literal_count()),
            had_atom_removal: t.had_atom_removal,
            had_datatype_choice: t.had_datatype_choice,
            had_incomplete_datatype_refutation: t.had_incomplete_datatype_refutation,
        }
    }

    fn rollback(self, t: &mut Tableau) {
        t.backjump_to(self.trail);
        t.reclaim_proofs_to(self.proof);
        if let Some(literal_count) = self.literal_count {
            t.interner.truncate_literals(literal_count);
        }
        t.had_atom_removal = self.had_atom_removal;
        t.had_datatype_choice = self.had_datatype_choice;
        t.had_incomplete_datatype_refutation = self.had_incomplete_datatype_refutation;
    }
}

/// ≥-rule: when `Q(on_node)` holds and `Q ≡ ≥k R.A`, ensure `on_node` has
/// `k` distinct `R`-successors labelled `A`. Reuse counts existing
/// `R`-successors that already carry the target literal; fresh ones are
/// introduced for the shortfall, with a [`SameIndividual`-style]
/// distinctness assertion.
///
/// Distinctness uses the trail-backed inequality relation read by the ≤-rule.
/// Returns the fresh successor IDs in allocation order. A projected node,
/// proof-node, or retained-work breach is returned before reserving the witness
/// vector, creating nodes, or publishing the compact all-different group.
/// Cancellation is charged while collecting, sorting, and comparing existing
/// witnesses and checked per fresh witness and while building the compact
/// all-different index; any partial batch is rolled back before returning.
pub fn fire_at_least(
    t: &mut Tableau,
    on_node: NodeId,
    k: u32,
    role: Role,
    target: &Concept,
    source_proof: ProofNodeId,
    context: AtLeastContext<'_>,
) -> Result<Vec<NodeId>, BulkRuleError<AtLeastLimitExceeded>> {
    let mut budget = RuleCancellationBudget::new(context.cancel_token);
    if !budget.checkpoint() {
        return Err(BulkRuleError::Cancelled);
    }
    let on_node = t.abox.canonical(on_node);

    // Blocking: same justification as ∃-rule.
    let blocked = blocked_by_cached(t, on_node).is_some();
    if !budget.checkpoint() {
        return Err(BulkRuleError::Cancelled);
    }
    if blocked {
        return Ok(Vec::new());
    }

    let successors = semantic_successors_with_budget(t, on_node, role, &mut budget)
        .map_err(|_| BulkRuleError::Cancelled)?;
    let mut candidates = Vec::new();
    for successor in successors {
        if !budget.charge() {
            return Err(BulkRuleError::Cancelled);
        }
        let successor = t.abox.canonical(successor);
        if node_holds_literal(t, successor, target) {
            candidates.push(successor);
        }
    }
    if !budget.checkpoint() {
        return Err(BulkRuleError::Cancelled);
    }
    candidates.sort_unstable_by_key(|n| n.data().as_ffi());
    candidates.dedup();
    if !budget.checkpoint() {
        return Err(BulkRuleError::Cancelled);
    }
    // Distinct node IDs do not imply different individuals. Reuse only
    // a set already proved pairwise different; arbitrarily asserting
    // inequality between existing nodes would overconstrain the model.
    let mut existing = Vec::new();
    let mut existing_distinct_deps = DependencySet::empty();
    for candidate in candidates {
        if !budget.charge() {
            return Err(BulkRuleError::Cancelled);
        }
        let mut candidate_distinct_deps = DependencySet::empty();
        let mut pairwise_distinct = true;
        for &other in &existing {
            if !budget.charge() {
                return Err(BulkRuleError::Cancelled);
            }
            let Some((other_deps, _)) = t.distinct_violation(candidate, other) else {
                pairwise_distinct = false;
                break;
            };
            candidate_distinct_deps = candidate_distinct_deps.union(&other_deps);
        }
        if pairwise_distinct {
            existing_distinct_deps = existing_distinct_deps.union(&candidate_distinct_deps);
            existing.push(candidate);
            if existing.len() >= k as usize {
                break;
            }
        }
    }

    if (existing.len() as u32) >= k {
        return Ok(Vec::new());
    }

    let need = k as usize - existing.len();
    let projected_count = t
        .abox
        .raw_node_count()
        .checked_add(need)
        .ok_or(BulkRuleError::Limit(AtLeastLimitExceeded::Nodes(
            NodeLimitExceeded {
                projected_count: usize::MAX,
            },
        )))?;
    if projected_count > context.max_nodes {
        return Err(BulkRuleError::Limit(AtLeastLimitExceeded::Nodes(
            NodeLimitExceeded { projected_count },
        )));
    }
    let mut deps = t.proof.deps_of(source_proof).union(&existing_distinct_deps);
    for &successor in &existing {
        if !budget.charge() {
            return Err(BulkRuleError::Cancelled);
        }
        if let Some(edge) = t
            .index
            .edge_proof(on_node, successor, role)
            .or_else(|| t.index.edge_proof(successor, on_node, role.invert()))
        {
            deps = deps.union(&t.proof.deps_of(edge));
        }
        let proof = match literal_to_ground_atom(target, successor) {
            Some(GroundAtom::Concept { c, polarity, n }) => t.index.concept_proof(n, c, polarity),
            Some(GroundAtom::Nominal { o, polarity, n }) => t.index.nominal_proof(n, o, polarity),
            Some(GroundAtom::SelfRole { r, polarity, n }) => t.index.self_proof(n, r, polarity),
            _ => None,
        };
        if let Some(proof) = proof {
            deps = deps.union(&t.proof.deps_of(proof));
        }
    }

    let proofs_per_fresh = 1usize.saturating_add(usize::from(
        literal_to_ground_atom(target, on_node).is_some(),
    ));
    let additional_proofs = need.saturating_mul(proofs_per_fresh);
    let projected_proofs = t.proof.len().saturating_add(additional_proofs);
    if projected_proofs > context.max_proof_nodes {
        return Err(BulkRuleError::Limit(AtLeastLimitExceeded::ProofNodes(
            ProofNodeLimitExceeded {
                projected_count: projected_proofs,
            },
        )));
    }
    let group_records = if k < 2 {
        0
    } else {
        Tableau::distinct_group_record_count(k as usize, deps.len())
    };
    let proof_support_records = additional_proofs.saturating_mul(deps.len());
    let additional_retained_records = group_records.saturating_add(proof_support_records);
    if additional_retained_records > context.max_additional_retained_records {
        return Err(BulkRuleError::Limit(AtLeastLimitExceeded::RetainedWork(
            RetainedWorkLimitExceeded {
                additional_records: additional_retained_records,
            },
        )));
    }

    if !budget.checkpoint() {
        return Err(BulkRuleError::Cancelled);
    }
    let mut fresh = Vec::with_capacity(need);
    let checkpoint = BulkRuleCheckpoint::capture(t, false);
    for i in 0..need {
        if !budget.checkpoint() {
            checkpoint.rollback(t);
            return Err(BulkRuleError::Cancelled);
        }
        let succ = t.create_blockable_child(on_node);
        t.add_edge(on_node, role, succ);

        t.assert_ground(
            GroundAtom::Role {
                r: role,
                from: on_node,
                to: succ,
            },
            deps.clone(),
            Justification::AtLeastIntro {
                on_node,
                triggering: source_proof,
                successor_index: i as u32,
            },
        );

        if let Some(target_atom) = literal_to_ground_atom(target, succ) {
            t.assert_ground(
                target_atom,
                deps.clone(),
                Justification::AtLeastIntro {
                    on_node: succ,
                    triggering: source_proof,
                    successor_index: i as u32,
                },
            );
        }

        fresh.push(succ);
    }

    // Retain one all-different witness group instead of materialising
    // k*(k-1)/2 pair records. The reused witnesses were already proved
    // pairwise different above; including them makes each new witness differ
    // from both reused and fresh witnesses without inventing a new semantic
    // relation between previously unconstrained nodes.
    let introduced_from = existing.len();
    existing.extend_from_slice(&fresh);
    if t.add_distinct_group(
        existing,
        introduced_from,
        deps,
        source_proof,
        context.cancel_token,
    )
    .is_err()
    {
        checkpoint.rollback(t);
        return Err(BulkRuleError::Cancelled);
    }

    Ok(fresh)
}

// ----------------------------------------------------------- ≤-rule (k>0)

/// Forced ≤-rule: when `Q(on_node)` holds with `Q ≡ ≤k R.A` and too
/// many matching successors exist, merge the unique admissible pair.
/// If several pairs remain admissible, return `None` without changing the
/// graph: the reasoner driver must branch exhaustively over those choices.
///
/// The equality goes through [`Tableau::assert_ground`], retaining its
/// cause proof and reversible trail. Returns the `(absorbed, surviving)`
/// pair if a merge happened.
///
/// A nominal survives a blockable node; otherwise the lower node ID survives.
/// No admissible pair records a clash retaining every excluding inequality.
pub fn fire_at_most(
    t: &mut Tableau,
    on_node: NodeId,
    k: u32,
    role: Role,
    target: &Concept,
    source_proof: ProofNodeId,
) -> Option<(NodeId, NodeId)> {
    let on_node = t.abox.canonical(on_node);

    // Collect all canonical SEMANTIC R-successors carrying the target
    // literal (both stored orientations — see `semantic_successors`).
    let mut matching: Vec<NodeId> = semantic_successors(t, on_node, role)
        .into_iter()
        .filter(|s| node_holds_literal(t, *s, target))
        .map(|s| t.abox.canonical(s))
        .collect();
    matching.sort_unstable_by_key(|n| n.data().as_ffi());
    matching.dedup();

    if (matching.len() as u32) <= k {
        return None;
    }

    let mut forced_pair = None;
    for i in 0..matching.len() {
        for j in (i + 1)..matching.len() {
            if t.distinct_violation(matching[i], matching[j]).is_none()
                && forced_pair.replace((matching[i], matching[j])).is_some()
            {
                return None;
            }
        }
    }

    let mut premises = cardinality_premises(t, on_node, role, target, &matching, source_proof);
    let mut deps = DependencySet::empty();
    for &p in &premises {
        deps = deps.union(&t.proof.deps_of(p));
    }
    // A forced pair can be forced only because other identifications
    // are excluded. Those inequalities can themselves depend on choices.
    for (i, &a) in matching.iter().enumerate() {
        for &b in &matching[i + 1..] {
            if let Some((distinct_deps, distinct_proofs)) = t.distinct_evidence(a, b) {
                deps = deps.union(&distinct_deps);
                for distinct_proof in distinct_proofs {
                    if !premises.contains(&distinct_proof) {
                        premises.push(distinct_proof);
                    }
                }
            }
        }
    }

    // Merge the only pair not barred by a distinctness constraint.
    // If every candidate pair is distinct, the
    // restriction is violated outright — record a clash citing the
    // ≤-trigger plus the blocking constraints (previously the rule
    // blindly merged matching[0]/matching[1], silently un-counting
    // ≠-successors).
    if let Some((mut surviving, mut absorbed)) = forced_pair {
        // A nominal node always survives a blockable partner
        // (HermiT's convention; see the assert_ground Equal arm).
        let surv_nominal = t.abox.get(surviving).is_some_and(|n| n.is_nominal());
        let abs_nominal = t.abox.get(absorbed).is_some_and(|n| n.is_nominal());
        if abs_nominal && !surv_nominal {
            std::mem::swap(&mut surviving, &mut absorbed);
        }
        t.assert_ground(
            GroundAtom::Equal {
                a: absorbed,
                b: surviving,
            },
            deps,
            Justification::AtMostMerge { premises },
        );
        return Some((absorbed, surviving));
    }
    let mut premises: smallvec::SmallVec<[ProofNodeId; 2]> = premises.into_iter().collect();
    for i in 0..matching.len() {
        for j in (i + 1)..matching.len() {
            if let Some((ddeps, proofs)) = t.distinct_evidence(matching[i], matching[j]) {
                deps = deps.union(&ddeps);
                for dproof in proofs {
                    if !premises.contains(&dproof) {
                        premises.push(dproof);
                    }
                }
            }
        }
    }
    t.record_clash(
        ClashKind::Other("≤k violated: more than k pairwise-distinct successors".into()),
        premises,
        deps,
        Justification::Reflexivity,
    );
    None
}

// ---------------------------------------------------------- ≤₀ (trivial)

/// Trivial ≤-rule for `≤0 R.A`: fires a clash on every `R`-successor of
/// `on_node` that holds `A`.
///
/// Returns the number of clashes generated. Each clash is recorded as a
/// concept-polarity clash on the offending successor node so the proof
/// graph captures both witnesses (the ≤₀ trigger and the offending
/// `A` label).
pub fn fire_at_most_zero(
    t: &mut Tableau,
    on_node: NodeId,
    role: Role,
    target: &Concept,
    source_proof: ProofNodeId,
) -> usize {
    let on_node = t.abox.canonical(on_node);
    let mut count = 0;
    let successors: Vec<NodeId> = semantic_successors(t, on_node, role);
    for succ in successors {
        if node_holds_literal(t, succ, target) {
            // Record an explicit clash via the proof graph by asserting
            // the *negative* literal. assert_ground will see a polarity
            // collision in chunk 9 — but for now we surface the clash
            // ourselves with a dedicated proof node.
            record_at_most_zero_clash(t, on_node, role, source_proof, succ, target);
            count += 1;
        }
    }
    count
}

pub(crate) fn record_at_most_zero_clash(
    t: &mut Tableau,
    on_node: NodeId,
    role: Role,
    source_proof: ProofNodeId,
    succ: NodeId,
    target: &Concept,
) {
    use smallvec::smallvec;

    let succ = t.abox.canonical(succ);
    let witness_proof = match target {
        Concept::Named(c) => t.index.concept_proof(succ, *c, Polarity::Pos),
        Concept::Not(inner) => match inner.as_ref() {
            Concept::Named(c) => t.index.concept_proof(succ, *c, Polarity::Neg),
            Concept::Nominal(o) => t.index.nominal_proof(succ, *o, Polarity::Neg),
            Concept::HasSelf(r) => t.index.self_proof(succ, *r, Polarity::Neg),
            _ => None,
        },
        Concept::Nominal(o) => t.index.nominal_proof(succ, *o, Polarity::Pos),
        Concept::HasSelf(r) => t.index.self_proof(succ, *r, Polarity::Pos),
        _ => None,
    };

    let mut witnesses = smallvec![source_proof];
    let mut deps = t.proof.deps_of(source_proof);
    if let Some(w) = witness_proof {
        witnesses.push(w);
        deps = deps.union(&t.proof.deps_of(w));
    }
    if let Some(edge) = t
        .index
        .edge_proof(on_node, succ, role)
        .or_else(|| t.index.edge_proof(succ, on_node, role.invert()))
    {
        witnesses.push(edge);
        deps = deps.union(&t.proof.deps_of(edge));
    }

    t.record_clash(
        ClashKind::AtMostZero,
        witnesses,
        deps,
        Justification::Reflexivity,
    );
}

// ----------------------------------------------------------- NI-rule

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum NiRuleError {
    NodeLimitExceeded(NodeLimitExceeded),
    Mint(NiMintError),
}

/// NI-rule (PLAN §6 — nominal + inverse + cardinality termination):
///
/// Fires when:
/// - Nominal node `o_node` (named individual `o_name`).
/// - `Q(o_node)` holds where `Q ≡ ≤n R.C`.
/// - Some blockable node `y` has `R(o_node, y)` and `C(y)`.
///
/// Action: mint (or reuse) `n` fresh nominals for the trigger
/// `(o, R, n, C)` and merge `y` into the lowest-id fresh nominal. The
/// `introduced` table on [`NiRuleState`] is **non-backtrackable**: once
/// minted these fresh nominals persist across the rest of the run.
///
/// **Limitation (chunk 5):** the merge choice is deterministic
/// (lowest-id fresh nominal), not branched. PLAN §6 says only the merge
/// is backtrackable; a complete implementation would push a branch
/// point per candidate fresh nominal so alternative merges can be
/// tried on clash. That refinement is queued — today's version
/// validates the persistence shape.
#[allow(clippy::too_many_arguments)]
pub fn fire_ni_rule(
    t: &mut Tableau,
    o_node: NodeId,
    o_name: IndividualName,
    role: Role,
    n: u32,
    target: &Concept,
    fresh_individual_base: u32,
    source_proof: ProofNodeId,
    max_nodes: usize,
) -> Result<Vec<NodeId>, NiRuleError> {
    let o_node = t.abox.canonical(o_node);

    // Find every blockable y reachable from o via `role` carrying the
    // target literal — those are the merge candidates.
    let candidates: Vec<NodeId> = t
        .abox
        .successors(o_node, role)
        .filter(|y| {
            let canon = t.abox.canonical(*y);
            t.abox
                .get(canon)
                .map(|node| node.is_blockable())
                .unwrap_or(false)
                && node_holds_literal(t, canon, target)
        })
        .map(|y| t.abox.canonical(y))
        .collect();

    if candidates.is_empty() {
        return Ok(Vec::new());
    }

    // A new pool materialises one node per fresh name. Guard that complete
    // batch before the pool mutates its compact name range. Reused pools can have
    // some nodes retained and some rolled back, so project their exact missing
    // materialisations below.
    let fresh_names = match t.ni_state.get(o_name, role, n, target) {
        Some(names) => names,
        None => {
            let projected_count = t.abox.raw_node_count().checked_add(n as usize).ok_or(
                NiRuleError::NodeLimitExceeded(NodeLimitExceeded {
                    projected_count: usize::MAX,
                }),
            )?;
            if projected_count > max_nodes {
                return Err(NiRuleError::NodeLimitExceeded(NodeLimitExceeded {
                    projected_count,
                }));
            }
            t.ni_state
                .get_or_mint(o_name, role, n, target, fresh_individual_base, max_nodes)
                .map_err(NiRuleError::Mint)?
        }
    };

    let missing_nodes = fresh_names
        .iter()
        .filter(|name| t.abox.node_for_individual(*name).is_none())
        .count();
    let projected_count = t.abox.raw_node_count().checked_add(missing_nodes).ok_or(
        NiRuleError::NodeLimitExceeded(NodeLimitExceeded {
            projected_count: usize::MAX,
        }),
    )?;
    if projected_count > max_nodes {
        return Err(NiRuleError::NodeLimitExceeded(NodeLimitExceeded {
            projected_count,
        }));
    }

    // Materialise nominal nodes for each fresh name.
    let mut fresh_nodes = Vec::with_capacity(fresh_names.len());
    for name in fresh_names.iter() {
        let node = t.create_or_lookup_nominal(name);
        // Label the fresh node as the corresponding nominal.
        let _ = t.assert_ground(
            GroundAtom::Nominal {
                o: name,
                polarity: Polarity::Pos,
                n: node,
            },
            t.proof.deps_of(source_proof),
            Justification::Asserted {
                axiom: sroiq_syntax::AxiomId::from_raw(u32::MAX),
            },
        );
        fresh_nodes.push(node);
    }

    // Deterministic merge choice: every candidate goes into the
    // lowest-id fresh nominal. Branchable alternatives are a follow-up.
    let surviving = fresh_nodes[0];
    for candidate in candidates {
        if t.abox.canonical(candidate) != t.abox.canonical(surviving) {
            let cause = t.proof.deps_of(source_proof);
            t.merge_with_cause(candidate, surviving, cause);
        }
    }

    Ok(fresh_nodes)
}

// ----------------------------------------------------- role characteristics

/// Irreflexive(R) check: a self-loop `R(x, x)` violates irreflexivity.
/// Records a clash if `from == to` (after canonicalisation).
pub fn enforce_irreflexive(
    t: &mut Tableau,
    role: Role,
    from: NodeId,
    to: NodeId,
    edge_proof: ProofNodeId,
) {
    let from = t.abox.canonical(from);
    let to = t.abox.canonical(to);
    if from != to {
        return;
    }
    let _ = role;
    let mut witnesses: smallvec::SmallVec<[ProofNodeId; 2]> = smallvec::SmallVec::new();
    witnesses.push(edge_proof);
    let deps = t.proof.deps_of(edge_proof);
    t.record_clash(
        ClashKind::Other("Irreflexive role with self-loop".into()),
        witnesses,
        deps,
        Justification::Reflexivity,
    );
}

/// Asymmetric(R) check: `R(x, y)` plus `R(y, x)` violates asymmetry.
/// Looks up the reverse edge in the [`GroundIndex`]; if present, clash.
pub fn enforce_asymmetric(
    t: &mut Tableau,
    role: Role,
    from: NodeId,
    to: NodeId,
    edge_proof: ProofNodeId,
) {
    let from = t.abox.canonical(from);
    let to = t.abox.canonical(to);
    if from == to {
        // Same node — no asymmetry violation possible (irreflexive
        // covers self-loops if also asserted).
        return;
    }
    let Some(reverse_proof) = t.index.edge_proof(to, from, role) else {
        return;
    };
    let mut witnesses: smallvec::SmallVec<[ProofNodeId; 2]> = smallvec::SmallVec::new();
    witnesses.push(edge_proof);
    witnesses.push(reverse_proof);
    let deps = t
        .proof
        .deps_of(edge_proof)
        .union(&t.proof.deps_of(reverse_proof));
    t.record_clash(
        ClashKind::Other("Asymmetric role violated by R(x,y) ∧ R(y,x)".into()),
        witnesses,
        deps,
        Justification::Reflexivity,
    );
}

/// Reflexive(R) firing: assert `R(node, node)` for the given node. The
/// reasoner driver invokes this for every node at initialisation when
/// `Reflexive(R)` is part of the RBox; equivalent to `⊤ ⊑ ∃R.Self`.
pub fn enforce_reflexive(
    t: &mut Tableau,
    role: Role,
    node: NodeId,
    source_proof: ProofNodeId,
) -> Option<ProofNodeId> {
    let node = t.abox.canonical(node);
    t.add_edge(node, role, node);
    let deps = t.proof.deps_of(source_proof);
    let outcome = t.assert_ground(
        GroundAtom::Role {
            r: role,
            from: node,
            to: node,
        },
        deps,
        Justification::Asserted {
            axiom: sroiq_syntax::AxiomId::from_raw(u32::MAX),
        },
    );
    outcome.proof_id()
}

// ---------------------------------------------------------------- ∀-rule

/// ∀-rule via [`RoleDfas`]: when `Q(on_node)` holds and `Q ≡ ∀R.A`,
/// traverse `R`'s DFA in lockstep with the ABox role edges and assert
/// `A` on every reachable accepting pair `(dfa_state, abox_node)`.
///
/// The DFA encodes the full set of role-chains that imply `R` (PLAN §4 +
/// ADR 0001). For trivial role hierarchies this collapses to "for every
/// `R`-successor `y` of `on_node`, assert `A(y)`".
///
/// Returns the number of new label assertions produced.
pub fn fire_universal(
    t: &mut Tableau,
    rbox: &CompiledRBox,
    on_node: NodeId,
    role: Role,
    target: &Concept,
    source_proof: ProofNodeId,
) -> usize {
    let on_node = t.abox.canonical(on_node);
    let (source_node, source_proof) = match live_universal_source(t, source_proof) {
        Ok(Some(source)) => source,
        Ok(None) => return 0,
        Err(()) => {
            t.had_incomplete_role_provenance = true;
            return 0;
        }
    };
    if source_node != on_node {
        t.had_incomplete_role_provenance = true;
        return 0;
    }
    let Some(dfa) = rbox.dfas.for_role(role, &rbox.equivalence) else {
        return 0;
    };
    let Some(initial) = dfa.initial() else {
        return 0;
    };

    // BFS over the product graph (DFA state × ABox node). Each
    // frontier element carries the chosen path's accumulated dependency
    // set — the union of the ∀-source's deps with every edge proof
    // consumed so far. CDBJ correctness requires that the asserted
    // atom at an accepting state depends on every premise that
    // brought us there, not just the source.
    let mut visited: FxSet<(StateId, NodeId)> = FxSet::default();
    let initial_deps = t.proof.deps_of(source_proof);
    let mut frontier: VecDeque<(StateId, NodeId, DependencySet, Option<usize>)> =
        VecDeque::from([(initial, on_node, initial_deps, None)]);
    let mut paths = UniversalPaths::default();
    let mut work = 0usize;
    visited.insert((initial, on_node));

    let mut asserted = 0;

    while let Some((dfa_state, abox_node, path_deps, path)) = frontier.pop_front() {
        // Don't label the seed pair (no R-edge consumed yet) — only
        // proper successors satisfy the universal restriction.
        if dfa_state != initial
            && dfa.accepts_state(dfa_state)
            && !node_holds_literal(t, abox_node, target)
        {
            let Some((word, edges)) = paths.recover(path) else {
                t.had_incomplete_role_provenance = true;
                return asserted;
            };
            asserted += usize::from(assert_universal_path(
                t,
                rbox,
                role,
                target,
                abox_node,
                source_proof,
                &word,
                edges,
            ));
            if t.had_incomplete_role_provenance {
                return asserted;
            }
        }

        // Explore every (role, successor) edge from abox_node, and for
        // each see if the DFA has a transition.
        let abox_node = t.abox.canonical(abox_node);
        let outgoing = collect_outgoing(t, abox_node);
        for (edge_role, succ, (pf, pt, pr)) in outgoing {
            work += 1;
            if work > MAX_UNIVERSAL_PATH_WORK {
                t.had_incomplete_role_provenance = true;
                return asserted;
            }
            let canonical_role = rbox.equivalence.representative(edge_role);
            if let Some(next_state) = dfa.step(dfa_state, canonical_role) {
                let key = (next_state, succ);
                if visited.insert(key) {
                    let Some(edge_proof) = exact_edge_proof(t, pf, pt, pr) else {
                        t.had_incomplete_role_provenance = true;
                        return asserted;
                    };
                    if visited.len() > MAX_UNIVERSAL_PATH_STATES {
                        t.had_incomplete_role_provenance = true;
                        return asserted;
                    }
                    let edge_deps = t.proof.deps_of(edge_proof);
                    let next_deps = path_deps.union(&edge_deps);
                    let next_path = paths.push(path, edge_role, edge_proof);
                    frontier.push_back((next_state, succ, next_deps, Some(next_path)));
                }
            }
        }
    }

    asserted
}

// Recovery follows one concrete product path, never enumerates all paths.
// Parent links use O(visited states) memory; only a needed accepting witness
// allocates a role word. Bounds are independent of the tableau iteration cap.
const MAX_UNIVERSAL_PATH_STATES: usize = 65_536;
const MAX_UNIVERSAL_PATH_WORK: usize = 1_000_000;

#[derive(Default)]
struct UniversalPaths(Vec<(Option<usize>, Role, ProofNodeId)>);

impl UniversalPaths {
    fn push(&mut self, parent: Option<usize>, role: Role, proof: ProofNodeId) -> usize {
        let index = self.0.len();
        self.0.push((parent, role, proof));
        index
    }

    fn recover(&self, mut tail: Option<usize>) -> Option<(Vec<Role>, Vec<ProofNodeId>)> {
        let mut word = Vec::new();
        let mut proofs = Vec::new();
        while let Some(index) = tail {
            if word.len() >= sroiq_rbox::provenance::MAX_ROLE_PROOF_WORD {
                return None;
            }
            let &(parent, role, proof) = self.0.get(index)?;
            word.push(role);
            proofs.push(proof);
            tail = parent;
        }
        word.reverse();
        proofs.reverse();
        Some((word, proofs))
    }
}

/// Refresh the universal source after merges. Its migrated membership proof
/// contains the equality needed to identify the current starting node.
fn live_universal_source(
    t: &Tableau,
    source: ProofNodeId,
) -> Result<Option<(NodeId, ProofNodeId)>, ()> {
    let ProofConclusion::Concept { n, c, polarity } = t.proof.get(source).ok_or(())?.conclusion
    else {
        return Err(());
    };
    let node = t.abox.canonical(n);
    let Some(proof) = t.index.concept_proof(node, c, polarity) else {
        return Ok(None);
    };
    if !matches!(
        t.proof.get(proof).ok_or(())?.conclusion,
        ProofConclusion::Concept { n, c: pc, polarity: pp }
            if n == node && pc == c && pp == polarity
    ) {
        return Err(());
    }
    Ok(Some((node, proof)))
}

/// Current endpoint proofs, rather than their pre-merge predecessors, retain
/// the identities joining adjacent pieces of the path. A missing/mismatched
/// proof cannot be replaced with empty dependencies or a synthetic premise.
pub(crate) fn exact_edge_proof(
    t: &Tableau,
    from: NodeId,
    to: NodeId,
    role: Role,
) -> Option<ProofNodeId> {
    let proof = t.index.edge_proof(from, to, role)?;
    matches!(
        t.proof.get(proof)?.conclusion,
        ProofConclusion::Edge { from: pf, to: pt, role: pr }
            if pf == from && pt == to && pr == role
    )
    .then_some(proof)
}

#[allow(clippy::too_many_arguments)]
fn assert_universal_path(
    t: &mut Tableau,
    rbox: &CompiledRBox,
    role: Role,
    target: &Concept,
    node: NodeId,
    source: ProofNodeId,
    word: &[Role],
    edges: Vec<ProofNodeId>,
) -> bool {
    let Ok(Some(source_axioms)) = rbox.provenance.explain(role, word) else {
        t.had_incomplete_role_provenance = true;
        return false;
    };
    let mut deps = t.proof.deps_of(source);
    for &edge in &edges {
        deps = deps.union(&t.proof.deps_of(edge));
    }
    let witnesses = std::iter::once(source)
        .chain(edges.iter().copied())
        .collect();
    let justification = Justification::AutomatonStep {
        forall: source,
        edges,
        source_axioms,
    };
    if matches!(*target, Concept::Bottom) {
        t.record_clash(ClashKind::Bottom, witnesses, deps, justification);
        true
    } else if let Some(atom) = literal_to_ground_atom(target, node) {
        t.assert_ground(atom, deps, justification).is_inserted()
    } else {
        false
    }
}

/// Semantic outgoing edges of `n` for the ∀ product walks: the stored
/// forward edges PLUS the inverse traversal of stored incoming edges —
/// `R(m, n)` semantically IS `R⁻(n, m)`, but only the forward
/// orientation is stored, so without the second half a `∀R⁻.B` (or any
/// DFA path through an inverse symbol) never traversed asserted edges
/// (EVALUATION_2026-06.md §2.1). Each entry carries the STORED
/// `(from, to, role)` orientation for the edge-proof lookup.
fn collect_outgoing(t: &Tableau, n: NodeId) -> Vec<(Role, NodeId, (NodeId, NodeId, Role))> {
    // O(degree(n)) thanks to the nested EdgeIndex (per the red-team
    // review fix). Used to be O(|E|) — every ∀-rule step was a full
    // edge-population scan.
    let mut out: Vec<(Role, NodeId, (NodeId, NodeId, Role))> = t
        .abox
        .outgoing(n)
        .map(|(r, to)| (r, to, (n, to, r)))
        .collect();
    out.extend(
        t.abox
            .incoming(n)
            .map(|(from, r)| (r.invert(), from, (from, n, r))),
    );
    out
}

// ----------------------------------------- incremental ∀-propagation tokens
//
// The `ForallMode::Incremental` alternative to `fire_universal`'s per-edge
// full product-graph re-walk. A "token" `(source_proof, dfa_id, state)` at a
// node records that the ∀-automaton rooted at `source_proof` reaches `state`
// there, carrying the accumulated CDBJ dependency set. Tokens persist in
// `Tableau::forall_tokens` (trailed), so a newly-added edge only advances the
// frontier one DFA step ([`step_tokens_on_edge`]) instead of re-walking.
// Verdict-equivalent to `fire_universal` (same transitions, same dep-union,
// same accepting-state assertions). See
// `docs/design/sroiq-reasoner/INCREMENTAL_FORALL_2026-05.md`.

/// Tokens retain dependency sets, not historical edge paths. Recover one
/// accepted path from the live graph before publishing a new consequence.
/// This also validates tokens that survived a merge, pruning, or backjump.
fn maybe_assert_accept(
    t: &mut Tableau,
    rbox: &CompiledRBox,
    target: &Concept,
    node: NodeId,
    source_proof: ProofNodeId,
) {
    if node_holds_literal(t, node, target) {
        return;
    }
    let (origin, current_source) = match live_universal_source(t, source_proof) {
        Ok(Some(source)) => source,
        Ok(None) => return, // No live universal premise remains for this token.
        Err(()) => {
            t.had_incomplete_role_provenance = true;
            return;
        }
    };
    let Some(role) = t.forall_role.get(&source_proof).copied() else {
        t.had_incomplete_role_provenance = true;
        return;
    };
    match find_universal_path(t, rbox, role, origin, node) {
        Ok(Some((word, edges))) => {
            assert_universal_path(t, rbox, role, target, node, current_source, &word, edges);
        }
        Ok(None) => {} // A stale token is not evidence of a current path.
        Err(()) => t.had_incomplete_role_provenance = true,
    }
}

type UniversalWitness = (Vec<Role>, Vec<ProofNodeId>);

fn find_universal_path(
    t: &Tableau,
    rbox: &CompiledRBox,
    role: Role,
    origin: NodeId,
    target: NodeId,
) -> Result<Option<UniversalWitness>, ()> {
    let Some(dfa) = rbox.dfas.for_role(role, &rbox.equivalence) else {
        return Ok(None);
    };
    let Some(initial) = dfa.initial() else {
        return Ok(None);
    };
    let mut visited = FxSet::default();
    visited.insert((initial, origin));
    let mut frontier = VecDeque::from([(initial, origin, None)]);
    let mut paths = UniversalPaths::default();
    let mut work = 0usize;
    while let Some((state, node, path)) = frontier.pop_front() {
        if node == target && state != initial && dfa.accepts_state(state) {
            return paths.recover(path).map(Some).ok_or(());
        }
        for (symbol, successor, (from, to, stored_role)) in collect_outgoing(t, node) {
            work += 1;
            if work > MAX_UNIVERSAL_PATH_WORK {
                return Err(());
            }
            let Some(next_state) = dfa.step(state, rbox.equivalence.representative(symbol)) else {
                continue;
            };
            if !visited.insert((next_state, successor)) {
                continue;
            }
            if visited.len() > MAX_UNIVERSAL_PATH_STATES {
                return Err(());
            }
            let edge = exact_edge_proof(t, from, to, stored_role).ok_or(())?;
            let next_path = paths.push(path, symbol, edge);
            frontier.push_back((next_state, successor, Some(next_path)));
        }
    }
    Ok(None)
}

/// Drive automaton tokens to a fixpoint over the product graph (DFA-state ×
/// ABox-node), persisting each in `Tableau::forall_tokens`. For every token
/// inserted-or-grown, assert the target if the state accepts and walk the
/// node's current outgoing edges to push successor tokens. `worklist` seeds
/// the initial frontier; `target`/`source_proof`/`dfa_id` are fixed for the
/// whole call (one ∀-source).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) struct ForallTokenLimitExceeded {
    pub projected_count: usize,
}

fn propagate_tokens(
    t: &mut Tableau,
    rbox: &CompiledRBox,
    target: &Concept,
    source_proof: ProofNodeId,
    dfa_id: Role,
    mut worklist: Vec<(NodeId, StateId, DependencySet, Option<ProofNodeId>)>,
    max_tokens: usize,
) -> Result<(), ForallTokenLimitExceeded> {
    let Some(dfa) = rbox.dfas.for_role(dfa_id, &rbox.equivalence) else {
        return Ok(());
    };
    let Some(initial) = dfa.initial() else {
        return Ok(());
    };
    while let Some((node, state, deps, _producing_edge)) = worklist.pop() {
        let node = t.abox.canonical(node);
        let key: ForallTokenKey = (source_proof, dfa_id, state);

        // Insert the token or grow its deps (sound over-approximation).
        let old = t
            .forall_tokens
            .get(&node)
            .and_then(|m| m.get(&key))
            .cloned();
        let changed = match &old {
            None => {
                t.reserve_forall_token(max_tokens)
                    .map_err(|projected_count| ForallTokenLimitExceeded { projected_count })?;
                t.forall_tokens
                    .entry(node)
                    .or_default()
                    .insert(key, deps.clone());
                t.trail.push(TrailEntry::TokenAdded { node, key });
                true
            }
            Some(prev) => {
                let merged = prev.union(&deps);
                if &merged == prev {
                    false
                } else {
                    t.forall_tokens.entry(node).or_default().insert(key, merged);
                    t.trail.push(TrailEntry::TokenDepsUpdated {
                        node,
                        key,
                        prev: prev.clone(),
                    });
                    true
                }
            }
        };

        // Use the post-merge deps for assertion/propagation.
        let live_deps = t
            .forall_tokens
            .get(&node)
            .and_then(|m| m.get(&key))
            .cloned()
            .unwrap_or(deps);

        // Assert on accepting states (never the initial/seed pair). Attempted
        // unconditionally — idempotent, and re-asserts if a backjump dropped
        // the atom while the token survived.
        if state != initial && dfa.accepts_state(state) {
            maybe_assert_accept(t, rbox, target, node, source_proof);
            if t.had_incomplete_role_provenance {
                return Ok(());
            }
        }

        // Walk the frontier only when the token was inserted or grew (fixpoint
        // guard). A grown token re-walks so larger deps reach successors.
        if changed {
            let outgoing = collect_outgoing(t, node);
            for (edge_role, succ, (pf, pt, pr)) in outgoing {
                let canonical_role = rbox.equivalence.representative(edge_role);
                if let Some(next_state) = dfa.step(state, canonical_role) {
                    let edge_proof = t.index.edge_proof(pf, pt, pr);
                    let edge_deps = edge_proof
                        .map(|p| t.proof.deps_of(p))
                        .unwrap_or_else(DependencySet::empty);
                    let next_deps = live_deps.union(&edge_deps);
                    worklist.push((succ, next_state, next_deps, edge_proof));
                }
            }
        }
    }
    Ok(())
}

/// Seed an automaton token for a freshly-asserted ∀-restriction `∀role.target`
/// on `on_node` (the `ForallMode::Incremental` analogue of the initial
/// `fire_universal` call). Records the target for later edge steps, then drives
/// the token from the DFA's initial state over `on_node`'s current edges.
pub(crate) fn seed_forall_token(
    t: &mut Tableau,
    rbox: &CompiledRBox,
    on_node: NodeId,
    role: Role,
    target: &Concept,
    source_proof: ProofNodeId,
    max_tokens: usize,
) -> Result<(), ForallTokenLimitExceeded> {
    let on_node = t.abox.canonical(on_node);
    let (initial, dfa_id) = {
        let Some(dfa) = rbox.dfas.for_role(role, &rbox.equivalence) else {
            return Ok(());
        };
        let Some(initial) = dfa.initial() else {
            return Ok(());
        };
        (initial, rbox.equivalence.representative(role))
    };
    t.forall_target.insert(source_proof, target.clone());
    t.forall_role.insert(source_proof, role);
    let deps = t.proof.deps_of(source_proof);
    propagate_tokens(
        t,
        rbox,
        target,
        source_proof,
        dfa_id,
        vec![(on_node, initial, deps, None)],
        max_tokens,
    )
}

/// Advance every automaton token at `from` one DFA step along the newly-added
/// edge `(from, role, to)` (the `ForallMode::Incremental` replacement for
/// `refire_universals_after_edge`). Only the new frontier is explored.
pub(crate) fn step_tokens_on_edge(
    t: &mut Tableau,
    rbox: &CompiledRBox,
    role: Role,
    from: NodeId,
    to: NodeId,
    max_tokens: usize,
) -> Result<(), ForallTokenLimitExceeded> {
    // Forward direction: tokens at `from` step on `role` toward `to`.
    step_tokens_one_direction(t, rbox, role, from, to, (from, to, role), max_tokens)?;
    // Inverse direction: `R(from, to)` semantically is `R⁻(to, from)`,
    // so tokens at `to` step on `role⁻` toward `from` (mirrors the
    // FullBfs `collect_outgoing` inverse traversal — without it
    // `∀R⁻.B` never advanced over asserted edges).
    step_tokens_one_direction(
        t,
        rbox,
        role.invert(),
        to,
        from,
        (from, to, role),
        max_tokens,
    )
}

/// One directed step of [`step_tokens_on_edge`]: advance the tokens at
/// `at` over `symbol` toward `next`, citing the stored edge orientation
/// `proof_key` for deps.
fn step_tokens_one_direction(
    t: &mut Tableau,
    rbox: &CompiledRBox,
    symbol: Role,
    at: NodeId,
    next: NodeId,
    proof_key: (NodeId, NodeId, Role),
    max_tokens: usize,
) -> Result<(), ForallTokenLimitExceeded> {
    let at = t.abox.canonical(at);
    let canonical_symbol = rbox.equivalence.representative(symbol);
    let snapshot: Vec<(ForallTokenKey, DependencySet)> = match t.forall_tokens.get(&at) {
        Some(tokens) => tokens.iter().map(|(k, d)| (*k, d.clone())).collect(),
        None => return Ok(()),
    };
    let edge_proof = t.index.edge_proof(proof_key.0, proof_key.1, proof_key.2);
    let edge_deps = edge_proof
        .map(|p| t.proof.deps_of(p))
        .unwrap_or_else(DependencySet::empty);
    for ((source_proof, dfa_id, state), deps) in snapshot {
        let next_state = {
            let Some(dfa) = rbox.dfas.for_role(dfa_id, &rbox.equivalence) else {
                continue;
            };
            match dfa.step(state, canonical_symbol) {
                Some(n) => n,
                None => continue,
            }
        };
        let Some(target) = t.forall_target.get(&source_proof).cloned() else {
            continue;
        };
        let next_deps = deps.union(&edge_deps);
        propagate_tokens(
            t,
            rbox,
            &target,
            source_proof,
            dfa_id,
            vec![(next, next_state, next_deps, edge_proof)],
            max_tokens,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Facet, Literal};
    use sroiq_syntax::{AxiomId, ConceptName, DependencySet, RoleName};

    fn cn(id: u32) -> ConceptName {
        ConceptName::from_raw(id)
    }
    fn rn(id: u32) -> RoleName {
        RoleName::from_raw(id)
    }
    fn r(id: u32) -> Role {
        Role::Atomic(rn(id))
    }
    fn aid(id: u32) -> AxiomId {
        AxiomId::from_raw(id)
    }

    fn at_least_context(
        max_nodes: usize,
        cancel_token: Option<&crate::CancellationToken>,
    ) -> AtLeastContext<'_> {
        AtLeastContext {
            max_nodes,
            max_proof_nodes: usize::MAX,
            max_additional_retained_records: usize::MAX,
            cancel_token,
        }
    }

    #[test]
    fn anyuri_pattern_picker_produces_distinct_checked_witnesses() {
        let registry = CheckerRegistry::new();
        let range = DataRange::Restriction {
            base: Datatype::AnyUri,
            facets: vec![
                (Facet::Length, Literal::int_literal("6")),
                (Facet::Pattern, Literal::string_literal("urn:[0-9]{2}")),
            ],
        };
        let first = pick_witness(&range, &registry).expect("URI range has a witness");
        let second = pick_witness_distinct(&range, &registry, std::slice::from_ref(&first))
            .expect("URI range has a second value");
        assert_eq!(range.satisfies(&first, &registry), Ok(true));
        assert_eq!(range.satisfies(&second, &registry), Ok(true));
        assert!(!literals_value_equal(&first, &second, &registry));
    }

    /// Insert a concept fact and return its proof.
    fn assert_concept(
        t: &mut Tableau,
        n: NodeId,
        c: ConceptName,
        polarity: Polarity,
    ) -> ProofNodeId {
        t.assert_ground(
            GroundAtom::Concept { c, polarity, n },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        )
        .proof_id()
        .unwrap()
    }

    // ------------------------------------------------------ ∃-rule tests

    #[test]
    fn existential_introduces_fresh_successor_when_no_reuse() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        // Q ≡ ∃R.A — fire on alice.
        let succ = fire_existential(&mut t, alice, r(0), &Concept::Named(cn(1)), q_proof, None)
            .unwrap()
            .expect("fresh successor introduced");
        // alice now has an R-edge to succ, succ has label A.
        let succs: Vec<NodeId> = t.abox.successors(alice, r(0)).collect();
        assert_eq!(succs, vec![succ]);
        assert!(t.index.contains_concept(succ, cn(1), Polarity::Pos));
        // Edge is recorded with a proof.
        assert!(t.index.contains_edge(alice, succ, r(0)));
    }

    #[test]
    fn existential_reuses_existing_successor() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let bob = t.abox.create_blockable_node();
        // alice already has R-successor bob with A label.
        t.abox.add_edge(alice, r(0), bob);
        t.assert_ground(
            GroundAtom::Role {
                r: r(0),
                from: alice,
                to: bob,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        assert_concept(&mut t, bob, cn(1), Polarity::Pos);

        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let result =
            fire_existential(&mut t, alice, r(0), &Concept::Named(cn(1)), q_proof, None).unwrap();
        assert!(result.is_none(), "should reuse, not introduce");
        // No new node created.
        let succs: Vec<NodeId> = t.abox.successors(alice, r(0)).collect();
        assert_eq!(succs, vec![bob]);
    }

    #[test]
    fn cancelled_existential_publication_is_atomic_and_retryable() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let before_nodes = t.abox.raw_node_count();
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        // Entry and post-blocking checks pass; the final pre-publication
        // boundary observes cancellation.
        let token = crate::CancellationToken::after_checks(2);

        assert_eq!(
            fire_existential(
                &mut t,
                alice,
                r(0),
                &Concept::Named(cn(1)),
                q_proof,
                Some(&token),
            ),
            Err(crate::cancel::Cancelled)
        );
        assert_eq!(t.abox.raw_node_count(), before_nodes);
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);
        assert_eq!(t.abox.successors(alice, r(0)).count(), 0);

        let successor =
            fire_existential(&mut t, alice, r(0), &Concept::Named(cn(1)), q_proof, None)
                .unwrap()
                .expect("retry must publish the missing witness");
        assert_eq!(
            t.abox.successors(alice, r(0)).collect::<Vec<_>>(),
            vec![successor]
        );
    }

    #[test]
    fn existential_reuse_scan_honors_bounded_cancellation() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        for _ in 0..300 {
            let successor = t.abox.create_blockable_node();
            t.abox.add_edge(alice, r(0), successor);
            t.assert_ground(
                GroundAtom::Role {
                    r: r(0),
                    from: alice,
                    to: successor,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            );
        }
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let before_nodes = t.abox.raw_node_count();
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        let token = crate::CancellationToken::after_checks(2);

        assert_eq!(
            fire_existential(
                &mut t,
                alice,
                r(0),
                &Concept::Named(cn(1)),
                q_proof,
                Some(&token),
            ),
            Err(crate::cancel::Cancelled)
        );
        assert_eq!(t.abox.raw_node_count(), before_nodes);
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);

        assert!(
            fire_existential(&mut t, alice, r(0), &Concept::Named(cn(1)), q_proof, None,)
                .unwrap()
                .is_some()
        );
    }

    // ------------------------------------------------------ ≥-rule tests

    #[test]
    fn at_least_introduces_k_fresh_successors() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let fresh = fire_at_least(
            &mut t,
            alice,
            3,
            r(0),
            &Concept::Named(cn(1)),
            q_proof,
            at_least_context(usize::MAX, None),
        )
        .unwrap();
        assert_eq!(fresh.len(), 3);
        for s in &fresh {
            assert!(t.index.contains_concept(*s, cn(1), Polarity::Pos));
        }
        // alice has 3 R-successors.
        assert_eq!(t.abox.successors(alice, r(0)).count(), 3);
        assert!(t.distinct_pairs.is_empty());
        assert_eq!(t.distinct_groups().len(), 1);
        assert_eq!(t.distinct_groups()[0].members(), fresh.as_slice());
    }

    #[test]
    fn at_least_rejects_bulk_nodes_before_reserving_witness_storage() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let before_nodes = t.abox.raw_node_count();
        let before_trail = t.mark();

        let error = fire_at_least(
            &mut t,
            alice,
            u32::MAX,
            r(0),
            &Concept::Named(cn(1)),
            q_proof,
            at_least_context(before_nodes + 8, None),
        )
        .unwrap_err();

        assert_eq!(
            error,
            BulkRuleError::Limit(AtLeastLimitExceeded::Nodes(NodeLimitExceeded {
                projected_count: before_nodes + u32::MAX as usize,
            }))
        );
        assert_eq!(t.abox.raw_node_count(), before_nodes);
        assert_eq!(t.mark(), before_trail);
        assert!(t.distinct_groups().is_empty());
    }

    #[test]
    fn at_least_rejects_bulk_proofs_before_allocating_witnesses() {
        const WITNESSES: u32 = 64;

        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let before_nodes = t.abox.raw_node_count();
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        let projected_proofs = before_proofs + 2 * WITNESSES as usize;

        let error = fire_at_least(
            &mut t,
            alice,
            WITNESSES,
            r(0),
            &Concept::Named(cn(1)),
            q_proof,
            AtLeastContext {
                max_nodes: usize::MAX,
                max_proof_nodes: projected_proofs - 1,
                max_additional_retained_records: usize::MAX,
                cancel_token: None,
            },
        )
        .unwrap_err();

        assert_eq!(
            error,
            BulkRuleError::Limit(AtLeastLimitExceeded::ProofNodes(ProofNodeLimitExceeded {
                projected_count: projected_proofs,
            }))
        );
        assert_eq!(t.abox.raw_node_count(), before_nodes);
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);
        assert_eq!(t.distinctness_record_count(), 0);
        assert!(t.distinct_groups().is_empty());
    }

    #[test]
    fn at_least_rejects_distinct_group_before_allocating_witnesses() {
        const WITNESSES: u32 = 64;

        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let before_nodes = t.abox.raw_node_count();
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        let required = Tableau::distinct_group_record_count(WITNESSES as usize, 0);

        let error = fire_at_least(
            &mut t,
            alice,
            WITNESSES,
            r(0),
            &Concept::Named(cn(1)),
            q_proof,
            AtLeastContext {
                max_nodes: usize::MAX,
                max_proof_nodes: usize::MAX,
                max_additional_retained_records: required - 1,
                cancel_token: None,
            },
        )
        .unwrap_err();

        assert_eq!(
            error,
            BulkRuleError::Limit(AtLeastLimitExceeded::RetainedWork(
                RetainedWorkLimitExceeded {
                    additional_records: required,
                }
            ))
        );
        assert_eq!(required, 129);
        assert_eq!(t.abox.raw_node_count(), before_nodes);
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);
        assert_eq!(t.distinctness_record_count(), 0);
        assert!(t.distinct_groups().is_empty());
    }

    #[test]
    fn at_least_projects_distinctness_and_proof_dependency_records_together() {
        const WITNESSES: u32 = 4;

        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let q_proof = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n: alice,
                },
                DependencySet::singleton(7),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        let before_nodes = t.abox.raw_node_count();
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        let group_records = Tableau::distinct_group_record_count(WITNESSES as usize, 1);
        let proof_support_records = 2 * WITNESSES as usize;
        let required = group_records + proof_support_records;

        let error = fire_at_least(
            &mut t,
            alice,
            WITNESSES,
            r(0),
            &Concept::Named(cn(1)),
            q_proof,
            AtLeastContext {
                max_nodes: usize::MAX,
                max_proof_nodes: usize::MAX,
                max_additional_retained_records: required - 1,
                cancel_token: None,
            },
        )
        .unwrap_err();

        assert_eq!(group_records, 10);
        assert_eq!(proof_support_records, 8);
        assert_eq!(
            error,
            BulkRuleError::Limit(AtLeastLimitExceeded::RetainedWork(
                RetainedWorkLimitExceeded {
                    additional_records: required,
                }
            ))
        );
        assert_eq!(t.abox.raw_node_count(), before_nodes);
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);
        assert_eq!(t.distinctness_record_count(), 0);
    }

    #[test]
    fn cancelled_object_minimum_rolls_back_the_partial_witness_batch() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let before_nodes = t.abox.raw_node_count();
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        // Preparation and the first-witness poll pass. The second witness
        // observes cancellation after the first was fully asserted.
        let token = crate::CancellationToken::after_checks(6);

        let error = fire_at_least(
            &mut t,
            alice,
            128,
            r(0),
            &Concept::Named(cn(1)),
            q_proof,
            at_least_context(usize::MAX, Some(&token)),
        )
        .unwrap_err();

        assert_eq!(error, BulkRuleError::Cancelled);
        assert_eq!(t.abox.raw_node_count(), before_nodes);
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);
        assert_eq!(t.abox.successors(alice, r(0)).count(), 0);
        assert!(t.distinct_groups().is_empty());
        assert!(!t.had_atom_removal);
    }

    #[test]
    fn object_minimum_existing_successor_scan_is_bounded_and_retryable() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        for _ in 0..140 {
            let successor = t.abox.create_blockable_node();
            t.abox.add_edge(alice, r(0), successor);
            t.assert_ground(
                GroundAtom::Role {
                    r: r(0),
                    from: alice,
                    to: successor,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            );
            assert_concept(&mut t, successor, cn(1), Polarity::Pos);
        }
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let before_nodes = t.abox.raw_node_count();
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        let token = crate::CancellationToken::after_checks(2);

        assert_eq!(
            fire_at_least(
                &mut t,
                alice,
                1,
                r(0),
                &Concept::Named(cn(1)),
                q_proof,
                at_least_context(usize::MAX, Some(&token)),
            ),
            Err(BulkRuleError::Cancelled)
        );
        assert_eq!(t.abox.raw_node_count(), before_nodes);
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);

        assert!(
            fire_at_least(
                &mut t,
                alice,
                1,
                r(0),
                &Concept::Named(cn(1)),
                q_proof,
                at_least_context(usize::MAX, None),
            )
            .unwrap()
            .is_empty()
        );
    }

    #[test]
    fn cancelled_data_minimum_rolls_back_facts_proofs_literals_and_flags() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let property = sroiq_syntax::DataPropertyName::from_raw(0);
        let registry = sroiq_syntax::datatype::CheckerRegistry::new();
        let range =
            sroiq_syntax::datatype::DataRange::Datatype(sroiq_syntax::datatype::Datatype::String);
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        let before_literals = t.interner.literal_count();
        // Entry, batch-publication, and the first witness's pre/post picker
        // boundaries pass. The second witness observes cancellation after the
        // first value was fully asserted.
        let token = crate::CancellationToken::after_checks(4);

        let error = fire_data_at_least(
            &mut t,
            alice,
            128,
            property,
            &range,
            q_proof,
            DataAtLeastContext {
                registry: &registry,
                synth_axiom: aid(0),
                max_proof_nodes: usize::MAX,
                cancel_token: Some(&token),
            },
        )
        .unwrap_err();

        assert_eq!(error, BulkRuleError::Cancelled);
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);
        assert_eq!(t.interner.literal_count(), before_literals);
        assert_eq!(t.index.data_proof_count(), 0);
        assert!(!t.had_atom_removal);
        assert!(!t.had_datatype_choice);
        assert!(!t.had_incomplete_datatype_refutation);
    }

    #[test]
    fn cancelled_data_existential_publication_is_atomic_and_retryable() {
        use sroiq_syntax::datatype::{DataRange, Literal};

        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let property = sroiq_syntax::DataPropertyName::from_raw(0);
        let registry = sroiq_syntax::datatype::CheckerRegistry::new();
        let range = DataRange::one_of([Literal::int_literal("7")]);
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        let before_literals = t.interner.literal_count();
        let token = crate::CancellationToken::after_checks(1);

        assert_eq!(
            fire_data_exists(
                &mut t,
                alice,
                property,
                &range,
                q_proof,
                &registry,
                aid(0),
                Some(&token),
            ),
            Err(crate::cancel::Cancelled)
        );
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);
        assert_eq!(t.interner.literal_count(), before_literals);
        assert_eq!(t.index.data_proof_count(), 0);

        assert!(
            fire_data_exists(
                &mut t,
                alice,
                property,
                &range,
                q_proof,
                &registry,
                aid(0),
                None,
            )
            .unwrap()
        );
        assert_eq!(t.index.data_proof_count(), 1);
    }

    #[test]
    fn data_existential_reuse_scan_is_bounded_and_retryable() {
        use sroiq_syntax::datatype::{DataRange, Literal};

        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let property = sroiq_syntax::DataPropertyName::from_raw(0);
        for raw in 0..300 {
            let value = t
                .interner
                .intern_literal(Literal::int_literal(raw.to_string()));
            t.assert_ground(
                GroundAtom::DataProperty {
                    p: property,
                    from: alice,
                    to: value,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            );
        }
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let registry = sroiq_syntax::datatype::CheckerRegistry::new();
        let range = DataRange::one_of([Literal::int_literal("999")]);
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        let before_literals = t.interner.literal_count();
        let token = crate::CancellationToken::after_checks(1);

        assert_eq!(
            fire_data_exists(
                &mut t,
                alice,
                property,
                &range,
                q_proof,
                &registry,
                aid(0),
                Some(&token),
            ),
            Err(crate::cancel::Cancelled)
        );
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);
        assert_eq!(t.interner.literal_count(), before_literals);

        assert!(
            fire_data_exists(
                &mut t,
                alice,
                property,
                &range,
                q_proof,
                &registry,
                aid(0),
                None,
            )
            .unwrap()
        );
        assert_eq!(t.index.data_proof_count(), 301);
    }

    #[test]
    fn data_minimum_dedup_scan_is_bounded_and_retryable() {
        use sroiq_syntax::datatype::{DataRange, Datatype, Literal};

        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let property = sroiq_syntax::DataPropertyName::from_raw(0);
        for raw in 0..140 {
            let value = t
                .interner
                .intern_literal(Literal::int_literal(raw.to_string()));
            t.assert_ground(
                GroundAtom::DataProperty {
                    p: property,
                    from: alice,
                    to: value,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            );
        }
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let registry = sroiq_syntax::datatype::CheckerRegistry::new();
        let range = DataRange::Datatype(Datatype::RdfsLiteral);
        let before_trail = t.mark();
        let before_proofs = t.proof.len();
        let before_literals = t.interner.literal_count();
        let token = crate::CancellationToken::after_checks(1);

        assert_eq!(
            fire_data_at_least(
                &mut t,
                alice,
                1,
                property,
                &range,
                q_proof,
                DataAtLeastContext {
                    registry: &registry,
                    synth_axiom: aid(0),
                    max_proof_nodes: usize::MAX,
                    cancel_token: Some(&token),
                },
            ),
            Err(BulkRuleError::Cancelled)
        );
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.proof.len(), before_proofs);
        assert_eq!(t.interner.literal_count(), before_literals);

        assert_eq!(
            fire_data_at_least(
                &mut t,
                alice,
                1,
                property,
                &range,
                q_proof,
                DataAtLeastContext {
                    registry: &registry,
                    synth_axiom: aid(0),
                    max_proof_nodes: usize::MAX,
                    cancel_token: None,
                },
            )
            .unwrap(),
            0
        );
    }

    #[test]
    fn at_least_distinctness_storage_is_linear_and_backtrackable() {
        const WITNESSES: u32 = 128;

        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let mark = t.mark();
        let fresh = fire_at_least(
            &mut t,
            alice,
            WITNESSES,
            r(0),
            &Concept::Named(cn(1)),
            q_proof,
            at_least_context(usize::MAX, None),
        )
        .unwrap();

        assert_eq!(fresh.len(), WITNESSES as usize);
        assert!(t.distinct_pairs.is_empty());
        assert_eq!(t.distinct_groups().len(), 1);
        assert_eq!(t.distinct_groups()[0].members().len(), WITNESSES as usize);
        assert_eq!(t.distinct_groups()[0].introduced_from(), 0);
        assert_eq!(
            t.distinctness_record_count(),
            Tableau::distinct_group_record_count(WITNESSES as usize, 0)
        );
        assert_eq!(
            t.trail
                .entries()
                .iter()
                .filter(|entry| matches!(entry, crate::trail::TrailEntry::DistinctGroupAdded))
                .count(),
            1
        );
        assert!(t.distinct_violation(fresh[0], fresh[127]).is_some());

        t.backjump_to(mark);
        assert!(t.distinct_groups().is_empty());
        assert_eq!(t.distinctness_record_count(), 0);
        assert!(t.distinct_violation(fresh[0], fresh[127]).is_none());
        assert_eq!(t.abox.successors(alice, r(0)).count(), 0);
    }

    #[test]
    fn at_least_reuses_existing_successors() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let bob = t.abox.create_blockable_node();
        let carol = t.abox.create_blockable_node();
        // alice already has bob and carol as R-successors with A label.
        for s in [bob, carol] {
            t.abox.add_edge(alice, r(0), s);
            t.assert_ground(
                GroundAtom::Role {
                    r: r(0),
                    from: alice,
                    to: s,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            );
            assert_concept(&mut t, s, cn(1), Polarity::Pos);
        }
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        // Node IDs alone do not establish distinctness.
        t.add_distinct_pair(bob, carol, DependencySet::singleton(11), q_proof);
        // ≥3 R.A with two proved distinct neighbours needs one more.
        let fresh = fire_at_least(
            &mut t,
            alice,
            3,
            r(0),
            &Concept::Named(cn(1)),
            q_proof,
            at_least_context(usize::MAX, None),
        )
        .unwrap();
        assert_eq!(fresh.len(), 1);
        let (fresh_bob_deps, _) = t.distinct_violation(fresh[0], bob).unwrap();
        assert!(fresh_bob_deps.contains(11));
        assert!(t.distinct_violation(fresh[0], carol).is_some());
        // alice has 3 successors total.
        assert_eq!(t.abox.successors(alice, r(0)).count(), 3);
    }

    // ----------------------------------------------------- ≤₀-rule tests

    #[test]
    fn at_most_zero_records_clash_for_every_offending_successor() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let bob = t.abox.create_blockable_node();
        let carol = t.abox.create_blockable_node();
        // alice has R-successors bob and carol, both with A.
        for s in [bob, carol] {
            t.abox.add_edge(alice, r(0), s);
            t.assert_ground(
                GroundAtom::Role {
                    r: r(0),
                    from: alice,
                    to: s,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            );
            assert_concept(&mut t, s, cn(1), Polarity::Pos);
        }
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let clashes = fire_at_most_zero(&mut t, alice, r(0), &Concept::Named(cn(1)), q_proof);
        assert_eq!(clashes, 2);
    }

    #[test]
    fn at_most_k_merges_excess_successors() {
        // ≤1 R.A on alice with two A-labeled R-successors bob and carol.
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let bob = t.create_blockable_node();
        let carol = t.create_blockable_node();
        for s in [bob, carol] {
            t.add_edge(alice, r(0), s);
            t.assert_ground(
                GroundAtom::Role {
                    r: r(0),
                    from: alice,
                    to: s,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            );
            assert_concept(&mut t, s, cn(1), Polarity::Pos);
        }
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let result = fire_at_most(&mut t, alice, 1, r(0), &Concept::Named(cn(1)), q_proof);
        let (absorbed, surviving) = result.expect("merge happened");
        // Lowest-NodeId absorbed-into-other: smaller wins.
        assert_eq!(t.abox.canonical(absorbed), surviving);
        // alice now has only one canonical R-successor.
        let canonical_succs: std::collections::BTreeSet<NodeId> = t
            .abox
            .successors(alice, r(0))
            .map(|s| t.abox.canonical(s))
            .collect();
        assert_eq!(canonical_succs.len(), 1);
    }

    #[test]
    fn at_most_k_no_op_when_within_bound() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let bob = t.create_blockable_node();
        t.add_edge(alice, r(0), bob);
        t.assert_ground(
            GroundAtom::Role {
                r: r(0),
                from: alice,
                to: bob,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        assert_concept(&mut t, bob, cn(1), Polarity::Pos);
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        // ≤2 R.A with only one A-successor — no merge.
        let result = fire_at_most(&mut t, alice, 2, r(0), &Concept::Named(cn(1)), q_proof);
        assert!(result.is_none());
    }

    #[test]
    fn at_most_zero_no_clash_when_successors_lack_target() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let bob = t.abox.create_blockable_node();
        // alice has R-successor bob, but bob is NOT in A.
        t.abox.add_edge(alice, r(0), bob);
        t.assert_ground(
            GroundAtom::Role {
                r: r(0),
                from: alice,
                to: bob,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let clashes = fire_at_most_zero(&mut t, alice, r(0), &Concept::Named(cn(1)), q_proof);
        assert_eq!(clashes, 0);
    }

    // ----------------------------------------------------- ∀-rule tests

    #[test]
    fn universal_propagates_label_to_direct_successors() {
        use sroiq_syntax::{Axiom, Ontology, SubRoleExpression};

        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let bob = t.abox.create_blockable_node();
        let carol = t.abox.create_blockable_node();
        t.abox.add_edge(alice, r(0), bob);
        t.abox.add_edge(alice, r(0), carol);
        t.assert_ground(
            GroundAtom::Role {
                r: r(0),
                from: alice,
                to: bob,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        t.assert_ground(
            GroundAtom::Role {
                r: r(0),
                from: alice,
                to: carol,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );

        // Build an RBox with the trivial NFA for r(0).
        let mut o = Ontology::new();
        let role_id = o.interner_mut().intern_role("r0");
        // Self-inclusion mentions the role so its NFA exists.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(role_id)),
            Role::Atomic(role_id),
        ));
        let rbox = sroiq_rbox::compile_rbox(&o).unwrap();

        let q_proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        // ∀R.A on alice — bob and carol should both pick up A.
        let asserted = fire_universal(
            &mut t,
            &rbox,
            alice,
            Role::Atomic(role_id),
            &Concept::Named(cn(1)),
            q_proof,
        );
        assert_eq!(asserted, 2);
        assert!(t.index.contains_concept(bob, cn(1), Polarity::Pos));
        assert!(t.index.contains_concept(carol, cn(1), Polarity::Pos));
    }

    // ----------------------------------------------------- NI-rule tests

    #[test]
    fn ni_rule_mints_fresh_nominals_once_and_reuses() {
        let mut t = Tableau::new();
        let o_name = IndividualName::from_raw(0);
        let o_node = t.create_or_lookup_nominal(o_name);
        let blockable = t.create_blockable_node();
        t.add_edge(o_node, r(0), blockable);
        t.assert_ground(
            GroundAtom::Role {
                r: r(0),
                from: o_node,
                to: blockable,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        assert_concept(&mut t, blockable, cn(1), Polarity::Pos);
        let q_proof = assert_concept(&mut t, o_node, cn(0), Polarity::Pos);

        let fresh1 = fire_ni_rule(
            &mut t,
            o_node,
            o_name,
            r(0),
            2,
            &Concept::Named(cn(1)),
            1000,
            q_proof,
            usize::MAX,
        )
        .unwrap();
        assert_eq!(fresh1.len(), 2);
        assert_eq!(t.ni_state.pool_count(), 1);

        // Second firing reuses the same fresh nominals.
        let blockable2 = t.create_blockable_node();
        t.add_edge(o_node, r(0), blockable2);
        t.assert_ground(
            GroundAtom::Role {
                r: r(0),
                from: o_node,
                to: blockable2,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(1) },
        );
        assert_concept(&mut t, blockable2, cn(1), Polarity::Pos);
        let fresh2 = fire_ni_rule(
            &mut t,
            o_node,
            o_name,
            r(0),
            2,
            &Concept::Named(cn(1)),
            1000,
            q_proof,
            usize::MAX,
        )
        .unwrap();
        assert_eq!(fresh1, fresh2, "introduced nominals must persist");
    }

    #[test]
    fn ni_rule_no_op_when_no_blockable_candidates() {
        let mut t = Tableau::new();
        let o_name = IndividualName::from_raw(0);
        let o_node = t.create_or_lookup_nominal(o_name);
        let q_proof = assert_concept(&mut t, o_node, cn(0), Polarity::Pos);
        let fresh = fire_ni_rule(
            &mut t,
            o_node,
            o_name,
            r(0),
            2,
            &Concept::Named(cn(1)),
            1000,
            q_proof,
            usize::MAX,
        )
        .unwrap();
        assert!(fresh.is_empty());
        assert_eq!(t.ni_state.pool_count(), 0);
    }

    #[test]
    fn ni_rule_rejects_bulk_pool_before_names_or_nodes_are_allocated() {
        let mut t = Tableau::new();
        let o_name = IndividualName::from_raw(0);
        let o_node = t.create_or_lookup_nominal(o_name);
        let blockable = t.create_blockable_node();
        t.add_edge(o_node, r(0), blockable);
        t.assert_ground(
            GroundAtom::Role {
                r: r(0),
                from: o_node,
                to: blockable,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        assert_concept(&mut t, blockable, cn(1), Polarity::Pos);
        let q_proof = assert_concept(&mut t, o_node, cn(0), Polarity::Pos);
        let before_nodes = t.abox.raw_node_count();
        let before_trail = t.mark();

        let error = fire_ni_rule(
            &mut t,
            o_node,
            o_name,
            r(0),
            u32::MAX,
            &Concept::Named(cn(1)),
            1_000,
            q_proof,
            before_nodes + 8,
        )
        .unwrap_err();

        assert_eq!(
            error,
            NiRuleError::NodeLimitExceeded(NodeLimitExceeded {
                projected_count: before_nodes + u32::MAX as usize
            })
        );
        assert_eq!(t.abox.raw_node_count(), before_nodes);
        assert_eq!(t.mark(), before_trail);
        assert_eq!(t.ni_state.pool_count(), 0);
        assert_eq!(t.ni_state.name_count(), 0);
    }

    // ----------------------------------------- role-characteristics tests

    #[test]
    fn irreflexive_self_loop_records_clash() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let edge_proof = t
            .assert_ground(
                GroundAtom::Role {
                    r: r(0),
                    from: alice,
                    to: alice,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        enforce_irreflexive(&mut t, r(0), alice, alice, edge_proof);
        assert!(t.is_inconsistent());
    }

    #[test]
    fn irreflexive_distinct_endpoints_no_clash() {
        let mut t = Tableau::new();
        let a = t.create_blockable_node();
        let b = t.create_blockable_node();
        let proof = t
            .assert_ground(
                GroundAtom::Role {
                    r: r(0),
                    from: a,
                    to: b,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        enforce_irreflexive(&mut t, r(0), a, b, proof);
        assert!(!t.is_inconsistent());
    }

    #[test]
    fn asymmetric_records_clash_on_reverse_edge() {
        let mut t = Tableau::new();
        let a = t.create_blockable_node();
        let b = t.create_blockable_node();
        let _p_ab = t
            .assert_ground(
                GroundAtom::Role {
                    r: r(0),
                    from: a,
                    to: b,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        let p_ba = t
            .assert_ground(
                GroundAtom::Role {
                    r: r(0),
                    from: b,
                    to: a,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(1) },
            )
            .proof_id()
            .unwrap();
        enforce_asymmetric(&mut t, r(0), b, a, p_ba);
        assert!(t.is_inconsistent());
    }

    #[test]
    fn reflexive_introduces_self_loop() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let proof = assert_concept(&mut t, alice, cn(0), Polarity::Pos);
        let outcome = enforce_reflexive(&mut t, r(0), alice, proof);
        assert!(outcome.is_some());
        let succs: Vec<_> = t.abox.successors(alice, r(0)).collect();
        assert_eq!(succs, vec![alice]);
        assert!(t.index.contains_edge(alice, alice, r(0)));
    }

    // -------------------------------------------- universal-role tests

    #[test]
    fn universal_role_successors_returns_all_canonical_nodes() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let bob = t.create_blockable_node();
        let carol = t.create_blockable_node();
        let succs: std::collections::BTreeSet<u64> = t
            .abox
            .successors(alice, Role::Top)
            .map(|n| n.data().as_ffi())
            .collect();
        let expected: std::collections::BTreeSet<u64> = [alice, bob, carol]
            .into_iter()
            .map(|n| n.data().as_ffi())
            .collect();
        assert_eq!(succs, expected);
    }

    #[test]
    fn universal_role_skips_forwarded_nodes() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let bob = t.create_blockable_node();
        t.merge(bob, alice);
        let succs: Vec<NodeId> = t.abox.successors(alice, Role::Top).collect();
        // Only alice (the survivor) should appear.
        assert_eq!(succs, vec![alice]);
    }
}
