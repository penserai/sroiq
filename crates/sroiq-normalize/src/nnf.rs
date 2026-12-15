//! Negation Normal Form.
//!
//! Pushes negations inward through the SROIQ concept algebra so that, in the
//! result, [`Concept::Not`] only ever wraps an atomic literal:
//! [`Concept::Named`], [`Concept::Nominal`], or [`Concept::HasSelf`].
//!
//! # Rewrite rules
//!
//! ```text
//! ¬⊤            ⇒ ⊥
//! ¬⊥            ⇒ ⊤
//! ¬¬C           ⇒ C
//! ¬(C ⊓ D)      ⇒ ¬C ⊔ ¬D            (De Morgan)
//! ¬(C ⊔ D)      ⇒ ¬C ⊓ ¬D
//! ¬∃R.C         ⇒ ∀R.¬C
//! ¬∀R.C         ⇒ ∃R.¬C
//! ¬(≤n R.C)     ⇒ ≥(n+1) R.C
//! ¬(≥0 R.C)     ⇒ ⊥
//! ¬(≥n R.C)     ⇒ ≤(n-1) R.C        (n ≥ 1)
//! ¬{a}          ⇒ ¬{a}                 (primitive — kept as Not(Nominal))
//! ¬∃R.Self      ⇒ ¬∃R.Self             (primitive — kept as Not(HasSelf))
//! ¬A            ⇒ ¬A                   (primitive — atomic concept)
//! ```
//!
//! Negative nominals and `¬∃R.Self` stay as `Not(_)` rather than becoming
//! distinct concept variants — they are the explicit "primitive negations"
//! of PLAN §3, and `[Concept::is_nnf]` recognises this shape.

use sroiq_syntax::{Axiom, Concept};

/// A semantic representation limit, never an ontology refutation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NnfError {
    /// The exact negative maximum dual does not fit the legacy u32 AST.
    CardinalityOverflow { required: u64, data: bool },
}

/// Borrowed preflight for absorbed concept positions that bypass rewriting.
/// Cardinality fillers keep their own sign; negating the restriction changes
/// its comparison, not the filler's membership predicate.
pub fn check_nnf(c: &Concept) -> Result<(), NnfError> {
    let mut pending = vec![(c, false)];
    while let Some((c, negated)) = pending.pop() {
        match c {
            Concept::Not(c) => pending.push((c, !negated)),
            Concept::And(cs) | Concept::Or(cs) => pending.extend(cs.iter().map(|c| (c, negated))),
            Concept::Exists(_, c) | Concept::Forall(_, c) => pending.push((c, negated)),
            Concept::AtLeast(0, ..) if negated => (),
            Concept::AtMost(u32::MAX, ..) if negated => {
                return Err(NnfError::CardinalityOverflow {
                    required: 4_294_967_296,
                    data: false,
                });
            }
            Concept::AtLeast(_, _, c) | Concept::AtMost(_, _, c) => pending.push((c, false)),
            Concept::DataMaxCardinality(u32::MAX, ..) if negated => {
                return Err(NnfError::CardinalityOverflow {
                    required: 4_294_967_296,
                    data: true,
                });
            }
            _ => (),
        }
    }
    Ok(())
}

/// Convert `c` into NNF.
pub fn nnf(c: Concept) -> Result<Concept, NnfError> {
    Ok(match c {
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_) => c,

        Concept::Not(inner) => return nnf_neg(*inner),

        Concept::And(parts) => Concept::And(parts.into_iter().map(nnf).collect::<Result<_, _>>()?),
        Concept::Or(parts) => Concept::Or(parts.into_iter().map(nnf).collect::<Result<_, _>>()?),

        Concept::Exists(r, inner) => Concept::Exists(r, Box::new(nnf(*inner)?)),
        Concept::Forall(r, inner) => Concept::Forall(r, Box::new(nnf(*inner)?)),

        Concept::AtLeast(n, r, inner) => Concept::AtLeast(n, r, Box::new(nnf(*inner)?)),
        Concept::AtMost(n, r, inner) => Concept::AtMost(n, r, Box::new(nnf(*inner)?)),

        // Data restrictions: recurse to simplify the DataRange, but there
        // is no concept-level NNF to perform (negation is internal to
        // DataRange).
        Concept::DataSomeValuesFrom(p, dr) => Concept::DataSomeValuesFrom(p, nnf_datarange(dr)),
        Concept::DataAllValuesFrom(p, dr) => Concept::DataAllValuesFrom(p, nnf_datarange(dr)),
        Concept::DataHasValue(..) => c,
        Concept::DataMinCardinality(n, p, dr) => {
            Concept::DataMinCardinality(n, p, nnf_datarange(dr))
        }
        Concept::DataMaxCardinality(n, p, dr) => {
            Concept::DataMaxCardinality(n, p, nnf_datarange(dr))
        }
    })
}

/// Convert `¬c` into NNF without re-wrapping in [`Concept::Not`].
fn nnf_neg(c: Concept) -> Result<Concept, NnfError> {
    Ok(match c {
        Concept::Top => Concept::Bottom,
        Concept::Bottom => Concept::Top,

        // Primitive negations: keep as Not(<atomic>).
        Concept::Named(_) | Concept::Nominal(_) | Concept::HasSelf(_) => Concept::Not(Box::new(c)),

        // Double negation eliminates and recurses to NNF on the inner term.
        Concept::Not(inner) => return nnf(*inner),

        // De Morgan.
        Concept::And(parts) => {
            Concept::Or(parts.into_iter().map(nnf_neg).collect::<Result<_, _>>()?)
        }
        Concept::Or(parts) => {
            Concept::And(parts.into_iter().map(nnf_neg).collect::<Result<_, _>>()?)
        }

        Concept::Exists(r, inner) => Concept::Forall(r, Box::new(nnf_neg(*inner)?)),
        Concept::Forall(r, inner) => Concept::Exists(r, Box::new(nnf_neg(*inner)?)),

        // ¬(≥n R.C):  n=0 → ⊥;  n≥1 → ≤(n-1) R.C
        Concept::AtLeast(n, r, inner) => {
            if n == 0 {
                Concept::Bottom
            } else {
                Concept::AtMost(n - 1, r, Box::new(nnf(*inner)?))
            }
        }
        // ¬(≤n R.C) → ≥(n+1) R.C
        Concept::AtMost(n, r, inner) => {
            let exact = u64::from(n) + 1;
            let n_plus_one = u32::try_from(exact).map_err(|_| NnfError::CardinalityOverflow {
                required: exact,
                data: false,
            })?;
            Concept::AtLeast(n_plus_one, r, Box::new(nnf(*inner)?))
        }

        // Data restrictions: ¬(some P.D) ≡ (all P.¬D), etc.
        Concept::DataSomeValuesFrom(p, dr) => Concept::DataAllValuesFrom(p, nnf_datarange_neg(dr)),
        Concept::DataAllValuesFrom(p, dr) => Concept::DataSomeValuesFrom(p, nnf_datarange_neg(dr)),
        Concept::DataHasValue(p, v) => {
            // property hasValue literal negated is all P.complement(OneOf([v]))
            Concept::DataAllValuesFrom(
                p,
                nnf_datarange_neg(sroiq_syntax::datatype::DataRange::one_of([v])),
            )
        }
        Concept::DataMinCardinality(n, p, dr) => {
            if n == 0 {
                Concept::Bottom
            } else {
                Concept::DataMaxCardinality(n - 1, p, nnf_datarange(dr))
            }
        }
        Concept::DataMaxCardinality(n, p, dr) => {
            let exact = u64::from(n) + 1;
            let n_plus_one = u32::try_from(exact).map_err(|_| NnfError::CardinalityOverflow {
                required: exact,
                data: true,
            })?;
            Concept::DataMinCardinality(n_plus_one, p, nnf_datarange(dr))
        }
    })
}

fn nnf_datarange(dr: sroiq_syntax::datatype::DataRange) -> sroiq_syntax::datatype::DataRange {
    use sroiq_syntax::datatype::DataRange;
    match dr {
        DataRange::Datatype(_) | DataRange::Restriction { .. } | DataRange::OneOf(_) => dr,
        DataRange::Complement(inner) => nnf_datarange_neg(*inner),
        DataRange::Intersection(parts) => {
            DataRange::Intersection(parts.into_iter().map(nnf_datarange).collect())
        }
        DataRange::Union(parts) => DataRange::Union(parts.into_iter().map(nnf_datarange).collect()),
    }
}

fn nnf_datarange_neg(dr: sroiq_syntax::datatype::DataRange) -> sroiq_syntax::datatype::DataRange {
    use sroiq_syntax::datatype::DataRange;
    match dr {
        DataRange::Complement(inner) => nnf_datarange(*inner),
        DataRange::Intersection(parts) => {
            DataRange::Union(parts.into_iter().map(nnf_datarange_neg).collect())
        }
        DataRange::Union(parts) => {
            DataRange::Intersection(parts.into_iter().map(nnf_datarange_neg).collect())
        }
        other => DataRange::Complement(Box::new(nnf_datarange(other))),
    }
}

/// Constant-fold and flatten boolean structure of an NNF concept.
///
/// Performs the absorption identities that NNF leaves alone:
///
/// ```text
/// And(...,⊤,...)   ⇒ And(...,...)         drop ⊤
/// And(...,⊥,...)   ⇒ ⊥                    short-circuit
/// And(<single>)    ⇒ <single>             unwrap unary
/// And()            ⇒ ⊤                    empty conjunction is true
/// And(And(a,b),c)  ⇒ And(a,b,c)           flatten nesting
/// Or(...,⊥,...)    ⇒ Or(...,...)          drop ⊥
/// Or(...,⊤,...)    ⇒ ⊤                    short-circuit
/// Or(<single>)     ⇒ <single>             unwrap unary
/// Or()             ⇒ ⊥                    empty disjunction is false
/// Or(Or(a,b),c)    ⇒ Or(a,b,c)            flatten nesting
/// ```
///
/// Idempotent. Designed to run after [`nnf`] so that nested boolean
/// expressions arrived at via `¬C ⊔ D` etc. don't trigger spurious
/// fresh-name introductions in the structural transformer.
pub fn simplify(c: Concept) -> Concept {
    match c {
        Concept::And(parts) => {
            let mut flat: Vec<Concept> = Vec::with_capacity(parts.len());
            for p in parts {
                match simplify(p) {
                    Concept::Top => continue,
                    Concept::Bottom => return Concept::Bottom,
                    Concept::And(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            match flat.len() {
                0 => Concept::Top,
                1 => flat.into_iter().next().unwrap(),
                _ => Concept::And(flat),
            }
        }
        Concept::Or(parts) => {
            let mut flat: Vec<Concept> = Vec::with_capacity(parts.len());
            for p in parts {
                match simplify(p) {
                    Concept::Bottom => continue,
                    Concept::Top => return Concept::Top,
                    Concept::Or(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            match flat.len() {
                0 => Concept::Bottom,
                1 => flat.into_iter().next().unwrap(),
                _ => Concept::Or(flat),
            }
        }
        Concept::Not(inner) => Concept::Not(Box::new(simplify(*inner))),
        Concept::Exists(r, inner) => Concept::Exists(r, Box::new(simplify(*inner))),
        Concept::Forall(r, inner) => Concept::Forall(r, Box::new(simplify(*inner))),
        Concept::AtLeast(n, r, inner) => Concept::AtLeast(n, r, Box::new(simplify(*inner))),
        Concept::AtMost(n, r, inner) => Concept::AtMost(n, r, Box::new(simplify(*inner))),
        Concept::DataSomeValuesFrom(p, dr) => {
            Concept::DataSomeValuesFrom(p, simplify_datarange(dr))
        }
        Concept::DataAllValuesFrom(p, dr) => Concept::DataAllValuesFrom(p, simplify_datarange(dr)),
        Concept::DataMinCardinality(n, p, dr) => {
            Concept::DataMinCardinality(n, p, simplify_datarange(dr))
        }
        Concept::DataMaxCardinality(n, p, dr) => {
            Concept::DataMaxCardinality(n, p, simplify_datarange(dr))
        }
        atom => atom,
    }
}

fn simplify_datarange(dr: sroiq_syntax::datatype::DataRange) -> sroiq_syntax::datatype::DataRange {
    use sroiq_syntax::datatype::DataRange;
    match dr {
        DataRange::Intersection(parts) => {
            let mut flat: Vec<DataRange> = Vec::with_capacity(parts.len());
            for p in parts {
                match simplify_datarange(p) {
                    DataRange::Intersection(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            match flat.len() {
                1 => flat.into_iter().next().unwrap(),
                _ => DataRange::Intersection(flat),
            }
        }
        DataRange::Union(parts) => {
            let mut flat: Vec<DataRange> = Vec::with_capacity(parts.len());
            for p in parts {
                match simplify_datarange(p) {
                    DataRange::Union(inner) => flat.extend(inner),
                    other => flat.push(other),
                }
            }
            match flat.len() {
                1 => flat.into_iter().next().unwrap(),
                _ => DataRange::Union(flat),
            }
        }
        DataRange::Complement(inner) => DataRange::Complement(Box::new(simplify_datarange(*inner))),
        atom => atom,
    }
}

/// Apply NNF to all concept positions inside an axiom.
pub fn nnf_axiom(axiom: Axiom) -> Result<Axiom, NnfError> {
    Ok(match axiom {
        Axiom::SubClassOf(lhs, rhs) => Axiom::SubClassOf(nnf(lhs)?, nnf(rhs)?),
        Axiom::EquivalentClasses(parts) => {
            Axiom::EquivalentClasses(parts.into_iter().map(nnf).collect::<Result<_, _>>()?)
        }
        Axiom::DisjointClasses(parts) => {
            Axiom::DisjointClasses(parts.into_iter().map(nnf).collect::<Result<_, _>>()?)
        }
        Axiom::ObjectPropertyDomain(r, c) => Axiom::ObjectPropertyDomain(r, nnf(c)?),
        Axiom::ObjectPropertyRange(r, c) => Axiom::ObjectPropertyRange(r, nnf(c)?),
        Axiom::ClassAssertion(c, ind) => Axiom::ClassAssertion(nnf(c)?, ind),

        // Data property axioms: most only contain DataRange (no concepts),
        // but DataPropertyDomain contains a Concept. Recurse.
        Axiom::DataPropertyDomain(p, c) => Axiom::DataPropertyDomain(p, nnf(c)?),
        Axiom::DataPropertyRange(p, dr) => Axiom::DataPropertyRange(p, nnf_datarange(dr)),
        Axiom::DatatypeDefinition(d, dr) => Axiom::DatatypeDefinition(d, nnf_datarange(dr)),

        // Axioms with no concept/datarange payload pass through unchanged.
        other => other,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn nnf(c: Concept) -> Concept {
        super::nnf(c).unwrap()
    }
    fn nnf_axiom(a: Axiom) -> Axiom {
        super::nnf_axiom(a).unwrap()
    }

    #[test]
    fn borrowed_preflight_keeps_filler_signs_and_vacuous_count_duals_exact() {
        let too_wide = Concept::not(Concept::at_most(u32::MAX, r(0), Concept::Top));
        let positive_count = Concept::at_most(1, r(0), too_wide.clone());
        assert!(check_nnf(&positive_count).is_err());
        assert!(super::nnf(positive_count).is_err());
        let impossible = Concept::not(Concept::at_least(0, r(0), too_wide));
        assert_eq!(check_nnf(&impossible), Ok(()));
        assert_eq!(super::nnf(impossible), Ok(Concept::Bottom));
    }

    #[test]
    fn symbolic_maximum_duals_never_saturate_object_or_data_counts() {
        use sroiq_syntax::{DataPropertyName, DataRange, Datatype};
        for data in [false, true] {
            for n in [0, 1, 2, u32::MAX - 1, u32::MAX] {
                let maximum = if data {
                    Concept::data_at_most(
                        n,
                        DataPropertyName::from_raw(0),
                        DataRange::Datatype(Datatype::Integer),
                    )
                } else {
                    Concept::at_most(n, r(0), Concept::Top)
                };
                let result = super::nnf(Concept::not(maximum));
                if n == u32::MAX {
                    assert_eq!(
                        result,
                        Err(NnfError::CardinalityOverflow {
                            required: 4_294_967_296,
                            data
                        })
                    );
                    continue;
                }
                let bound = match result.unwrap() {
                    Concept::AtLeast(bound, ..) | Concept::DataMinCardinality(bound, ..) => {
                        u64::from(bound)
                    }
                    _ => panic!("wrong cardinality dual"),
                };
                for count in [
                    0,
                    1,
                    2,
                    u64::from(u32::MAX) - 1,
                    u64::from(u32::MAX),
                    u64::from(u32::MAX) + 1,
                ] {
                    assert_eq!(count > u64::from(n), count >= bound);
                }
            }
        }
    }
    use sroiq_syntax::{ConceptName, IndividualName, Role, RoleName};

    fn cn(id: u32) -> ConceptName {
        ConceptName::from_raw(id)
    }
    fn rn(id: u32) -> RoleName {
        RoleName::from_raw(id)
    }
    fn ind(id: u32) -> IndividualName {
        IndividualName::from_raw(id)
    }
    fn r(id: u32) -> Role {
        Role::Atomic(rn(id))
    }
    fn a(id: u32) -> Concept {
        Concept::named(cn(id))
    }

    #[test]
    fn nnf_is_identity_on_atoms() {
        for c in [
            Concept::Top,
            Concept::Bottom,
            a(0),
            Concept::nominal(ind(0)),
            Concept::has_self(r(0)),
        ] {
            assert_eq!(nnf(c.clone()), c);
        }
    }

    #[test]
    fn double_negation_eliminates() {
        let c = Concept::not(Concept::not(a(0)));
        assert_eq!(nnf(c), a(0));
    }

    #[test]
    fn neg_top_becomes_bottom_and_vice_versa() {
        assert_eq!(nnf(Concept::not(Concept::Top)), Concept::Bottom);
        assert_eq!(nnf(Concept::not(Concept::Bottom)), Concept::Top);
    }

    #[test]
    fn de_morgan_swaps_and_or() {
        // ¬(A ⊓ B) → ¬A ⊔ ¬B
        let input = Concept::not(Concept::and([a(0), a(1)]));
        let expected = Concept::or([Concept::not(a(0)), Concept::not(a(1))]);
        assert_eq!(nnf(input), expected);

        // ¬(A ⊔ B) → ¬A ⊓ ¬B
        let input = Concept::not(Concept::or([a(0), a(1)]));
        let expected = Concept::and([Concept::not(a(0)), Concept::not(a(1))]);
        assert_eq!(nnf(input), expected);
    }

    #[test]
    fn neg_exists_becomes_forall_with_negated_inner() {
        // ¬∃R.A → ∀R.¬A
        let input = Concept::not(Concept::exists(r(0), a(0)));
        let expected = Concept::forall(r(0), Concept::not(a(0)));
        assert_eq!(nnf(input), expected);
    }

    #[test]
    fn neg_forall_becomes_exists_with_negated_inner() {
        let input = Concept::not(Concept::forall(r(0), a(0)));
        let expected = Concept::exists(r(0), Concept::not(a(0)));
        assert_eq!(nnf(input), expected);
    }

    #[test]
    fn neg_at_least_zero_is_bottom() {
        let input = Concept::not(Concept::at_least(0, r(0), a(0)));
        assert_eq!(nnf(input), Concept::Bottom);
    }

    #[test]
    fn neg_at_least_n_becomes_at_most_n_minus_one() {
        let input = Concept::not(Concept::at_least(3, r(0), a(0)));
        let expected = Concept::at_most(2, r(0), a(0));
        assert_eq!(nnf(input), expected);
    }

    #[test]
    fn neg_at_most_becomes_at_least_n_plus_one() {
        let input = Concept::not(Concept::at_most(3, r(0), a(0)));
        let expected = Concept::at_least(4, r(0), a(0));
        assert_eq!(nnf(input), expected);
    }

    #[test]
    fn negative_nominal_stays_primitive() {
        let input = Concept::not(Concept::nominal(ind(0)));
        // Should not collapse — stays as Not(Nominal).
        let result = nnf(input.clone());
        assert_eq!(result, input);
        assert!(result.is_nnf());
    }

    #[test]
    fn negative_has_self_stays_primitive() {
        let input = Concept::not(Concept::has_self(r(0)));
        let result = nnf(input.clone());
        assert_eq!(result, input);
        assert!(result.is_nnf());
    }

    #[test]
    fn nnf_recurses_under_role_restrictions() {
        // ∃R.(¬¬A) → ∃R.A
        let input = Concept::exists(r(0), Concept::not(Concept::not(a(0))));
        let expected = Concept::exists(r(0), a(0));
        assert_eq!(nnf(input), expected);
    }

    #[test]
    fn nnf_is_idempotent() {
        // Construct a moderately deep tower and check `nnf(nnf(c)) == nnf(c)`.
        let c = Concept::not(Concept::and([
            Concept::or([a(0), Concept::not(a(1))]),
            Concept::not(Concept::exists(r(0), Concept::and([a(2), a(3)]))),
            Concept::at_most(2, r(1), Concept::not(a(4))),
        ]));
        let once = nnf(c.clone());
        let twice = nnf(once.clone());
        assert_eq!(once, twice);
        assert!(once.is_nnf(), "once: {once:?}");
    }

    #[test]
    fn nnf_preserves_already_nnf_concepts() {
        let c = Concept::and([
            a(0),
            Concept::not(a(1)),
            Concept::exists(r(0), a(2)),
            Concept::forall(r(1), Concept::not(a(3))),
            Concept::at_least(2, r(2), a(4)),
            Concept::at_most(5, r(3), a(5)),
            Concept::has_self(r(4)),
            Concept::not(Concept::has_self(r(5))),
            Concept::nominal(ind(0)),
            Concept::not(Concept::nominal(ind(1))),
        ]);
        assert!(c.is_nnf());
        assert_eq!(nnf(c.clone()), c);
    }

    #[test]
    fn nnf_axiom_normalises_concept_positions() {
        let lhs = Concept::not(Concept::not(a(0)));
        let rhs = Concept::not(Concept::and([a(1), a(2)]));
        let axiom = Axiom::SubClassOf(lhs, rhs);
        let after = nnf_axiom(axiom);

        match after {
            Axiom::SubClassOf(l, r) => {
                assert_eq!(l, a(0));
                assert_eq!(r, Concept::or([Concept::not(a(1)), Concept::not(a(2))]));
            }
            other => panic!("unexpected axiom shape: {other:?}"),
        }
    }

    // ----------------------------------------------------------- simplify

    #[test]
    fn simplify_drops_top_from_and() {
        let input = Concept::and([Concept::Top, a(0), Concept::Top, a(1)]);
        let expected = Concept::and([a(0), a(1)]);
        assert_eq!(simplify(input), expected);
    }

    #[test]
    fn simplify_short_circuits_and_with_bottom() {
        let input = Concept::and([a(0), Concept::Bottom, a(1)]);
        assert_eq!(simplify(input), Concept::Bottom);
    }

    #[test]
    fn simplify_drops_bottom_from_or() {
        let input = Concept::or([Concept::Bottom, a(0), Concept::Bottom, a(1)]);
        let expected = Concept::or([a(0), a(1)]);
        assert_eq!(simplify(input), expected);
    }

    #[test]
    fn simplify_short_circuits_or_with_top() {
        let input = Concept::or([a(0), Concept::Top, a(1)]);
        assert_eq!(simplify(input), Concept::Top);
    }

    #[test]
    fn simplify_unwraps_unary_and_or() {
        // Unary And(<single>) → <single>
        let input = Concept::And(vec![a(0)]);
        assert_eq!(simplify(input), a(0));
        // Unary Or(<single>) → <single>
        let input = Concept::Or(vec![a(0)]);
        assert_eq!(simplify(input), a(0));
    }

    #[test]
    fn simplify_flattens_nested_and_or() {
        // And(And(A, B), C) → And(A, B, C)
        let input = Concept::and([Concept::and([a(0), a(1)]), a(2)]);
        let expected = Concept::and([a(0), a(1), a(2)]);
        assert_eq!(simplify(input), expected);

        // Or(Or(A, B), Or(C)) → Or(A, B, C)
        let input = Concept::or([Concept::or([a(0), a(1)]), Concept::Or(vec![a(2)])]);
        let expected = Concept::or([a(0), a(1), a(2)]);
        assert_eq!(simplify(input), expected);
    }

    #[test]
    fn simplify_empty_collapses_to_unit() {
        assert_eq!(simplify(Concept::And(vec![])), Concept::Top);
        assert_eq!(simplify(Concept::Or(vec![])), Concept::Bottom);
    }

    #[test]
    fn simplify_is_idempotent() {
        let input = Concept::or([
            Concept::and([Concept::Top, a(0)]),
            Concept::Bottom,
            Concept::and([a(1), Concept::and([a(2), Concept::Top])]),
        ]);
        let once = simplify(input);
        let twice = simplify(once.clone());
        assert_eq!(once, twice);
    }

    #[test]
    fn simplify_preserves_role_restriction_inner() {
        // Inner of a role restriction also gets simplified.
        let input = Concept::exists(r(0), Concept::and([a(0), Concept::Top]));
        let expected = Concept::exists(r(0), a(0));
        assert_eq!(simplify(input), expected);
    }

    #[test]
    fn nnf_axiom_passes_through_role_axioms() {
        let r0 = r(0);
        let axiom = Axiom::TransitiveObjectProperty(r0);
        match nnf_axiom(axiom.clone()) {
            Axiom::TransitiveObjectProperty(r) => assert_eq!(r, r0),
            _ => panic!("transitive axiom mutated"),
        }
    }
}
