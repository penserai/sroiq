//! Concept (class) expressions.
//!
//! Closely follows the SROIQ grammar (Horrocks/Kutz/Sattler, KR 2006). Pre-NNF
//! and post-NNF concepts share this single type — NNF is enforced by a
//! transformation, not by the type system.
//!
//! # Variants
//!
//! | Variant     | Math               | Notes                                      |
//! |-------------|--------------------|--------------------------------------------|
//! | `Top`       | `⊤`                | Always-true concept.                       |
//! | `Bottom`    | `⊥`                | Always-false concept.                      |
//! | `Named`     | `A`                | Atomic concept name.                       |
//! | `Nominal`   | `{a}`              | Singleton extension.                       |
//! | `Not`       | `¬C`               | Post-NNF: only over `Named`/`Nominal`/`HasSelf`. |
//! | `And`       | `C₁ ⊓ ... ⊓ Cₙ`   | n-ary, n ≥ 2.                              |
//! | `Or`        | `C₁ ⊔ ... ⊔ Cₙ`   | n-ary, n ≥ 2.                              |
//! | `Exists`    | `∃R.C`             |                                            |
//! | `Forall`    | `∀R.C`             |                                            |
//! | `AtLeast`   | `≥n R.C`           | Number restriction.                        |
//! | `AtMost`    | `≤n R.C`           | Number restriction.                        |
//! | `HasSelf`   | `∃R.Self`          | Self-restriction (simple roles only).      |
//!
//! # Sugar handled at construction
//!
//! - Exact cardinality `=n R.C`: build as `And([AtLeast(n,R,C), AtMost(n,R,C)])`.
//! - One-of `{a₁, ..., aₙ}`: build as `Or([Nominal(a₁), ..., Nominal(aₙ)])`.

use crate::datatype::{DataRange, Literal};
use crate::name::{ConceptName, DataPropertyName, IndividualName};
use crate::role::Role;
use std::ops::Not;

/// SROIQ concept expression.
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum Concept {
    Top,
    Bottom,
    Named(ConceptName),
    Nominal(IndividualName),
    Not(Box<Concept>),
    And(Vec<Concept>),
    Or(Vec<Concept>),
    Exists(Role, Box<Concept>),
    Forall(Role, Box<Concept>),
    AtLeast(u32, Role, Box<Concept>),
    AtMost(u32, Role, Box<Concept>),
    HasSelf(Role),

    // --- Datatypes (Phase 10 integration) ---------------------------------
    /// `∃property.range` — at least one literal value satisfying `range`.
    DataSomeValuesFrom(DataPropertyName, DataRange),
    /// `∀property.range` — every literal value satisfies `range`.
    DataAllValuesFrom(DataPropertyName, DataRange),
    /// `property hasValue literal` — the property carries `literal`.
    DataHasValue(DataPropertyName, Literal),
    /// `≥n property.range`.
    DataMinCardinality(u32, DataPropertyName, DataRange),
    /// `≤n property.range`.
    DataMaxCardinality(u32, DataPropertyName, DataRange),
}

impl Concept {
    // ---------------------------------------------------------------- ctors

    pub fn named(c: ConceptName) -> Self {
        Self::Named(c)
    }

    pub fn nominal(o: IndividualName) -> Self {
        Self::Nominal(o)
    }

    /// Logical negation `¬c`. Equivalent to `!c` via the [`Not`] impl.
    #[allow(clippy::should_implement_trait)]
    pub fn not(c: Concept) -> Self {
        Self::Not(Box::new(c))
    }

    pub fn and<I: IntoIterator<Item = Concept>>(it: I) -> Self {
        Self::And(it.into_iter().collect())
    }

    pub fn or<I: IntoIterator<Item = Concept>>(it: I) -> Self {
        Self::Or(it.into_iter().collect())
    }

    pub fn exists(r: Role, c: Concept) -> Self {
        Self::Exists(r, Box::new(c))
    }

    pub fn forall(r: Role, c: Concept) -> Self {
        Self::Forall(r, Box::new(c))
    }

    pub fn at_least(n: u32, r: Role, c: Concept) -> Self {
        Self::AtLeast(n, r, Box::new(c))
    }

    pub fn at_most(n: u32, r: Role, c: Concept) -> Self {
        Self::AtMost(n, r, Box::new(c))
    }

    // --- Data-side ctors (Phase 10 integration) ---------------------------

    pub fn data_exists(p: DataPropertyName, range: DataRange) -> Self {
        Self::DataSomeValuesFrom(p, range)
    }

    pub fn data_forall(p: DataPropertyName, range: DataRange) -> Self {
        Self::DataAllValuesFrom(p, range)
    }

    pub fn data_has_value(p: DataPropertyName, value: Literal) -> Self {
        Self::DataHasValue(p, value)
    }

    pub fn data_at_least(n: u32, p: DataPropertyName, range: DataRange) -> Self {
        Self::DataMinCardinality(n, p, range)
    }

    pub fn data_at_most(n: u32, p: DataPropertyName, range: DataRange) -> Self {
        Self::DataMaxCardinality(n, p, range)
    }

    /// Exact data cardinality `=n P.D`, expanded into `≥n P.D ⊓ ≤n P.D`.
    pub fn data_exactly(n: u32, p: DataPropertyName, range: DataRange) -> Self {
        Self::and([
            Self::data_at_least(n, p, range.clone()),
            Self::data_at_most(n, p, range),
        ])
    }

    /// Exact cardinality `=n R.C`, expanded into `≥n R.C ⊓ ≤n R.C`.
    pub fn exactly(n: u32, r: Role, c: Concept) -> Self {
        Self::and([Self::at_least(n, r, c.clone()), Self::at_most(n, r, c)])
    }

    pub fn has_self(r: Role) -> Self {
        Self::HasSelf(r)
    }

    pub fn as_named(&self) -> Option<ConceptName> {
        match self {
            Self::Named(c) => Some(*c),
            _ => None,
        }
    }

    /// `{a₁, ..., aₙ}` — set of named individuals. Single-element form is a
    /// `Nominal`; multi-element is `Or` over nominals.
    pub fn one_of<I: IntoIterator<Item = IndividualName>>(it: I) -> Self {
        let mut iter = it.into_iter();
        let Some(first) = iter.next() else {
            return Self::Bottom;
        };
        match iter.next() {
            None => Self::Nominal(first),
            Some(second) => {
                let mut nominals = vec![Self::Nominal(first), Self::Nominal(second)];
                nominals.extend(iter.map(Self::Nominal));
                Self::Or(nominals)
            }
        }
    }

    // ----------------------------------------------------------- predicates

    /// `true` if this concept is an atomic literal (no internal structure).
    pub fn is_atomic(&self) -> bool {
        matches!(
            self,
            Self::Top | Self::Bottom | Self::Named(_) | Self::Nominal(_) | Self::HasSelf(_)
        )
    }

    /// `true` if this is `Not(<atomic>)` — i.e., a primitive negative literal
    /// such as `¬A`, `¬{a}`, or `¬∃R.Self`.
    pub fn is_negative_literal(&self) -> bool {
        matches!(
            self,
            Self::Not(inner) if matches!(
                inner.as_ref(),
                Self::Named(_) | Self::Nominal(_) | Self::HasSelf(_)
            )
        )
    }

    /// `true` if this is an "NNF literal": an atomic concept ([`is_atomic`])
    /// or a negative atomic ([`is_negative_literal`]).
    ///
    /// `Top` and `Bottom` count as literals — they are nullary atoms.
    ///
    /// [`is_atomic`]: Self::is_atomic
    /// [`is_negative_literal`]: Self::is_negative_literal
    pub fn is_literal(&self) -> bool {
        self.is_atomic() || self.is_negative_literal()
    }

    /// `true` if this concept is in NNF form: negation only appears
    /// immediately above a `Named`, `Nominal`, or `HasSelf` atom.
    ///
    /// Useful as an invariant check after running [`crate`]'s NNF pass.
    pub fn is_nnf(&self) -> bool {
        match self {
            Self::Top | Self::Bottom | Self::Named(_) | Self::Nominal(_) | Self::HasSelf(_) => true,
            Self::Not(inner) => matches!(
                inner.as_ref(),
                Self::Named(_) | Self::Nominal(_) | Self::HasSelf(_)
            ),
            Self::And(cs) | Self::Or(cs) => cs.iter().all(Self::is_nnf),
            Self::Exists(_, inner) | Self::Forall(_, inner) => inner.is_nnf(),
            Self::AtLeast(_, _, inner) | Self::AtMost(_, _, inner) => inner.is_nnf(),

            // Data restrictions don't contain sub-concepts, so they are
            // trivially NNF-compliant (negation cannot be pushed into them).
            Self::DataSomeValuesFrom(..)
            | Self::DataAllValuesFrom(..)
            | Self::DataHasValue(..)
            | Self::DataMinCardinality(..)
            | Self::DataMaxCardinality(..) => true,
        }
    }
}

impl Not for Concept {
    type Output = Self;

    /// `!c` constructs `Concept::Not(c)`. To get an NNF-canonicalised
    /// negation, run [`crate::nnf`](sroiq-normalize) over the result.
    fn not(self) -> Self::Output {
        Self::not(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(id: u32) -> ConceptName {
        ConceptName::from_raw(id)
    }

    fn r(id: u32) -> crate::name::RoleName {
        crate::name::RoleName::from_raw(id)
    }

    fn ind(id: u32) -> IndividualName {
        IndividualName::from_raw(id)
    }

    #[test]
    fn smart_constructors_build_expected_shapes() {
        let a = Concept::named(c(0));
        let b = Concept::named(c(1));
        let andab = Concept::and([a.clone(), b.clone()]);
        assert_eq!(andab, Concept::And(vec![a.clone(), b.clone()]));

        let some_r_a = Concept::exists(Role::Atomic(r(0)), a.clone());
        assert_eq!(
            some_r_a,
            Concept::Exists(Role::Atomic(r(0)), Box::new(a.clone()))
        );

        let exact = Concept::exactly(2, Role::Atomic(r(0)), a.clone());
        match exact {
            Concept::And(parts) => {
                assert_eq!(parts.len(), 2);
                assert!(matches!(parts[0], Concept::AtLeast(2, _, _)));
                assert!(matches!(parts[1], Concept::AtMost(2, _, _)));
            }
            _ => panic!("expected And from exactly"),
        }
    }

    #[test]
    fn one_of_handles_arity() {
        assert_eq!(
            Concept::one_of(std::iter::empty::<IndividualName>()),
            Concept::Bottom
        );
        assert_eq!(Concept::one_of([ind(0)]), Concept::Nominal(ind(0)));
        let multi = Concept::one_of([ind(0), ind(1), ind(2)]);
        match multi {
            Concept::Or(parts) => {
                assert_eq!(parts.len(), 3);
                for (i, p) in parts.iter().enumerate() {
                    assert_eq!(p, &Concept::Nominal(ind(i as u32)));
                }
            }
            _ => panic!("expected Or for multi-element one_of"),
        }
    }

    #[test]
    fn is_atomic_predicates() {
        assert!(Concept::Top.is_atomic());
        assert!(Concept::named(c(0)).is_atomic());
        assert!(Concept::nominal(ind(0)).is_atomic());
        assert!(Concept::has_self(Role::Atomic(r(0))).is_atomic());
        assert!(!Concept::not(Concept::named(c(0))).is_atomic());
        assert!(!Concept::and([Concept::Top, Concept::Bottom]).is_atomic());
    }

    #[test]
    fn is_nnf_recognises_canonical_forms() {
        assert!(Concept::Top.is_nnf());
        assert!(Concept::named(c(0)).is_nnf());
        assert!(Concept::not(Concept::named(c(0))).is_nnf());
        assert!(Concept::not(Concept::nominal(ind(0))).is_nnf());
        assert!(Concept::not(Concept::has_self(Role::Atomic(r(0)))).is_nnf());
        // ¬⊤ is NOT in NNF — should be ⊥
        assert!(!Concept::not(Concept::Top).is_nnf());
        // ¬¬A is NOT in NNF
        assert!(!Concept::not(Concept::not(Concept::named(c(0)))).is_nnf());
        // ¬(A ⊓ B) is NOT in NNF
        assert!(
            !Concept::not(Concept::and([Concept::named(c(0)), Concept::named(c(1)),])).is_nnf()
        );
        // Nested NNF concepts pass
        assert!(
            Concept::and([
                Concept::named(c(0)),
                Concept::not(Concept::named(c(1))),
                Concept::exists(Role::Atomic(r(0)), Concept::named(c(2))),
            ])
            .is_nnf()
        );
    }
}
