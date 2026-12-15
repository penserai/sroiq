//! DL-clause representation: terms, atoms, clauses.
//!
//! These are the **post-clausification** types — the data the matching engine
//! (PLAN §4) actually operates on. They live in `sroiq-syntax` rather than
//! `sroiq-normalize` so that downstream consumers (the tableau, the reasoner)
//! can import them without a circular dependency on the normalizer.
//!
//! # Atom polarity
//!
//! `Concept`, `SelfRole`, and `Nominal` atoms carry an explicit
//! [`Polarity`] flag. The plan keeps negative nominals as a distinct atom
//! kind (PLAN §3); we model that distinction with the polarity flag for
//! uniformity with the concept/self atoms.
//!
//! `Role` atoms have no polarity: hypertableau represents
//! `NegativeObjectPropertyAssertion(R, a, b)` as a clash trigger ("derive
//! a contradiction if `R(a,b)` ever holds"), not as a stored negative fact.
//! That logic lives in the tableau, not in the atom type.

use crate::axiom::AxiomId;
use crate::name::{ClauseId, ConceptName, DataPropertyName, IndividualName, LiteralId};
use crate::polarity::Polarity;
use crate::role::Role;
use smallvec::SmallVec;

/// Variable index within a clause. Kept narrow (`u8`) on the assumption that
/// no DL-clause needs more than 256 distinct variables — typical clauses use
/// 1–3 after structural transformation.
pub type VarId = u8;

/// Term in a DL-clause: either a clause-local variable, a named individual
/// (which is grounded against the ABox at match time), or an interned literal.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum Term {
    Var(VarId),
    Ind(IndividualName),
    /// Phase 10 hardening — interned literal value. Keeping this Copy
    /// avoids allocation overhead in the join engine.
    Literal(LiteralId),
}

impl Term {
    /// `Some(v)` if the term is a variable.
    #[inline]
    pub fn as_var(&self) -> Option<VarId> {
        match self {
            Self::Var(v) => Some(*v),
            Self::Ind(_) | Self::Literal(_) => None,
        }
    }

    /// `Some(i)` if the term is a named individual.
    #[inline]
    pub fn as_ind(&self) -> Option<IndividualName> {
        match self {
            Self::Ind(i) => Some(*i),
            Self::Var(_) | Self::Literal(_) => None,
        }
    }

    /// `Some(l)` if the term is an interned literal.
    #[inline]
    pub fn as_literal(&self) -> Option<LiteralId> {
        match self {
            Self::Literal(l) => Some(*l),
            Self::Var(_) | Self::Ind(_) => None,
        }
    }

    #[inline]
    pub fn is_var(&self) -> bool {
        matches!(self, Self::Var(_))
    }

    #[inline]
    pub fn is_ind(&self) -> bool {
        matches!(self, Self::Ind(_))
    }

    #[inline]
    pub fn is_literal(&self) -> bool {
        matches!(self, Self::Literal(_))
    }
}

/// Clause atom — the shapes the matching engine indexes and joins on.
#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub enum Atom {
    /// `±A(x)`: concept literal with explicit polarity.
    Concept {
        c: ConceptName,
        polarity: Polarity,
        x: Term,
    },
    /// `R(x, y)`: role atom (positive only — see module docs).
    Role { r: Role, x: Term, y: Term },
    /// `±∃R.Self(x)`: self-restriction literal.
    SelfRole {
        r: Role,
        polarity: Polarity,
        x: Term,
    },
    /// `x ≈ y`: equality.
    Equal { x: Term, y: Term },
    /// `±{o}(x)`: nominal literal. `Pos` means "`x` is the individual `o`";
    /// `Neg` means "`x` is distinct from `o`".
    Nominal {
        o: IndividualName,
        polarity: Polarity,
        x: Term,
    },
    /// Phase 10 chunk 3 — data property atom. Relates a subject to a
    /// literal value.
    DataProperty {
        p: DataPropertyName,
        x: Term,
        y: Term,
    },
}

impl Atom {
    /// All [`Term`]s appearing in this atom.
    pub fn terms(&self) -> SmallVec<[Term; 2]> {
        let mut out = SmallVec::new();
        match self {
            Self::Concept { x, .. } | Self::SelfRole { x, .. } | Self::Nominal { x, .. } => {
                out.push(*x);
            }
            Self::Role { x, y, .. } | Self::Equal { x, y } | Self::DataProperty { x, y, .. } => {
                out.push(*x);
                out.push(*y);
            }
        }
        out
    }

    /// All variables this atom mentions, in *sorted* order — supplies a
    /// deterministic basis for join planning (PLAN §4.3).
    pub fn vars(&self) -> SmallVec<[VarId; 2]> {
        let mut vs: SmallVec<[VarId; 2]> = self
            .terms()
            .into_iter()
            .filter_map(|t| t.as_var())
            .collect();
        vs.sort_unstable();
        vs.dedup();
        vs
    }

    /// Negate the atom in place where polarity is explicit. Returns `None`
    /// for [`Atom::Role`] (no polarity) and [`Atom::Equal`] (negation handled
    /// elsewhere).
    pub fn negate(self) -> Option<Self> {
        match self {
            Self::Concept { c, polarity, x } => Some(Self::Concept {
                c,
                polarity: polarity.flip(),
                x,
            }),
            Self::SelfRole { r, polarity, x } => Some(Self::SelfRole {
                r,
                polarity: polarity.flip(),
                x,
            }),
            Self::Nominal { o, polarity, x } => Some(Self::Nominal {
                o,
                polarity: polarity.flip(),
                x,
            }),
            Self::Role { .. } | Self::Equal { .. } | Self::DataProperty { .. } => None,
        }
    }
}

/// Clausified axiom in DL-clause form: `body₁ ∧ ... → head₁ ∨ ... ∨ headₘ`.
///
/// Empty body means "fires on every node" (after the matcher produces a
/// trivial seed firing). Empty head means "always false" — a clash clause.
///
/// **SmallVec inline cap = 1**: tuned for the OWL2Bench-DL clause
/// distribution (99% ABox: body=0, head=1). Inline cap of 1 keeps the
/// ABox common case alloc-free; complex TBox shapes with body=2-3
/// conjuncts or head=2 disjuncts spill to the heap. With this layout
/// `DlClause` shrinks from ~152 to ~80 bytes; on the 2.2M-clause vec
/// at 50univ-DL the per-push memcpy drops by ~160MB total.
#[derive(Clone, Debug)]
pub struct DlClause {
    pub id: ClauseId,
    pub source_axiom: AxiomId,
    pub body: SmallVec<[Atom; 1]>,
    pub head: SmallVec<[Atom; 1]>,
    pub num_vars: u8,
}

impl DlClause {
    /// `true` iff the body is empty — the clause fires on every node.
    pub fn is_unconditional(&self) -> bool {
        self.body.is_empty()
    }

    /// `true` iff the head is empty — the clause is a clash (false in body
    /// alone).
    pub fn is_clash(&self) -> bool {
        self.head.is_empty()
    }

    /// `true` iff the head holds a single atom (deterministic implication, no
    /// disjunctive branching needed).
    pub fn is_horn(&self) -> bool {
        self.head.len() == 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::{ConceptName, RoleName};

    fn cn(id: u32) -> ConceptName {
        ConceptName::from_raw(id)
    }
    fn rn(id: u32) -> RoleName {
        RoleName::from_raw(id)
    }
    fn ind(id: u32) -> IndividualName {
        IndividualName::from_raw(id)
    }

    #[test]
    fn term_predicates() {
        assert!(Term::Var(0).is_var());
        assert!(!Term::Var(0).is_ind());
        assert_eq!(Term::Var(2).as_var(), Some(2));
        assert_eq!(Term::Ind(ind(0)).as_ind(), Some(ind(0)));
        assert_eq!(Term::Var(1).as_ind(), None);
    }

    #[test]
    fn atom_terms_extracts_all_term_positions() {
        let a = Atom::Concept {
            c: cn(0),
            polarity: Polarity::Pos,
            x: Term::Var(0),
        };
        assert_eq!(a.terms().as_slice(), &[Term::Var(0)]);

        let r = Atom::Role {
            r: Role::Atomic(rn(0)),
            x: Term::Var(0),
            y: Term::Ind(ind(1)),
        };
        assert_eq!(r.terms().as_slice(), &[Term::Var(0), Term::Ind(ind(1))]);
    }

    #[test]
    fn atom_vars_is_sorted_and_unique() {
        let r = Atom::Role {
            r: Role::Atomic(rn(0)),
            x: Term::Var(2),
            y: Term::Var(1),
        };
        assert_eq!(r.vars().as_slice(), &[1u8, 2u8]);

        // Self-loop: same variable on both sides — dedup yields one entry.
        let loop_atom = Atom::Role {
            r: Role::Atomic(rn(0)),
            x: Term::Var(0),
            y: Term::Var(0),
        };
        assert_eq!(loop_atom.vars().as_slice(), &[0u8]);
    }

    #[test]
    fn negate_flips_polarity_for_eligible_atoms() {
        let pos = Atom::Concept {
            c: cn(0),
            polarity: Polarity::Pos,
            x: Term::Var(0),
        };
        let neg = pos.clone().negate().unwrap();
        assert!(matches!(
            neg,
            Atom::Concept {
                polarity: Polarity::Neg,
                ..
            }
        ));
        assert_eq!(neg.negate().unwrap(), pos);
    }

    #[test]
    fn negate_returns_none_for_role_and_equal() {
        let r = Atom::Role {
            r: Role::Atomic(rn(0)),
            x: Term::Var(0),
            y: Term::Var(1),
        };
        assert!(r.negate().is_none());

        let eq = Atom::Equal {
            x: Term::Var(0),
            y: Term::Var(1),
        };
        assert!(eq.negate().is_none());
    }

    #[test]
    fn clause_predicates() {
        let id = ClauseId::from_raw(0);
        let src = AxiomId::from_raw(0);
        let trivial = DlClause {
            id,
            source_axiom: src,
            body: SmallVec::new(),
            head: SmallVec::new(),
            num_vars: 0,
        };
        assert!(trivial.is_unconditional());
        assert!(trivial.is_clash());
        assert!(!trivial.is_horn());

        let horn = DlClause {
            id,
            source_axiom: src,
            body: SmallVec::from_iter([Atom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }]),
            head: SmallVec::from_iter([Atom::Concept {
                c: cn(1),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }]),
            num_vars: 1,
        };
        assert!(!horn.is_unconditional());
        assert!(!horn.is_clash());
        assert!(horn.is_horn());
    }
}
