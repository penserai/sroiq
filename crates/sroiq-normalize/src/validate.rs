//! Simple-role validation — the ADR 0001 enforcement seam.
//!
//! `sroiq-rbox` computes [`SimpleRoles`] as data; this module walks an
//! ontology's concept and role-axiom positions to enforce the SROIQ
//! restriction that only simple roles may appear in:
//!
//! - **Number restrictions** — `Concept::AtLeast(n, R, C)`, `Concept::AtMost(n, R, C)`
//! - **Self atoms** — `Concept::HasSelf(R)`
//! - **Irreflexive / Asymmetric / Disjoint role axioms**
//! - **Functional / InverseFunctional role axioms** (each is sugar for `≤1 R.⊤`)
//!
//! Allowing non-simple roles in any of those positions makes the calculus
//! undecidable (Horrocks/Kutz/Sattler 2006). Default policy is hard error;
//! a future `--lax` flag can downgrade to warning per PLAN §7.
//!
//! [`SimpleRoles`]: sroiq_rbox::SimpleRoles

use sroiq_rbox::CompiledRBox;
use sroiq_syntax::{Axiom, AxiomId, Concept, Ontology, Role};
use std::fmt;

/// One use of a non-simple role in a position that requires simplicity.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct SimpleRoleViolation {
    pub axiom: AxiomId,
    pub role: Role,
    pub position: SimpleRolePosition,
}

/// Where the offending role appears.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum SimpleRolePosition {
    /// `≥n R.C` minimum cardinality restriction.
    AtLeast,
    /// `≤n R.C` maximum cardinality restriction.
    AtMost,
    /// `∃R.Self` self-restriction.
    HasSelf,
    /// `IrreflexiveObjectProperty(R)` axiom.
    Irreflexive,
    /// `AsymmetricObjectProperty(R)` axiom.
    Asymmetric,
    /// One of the roles in a `DisjointObjectProperties(R₁, ..., Rₙ)` axiom.
    DisjointObjectProperties,
    /// `FunctionalObjectProperty(R)` — sugar for `⊤ ⊑ ≤1 R.⊤`.
    Functional,
    /// `InverseFunctionalObjectProperty(R)` — sugar for `⊤ ⊑ ≤1 R⁻.⊤`.
    InverseFunctional,
}

impl fmt::Display for SimpleRolePosition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::AtLeast => "≥n.R.C",
            Self::AtMost => "≤n.R.C",
            Self::HasSelf => "∃R.Self",
            Self::Irreflexive => "IrreflexiveObjectProperty",
            Self::Asymmetric => "AsymmetricObjectProperty",
            Self::DisjointObjectProperties => "DisjointObjectProperties",
            Self::Functional => "FunctionalObjectProperty",
            Self::InverseFunctional => "InverseFunctionalObjectProperty",
        })
    }
}

impl fmt::Display for SimpleRoleViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "axiom {:?}: non-simple role {:?} used in {} position",
            self.axiom, self.role, self.position
        )
    }
}

impl std::error::Error for SimpleRoleViolation {}

/// Walk every concept and role-axiom position in `ontology` and report any
/// non-simple role used where SROIQ requires simplicity.
///
/// All violations are collected (rather than aborting on the first) so
/// authors get a complete picture of the work needed to bring the
/// ontology into compliance.
///
/// # Preconditions
///
/// `rbox` must be the result of a successful
/// [`compile_rbox`](sroiq_rbox::compile_rbox) call on the same ontology.
/// Running this function on a `CompiledRBox` from a different ontology is
/// a logic error.
pub fn validate_simple_roles(
    ontology: &Ontology,
    rbox: &CompiledRBox,
) -> Result<(), Vec<SimpleRoleViolation>> {
    let mut violations = Vec::new();
    for (id, axiom) in ontology.axioms() {
        match axiom {
            Axiom::SubClassOf(lhs, rhs) => {
                walk_concept(lhs, id, rbox, &mut violations);
                walk_concept(rhs, id, rbox, &mut violations);
            }
            Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
                for c in parts {
                    walk_concept(c, id, rbox, &mut violations);
                }
            }
            Axiom::ClassAssertion(c, _) => {
                walk_concept(c, id, rbox, &mut violations);
            }
            Axiom::ObjectPropertyDomain(_, c) | Axiom::ObjectPropertyRange(_, c) => {
                walk_concept(c, id, rbox, &mut violations);
            }
            Axiom::IrreflexiveObjectProperty(r) => {
                check_role(
                    *r,
                    id,
                    SimpleRolePosition::Irreflexive,
                    rbox,
                    &mut violations,
                );
            }
            Axiom::AsymmetricObjectProperty(r) => {
                check_role(
                    *r,
                    id,
                    SimpleRolePosition::Asymmetric,
                    rbox,
                    &mut violations,
                );
            }
            Axiom::DisjointObjectProperties(roles) => {
                for r in roles {
                    check_role(
                        *r,
                        id,
                        SimpleRolePosition::DisjointObjectProperties,
                        rbox,
                        &mut violations,
                    );
                }
            }
            Axiom::FunctionalObjectProperty(r) => {
                check_role(
                    *r,
                    id,
                    SimpleRolePosition::Functional,
                    rbox,
                    &mut violations,
                );
            }
            Axiom::InverseFunctionalObjectProperty(r) => {
                check_role(
                    *r,
                    id,
                    SimpleRolePosition::InverseFunctional,
                    rbox,
                    &mut violations,
                );
            }
            // The rest are role inclusions, equivalences, inverses,
            // transitivity / symmetry markers, and ABox role assertions —
            // none of these require simple roles.
            _ => {}
        }
    }
    if violations.is_empty() {
        Ok(())
    } else {
        Err(violations)
    }
}

fn walk_concept(
    c: &Concept,
    axiom: AxiomId,
    rbox: &CompiledRBox,
    out: &mut Vec<SimpleRoleViolation>,
) {
    match c {
        Concept::Top | Concept::Bottom | Concept::Named(_) | Concept::Nominal(_) => {}
        Concept::Not(inner) => walk_concept(inner, axiom, rbox, out),
        Concept::And(parts) | Concept::Or(parts) => {
            for p in parts {
                walk_concept(p, axiom, rbox, out);
            }
        }
        Concept::Exists(_, inner) | Concept::Forall(_, inner) => {
            walk_concept(inner, axiom, rbox, out);
        }
        Concept::AtLeast(_, role, inner) => {
            check_role(*role, axiom, SimpleRolePosition::AtLeast, rbox, out);
            walk_concept(inner, axiom, rbox, out);
        }
        Concept::AtMost(_, role, inner) => {
            check_role(*role, axiom, SimpleRolePosition::AtMost, rbox, out);
            walk_concept(inner, axiom, rbox, out);
        }
        Concept::HasSelf(role) => {
            check_role(*role, axiom, SimpleRolePosition::HasSelf, rbox, out);
        }

        // Data restrictions: properties are always simple. No concept to
        // recurse into.
        Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => {}
    }
}

fn check_role(
    role: Role,
    axiom: AxiomId,
    position: SimpleRolePosition,
    rbox: &CompiledRBox,
    out: &mut Vec<SimpleRoleViolation>,
) {
    if !rbox.is_simple(role) {
        out.push(SimpleRoleViolation {
            axiom,
            role,
            position,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_rbox::compile_rbox;
    use sroiq_syntax::{ConceptName, RoleName, SubRoleExpression};

    fn intern_role(o: &mut Ontology, s: &str) -> RoleName {
        o.interner_mut().intern_role(s)
    }
    fn intern_concept(o: &mut Ontology, s: &str) -> ConceptName {
        o.interner_mut().intern_concept(s)
    }

    fn r(name: RoleName) -> Role {
        Role::Atomic(name)
    }

    #[test]
    fn empty_ontology_validates() {
        let o = Ontology::new();
        let rbox = compile_rbox(&o).unwrap();
        validate_simple_roles(&o, &rbox).unwrap();
    }

    #[test]
    fn simple_role_in_at_least_passes() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        // C ⊑ ≥2 R.D — R is simple (no Trans, no chain) so this is fine.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_least(2, r(r0), Concept::named(d)),
        ));
        let rbox = compile_rbox(&o).unwrap();
        validate_simple_roles(&o, &rbox).unwrap();
    }

    #[test]
    fn transitive_role_in_at_least_rejected() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let bad = o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_least(2, r(r0), Concept::named(d)),
        ));
        let rbox = compile_rbox(&o).unwrap();
        let violations = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(violations.len(), 1);
        assert_eq!(violations[0].axiom, bad);
        assert_eq!(violations[0].role, r(r0));
        assert_eq!(violations[0].position, SimpleRolePosition::AtLeast);
    }

    #[test]
    fn transitive_role_in_at_most_rejected() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_most(1, r(r0), Concept::Top),
        ));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v[0].position, SimpleRolePosition::AtMost);
    }

    #[test]
    fn transitive_role_in_has_self_rejected() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        let c = intern_concept(&mut o, "C");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::has_self(r(r0)),
        ));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v[0].position, SimpleRolePosition::HasSelf);
    }

    #[test]
    fn nested_violation_attributes_to_outer_axiom() {
        // Trans(R); A ⊑ ∃S.(≤2 R.B) — violation is on R (non-simple),
        // but the offending axiom is the SubClassOf, even though it's
        // nested under an existential.
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        let s = intern_role(&mut o, "S");
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let bad = o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(r(s), Concept::at_most(2, r(r0), Concept::named(b))),
        ));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].axiom, bad);
        assert_eq!(v[0].position, SimpleRolePosition::AtMost);
    }

    #[test]
    fn non_simple_role_in_irreflexive_rejected() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let bad = o.add_axiom(Axiom::IrreflexiveObjectProperty(r(r0)));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].axiom, bad);
        assert_eq!(v[0].position, SimpleRolePosition::Irreflexive);
    }

    #[test]
    fn non_simple_role_in_asymmetric_rejected() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        o.add_axiom(Axiom::AsymmetricObjectProperty(r(r0)));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v[0].position, SimpleRolePosition::Asymmetric);
    }

    #[test]
    fn non_simple_role_in_disjoint_object_properties_rejected() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        let s = intern_role(&mut o, "S");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        o.add_axiom(Axiom::DisjointObjectProperties(vec![r(r0), r(s)]));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v.len(), 1);
        assert_eq!(v[0].role, r(r0));
        assert_eq!(v[0].position, SimpleRolePosition::DisjointObjectProperties);
    }

    #[test]
    fn non_simple_role_in_functional_rejected() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        o.add_axiom(Axiom::FunctionalObjectProperty(r(r0)));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v[0].position, SimpleRolePosition::Functional);
    }

    #[test]
    fn non_simple_role_in_inverse_functional_rejected() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        o.add_axiom(Axiom::InverseFunctionalObjectProperty(r(r0)));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v[0].position, SimpleRolePosition::InverseFunctional);
    }

    #[test]
    fn multiple_violations_collected() {
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        let c = intern_concept(&mut o, "C");
        let d = intern_concept(&mut o, "D");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        // Two violating axioms.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_least(2, r(r0), Concept::named(d)),
        ));
        o.add_axiom(Axiom::IrreflexiveObjectProperty(r(r0)));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v.len(), 2);
        // Both attributed to their own axiom.
        let axioms: std::collections::BTreeSet<_> = v.iter().map(|x| x.axiom).collect();
        assert_eq!(axioms.len(), 2);
    }

    #[test]
    fn role_assertions_do_not_require_simple() {
        // ObjectPropertyAssertion uses non-simple role — that's fine.
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        o.add_axiom(Axiom::ObjectPropertyAssertion(r(r0), alice, bob));
        let rbox = compile_rbox(&o).unwrap();
        validate_simple_roles(&o, &rbox).unwrap();
    }

    #[test]
    fn role_inclusions_do_not_require_simple() {
        let mut o = Ontology::new();
        let a = intern_role(&mut o, "A");
        let b = intern_role(&mut o, "B");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(a)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let rbox = compile_rbox(&o).unwrap();
        validate_simple_roles(&o, &rbox).unwrap();
    }

    #[test]
    fn inverse_role_in_at_least_rejected_via_equivalence() {
        // Trans(R); A ⊑ ≥1 R⁻.B — R⁻ is non-simple via inverse symmetry.
        let mut o = Ontology::new();
        let r0 = intern_role(&mut o, "R");
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let bad = o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::at_least(1, Role::Inverse(r0), Concept::named(b)),
        ));
        let rbox = compile_rbox(&o).unwrap();
        let v = validate_simple_roles(&o, &rbox).unwrap_err();
        assert_eq!(v[0].axiom, bad);
        assert_eq!(v[0].role, Role::Inverse(r0));
    }
}
