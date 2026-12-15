//! Simple-role analysis.
//!
//! A role is **non-simple** if its extension can be inferred from a complex
//! role chain or a transitive sub-role. SROIQ forbids non-simple roles in
//! number restrictions (`≤n R.C` / `≥n R.C`), self-restrictions
//! (`∃R.Self`), reflexivity / irreflexivity / asymmetry / disjointness
//! axioms — allowing them there breaks decidability.
//!
//! ## Sources of non-simplicity (Horrocks/Kutz/Sattler 2006)
//!
//! - Transitivity: `Trans(R)` makes `R` non-simple.
//! - Complex chain: a RIA `R₁ ∘ ... ∘ Rₙ ⊑ S` with `n ≥ 2` makes `S`
//!   non-simple.
//! - Super-role propagation: if `S ⊑ R` (i.e., `S ≺ R` in the role graph)
//!   and `S` is non-simple, then `R` is non-simple too.
//! - Inverse symmetry: `R` non-simple ⇔ `R⁻` non-simple. We mark both
//!   together at every step rather than relying on a separate closure
//!   pass.
//!
//! ## Algorithm
//!
//! Worklist over equivalence-class representatives. Seeded from direct
//! evidence (`Trans` axioms and chain RIAs). Each pop visits the role's
//! super-roles in the regularity graph and adds any newly-marked ones
//! back onto the worklist. Iterate to fixed point.
//!
//! The set is computed *after* [`check_regularity`] returns Ok — non-
//! regular chains can otherwise pollute the simple-role set unsoundly.
//!
//! [`check_regularity`]: super::regularity::check_regularity

use crate::equivalence::EquivalenceTable;
use crate::regularity::RoleGraph;
use sroiq_syntax::{Axiom, FxSet, Ontology, Role, SubRoleExpression};

/// Simple-role classification for a compiled RBox.
///
/// Internally records the equivalence-class representatives that are
/// **non-simple**. A role is simple iff its canonical form is not in this
/// set. Storing the non-simple set (rather than the simple set) handles
/// roles that never appear in any axiom uniformly: they're absent from the
/// non-simple set and so are reported as simple, which matches the
/// SROIQ specification.
#[derive(Default, Debug, Clone)]
pub struct SimpleRoles {
    non_simple: FxSet<Role>,
}

impl SimpleRoles {
    /// Compute the simple-role classification for `ontology`, given a
    /// regularity-verified [`RoleGraph`] and the matching
    /// [`EquivalenceTable`].
    ///
    /// Caller is responsible for running [`check_regularity`] first; this
    /// function does not re-validate.
    ///
    /// [`check_regularity`]: crate::regularity::check_regularity
    pub fn analyze(ontology: &Ontology, eq: &EquivalenceTable, graph: &RoleGraph) -> Self {
        Self::build(ontology.axioms().map(|(_, a)| a), eq, graph)
    }

    /// Pre-filtered slice variant of [`Self::analyze`].
    pub fn from_role_axioms(
        role_axioms: &[(sroiq_syntax::AxiomId, &Axiom)],
        eq: &EquivalenceTable,
        graph: &RoleGraph,
    ) -> Self {
        Self::build(role_axioms.iter().map(|(_, a)| *a), eq, graph)
    }

    fn build<'a>(
        axioms: impl Iterator<Item = &'a Axiom>,
        eq: &EquivalenceTable,
        graph: &RoleGraph,
    ) -> Self {
        let mut non_simple: FxSet<Role> = FxSet::default();
        let mut worklist: Vec<Role> = Vec::new();
        for axiom in axioms {
            match axiom {
                Axiom::TransitiveObjectProperty(r) => {
                    let rep = eq.representative(*r);
                    mark_with_inverse(rep, eq, &mut non_simple, &mut worklist);
                }
                Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs)
                    if chain.len() >= 2 =>
                {
                    let _ = chain;
                    let rep = eq.representative(*rhs);
                    mark_with_inverse(rep, eq, &mut non_simple, &mut worklist);
                }
                _ => {}
            }
        }
        while let Some(r) = worklist.pop() {
            let neighbours: Vec<Role> = graph.neighbors(r).collect();
            for super_role in neighbours {
                mark_with_inverse(super_role, eq, &mut non_simple, &mut worklist);
            }
        }
        Self { non_simple }
    }

    /// `true` iff `r` is simple in the compiled RBox.
    ///
    /// A role mentioned by no axiom whatsoever is trivially simple; this
    /// matches OWL 2 DL's behaviour for fresh role names.
    ///
    /// The universal role `U` ([`Role::Top`]) is **never** simple — OWL 2
    /// forbids `owl:topObjectProperty` in number restrictions, `Self`,
    /// irreflexivity / asymmetry / disjointness (its extension relates
    /// every pair, trivially "inferable from a chain"). Checked before
    /// canonicalisation AND after (an `EquivalentObjectProperties` class
    /// containing `U` makes every member universal, whichever role ends
    /// up as the class representative).
    pub fn is_simple(&self, r: Role, eq: &EquivalenceTable) -> bool {
        if r.is_universal() {
            return false;
        }
        let canonical = eq.representative(r);
        if canonical.is_universal() || eq.representative(Role::Top) == canonical {
            return false;
        }
        !self.non_simple.contains(&canonical)
    }

    /// Iterate the non-simple equivalence-class representatives. Useful
    /// for diagnostics and `validate_simple_roles` reporting.
    pub fn non_simple_roles(&self) -> impl Iterator<Item = Role> + '_ {
        self.non_simple.iter().copied()
    }

    pub fn non_simple_count(&self) -> usize {
        self.non_simple.len()
    }

    pub fn is_empty(&self) -> bool {
        self.non_simple.is_empty()
    }
}

/// Mark `r` (and its semantic inverse) as non-simple. Pushes any newly-
/// marked roles onto `worklist` for super-role propagation.
fn mark_with_inverse(
    r: Role,
    eq: &EquivalenceTable,
    non_simple: &mut FxSet<Role>,
    worklist: &mut Vec<Role>,
) {
    if non_simple.insert(r) {
        worklist.push(r);
    }
    let inv = eq.representative(r.invert());
    if non_simple.insert(inv) {
        worklist.push(inv);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compile_rbox;
    use sroiq_syntax::{RoleName, SubRoleExpression};

    fn r(name: RoleName) -> Role {
        Role::Atomic(name)
    }
    fn rinv(name: RoleName) -> Role {
        Role::Inverse(name)
    }
    fn intern(o: &mut Ontology, s: &str) -> RoleName {
        o.interner_mut().intern_role(s)
    }

    #[test]
    fn empty_ontology_marks_nothing_non_simple() {
        let o = Ontology::new();
        let c = compile_rbox(&o).unwrap();
        assert!(c.simple_roles.is_empty());
        let probe = r(RoleName::from_raw(0));
        assert!(c.is_simple(probe));
    }

    #[test]
    fn transitivity_marks_role_and_inverse_non_simple() {
        let mut o = Ontology::new();
        let r0 = intern(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let c = compile_rbox(&o).unwrap();
        assert!(!c.is_simple(r(r0)));
        assert!(!c.is_simple(rinv(r0)));
    }

    #[test]
    fn complex_chain_marks_only_the_head_non_simple() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c = intern(&mut o, "C");
        // A ∘ B ⊑ C — only C becomes non-simple. A and B are unaffected
        // unless something else makes them so.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(b)]),
            r(c),
        ));
        let result = compile_rbox(&o).unwrap();
        assert!(!result.is_simple(r(c)));
        assert!(!result.is_simple(rinv(c)));
        assert!(result.is_simple(r(a)));
        assert!(result.is_simple(r(b)));
    }

    #[test]
    fn non_simple_propagates_up_the_role_hierarchy() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        // Trans(A); A ⊑ B — B inherits non-simplicity from A.
        o.add_axiom(Axiom::TransitiveObjectProperty(r(a)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(!c.is_simple(r(a)));
        assert!(!c.is_simple(r(b)));
        assert!(!c.is_simple(rinv(b)));
    }

    #[test]
    fn non_simplicity_does_not_propagate_down_to_sub_roles() {
        // Trans(B) and A ⊑ B: B is non-simple, A is sub-role of B but
        // there is no axiom making A non-simple, so A stays simple.
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(b)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(c.is_simple(r(a)));
        assert!(!c.is_simple(r(b)));
    }

    #[test]
    fn multi_level_propagation() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c = intern(&mut o, "C");
        // Trans(A); A ⊑ B; B ⊑ C — all three end up non-simple.
        o.add_axiom(Axiom::TransitiveObjectProperty(r(a)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(b)),
            r(c),
        ));
        let result = compile_rbox(&o).unwrap();
        assert!(!result.is_simple(r(a)));
        assert!(!result.is_simple(r(b)));
        assert!(!result.is_simple(r(c)));
    }

    #[test]
    fn symmetric_role_handles_self_inverse() {
        let mut o = Ontology::new();
        let r0 = intern(&mut o, "R");
        // R ≡ R⁻ via Symmetric; Trans(R) makes R non-simple.
        o.add_axiom(Axiom::SymmetricObjectProperty(r(r0)));
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let c = compile_rbox(&o).unwrap();
        assert!(!c.is_simple(r(r0)));
        assert!(!c.is_simple(rinv(r0)));
    }

    #[test]
    fn inverse_axiom_propagates_non_simplicity_through_equivalence() {
        // Inverse(R, S) means R ≡ S⁻ (and R⁻ ≡ S). Trans(R) makes R and
        // R⁻ non-simple. Through equivalence, S — which canonicalizes to
        // R⁻'s class — is also non-simple.
        let mut o = Ontology::new();
        let r0 = intern(&mut o, "R");
        let s = intern(&mut o, "S");
        o.add_axiom(Axiom::InverseObjectProperties(r(r0), r(s)));
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let c = compile_rbox(&o).unwrap();
        assert!(!c.is_simple(r(r0)));
        assert!(!c.is_simple(r(s)));
        assert!(!c.is_simple(rinv(r0)));
        assert!(!c.is_simple(rinv(s)));
    }

    #[test]
    fn chain_with_three_atomic_roles_marks_only_head() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c = intern(&mut o, "C");
        let d = intern(&mut o, "D");
        // A ∘ B ∘ C ⊑ D
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(b), r(c)]),
            r(d),
        ));
        let result = compile_rbox(&o).unwrap();
        assert!(!result.is_simple(r(d)));
        for x in [a, b, c] {
            assert!(result.is_simple(r(x)), "expected {x:?} simple");
        }
    }

    #[test]
    fn determinism_simple_role_analysis() {
        let build = || {
            let mut o = Ontology::new();
            let a = intern(&mut o, "A");
            let b = intern(&mut o, "B");
            let c = intern(&mut o, "C");
            o.add_axiom(Axiom::TransitiveObjectProperty(r(a)));
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(r(a)),
                r(b),
            ));
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![r(b), r(c)]),
                r(c),
            ));
            o
        };
        let r1 = compile_rbox(&build()).unwrap();
        let r2 = compile_rbox(&build()).unwrap();
        let s1: Vec<Role> = r1.simple_roles.non_simple_roles().collect();
        let s2: Vec<Role> = r2.simple_roles.non_simple_roles().collect();
        assert_eq!(s1, s2);
    }

    #[test]
    fn fresh_role_not_in_any_axiom_is_simple() {
        let mut o = Ontology::new();
        let r0 = intern(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let c = compile_rbox(&o).unwrap();
        // A different role, never mentioned, defaults to simple.
        let unused = Role::Atomic(RoleName::from_raw(99));
        assert!(c.is_simple(unused));
    }
}
