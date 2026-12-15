//! Super-role closure — the reflexive-transitive closure of role
//! inclusions.
//!
//! For each canonical role `R`, [`SuperRoleClosure::supers_of`] returns
//! every role `S` such that `R ⊑* S` (including `R` itself). The matching
//! engine consults this for the *trivial-RIA fast path*: when an `R`-edge
//! is asserted, every super-role's tableau view immediately sees a
//! corresponding edge without re-traversing the role graph.
//!
//! ## Source
//!
//! Built from the regularity-verified [`RoleGraph`]. Edges in the graph
//! mean `Sᵢ ≺ R`, i.e. "Sᵢ is a sub-role of R", so following edges
//! forward from `R` yields `R`'s super-roles. Equivalent roles already
//! share a representative in the graph, so the closure is automatically
//! over equivalence classes.
//!
//! ## What it does **not** include
//!
//! Role chains. `A ∘ B ⊑ C` does not make `A` or `B` super-roles of `C`
//! in this sense — chains describe how compound paths satisfy a role, not
//! a sub-role relationship. The matching engine consults the
//! [`RoleAutomata`](super::automata::RoleAutomata) for chain effects;
//! this closure is purely about the inclusion (≺) relation.

use crate::EquivalenceTable;
use sroiq_syntax::{Axiom, FxMap, FxSet, Ontology, Role, SubRoleExpression};

/// Reflexive-transitive closure of the role-inclusion relation, indexed
/// by canonical role.
#[derive(Default, Debug, Clone)]
pub struct SuperRoleClosure {
    /// `supers[R]` is the set of canonical roles `S` such that `R ⊑* S`.
    /// Always includes `R` itself (reflexive).
    supers: FxMap<Role, FxSet<Role>>,
}

impl SuperRoleClosure {
    pub fn new() -> Self {
        Self::default()
    }

    /// Build the closure from `ontology`'s inclusion-only RBox axioms,
    /// canonicalising via `eq`.
    ///
    /// Walks `SubObjectPropertyOf` axioms with a single-role LHS — chain
    /// RIAs intentionally do **not** contribute, because they describe
    /// composition rather than inclusion. Each inclusion `R ⊑ S` adds an
    /// edge from `[R]` to `[S]`, plus the implied `R⁻ ⊑ S⁻` on the
    /// inverse side.
    ///
    /// Roles mentioned by any axiom (chains, transitivity, equivalence,
    /// ABox assertions) are registered as nodes so reflexive lookups
    /// (`is_super(r, r)`) work for every named role.
    pub fn build(ontology: &Ontology, eq: &EquivalenceTable) -> Self {
        Self::build_inner(ontology.axioms().map(|(_, a)| a), eq)
    }

    /// Pre-filtered slice variant of [`Self::build`].
    pub fn from_role_axioms(
        role_axioms: &[(sroiq_syntax::AxiomId, &Axiom)],
        eq: &EquivalenceTable,
    ) -> Self {
        Self::build_inner(role_axioms.iter().map(|(_, a)| *a), eq)
    }

    fn build_inner<'a>(axioms: impl Iterator<Item = &'a Axiom>, eq: &EquivalenceTable) -> Self {
        let mut adj: FxMap<Role, FxSet<Role>> = FxMap::default();
        let mut nodes: FxSet<Role> = FxSet::default();

        for axiom in axioms {
            match axiom {
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) => {
                    add_inclusion(*lhs, *rhs, eq, &mut adj, &mut nodes);
                    // Inverse propagation: R ⊑ S ⇒ R⁻ ⊑ S⁻.
                    add_inclusion(lhs.invert(), rhs.invert(), eq, &mut adj, &mut nodes);
                }
                // Chain RIAs don't create inclusions but the roles still
                // exist — register them for reflexive lookups.
                Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs) => {
                    for r in chain {
                        register(*r, eq, &mut nodes);
                    }
                    register(*rhs, eq, &mut nodes);
                }
                Axiom::TransitiveObjectProperty(r)
                | Axiom::SymmetricObjectProperty(r)
                | Axiom::ReflexiveObjectProperty(r)
                | Axiom::IrreflexiveObjectProperty(r)
                | Axiom::AsymmetricObjectProperty(r)
                | Axiom::FunctionalObjectProperty(r)
                | Axiom::InverseFunctionalObjectProperty(r) => {
                    register(*r, eq, &mut nodes);
                }
                Axiom::EquivalentObjectProperties(roles)
                | Axiom::DisjointObjectProperties(roles) => {
                    for r in roles {
                        register(*r, eq, &mut nodes);
                    }
                }
                Axiom::InverseObjectProperties(r, s) => {
                    register(*r, eq, &mut nodes);
                    register(*s, eq, &mut nodes);
                }
                Axiom::ObjectPropertyDomain(r, _) | Axiom::ObjectPropertyRange(r, _) => {
                    register(*r, eq, &mut nodes);
                }
                Axiom::ObjectPropertyAssertion(r, _, _)
                | Axiom::NegativeObjectPropertyAssertion(r, _, _) => {
                    register(*r, eq, &mut nodes);
                }
                _ => {}
            }
        }

        let mut supers: FxMap<Role, FxSet<Role>> = FxMap::default();
        for &node in &nodes {
            let mut reachable: FxSet<Role> = FxSet::default();
            reachable.insert(node);
            let mut worklist: Vec<Role> = vec![node];
            while let Some(s) = worklist.pop() {
                if let Some(succ) = adj.get(&s) {
                    for &n in succ {
                        if reachable.insert(n) {
                            worklist.push(n);
                        }
                    }
                }
            }
            supers.insert(node, reachable);
        }

        Self { supers }
    }

    /// Iterate the canonical super-roles of `r` (including `r` itself,
    /// via the reflexive closure). Returns an empty iterator for roles
    /// the closure was never built for.
    pub fn supers_of<'a>(
        &'a self,
        r: Role,
        eq: &EquivalenceTable,
    ) -> impl Iterator<Item = Role> + 'a {
        let canonical = eq.representative(r);
        self.supers
            .get(&canonical)
            .into_iter()
            .flat_map(|set| set.iter().copied())
    }

    /// `true` iff `super_role` is a (reflexive-transitive) super-role of
    /// `sub_role`. Both arguments are canonicalised before lookup.
    pub fn is_super(&self, super_role: Role, sub_role: Role, eq: &EquivalenceTable) -> bool {
        let sub = eq.representative(sub_role);
        let sup = eq.representative(super_role);
        if sub == sup {
            // Reflexivity: any role is its own super, even for roles not
            // in the closure (e.g., never mentioned in any inclusion).
            return true;
        }
        self.supers.get(&sub).is_some_and(|set| set.contains(&sup))
    }

    pub fn len(&self) -> usize {
        self.supers.len()
    }

    pub fn is_empty(&self) -> bool {
        self.supers.is_empty()
    }
}

fn register(r: Role, eq: &EquivalenceTable, nodes: &mut FxSet<Role>) {
    nodes.insert(eq.representative(r));
    nodes.insert(eq.representative(r.invert()));
}

fn add_inclusion(
    lhs: Role,
    rhs: Role,
    eq: &EquivalenceTable,
    adj: &mut FxMap<Role, FxSet<Role>>,
    nodes: &mut FxSet<Role>,
) {
    let l = eq.representative(lhs);
    let r = eq.representative(rhs);
    nodes.insert(l);
    nodes.insert(r);
    if l != r {
        adj.entry(l).or_default().insert(r);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compile_rbox;
    use sroiq_syntax::{Axiom, Ontology, Role, RoleName, SubRoleExpression};

    fn r(name: RoleName) -> Role {
        Role::Atomic(name)
    }
    fn intern(o: &mut Ontology, s: &str) -> RoleName {
        o.interner_mut().intern_role(s)
    }

    #[test]
    fn empty_ontology_has_empty_closure() {
        let o = Ontology::new();
        let c = compile_rbox(&o).unwrap();
        assert!(c.closure.is_empty());
        // A role unknown to the closure is reflexively its own super.
        let probe = r(RoleName::from_raw(0));
        assert!(c.closure.is_super(probe, probe, &c.equivalence));
    }

    #[test]
    fn direct_inclusion_recorded() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(c.closure.is_super(r(b), r(a), &c.equivalence));
        // Reverse direction is not (sub-role isn't super of its super).
        assert!(!c.closure.is_super(r(a), r(b), &c.equivalence));
    }

    #[test]
    fn transitive_chain_of_inclusions() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_r = intern(&mut o, "C");
        // A ⊑ B ⊑ C
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(b)),
            r(c_r),
        ));
        let c = compile_rbox(&o).unwrap();
        // A ⊑* C transitively.
        assert!(c.closure.is_super(r(c_r), r(a), &c.equivalence));
        assert!(c.closure.is_super(r(b), r(a), &c.equivalence));
        // C is not a super-role of itself's super-role chain backwards.
        assert!(!c.closure.is_super(r(a), r(c_r), &c.equivalence));
    }

    #[test]
    fn reflexivity_holds_for_known_roles() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(a),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(c.closure.is_super(r(a), r(a), &c.equivalence));
    }

    #[test]
    fn supers_of_includes_reflexive_self() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        let s: FxSet<Role> = c.closure.supers_of(r(a), &c.equivalence).collect();
        assert!(s.contains(&r(a)));
        assert!(s.contains(&r(b)));
        assert_eq!(s.len(), 2);
    }

    #[test]
    fn equivalent_roles_share_super_set() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_r = intern(&mut o, "C");
        // A ≡ B, both ⊑ C.
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(c_r),
        ));
        let c = compile_rbox(&o).unwrap();
        // Both A and B should report C as a super-role.
        assert!(c.closure.is_super(r(c_r), r(a), &c.equivalence));
        assert!(c.closure.is_super(r(c_r), r(b), &c.equivalence));
        // And A is super-of-B and vice versa (same equivalence class).
        assert!(c.closure.is_super(r(a), r(b), &c.equivalence));
        assert!(c.closure.is_super(r(b), r(a), &c.equivalence));
    }

    #[test]
    fn diamond_hierarchy() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_r = intern(&mut o, "C");
        let d = intern(&mut o, "D");
        // A ⊑ B, A ⊑ C, B ⊑ D, C ⊑ D — diamond.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(c_r),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(b)),
            r(d),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(c_r)),
            r(d),
        ));
        let c = compile_rbox(&o).unwrap();
        // A's supers: A, B, C, D.
        let supers: FxSet<Role> = c.closure.supers_of(r(a), &c.equivalence).collect();
        assert_eq!(supers.len(), 4);
        for x in [a, b, c_r, d] {
            assert!(supers.contains(&r(x)), "expected {x:?} in A's supers");
        }
        // B's supers: B, D (not A, not C).
        let bs: FxSet<Role> = c.closure.supers_of(r(b), &c.equivalence).collect();
        assert_eq!(bs.len(), 2);
        assert!(bs.contains(&r(b)));
        assert!(bs.contains(&r(d)));
    }

    #[test]
    fn chain_axioms_do_not_create_inclusions() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_r = intern(&mut o, "C");
        // A ∘ B ⊑ C — chain, NOT an inclusion of A or B in C.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(b)]),
            r(c_r),
        ));
        let c = compile_rbox(&o).unwrap();
        // C is not a super-role of A or B by the inclusion relation.
        assert!(!c.closure.is_super(r(c_r), r(a), &c.equivalence));
        assert!(!c.closure.is_super(r(c_r), r(b), &c.equivalence));
    }

    #[test]
    fn determinism_closure_construction() {
        let build = || {
            let mut o = Ontology::new();
            let a = intern(&mut o, "A");
            let b = intern(&mut o, "B");
            let c_r = intern(&mut o, "C");
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(r(a)),
                r(b),
            ));
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(r(b)),
                r(c_r),
            ));
            o
        };
        let c1 = compile_rbox(&build()).unwrap();
        let c2 = compile_rbox(&build()).unwrap();
        // The closure FxMap iterates in insertion order; comparing
        // entries directly catches any reordering across runs.
        let e1: Vec<(Role, Vec<Role>)> = c1
            .closure
            .supers
            .iter()
            .map(|(k, v)| (*k, v.iter().copied().collect()))
            .collect();
        let e2: Vec<(Role, Vec<Role>)> = c2
            .closure
            .supers
            .iter()
            .map(|(k, v)| (*k, v.iter().copied().collect()))
            .collect();
        assert_eq!(e1, e2);
    }
}
