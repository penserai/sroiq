//! Role equivalence classes.
//!
//! SROIQ permits role axioms that make distinct role names denote the same
//! role extension:
//!
//! - `EquivalentObjectProperties(R, S)` — `R ≡ S`.
//! - `InverseObjectProperties(R, S)` — `R ≡ S⁻`.
//! - `SymmetricObjectProperty(R)` — `R ≡ R⁻`.
//! - Ordinary inclusion cycles, such as `R ⊑ S` and `S ⊑ R`.
//!
//! For the regularity check (and any later analysis whose correctness
//! depends on a strict order ≺), equivalent roles must be treated as a
//! single node — otherwise the cyclic constraint `R ⊑ S, S ⊑ R` from a
//! plain `R ≡ S` would (incorrectly) be flagged as non-regular.
//!
//! [`EquivalenceTable`] computes the equivalence-closure once and exposes
//! a deterministic representative per class.
//!
//! # Inverse propagation
//!
//! A pair `R ≡ S` semantically implies `R⁻ ≡ S⁻`; `Inverse(R, S)` implies
//! both `R ≡ S⁻` *and* `R⁻ ≡ S`. The builder records both directions
//! explicitly so downstream consumers (chain shape check, NFA construction)
//! can canonicalize without thinking about inverses.
//!
//! # Determinism
//!
//! - The directed inclusion graph is insertion-ordered.
//! - Strongly connected components identify mutual inclusion; chain
//!   components are never interpreted as ordinary inclusions.
//! - The class representative is the [`Ord`]-minimum role in the class —
//!   stable regardless of iteration order.

use crate::regularity::{RoleGraph, tarjan_scc};
use sroiq_syntax::{Axiom, FxMap, Ontology, Role, SubRoleExpression};

/// Equivalence relation over [`Role`]s induced by an ontology's RBox.
///
/// Constructed by [`EquivalenceTable::from_ontology`]; lookups are read-only
/// after construction so the same table can be shared across analyses.
#[derive(Default, Debug, Clone)]
pub struct EquivalenceTable {
    /// Maps every role mentioned by an equivalence axiom (and its
    /// implied-by-inverse counterpart) to the canonical representative of
    /// its equivalence class. Roles never mentioned by an equivalence
    /// axiom are absent — `representative()` falls through to identity for
    /// those.
    rep: FxMap<Role, Role>,
}

impl EquivalenceTable {
    pub fn new() -> Self {
        Self::default()
    }

    /// Build the equivalence closure from a pre-filtered slice of
    /// role-relevant axioms (typically produced by `compile_rbox`'s
    /// up-front filter). Avoids the full O(|ontology.axioms|) walk
    /// when the ontology is ABox-heavy.
    pub fn from_role_axioms(role_axioms: &[(sroiq_syntax::AxiomId, &Axiom)]) -> Self {
        Self::build(role_axioms.iter().map(|(_, a)| *a))
    }

    /// Internal builder shared by [`Self::from_ontology`] and
    /// [`Self::from_role_axioms`]. Iterates `axioms` and applies the
    /// inclusion-collection + strongly-connected-component algorithm. Both
    /// callers feed the same shape of data — the difference is just
    /// whether the iterator has been pre-filtered to role-relevant
    /// axioms.
    fn build<'a>(axioms: impl Iterator<Item = &'a Axiom>) -> Self {
        let mut graph = RoleGraph::new();
        let connect = |a: Role, b: Role, graph: &mut RoleGraph| {
            graph.add_node(a);
            graph.add_node(b);
            graph.add_constraint(a, b);
            graph.add_constraint(b, a);
        };
        for axiom in axioms {
            match axiom {
                Axiom::EquivalentObjectProperties(roles) if roles.len() >= 2 => {
                    for &role in &roles[1..] {
                        connect(roles[0], role, &mut graph);
                        connect(roles[0].invert(), role.invert(), &mut graph);
                    }
                }
                Axiom::InverseObjectProperties(r, s) => {
                    connect(*r, s.invert(), &mut graph);
                    connect(r.invert(), *s, &mut graph);
                }
                Axiom::SymmetricObjectProperty(r) => {
                    connect(*r, r.invert(), &mut graph);
                }
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(sub), sup) => {
                    // Mutual ordinary inclusions imply equality of extensions.
                    // Mirror orientation only: R⊑S entails R⁻⊑S⁻, not R⁻⊑S.
                    graph.add_node(*sub);
                    graph.add_node(*sup);
                    graph.add_node(sub.invert());
                    graph.add_node(sup.invert());
                    graph.add_constraint(*sub, *sup);
                    graph.add_constraint(sub.invert(), sup.invert());
                }
                Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), sup)
                    if chain.len() == 1 =>
                {
                    graph.add_node(chain[0]);
                    graph.add_node(*sup);
                    graph.add_node(chain[0].invert());
                    graph.add_node(sup.invert());
                    graph.add_constraint(chain[0], *sup);
                    graph.add_constraint(chain[0].invert(), sup.invert());
                }
                // Composition does not imply equality of its component roles.
                _ => {}
            }
        }
        let mut rep: FxMap<Role, Role> = FxMap::default();
        for mut component in tarjan_scc(&graph) {
            component.sort_unstable();
            let representative = component[0];
            for role in component {
                rep.insert(role, representative);
            }
        }
        Self { rep }
    }

    /// Build the equivalence closure for `ontology`.
    pub fn from_ontology(ontology: &Ontology) -> Self {
        Self::build(ontology.axioms().map(|(_, a)| a))
    }

    /// Canonical representative of `r`'s equivalence class. Roles outside
    /// any equivalence axiom map to themselves.
    #[inline]
    pub fn representative(&self, r: Role) -> Role {
        self.rep.get(&r).copied().unwrap_or(r)
    }

    /// `true` if `a` and `b` belong to the same equivalence class.
    #[inline]
    pub fn equivalent(&self, a: Role, b: Role) -> bool {
        self.representative(a) == self.representative(b)
    }

    /// Iterate equivalence classes whose size is > 1, paired with their
    /// representative. Useful for diagnostics.
    pub fn nontrivial_classes(&self) -> impl Iterator<Item = (Role, Vec<Role>)> + '_ {
        let mut groups: FxMap<Role, Vec<Role>> = FxMap::default();
        for (r, rep) in &self.rep {
            groups.entry(*rep).or_default().push(*r);
        }
        groups
            .into_iter()
            .filter(|(_, members)| members.len() > 1)
            .map(|(rep, mut members)| {
                members.sort_unstable();
                (rep, members)
            })
    }

    pub fn is_empty(&self) -> bool {
        self.rep.is_empty()
    }

    pub fn len(&self) -> usize {
        self.rep.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::RoleName;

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
    fn empty_ontology_yields_empty_table() {
        let o = Ontology::new();
        let table = EquivalenceTable::from_ontology(&o);
        assert!(table.is_empty());
    }

    #[test]
    fn equivalent_two_roles_share_class() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        let table = EquivalenceTable::from_ontology(&o);
        assert!(table.equivalent(r(a), r(b)));
        // Inverses are also equivalent.
        assert!(table.equivalent(rinv(a), rinv(b)));
        // But forward and inverse are NOT (no symmetry implied).
        assert!(!table.equivalent(r(a), rinv(a)));
    }

    #[test]
    fn equivalence_is_transitive() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c = intern(&mut o, "C");
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(b), r(c)]));
        let table = EquivalenceTable::from_ontology(&o);
        assert!(table.equivalent(r(a), r(c)));
    }

    #[test]
    fn inverse_axiom_unions_both_directions() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        // Inverse(A, B) means A ≡ B⁻ AND A⁻ ≡ B.
        o.add_axiom(Axiom::InverseObjectProperties(r(a), r(b)));
        let table = EquivalenceTable::from_ontology(&o);
        assert!(table.equivalent(r(a), rinv(b)));
        assert!(table.equivalent(rinv(a), r(b)));
        // Forward A and forward B are NOT equivalent (only via inversion).
        assert!(!table.equivalent(r(a), r(b)));
    }

    #[test]
    fn symmetric_axiom_unifies_role_with_its_inverse() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        o.add_axiom(Axiom::SymmetricObjectProperty(r(a)));
        let table = EquivalenceTable::from_ontology(&o);
        assert!(table.equivalent(r(a), rinv(a)));
    }

    #[test]
    fn role_outside_axioms_is_its_own_representative() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        let c = intern(&mut o, "C");
        let table = EquivalenceTable::from_ontology(&o);
        // C wasn't in any equivalence axiom — `representative` returns it.
        assert_eq!(table.representative(r(c)), r(c));
        // A and B share a representative.
        assert_eq!(table.representative(r(a)), table.representative(r(b)));
    }

    #[test]
    fn representative_is_ord_minimum_of_class() {
        let mut o = Ontology::new();
        // Intern in a deliberately non-sorted order so the class members
        // have arbitrary internal IDs; the representative should still be
        // the Ord-minimum, not just the first inserted.
        let z = intern(&mut o, "Z");
        let a = intern(&mut o, "A");
        let m = intern(&mut o, "M");
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(z), r(a), r(m)]));
        let table = EquivalenceTable::from_ontology(&o);
        let rep = table.representative(r(z));
        // All three should have the same rep, and it should be the Ord-min
        // of {Atomic(z), Atomic(a), Atomic(m)}.
        let mut all = [r(z), r(a), r(m)];
        all.sort_unstable();
        assert_eq!(rep, all[0]);
        assert_eq!(table.representative(r(a)), rep);
        assert_eq!(table.representative(r(m)), rep);
    }

    #[test]
    fn nontrivial_classes_lists_only_multi_member_groups() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c = intern(&mut o, "C");
        let d = intern(&mut o, "D");
        // Two equivalence classes: {A,B} and {C,D}.
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(c), r(d)]));
        let table = EquivalenceTable::from_ontology(&o);
        let classes: Vec<_> = table.nontrivial_classes().collect();
        // Both forward classes plus both inverse classes — 4 total.
        assert_eq!(classes.len(), 4);
        // Each class has exactly two members.
        for (_, members) in classes {
            assert_eq!(members.len(), 2);
        }
    }

    #[test]
    fn from_ontology_is_deterministic() {
        let build = || {
            let mut o = Ontology::new();
            let a = intern(&mut o, "A");
            let b = intern(&mut o, "B");
            let c = intern(&mut o, "C");
            o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
            o.add_axiom(Axiom::InverseObjectProperties(r(b), r(c)));
            o
        };
        let t1 = EquivalenceTable::from_ontology(&build());
        let t2 = EquivalenceTable::from_ontology(&build());
        for r in [
            r(RoleName::from_raw(0)),
            r(RoleName::from_raw(1)),
            r(RoleName::from_raw(2)),
            rinv(RoleName::from_raw(0)),
            rinv(RoleName::from_raw(1)),
            rinv(RoleName::from_raw(2)),
        ] {
            assert_eq!(t1.representative(r), t2.representative(r));
        }
    }
}
