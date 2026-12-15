//! Structural "told" facts extracted directly from the axiom set
//! (PLAN §3 Phase 6 — Enhanced Traversal foundation).
//!
//! Many subsumption relationships are *told* — they're written into
//! the ontology directly as `SubClassOf`, `EquivalentClasses`, or
//! `DisjointClasses` axioms — and don't need a reasoner round-trip to
//! verify. Pulling those edges out before classification lets the
//! reasoner skip the easy cases and focus its sat queries on the
//! non-obvious ones, which is the difference between O(N²) sat queries
//! and something practical on real ontologies.
//!
//! # Scope
//!
//! - `A ⊑ B` for atomic `A`, atomic `B` → told subsumption.
//! - `A ⊑ B ⊓ C ⊓ ...` → A is told-subsumed by every named conjunct.
//! - `EquivalentClasses(...)` → mutual told subsumption between every
//!   pair, plus told subsumption from any named member to the named
//!   conjuncts of any `And`-shaped member.
//! - `DisjointClasses(...)` → every pair of named members is told-disjoint.
//! - `A ⊑ ⊥` (directly or via an `And` with ⊥) → A is told-unsatisfiable.
//!
//! Existentials, disjunctions, role restrictions: never told. The
//! told extractor errs on the side of "don't claim more than is
//! syntactically obvious" — anything missed will be picked up by the
//! sat-query fallback.
//!
//! # Determinism
//!
//! Iteration order over the [`Ontology`]'s axiom slice is preserved,
//! so a fixed ontology produces a byte-identical [`ToldFacts`] every
//! time. The transitive closure of `direct_supers` is computed by
//! BFS in insertion order.

use sroiq_syntax::{Axiom, Concept, ConceptName, FxMap, FxSet, Ontology};
use std::collections::BTreeSet;

/// Snapshot of the told subsumption / disjointness / unsat facts a
/// purely-syntactic scan can pull off `ontology`.
#[derive(Clone, Debug, Default)]
pub struct ToldFacts {
    /// Direct edges: `direct_supers[c]` ⊆ told supers of `c`. Not
    /// transitively closed; consult [`ToldFacts::is_told_subsumed`]
    /// for that.
    pub direct_supers: FxMap<ConceptName, FxSet<ConceptName>>,
    /// Transitive closure of `direct_supers`, indexed by sub. Computed
    /// once at extraction time so per-pair queries are O(log n).
    pub closure_supers: FxMap<ConceptName, BTreeSet<ConceptName>>,
    /// Concepts directly asserted `c ⊑ ⊥` (or via an `And` with ⊥).
    pub told_unsatisfiable: BTreeSet<ConceptName>,
    /// Pairs `(a, b)` with `a ≠ b` told disjoint. Symmetric, but we
    /// store both directions for O(1) lookup either way.
    pub told_disjoint: FxSet<(ConceptName, ConceptName)>,
}

impl ToldFacts {
    /// Pull every told fact off `ontology`.
    pub fn extract(ontology: &Ontology) -> Self {
        let mut direct_supers: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
        let mut told_unsatisfiable: BTreeSet<ConceptName> = BTreeSet::new();
        let mut told_disjoint: FxSet<(ConceptName, ConceptName)> = FxSet::default();

        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::SubClassOf(lhs, rhs) => {
                    if let Some(lhs_name) = atomic_concept(lhs) {
                        extract_told_supers(
                            rhs,
                            lhs_name,
                            &mut direct_supers,
                            &mut told_unsatisfiable,
                        );
                    }
                }
                Axiom::EquivalentClasses(parts) => {
                    // For each ordered pair (i, j), parts[i] ⊑ parts[j].
                    // If parts[i] is named, recurse into parts[j] to
                    // collect told-supers for it.
                    for (i, lhs) in parts.iter().enumerate() {
                        let Some(i_name) = atomic_concept(lhs) else {
                            continue;
                        };
                        for (j, rhs) in parts.iter().enumerate() {
                            if i == j {
                                continue;
                            }
                            extract_told_supers(
                                rhs,
                                i_name,
                                &mut direct_supers,
                                &mut told_unsatisfiable,
                            );
                        }
                    }
                }
                Axiom::DisjointClasses(parts) => {
                    let named: Vec<ConceptName> = parts.iter().filter_map(atomic_concept).collect();
                    for (i, &a) in named.iter().enumerate() {
                        for (j, &b) in named.iter().enumerate() {
                            if i != j {
                                told_disjoint.insert((a, b));
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        let closure_supers = transitive_closure(&direct_supers);

        Self {
            direct_supers,
            closure_supers,
            told_unsatisfiable,
            told_disjoint,
        }
    }

    /// `true` iff `sub ⊑ sup` is decidable from the told facts alone.
    ///
    /// Reflexive (`sub == sup` ⇒ `true`). Closes over the directly-told
    /// edges, so a chain `A ⊑ B ⊑ C` answers `is_told_subsumed(A, C) =
    /// true` without further inference.
    pub fn is_told_subsumed(&self, sub: ConceptName, sup: ConceptName) -> bool {
        if sub == sup {
            return true;
        }
        self.closure_supers
            .get(&sub)
            .map(|set| set.contains(&sup))
            .unwrap_or(false)
    }

    /// Merge SEMANTIC subsumption pairs (e.g. from the Horn-fragment
    /// saturation — "saturate once, probe the residue") into the told
    /// store and recompute the closure. Sound as long as every seeded
    /// pair is a real entailment of the ontology: consumers treat told
    /// subsumptions as probe-free verdicts.
    pub fn seed_subsumptions(
        &mut self,
        pairs: impl IntoIterator<Item = (ConceptName, ConceptName)>,
    ) {
        let mut changed = false;
        for (sub, sup) in pairs {
            if sub == sup {
                continue;
            }
            if self.direct_supers.entry(sub).or_default().insert(sup) {
                changed = true;
            }
        }
        if changed {
            self.closure_supers = transitive_closure(&self.direct_supers);
        }
    }

    /// Merge semantically-proven unsatisfiable concepts (same soundness
    /// contract as [`Self::seed_subsumptions`]).
    pub fn seed_unsatisfiable(&mut self, concepts: impl IntoIterator<Item = ConceptName>) {
        self.told_unsatisfiable.extend(concepts);
    }

    /// `true` iff `a` and `b` are told disjoint. Symmetric.
    pub fn is_told_disjoint(&self, a: ConceptName, b: ConceptName) -> bool {
        a != b && (self.told_disjoint.contains(&(a, b)) || self.told_disjoint.contains(&(b, a)))
    }

    /// `true` when disjointness follows from told superclass closure.
    ///
    /// If `a ⊑ A`, `b ⊑ B`, and `DisjointClasses(A B)` is explicit,
    /// then `a` and `b` are disjoint as well. This is evaluated on demand to
    /// avoid materialising the potentially quadratic downward closure of every
    /// disjoint pair in large ontologies.
    pub fn is_told_disjoint_via_supers(&self, a: ConceptName, b: ConceptName) -> bool {
        if self.is_told_disjoint(a, b) {
            return true;
        }
        let a_supers = self.closure_supers.get(&a);
        let b_supers = self.closure_supers.get(&b);
        if a_supers.is_some_and(|supers| {
            supers
                .iter()
                .any(|&a_super| self.is_told_disjoint(a_super, b))
        }) || b_supers.is_some_and(|supers| {
            supers
                .iter()
                .any(|&b_super| self.is_told_disjoint(a, b_super))
        }) {
            return true;
        }
        a_supers.is_some_and(|a_supers| {
            b_supers.is_some_and(|b_supers| {
                a_supers.iter().any(|&a_super| {
                    b_supers
                        .iter()
                        .any(|&b_super| self.is_told_disjoint(a_super, b_super))
                })
            })
        })
    }

    /// `true` iff the ontology directly asserts `c ⊑ ⊥`.
    pub fn is_told_unsatisfiable(&self, c: ConceptName) -> bool {
        self.told_unsatisfiable.contains(&c)
    }
}

/// If `c` is a named concept, return the [`ConceptName`]; otherwise
/// `None`. Used as a precondition filter for told-edge extraction.
fn atomic_concept(c: &Concept) -> Option<ConceptName> {
    match c {
        Concept::Named(n) => Some(*n),
        _ => None,
    }
}

/// Walk `rhs` for shapes that yield a told edge from `lhs_name`. Only
/// `Named` and `And`-of-named atoms produce edges; everything else
/// stays for the sat-query fallback.
fn extract_told_supers(
    rhs: &Concept,
    lhs_name: ConceptName,
    direct: &mut FxMap<ConceptName, FxSet<ConceptName>>,
    unsat: &mut BTreeSet<ConceptName>,
) {
    match rhs {
        Concept::Named(n) => {
            direct.entry(lhs_name).or_default().insert(*n);
        }
        Concept::And(parts) => {
            for p in parts {
                extract_told_supers(p, lhs_name, direct, unsat);
            }
        }
        Concept::Bottom => {
            unsat.insert(lhs_name);
        }
        // Top, Or, existentials, role restrictions, nominals, etc.:
        // not syntactically tellable.
        _ => {}
    }
}

/// BFS-based transitive closure of `direct`, keyed by start node.
fn transitive_closure(
    direct: &FxMap<ConceptName, FxSet<ConceptName>>,
) -> FxMap<ConceptName, BTreeSet<ConceptName>> {
    let mut closure: FxMap<ConceptName, BTreeSet<ConceptName>> = FxMap::default();
    for &start in direct.keys() {
        let mut reachable: BTreeSet<ConceptName> = BTreeSet::new();
        let mut frontier: Vec<ConceptName> = vec![start];
        while let Some(c) = frontier.pop() {
            if let Some(supers) = direct.get(&c) {
                for &s in supers {
                    if reachable.insert(s) && s != start {
                        frontier.push(s);
                    }
                }
            }
        }
        closure.insert(start, reachable);
    }
    closure
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::Axiom;

    fn cn(o: &mut Ontology, name: &str) -> ConceptName {
        o.interner_mut().intern_concept(name)
    }

    #[test]
    fn empty_ontology_has_no_told_facts() {
        let o = Ontology::new();
        let told = ToldFacts::extract(&o);
        assert!(told.direct_supers.is_empty());
        assert!(told.told_unsatisfiable.is_empty());
        assert!(told.told_disjoint.is_empty());
    }

    #[test]
    fn reflexivity_holds_for_unrelated_concepts() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let told = ToldFacts::extract(&o);
        assert!(told.is_told_subsumed(a, a));
    }

    #[test]
    fn direct_subclass_axiom_yields_told_subsumption() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let told = ToldFacts::extract(&o);
        assert!(told.is_told_subsumed(a, b));
        assert!(!told.is_told_subsumed(b, a));
    }

    #[test]
    fn chain_of_subclass_axioms_closes_transitively() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        let told = ToldFacts::extract(&o);
        assert!(told.is_told_subsumed(a, c));
    }

    #[test]
    fn intersection_rhs_yields_one_edge_per_named_conjunct() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        // A ⊑ B ⊓ C
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::and([Concept::named(b), Concept::named(c)]),
        ));
        let told = ToldFacts::extract(&o);
        assert!(told.is_told_subsumed(a, b));
        assert!(told.is_told_subsumed(a, c));
    }

    #[test]
    fn equivalence_yields_mutual_told_subsumption() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        let told = ToldFacts::extract(&o);
        assert!(told.is_told_subsumed(a, b));
        assert!(told.is_told_subsumed(b, a));
    }

    #[test]
    fn equivalence_with_intersection_carries_named_conjuncts_to_named_lhs() {
        // EquivalentClasses(A, B ⊓ C). Direction A ⊑ (B ⊓ C) gives
        // A⊑B and A⊑C as told edges. The reverse direction
        // (B ⊓ C) ⊑ A is NOT a told edge for B or C alone.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::and([Concept::named(b), Concept::named(c)]),
        ]));
        let told = ToldFacts::extract(&o);
        assert!(told.is_told_subsumed(a, b));
        assert!(told.is_told_subsumed(a, c));
        assert!(!told.is_told_subsumed(b, a));
        assert!(!told.is_told_subsumed(c, a));
    }

    #[test]
    fn subclass_of_bottom_marks_unsatisfiable() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Bottom));
        let told = ToldFacts::extract(&o);
        assert!(told.is_told_unsatisfiable(a));
    }

    #[test]
    fn disjoint_classes_axiom_yields_pairwise_told_disjoint() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
            Concept::named(c),
        ]));
        let told = ToldFacts::extract(&o);
        assert!(told.is_told_disjoint(a, b));
        assert!(told.is_told_disjoint(b, a));
        assert!(told.is_told_disjoint(a, c));
        assert!(told.is_told_disjoint(b, c));
        assert!(!told.is_told_disjoint(a, a));
    }

    #[test]
    fn told_disjointness_is_inherited_through_both_superclass_chains() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let a_super = cn(&mut o, "ASuper");
        let b = cn(&mut o, "B");
        let b_super = cn(&mut o, "BSuper");
        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(a), Concept::named(a_super)),
            Axiom::SubClassOf(Concept::named(b), Concept::named(b_super)),
            Axiom::DisjointClasses(vec![Concept::named(a_super), Concept::named(b_super)]),
        ]);
        let told = ToldFacts::extract(&o);
        assert!(!told.is_told_disjoint(a, b));
        assert!(told.is_told_disjoint_via_supers(a, b));
        assert!(told.is_told_disjoint_via_supers(a, b_super));
        assert!(told.is_told_disjoint_via_supers(a_super, b));
        assert!(!told.is_told_disjoint_via_supers(a, a_super));
    }

    #[test]
    fn existential_rhs_does_not_yield_told_edge() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("R");
        // A ⊑ ∃R.B — A is NOT told-subsumed by B (only by ⊤, vacuously).
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(b)),
        ));
        let told = ToldFacts::extract(&o);
        assert!(!told.is_told_subsumed(a, b));
    }
}
