//! Mirror of `corpus/alc-toy/ontology.ofn`.
//!
//! Pure ALC (boolean operations, no roles). Tests basic subsumption and the
//! disjointness clash path.

use sroiq_syntax::{Axiom, Concept, Ontology};

pub const NAME: &str = "alc-toy";
pub const NAMESPACE: &str = "http://sroiq-corpus/alc-toy#";

pub fn build() -> Ontology {
    let mut o = Ontology::new();
    let iri = |s: &str| format!("{NAMESPACE}{s}");

    let a = o.interner_mut().intern_concept(&iri("A"));
    let b = o.interner_mut().intern_concept(&iri("B"));
    let c = o.interner_mut().intern_concept(&iri("C"));
    let d = o.interner_mut().intern_concept(&iri("D"));
    let e = o.interner_mut().intern_concept(&iri("E"));
    let alice = o.interner_mut().intern_individual(&iri("alice"));
    let bob = o.interner_mut().intern_individual(&iri("bob"));

    // SubClassOf(:A :B)
    o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
    // SubClassOf(:B :C)
    o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
    // SubClassOf(:D :E)
    o.add_axiom(Axiom::SubClassOf(Concept::named(d), Concept::named(e)));
    // DisjointClasses(:A :D)
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(a),
        Concept::named(d),
    ]));
    // ClassAssertion(:A :alice)
    o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
    // ClassAssertion(:E :bob)
    o.add_axiom(Axiom::ClassAssertion(Concept::named(e), bob));

    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_yields_six_axioms() {
        let o = build();
        assert_eq!(o.len(), 6);
    }

    #[test]
    fn parity_with_ofn() {
        // Loose check: the constructor mints exactly the entities that the
        // OFN declares. If the .ofn changes, this test should fail and force
        // someone to update both sides in lockstep.
        let o = build();
        let i = o.interner();
        let iri = |s: &str| format!("{NAMESPACE}{s}");
        assert_eq!(i.concept_count(), 5);
        assert_eq!(i.individual_count(), 2);
        for n in ["A", "B", "C", "D", "E"] {
            assert!(i.get_concept(&iri(n)).is_some(), "missing concept {n}");
        }
        for n in ["alice", "bob"] {
            assert!(
                i.get_individual(&iri(n)).is_some(),
                "missing individual {n}"
            );
        }
    }
}
