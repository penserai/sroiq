//! Counterexamples from the September 2026 correctness audit.
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, Consistency, ReasonerSession};

fn check(o: Ontology, expected: Consistency) {
    assert_eq!(
        AlchReasoner::new(o.clone()).unwrap().check_consistency(),
        expected
    );
    assert_eq!(
        ReasonerSession::from_ontology(o)
            .unwrap()
            .check_consistency(),
        expected
    );
}

#[test]
fn complementary_qualified_zero_bounds_cover_every_successor() {
    for inverse in [false, true] {
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("r");
        let r = if inverse {
            Role::Inverse(r)
        } else {
            Role::Atomic(r)
        };
        let c = Concept::Named(o.interner_mut().intern_concept("C"));
        let a = o.interner_mut().intern_individual("a");
        for concept in [
            Concept::exists(r, Concept::Top),
            Concept::AtMost(0, r, Box::new(c.clone())),
            Concept::AtMost(0, r, Box::new(Concept::not(c))),
        ] {
            o.add_axiom(Axiom::ClassAssertion(concept, a));
        }
        check(o, Consistency::Inconsistent);
    }
}

#[test]
fn anonymous_merge_retries_the_compatible_pair() {
    for order in [[0, 1, 2], [2, 1, 0], [1, 0, 2]] {
        let mut o = Ontology::new();
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        let cs: Vec<_> = ["A", "B", "C"]
            .map(|c| Concept::Named(o.interner_mut().intern_concept(c)))
            .into();
        let a = o.interner_mut().intern_individual("a");
        o.add_axiom(Axiom::DisjointClasses(vec![cs[0].clone(), cs[1].clone()]));
        o.add_axiom(Axiom::DisjointClasses(vec![cs[1].clone(), cs[2].clone()]));
        for i in order {
            o.add_axiom(Axiom::ClassAssertion(Concept::exists(r, cs[i].clone()), a));
        }
        o.add_axiom(Axiom::ClassAssertion(
            Concept::AtMost(2, r, Box::new(Concept::Top)),
            a,
        ));
        check(o, Consistency::Consistent);
    }
}

#[test]
fn reused_and_fresh_minimum_witnesses_are_distinct() {
    let mut o = Ontology::new();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let c = Concept::Named(o.interner_mut().intern_concept("C"));
    let d = Concept::Named(o.interner_mut().intern_concept("D"));
    let a = o.interner_mut().intern_individual("a");
    o.add_axiom(Axiom::SubClassOf(c.clone(), d.clone()));
    for concept in [
        Concept::exists(r, c.clone()),
        Concept::AtLeast(2, r, Box::new(c)),
        Concept::AtMost(1, r, Box::new(d)),
    ] {
        o.add_axiom(Axiom::ClassAssertion(concept, a));
    }
    check(o, Consistency::Inconsistent);
}

#[test]
fn existing_nodes_are_allowed_to_denote_the_same_individual() {
    let mut o = Ontology::new();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let c = Concept::Named(o.interner_mut().intern_concept("C"));
    let a = o.interner_mut().intern_individual("a");
    let b = o.interner_mut().intern_individual("b");
    let d = o.interner_mut().intern_individual("d");
    for successor in [b, d] {
        o.add_axiom(Axiom::ObjectPropertyAssertion(r, a, successor));
        o.add_axiom(Axiom::ClassAssertion(c.clone(), successor));
    }
    o.add_axiom(Axiom::SameIndividual(vec![b, d]));
    o.add_axiom(Axiom::ClassAssertion(
        Concept::AtLeast(2, r, Box::new(c)),
        a,
    ));
    check(o, Consistency::Consistent);
}

#[test]
fn qualified_cardinality_agrees_with_exhaustive_finite_models() {
    // With ≤2 r.Thing, every model is represented by zero, one, or
    // two successor types. Each type independently decides C and D.
    // Enumerating these interpretations is independent of tableau rules.
    let mut worlds: Vec<Vec<u8>> = vec![vec![]];
    for a in 0..4 {
        worlds.push(vec![a]);
        for b in a..4 {
            worlds.push(vec![a, b]);
        }
    }
    for required in 0..16u8 {
        for code in 0..81u32 {
            let limits = [code % 3, code / 3 % 3, code / 9 % 3, code / 27];
            let satisfies = |world: &Vec<u8>| {
                (0..4).all(|literal| {
                    let count = world
                        .iter()
                        .filter(|&&ty| {
                            let positive = ty & (1 << (literal / 2)) != 0;
                            positive == (literal % 2 == 0)
                        })
                        .count() as u32;
                    count <= limits[literal] && (required & (1 << literal) == 0 || count > 0)
                })
            };
            let expected = if worlds.iter().any(satisfies) {
                Consistency::Consistent
            } else {
                Consistency::Inconsistent
            };
            let mut o = Ontology::new();
            let r = Role::Atomic(o.interner_mut().intern_role("r"));
            let c = Concept::Named(o.interner_mut().intern_concept("C"));
            let d = Concept::Named(o.interner_mut().intern_concept("D"));
            let a = o.interner_mut().intern_individual("a");
            o.add_axiom(Axiom::ClassAssertion(
                Concept::AtMost(2, r, Box::new(Concept::Top)),
                a,
            ));
            for (literal, target) in [c.clone(), Concept::not(c), d.clone(), Concept::not(d)]
                .into_iter()
                .enumerate()
            {
                o.add_axiom(Axiom::ClassAssertion(
                    Concept::AtMost(limits[literal], r, Box::new(target.clone())),
                    a,
                ));
                if required & (1 << literal) != 0 {
                    o.add_axiom(Axiom::ClassAssertion(Concept::exists(r, target), a));
                }
            }
            let actual = AlchReasoner::new(o).unwrap().check_consistency();
            assert_eq!(
                actual, expected,
                "existential mask={required}, bounds={limits:?}"
            );
        }
    }
}
