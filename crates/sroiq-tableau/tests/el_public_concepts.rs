use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology};
use sroiq_tableau::{ClassHierarchy, ReasonerSession, el};
use std::collections::BTreeSet;

fn sub(a: ConceptName, b: ConceptName) -> Axiom {
    Axiom::SubClassOf(Concept::Named(a), Concept::Named(b))
}
fn classify(ontology: &Ontology) -> ClassHierarchy {
    el::classify(ontology).expect("valid EL test ontology")
}
fn realize(ontology: &Ontology) -> sroiq_tableau::Realization {
    el::realize(ontology).expect("valid EL test ontology")
}
fn assert_same(a: &ClassHierarchy, b: &ClassHierarchy) {
    assert_eq!(a.concepts, b.concepts);
    assert_eq!(a.direct_subsumptions, b.direct_subsumptions);
    assert_eq!(a.equivalence_classes, b.equivalence_classes);
    assert_eq!(a.unsatisfiable, b.unsatisfiable);
}
fn closed(h: &ClassHierarchy) -> BTreeSet<(ConceptName, ConceptName)> {
    let mut pairs = h.direct_subsumptions.clone();
    for class in &h.equivalence_classes {
        for &a in class {
            for &b in class {
                pairs.insert((a, b));
            }
        }
    }
    for &a in &h.unsatisfiable {
        for &b in &h.concepts {
            pairs.insert((a, b));
        }
    }
    for &k in &h.concepts {
        for &a in &h.concepts {
            for &b in &h.concepts {
                if pairs.contains(&(a, k)) && pairs.contains(&(k, b)) {
                    pairs.insert((a, b));
                }
            }
        }
    }
    pairs.retain(|(a, b)| a != b);
    pairs
}

#[test]
fn projection_precedes_reduction_and_preserves_visible_realization() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let hidden = o
        .interner_mut()
        .intern_private_concept("__sroiq:concept:middle");
    let b = o.interner_mut().intern_concept("B");
    let hidden_eq = o
        .interner_mut()
        .intern_private_concept("__sroiq:concept:equivalent");
    let c = o.interner_mut().intern_concept("C");
    let x = o.interner_mut().intern_individual("x");
    let y = o.interner_mut().intern_individual("y");
    for ax in [
        sub(a, hidden),
        sub(hidden, b),
        sub(b, c),
        sub(a, hidden_eq),
        sub(hidden_eq, a),
        Axiom::ClassAssertion(Concept::Named(a), x),
        Axiom::ClassAssertion(Concept::Named(hidden), y),
    ] {
        o.add_axiom(ax);
    }
    assert!(el::classify_supported(&o));
    assert!(el::realize_supported(&o));
    let h = classify(&o);
    assert_eq!(h.concepts, vec![a, b, c]);
    assert_eq!(h.direct_subsumptions, BTreeSet::from([(a, b), (b, c)]));
    assert!(h.equivalence_classes.is_empty());
    assert!(h.unsatisfiable.is_empty());
    let expected = BTreeSet::from([(a, x), (b, y)]);
    assert_eq!(realize(&o).assertions, expected);
    let session = ReasonerSession::from_ontology(o).unwrap();
    assert_same(&session.classify().unwrap(), &h);
    assert_eq!(session.realize().unwrap().assertions, expected);
}

#[test]
fn incremental_public_closure_matches_all_three_node_graphs() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let hidden = o
        .interner_mut()
        .intern_private_concept("__sroiq:concept:middle");
    let b = o.interner_mut().intern_concept("B");
    let nodes = [a, hidden, b];
    let edges = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
    for mask in 0u32..64 {
        let mut ontology = o.clone();
        let mut frozen = el::ElSaturation::freeze(&ontology).expect("valid EL test ontology");
        let mut model = [[false; 3]; 3];
        let mut previous = BTreeSet::new();
        for (bit, &(from, to)) in edges.iter().enumerate() {
            if mask & (1 << bit) == 0 {
                continue;
            }
            model[from][to] = true;
            for k in 0..3 {
                for i in 0..3 {
                    for j in 0..3 {
                        model[i][j] |= model[i][k] && model[k][j];
                    }
                }
            }
            let expected: BTreeSet<_> = [(0, 2), (2, 0)]
                .into_iter()
                .filter(|&(i, j)| model[i][j])
                .map(|(i, j)| (nodes[i], nodes[j]))
                .collect();
            let ax = sub(nodes[from], nodes[to]);
            let delta = frozen.update_with_axiom(ax.clone()).unwrap();
            ontology.add_axiom(ax);
            assert_eq!(
                delta.new_subsumptions,
                expected.difference(&previous).copied().collect(),
                "mask={mask}, bit={bit}"
            );
            let h = frozen.classify_now();
            assert_eq!(h.concepts, vec![a, b]);
            assert_eq!(closed(&h), expected);
            assert_same(&h, &classify(&ontology));
            previous = expected;
        }
    }
}

#[test]
fn incremental_bottom_deltas_filter_reserved_slots() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let hidden = o
        .interner_mut()
        .intern_private_concept("__sroiq:concept:bottom");
    let b = o.interner_mut().intern_concept("B");
    o.add_axiom(sub(a, hidden));
    let mut frozen = el::ElSaturation::freeze(&o).expect("valid EL test ontology");
    let bottom = Axiom::SubClassOf(Concept::Named(hidden), Concept::Bottom);
    let delta = frozen.update_with_axiom(bottom.clone()).unwrap();
    assert_eq!(delta.new_subsumptions, BTreeSet::from([(a, b)]));
    o.add_axiom(bottom);
    let h = frozen.classify_now();
    assert_eq!(h.concepts, vec![a, b]);
    assert_eq!(h.unsatisfiable, BTreeSet::from([a]));
    assert_same(&h, &classify(&o));
}

#[test]
fn empty_and_internal_only_signatures_have_empty_public_results() {
    for internal in [false, true] {
        let mut o = Ontology::new();
        if internal {
            let hidden = o
                .interner_mut()
                .intern_private_concept("__sroiq:concept:only");
            let x = o.interner_mut().intern_individual("x");
            o.add_axiom(Axiom::ClassAssertion(Concept::Named(hidden), x));
        }
        assert!(el::classify_supported(&o));
        let h = classify(&o);
        assert!(h.concepts.is_empty());
        assert!(h.direct_subsumptions.is_empty());
        assert!(h.equivalence_classes.is_empty());
        assert!(h.unsatisfiable.is_empty());
        assert!(realize(&o).assertions.is_empty());
        assert_same(
            &el::ElSaturation::freeze(&o)
                .expect("valid EL test ontology")
                .classify_now(),
            &h,
        );
    }
}
