use super::{certificate::*, *};
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, Role};
use std::collections::BTreeSet;

fn fixture() -> (Arc<Ontology>, [ConceptName; 4]) {
    let mut o = Ontology::new();
    let [u, a, b, c] = ["U", "A", "B", "C"].map(|iri| o.interner_mut().intern_concept(iri));
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let s = Role::Atomic(o.interner_mut().intern_role("s"));
    let t = Role::Atomic(o.interner_mut().intern_role("t"));
    let slots = ["one", "two", "three"]
        .map(|iri| Concept::Nominal(o.interner_mut().intern_individual(iri)));
    o.extend_axioms([
        Axiom::EquivalentClasses(vec![
            Concept::Named(u),
            Concept::or([Concept::Named(b), Concept::Named(c)]),
        ]),
        Axiom::DisjointClasses(vec![Concept::Named(b), Concept::Named(c)]),
        Axiom::SubClassOf(Concept::Named(u), Concept::exists(r, Concept::Named(a))),
        Axiom::InverseFunctionalObjectProperty(r),
        Axiom::SubClassOf(Concept::Named(a), Concept::exists(s, Concept::Named(b))),
        Axiom::InverseFunctionalObjectProperty(s),
        Axiom::SubClassOf(Concept::Named(a), Concept::or(slots)),
        Axiom::SubClassOf(Concept::Named(b), Concept::exists(t, Concept::Named(c))),
    ]);
    (Arc::new(o), [u, a, b, c])
}

#[test]
fn injection_does_not_require_forward_functionality_and_empty_lemmas_propagate() {
    let (source, classes) = fixture();
    let analysis = derive(source.clone(), Limits::default());
    assert_eq!(analysis.empty.len(), 4);
    assert_eq!(analysis.statistics.rejected, 0);
    for class in classes {
        let verified = &analysis.empty[&class];
        assert_eq!(verified.class(), class);
        assert!(verify::verify(&source, verified.certificate().clone(), Limits::default()).is_ok());
    }
}

#[test]
fn deleted_required_premises_remove_the_cancelled_lemma() {
    let (source, [_, _, _, c]) = fixture();
    let analysis = derive(source.clone(), Limits::default());
    let support = analysis.empty[&c].support();
    assert_eq!(support.len(), 7);
    for removed in support {
        let mut reduced = Ontology::with_interner(source.interner().clone());
        reduced.extend_axioms(
            source
                .axioms()
                .filter(|(id, _)| id != removed)
                .map(|(_, a)| a.clone()),
        );
        assert!(
            !derive(Arc::new(reduced), Limits::default())
                .empty
                .contains_key(&c),
            "removed {removed:?}"
        );
    }
}

#[test]
fn infinite_negative_control_declines_finite_cancellation() {
    let (source, _) = fixture();
    let mut unbounded = Ontology::with_interner(source.interner().clone());
    unbounded.extend_axioms(
        source
            .axioms()
            .filter(|(id, _)| id.as_u32() != 6)
            .map(|(_, a)| a.clone()),
    );
    // Countable U=B disjoint-union C injects into countable A and B.
    // Countable B can also inject into countable C; all can be nonempty.
    // No finite-model-search failure can replace the deleted finite bound.
    assert!(
        derive(Arc::new(unbounded), Limits::default())
            .empty
            .is_empty()
    );
}

#[test]
fn aliases_are_upper_bounds_without_a_unique_name_assumption() {
    let (source, [_, a, _, _]) = fixture();
    let mut o = (*source).clone();
    let names: Vec<_> = ["one", "two", "three"]
        .map(|iri| o.interner_mut().intern_individual(iri))
        .into();
    o.add_axiom(Axiom::SameIndividual(names));
    let analysis = derive(Arc::new(o), Limits::default());
    assert_eq!(
        analysis.empty[&a]
            .certificate()
            .cancellation
            .finite_bound
            .upper,
        3
    );
}

#[test]
fn inverse_role_expressions_and_one_explicit_alias_replay() {
    let (source, [_, _, _, c]) = fixture();
    let r = source.interner().get_role("r").unwrap();
    for encoding in 0..3 {
        let mut o = Ontology::with_interner(source.interner().clone());
        let partner = Role::Atomic(o.interner_mut().intern_role("partner"));
        for (id, axiom) in source.axioms() {
            match (id.as_u32(), encoding) {
                (2, 0) => {
                    o.add_axiom(Axiom::SubClassOf(
                        Concept::Named(ConceptName::from_raw(0)),
                        Concept::exists(Role::Inverse(r), Concept::Named(ConceptName::from_raw(1))),
                    ));
                }
                (3, 0) => {
                    o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r)));
                }
                (3, 1) => {
                    o.add_axiom(Axiom::FunctionalObjectProperty(Role::Inverse(r)));
                }
                (3, 2) => {
                    o.add_axiom(Axiom::FunctionalObjectProperty(partner));
                }
                _ => {
                    o.add_axiom(axiom.clone());
                }
            }
        }
        if encoding == 2 {
            o.add_axiom(Axiom::InverseObjectProperties(Role::Atomic(r), partner));
        }
        let o = Arc::new(o);
        let analysis = derive(o.clone(), Limits::default());
        assert!(analysis.empty.contains_key(&c), "encoding {encoding}");
        assert!(
            verify::verify(
                &o,
                analysis.empty[&c].certificate().clone(),
                Limits::default()
            )
            .is_ok()
        );
    }
}

#[test]
fn certificate_corruption_and_budgets_cannot_create_a_lemma() {
    let (source, [u, a, b, c]) = fixture();
    let analysis = derive(source.clone(), Limits::default());
    let valid = analysis.empty[&c].certificate().clone();
    let mut corrupt = Vec::new();
    let mut x = valid.clone();
    x.source = Arc::new((*source).clone());
    corrupt.push(x);
    let mut x = valid.clone();
    x.claim = a;
    corrupt.push(x);
    let mut x = valid.clone();
    x.claim = ConceptName::from_raw(u32::MAX);
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.empty_member = b;
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.finite_bound.upper = u64::MAX;
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.finite_bound.class = u;
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.finite_bound.implication.direction = Direction::Reverse;
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.finite_bound.implication.conjuncts.push(0);
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.union.members.push(b);
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.union.members.swap(0, 1);
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.union.disjointness[0] = AxiomId::from_raw(0);
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.finite_path.clear();
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.cancellation_path.pop();
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.cancellation_path[0].requirement.from = a;
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.cancellation_path[0].requirement.to = c;
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.cancellation_path[0].requirement.role = x.cancellation.cancellation_path[0]
        .requirement
        .role
        .map(Role::invert);
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.cancellation_path[0]
        .injectivity
        .as_mut()
        .unwrap()
        .characteristic = AxiomId::from_raw(0);
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation.cancellation_path[0]
        .injectivity
        .as_mut()
        .unwrap()
        .inverse = Some(AxiomId::from_raw(0));
    corrupt.push(x);
    let mut x = valid.clone();
    x.cancellation
        .cancellation_path
        .push(x.cancellation.cancellation_path[0].clone());
    corrupt.push(x);
    let mut x = analysis.empty[&b].certificate().clone();
    x.propagation.push(x.propagation[0].clone());
    corrupt.push(x);
    for (index, candidate) in corrupt.into_iter().enumerate() {
        assert!(
            verify::verify(&source, candidate, Limits::default()).is_err(),
            "mutation {index}"
        );
    }
    for limits in [
        Limits {
            work: 0,
            ..Limits::default()
        },
        Limits {
            sets: 0,
            ..Limits::default()
        },
        Limits {
            facts: 0,
            ..Limits::default()
        },
        Limits {
            axioms: 0,
            ..Limits::default()
        },
    ] {
        let result = derive(source.clone(), limits);
        assert!(result.empty.is_empty());
        assert!(result.statistics.budget_miss);
    }
    assert_eq!(
        verify::verify(
            &source,
            valid,
            Limits {
                certificate_steps: 0,
                ..Limits::default()
            }
        )
        .unwrap_err(),
        verify::Rejected::Budget
    );
}

/// Independent tiny interpretation evaluator, separate from extraction/replay.
fn extension(c: &Concept, sets: &[u8], edges: &[u16], names: &[usize], n: usize) -> u8 {
    let domain = (1u8 << n) - 1;
    match c {
        Concept::Named(c) => sets[c.as_u32() as usize],
        Concept::Nominal(o) => 1 << names[o.as_u32() as usize],
        Concept::Or(cs) => cs
            .iter()
            .fold(0, |mask, c| mask | extension(c, sets, edges, names, n)),
        Concept::And(cs) => cs
            .iter()
            .fold(domain, |mask, c| mask & extension(c, sets, edges, names, n)),
        Concept::Exists(r, c) | Concept::AtLeast(1, r, c) => {
            let filler = extension(c, sets, edges, names, n);
            (0..n)
                .filter(|&x| (0..n).any(|y| filler & (1 << y) != 0 && has_edge(*r, x, y, edges, n)))
                .fold(0, |mask, x| mask | 1 << x)
        }
        Concept::AtLeast(k, r, c) => {
            let filler = extension(c, sets, edges, names, n);
            (0..n)
                .filter(|&x| {
                    (0..n)
                        .filter(|&y| filler & (1 << y) != 0 && has_edge(*r, x, y, edges, n))
                        .count()
                        >= *k as usize
                })
                .fold(0, |mask, x| mask | 1 << x)
        }
        _ => panic!("unsupported test expression {c:?}"),
    }
}

fn has_edge(r: Role, x: usize, y: usize, edges: &[u16], n: usize) -> bool {
    match r {
        Role::Atomic(r) => edges[r.as_u32() as usize] & (1 << (x * n + y)) != 0,
        Role::Inverse(r) => edges[r.as_u32() as usize] & (1 << (y * n + x)) != 0,
        Role::Top => true,
    }
}

fn holds(axiom: &Axiom, sets: &[u8], edges: &[u16], names: &[usize], n: usize) -> bool {
    match axiom {
        Axiom::SubClassOf(a, b) => {
            extension(a, sets, edges, names, n) & !extension(b, sets, edges, names, n) == 0
        }
        Axiom::EquivalentClasses(cs) => cs.windows(2).all(|p| {
            extension(&p[0], sets, edges, names, n) == extension(&p[1], sets, edges, names, n)
        }),
        Axiom::DisjointClasses(cs) => cs.iter().enumerate().all(|(i, a)| {
            cs[i + 1..].iter().all(|b| {
                extension(a, sets, edges, names, n) & extension(b, sets, edges, names, n) == 0
            })
        }),
        Axiom::InverseFunctionalObjectProperty(r) => {
            (0..n).all(|y| (0..n).filter(|&x| has_edge(*r, x, y, edges, n)).count() <= 1)
        }
        Axiom::FunctionalObjectProperty(r) => {
            (0..n).all(|x| (0..n).filter(|&y| has_edge(*r, x, y, edges, n)).count() <= 1)
        }
        Axiom::InverseObjectProperties(a, b) => (0..n)
            .all(|x| (0..n).all(|y| has_edge(*a, x, y, edges, n) == has_edge(*b, y, x, edges, n))),
        _ => panic!("unsupported test axiom {axiom:?}"),
    }
}

#[test]
fn extracted_injections_hold_in_exhaustive_small_interpretations() {
    for kind in 0..5 {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        let s = Role::Atomic(o.interner_mut().intern_role("s"));
        let requirement = match kind {
            0 => Concept::Named(b),
            1 => Concept::at_least(2, r, Concept::Named(b)),
            2 => Concept::exists(r.invert(), Concept::Named(b)),
            _ => Concept::exists(r, Concept::Named(b)),
        };
        o.add_axiom(Axiom::SubClassOf(Concept::Named(a), requirement));
        match kind {
            1 | 3 => {
                o.add_axiom(Axiom::InverseFunctionalObjectProperty(r));
            }
            2 => {
                o.add_axiom(Axiom::FunctionalObjectProperty(r));
            }
            4 => {
                o.add_axiom(Axiom::FunctionalObjectProperty(s));
                o.add_axiom(Axiom::InverseObjectProperties(r, s));
            }
            _ => {}
        }
        let ledger = extract::extract(&o, Limits::default()).unwrap();
        assert_eq!(ledger.injections.len(), 1);
        let n = 2;
        for aset in 0u8..4 {
            for bset in 0u8..4 {
                for re in 0u16..16 {
                    for se in 0u16..16 {
                        let sets = [aset, bset];
                        let edges = [re, se];
                        if o.axioms_slice()
                            .iter()
                            .all(|ax| holds(ax, &sets, &edges, &[], n))
                        {
                            assert!(
                                aset.count_ones() <= bset.count_ones(),
                                "encoding {kind}, {sets:?}, {edges:?}"
                            );
                        }
                    }
                }
            }
        }
    }
    // Existence alone allows distinct sources to share a target.
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("A");
    let b = o.interner_mut().intern_concept("B");
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    o.add_axiom(Axiom::SubClassOf(
        Concept::Named(a),
        Concept::exists(r, Concept::Named(b)),
    ));
    assert!(
        extract::extract(&o, Limits::default())
            .unwrap()
            .injections
            .is_empty()
    );
    assert!(holds(&o.axioms_slice()[0], &[3, 1], &[0b0101], &[], 2));
}

#[test]
fn bounds_and_disjoint_union_extraction_hold_without_distinct_names() {
    let mut o = Ontology::new();
    let u = o.interner_mut().intern_concept("U");
    let b = o.interner_mut().intern_concept("B");
    let c = o.interner_mut().intern_concept("C");
    let one = o.interner_mut().intern_individual("one");
    let two = o.interner_mut().intern_individual("two");
    o.extend_axioms([
        Axiom::SubClassOf(
            Concept::Named(u),
            Concept::or([
                Concept::Nominal(one),
                Concept::or([Concept::Nominal(two), Concept::Nominal(one)]),
            ]),
        ),
        Axiom::EquivalentClasses(vec![
            Concept::or([Concept::Named(b), Concept::Named(c)]),
            Concept::Named(u),
        ]),
        Axiom::DisjointClasses(vec![Concept::Named(b), Concept::Named(c)]),
    ]);
    let ledger = extract::extract(&o, Limits::default()).unwrap();
    assert_eq!(ledger.bounds[0].upper, 2);
    assert_eq!(ledger.unions.len(), 1);
    let mut aliased_nonempty = false;
    for us in 0u8..8 {
        for bs in 0u8..8 {
            for cs in 0u8..8 {
                for x in 0..3 {
                    for y in 0..3 {
                        let sets = [us, bs, cs];
                        let names = [x, y];
                        if o.axioms_slice()
                            .iter()
                            .all(|ax| holds(ax, &sets, &[], &names, 3))
                        {
                            assert!(us.count_ones() <= 2);
                            assert_eq!(us.count_ones(), bs.count_ones() + cs.count_ones());
                            if x == y && us != 0 {
                                aliased_nonempty = true;
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(aliased_nonempty);
    let malformed = Axiom::EquivalentClasses(vec![
        Concept::Named(u),
        Concept::or([Concept::Named(b), Concept::Named(b)]),
    ]);
    o.add_axiom(malformed);
    assert_eq!(
        extract::extract(&o, Limits::default())
            .unwrap()
            .unions
            .len(),
        1
    );
    assert_eq!(
        ledger.unions[0]
            .members
            .iter()
            .copied()
            .collect::<BTreeSet<_>>()
            .len(),
        2
    );
}
