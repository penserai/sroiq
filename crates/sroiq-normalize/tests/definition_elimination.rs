use sroiq_normalize::definitions::{DefinitionLimits, prepare};
use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology, Role, RoleName,
};
use std::collections::BTreeSet;

fn fixture() -> (Ontology, [ConceptName; 4]) {
    let mut ontology = Ontology::new();
    let names = ["A", "B", "C", "D"].map(|iri| ontology.interner_mut().intern_concept(iri));
    (ontology, names)
}

#[test]
fn aliases_multiple_definitions_reversed_equations_and_transitive_support() {
    let (mut o, [a, b, c, d]) = fixture();
    let ids = [
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ])),
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::not(Concept::named(c)),
            Concept::named(b),
        ])),
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::named(d),
        ])),
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(d))),
    ];
    o.add_import("urn:already-accounted-for-import");
    let p = prepare(&o, DefinitionLimits::default()).unwrap();
    assert_eq!(p.plan.len(), 2);
    assert_eq!(p.executable.len(), o.len());
    assert_eq!(p.executable.imports(), o.imports());
    assert_eq!(p.executable.interner().concept_count(), 4);
    assert_eq!(
        p.executable.axiom(ids[2]),
        Some(&Axiom::EquivalentClasses(vec![
            Concept::not(Concept::named(c)),
            Concept::named(d),
        ]))
    );
    assert_eq!(
        p.origins.lift([ids[3]]),
        BTreeSet::from([ids[0], ids[1], ids[3]])
    );
    let query = Axiom::ClassAssertion(Concept::not(Concept::named(a)), IndividualName::from_raw(0));
    let rewritten = p
        .plan
        .rewrite_batch(&[query], DefinitionLimits::default())
        .unwrap();
    assert_eq!(rewritten[0].1, BTreeSet::from([ids[0], ids[1]]));
}

#[test]
fn whole_recursive_components_survive_but_dependents_can_be_eliminated() {
    let (mut o, [a, b, c, d]) = fixture();
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(b),
        Concept::not(Concept::named(a)),
    ]));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(c),
        Concept::named(a),
    ]));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(d),
        Concept::named(d),
    ]));
    let p = prepare(&o, DefinitionLimits::default()).unwrap();
    assert_eq!(p.plan.len(), 1);
    for raw in [0, 1, 3] {
        let id = AxiomId::from_raw(raw);
        assert_eq!(p.executable.axiom(id), o.axiom(id));
    }
}

#[test]
fn every_class_position_is_rewritten_without_touching_punned_entities_or_data() {
    let (mut o, [a, b, _, _]) = fixture();
    let r = Role::Inverse(o.interner_mut().intern_role("A"));
    let i = o.interner_mut().intern_individual("A");
    let dp = o.interner_mut().intern_data_property("A");
    let value = Literal::typed("A", Datatype::String);
    let data = Concept::DataHasValue(dp, value.clone());
    let rhs = Concept::and([
        Concept::named(b),
        data.clone(),
        Concept::Nominal(i),
        Concept::has_self(r),
    ]);
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        rhs.clone(),
    ]));
    let contexts = [
        Concept::named(a),
        Concept::not(Concept::named(a)),
        Concept::exists(r, Concept::named(a)),
        Concept::forall(r, Concept::named(a)),
        Concept::at_least(0, r, Concept::named(a)),
        Concept::at_most(1, r, Concept::named(a)),
        Concept::or([Concept::named(a), Concept::Bottom]),
    ];
    for context in contexts {
        o.add_axiom(Axiom::SubClassOf(context.clone(), context.clone()));
        o.add_axiom(Axiom::EquivalentClasses(vec![context.clone(); 3]));
        o.add_axiom(Axiom::DisjointClasses(vec![
            context.clone(),
            Concept::Bottom,
        ]));
        o.add_axiom(Axiom::ClassAssertion(context.clone(), i));
        o.add_axiom(Axiom::ObjectPropertyDomain(r, context.clone()));
        o.add_axiom(Axiom::ObjectPropertyRange(r, context.clone()));
        o.add_axiom(Axiom::DataPropertyDomain(dp, context));
    }
    let unchanged = [
        Axiom::ObjectPropertyAssertion(r, i, i),
        Axiom::DataPropertyAssertion(dp, i, value),
        Axiom::DataPropertyRange(dp, DataRange::Datatype(Datatype::String)),
    ];
    let start = o.len();
    o.extend_axioms(unchanged.clone());
    let p = prepare(&o, DefinitionLimits::default()).unwrap();
    assert_eq!(p.plan.len(), 1);
    for raw in 1..start {
        let id = AxiomId::from_raw(raw as u32);
        assert_ne!(p.executable.axiom(id), o.axiom(id), "position {raw}");
        assert_eq!(
            p.origins.lift([id]),
            BTreeSet::from([AxiomId::from_raw(0), id])
        );
    }
    assert_eq!(&p.executable.axioms_slice()[start..], &unchanged);
    let rewritten = p
        .plan
        .rewrite_batch(
            &[Axiom::ClassAssertion(Concept::named(a), i)],
            DefinitionLimits::default(),
        )
        .unwrap();
    assert_eq!(rewritten[0].0, Axiom::ClassAssertion(rhs, i));
}

#[test]
fn keys_and_builtins_keep_original_constraints() {
    let (mut o, [a, b, _, _]) = fixture();
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::named(b),
    ]));
    o.add_axiom(Axiom::HasKey(Concept::named(a), vec![], vec![]));
    assert!(prepare(&o, DefinitionLimits::default()).is_none());
    for iri in [
        "owl:Thing",
        "owl:Nothing",
        "http://www.w3.org/2002/07/owl#Thing",
        "http://www.w3.org/2002/07/owl#Nothing",
    ] {
        let mut o = Ontology::new();
        let builtin = o.interner_mut().intern_concept(iri);
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(builtin),
            Concept::Bottom,
        ]));
        assert!(prepare(&o, DefinitionLimits::default()).is_none());
    }
}

#[test]
fn data_leaf_copies_are_charged_by_payload_size() {
    let (mut o, [a, _, _, _]) = fixture();
    let p = o.interner_mut().intern_data_property("data");
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::DataSomeValuesFrom(
            p,
            DataRange::OneOf(vec![Literal::typed("x".repeat(4096), Datatype::String)]),
        ),
    ]));
    assert!(
        prepare(
            &o,
            DefinitionLimits {
                max_nodes: 1000,
                max_depth: 128
            }
        )
        .is_none()
    );
    let prepared = prepare(&o, DefinitionLimits::default()).unwrap();
    assert!(
        prepared
            .plan
            .rewrite_batch(
                &[Axiom::SubClassOf(Concept::named(a), Concept::Top)],
                DefinitionLimits {
                    max_nodes: 1000,
                    max_depth: 128
                },
            )
            .is_none()
    );
    let mut nested = DataRange::Datatype(Datatype::String);
    for _ in 0..8 {
        nested = DataRange::Complement(Box::new(nested));
    }
    let mut deep = Ontology::with_interner(o.interner().clone());
    deep.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::DataSomeValuesFrom(p, nested),
    ]));
    assert!(
        prepare(
            &deep,
            DefinitionLimits {
                max_nodes: 1000,
                max_depth: 4
            }
        )
        .is_none()
    );
}

#[test]
fn exponential_diamonds_and_query_expansion_fail_atomically_under_limits() {
    let mut o = Ontology::new();
    let names: Vec<_> = (0..25)
        .map(|i| o.interner_mut().intern_concept(&format!("D{i}")))
        .collect();
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    for pair in names.windows(2) {
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(pair[0]),
            Concept::and([
                Concept::exists(r, Concept::named(pair[1])),
                Concept::forall(r, Concept::named(pair[1])),
            ]),
        ]));
    }
    assert!(
        prepare(
            &o,
            DefinitionLimits {
                max_nodes: 1000,
                max_depth: 128
            }
        )
        .is_none()
    );
    let (mut o, [a, b, _, _]) = fixture();
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        Concept::not(Concept::named(b)),
    ]));
    let p = prepare(&o, DefinitionLimits::default()).unwrap();
    let query = Axiom::SubClassOf(Concept::named(a), Concept::named(b));
    assert!(
        p.plan
            .rewrite_batch(
                &[query],
                DefinitionLimits {
                    max_nodes: 1,
                    max_depth: 128
                }
            )
            .is_none()
    );
    assert_eq!(
        p.plan.len(),
        1,
        "failed query must not mutate the frozen plan"
    );
}

// Independent direct semantics on two objects; no normalization or tableau
// rules. Exhaustively quantify primitive class extensions and directed edges.
fn member(c: &Concept, x: usize, classes: &[u8; 4], edges: u8) -> bool {
    let edge = |r: Role, y: usize| match r {
        Role::Atomic(_) => edges & (1 << (x * 2 + y)) != 0,
        Role::Inverse(_) => edges & (1 << (y * 2 + x)) != 0,
        Role::Top => true,
    };
    match c {
        Concept::Top => true,
        Concept::Bottom => false,
        Concept::Named(n) => classes[n.as_u32() as usize] & (1 << x) != 0,
        Concept::Nominal(i) => i.as_u32() as usize == x,
        Concept::Not(c) => !member(c, x, classes, edges),
        Concept::And(cs) => cs.iter().all(|c| member(c, x, classes, edges)),
        Concept::Or(cs) => cs.iter().any(|c| member(c, x, classes, edges)),
        Concept::Exists(r, c) => (0..2).any(|y| edge(*r, y) && member(c, y, classes, edges)),
        Concept::Forall(r, c) => (0..2).all(|y| !edge(*r, y) || member(c, y, classes, edges)),
        Concept::AtLeast(n, r, c) => {
            (0..2)
                .filter(|&y| edge(*r, y) && member(c, y, classes, edges))
                .count()
                >= *n as usize
        }
        Concept::AtMost(n, r, c) => {
            (0..2)
                .filter(|&y| edge(*r, y) && member(c, y, classes, edges))
                .count()
                <= *n as usize
        }
        Concept::HasSelf(r) => edge(*r, x),
        _ => panic!("oracle fixture outside object grammar"),
    }
}

#[test]
fn finite_semantics_checks_nested_signed_modal_counting_and_nominal_queries() {
    let (mut o, [a, b, c, d]) = fixture();
    let r = Role::Atomic(RoleName::from_raw(0));
    let rhs_b = Concept::or([Concept::named(c), Concept::not(Concept::named(d))]);
    let rhs_a = Concept::and([Concept::named(b), Concept::forall(r, Concept::named(b))]);
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(a),
        rhs_a.clone(),
    ]));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(b),
        rhs_b.clone(),
    ]));
    let p = prepare(&o, DefinitionLimits::default()).unwrap();
    let mut queries = vec![
        Concept::named(a),
        Concept::named(b),
        Concept::Nominal(IndividualName::from_raw(0)),
        Concept::has_self(r),
    ];
    for role in [r, Role::Inverse(RoleName::from_raw(0)), Role::Top] {
        for filler in [Concept::named(a), Concept::not(Concept::named(a))] {
            queries.push(Concept::exists(role, filler.clone()));
            queries.push(Concept::forall(role, filler.clone()));
            for n in 0..=3 {
                queries.push(Concept::at_least(n, role, filler.clone()));
                queries.push(Concept::at_most(n, role, filler.clone()));
            }
        }
    }
    let positive = queries.clone();
    queries.extend(positive.into_iter().map(Concept::not));
    let axioms: Vec<_> = queries
        .iter()
        .map(|q| Axiom::ClassAssertion(q.clone(), IndividualName::from_raw(0)))
        .collect();
    let rewritten = p
        .plan
        .rewrite_batch(&axioms, DefinitionLimits::default())
        .unwrap();
    for c_mask in 0..4 {
        for d_mask in 0..4 {
            for edges in 0..16 {
                let mut original = [0, 0, c_mask, d_mask];
                original[1] = (0..2)
                    .filter(|&x| member(&rhs_b, x, &original, edges))
                    .fold(0, |mask, x| mask | (1 << x));
                original[0] = (0..2)
                    .filter(|&x| member(&rhs_a, x, &original, edges))
                    .fold(0, |mask, x| mask | (1 << x));
                let reduced = [0, 0, c_mask, d_mask];
                for (query, (axiom, _)) in queries.iter().zip(&rewritten) {
                    let Axiom::ClassAssertion(expanded, _) = axiom else {
                        unreachable!()
                    };
                    for x in 0..2 {
                        assert_eq!(
                            member(query, x, &original, edges),
                            member(expanded, x, &reduced, edges),
                            "{query:?}, {original:?}, edges={edges}, x={x}"
                        );
                    }
                }
            }
        }
    }
}
