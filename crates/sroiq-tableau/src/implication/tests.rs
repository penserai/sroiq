use super::*;
use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
use sroiq_syntax::expr::{ExprNode, OwnedExprArena};
use sroiq_syntax::{Axiom, Concept, Polarity, Role};

fn fixture(
    local: bool,
    count: u32,
    qualified: bool,
) -> (Arc<Ontology>, ConceptName, ConceptName, Role) {
    let mut s = Ontology::new();
    let a = s.interner_mut().intern_concept("A");
    let b = s.interner_mut().intern_concept("B");
    let r = Role::Atomic(s.interner_mut().intern_role("R"));
    let c = s.interner_mut().intern_concept("C");
    s.add_axiom(Axiom::SubClassOf(
        Concept::named(a),
        Concept::exists(r, Concept::named(b)),
    ));
    s.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
    if local {
        s.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::at_most(
                count,
                r,
                if qualified {
                    Concept::named(b)
                } else {
                    Concept::Top
                },
            ),
        ));
    } else {
        s.add_axiom(Axiom::FunctionalObjectProperty(r));
    }
    s.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(b),
        Concept::forall(r, Concept::named(c)),
    ]));
    (Arc::new(s), a, b, r)
}
fn build(s: &Arc<Ontology>) -> Arc<CheckedProgram> {
    CheckedProgram::build(Arc::clone(s), ImplicationLimits::default(), None).unwrap()
}

fn integer_bridge_source() -> (Arc<Ontology>, ConceptName, ConceptName) {
    let mut source = Ontology::new();
    let request = source.interner_mut().intern_concept("Request");
    let ready = source.interner_mut().intern_concept("Ready");
    let sensor = source.interner_mut().intern_data_property("sensor");
    source.add_axiom(Axiom::SubClassOf(
        Concept::named(request),
        Concept::DataSomeValuesFrom(
            sensor,
            DataRange::Restriction {
                base: Datatype::Integer,
                facets: vec![(Facet::MinInclusive, Literal::int_literal("5"))],
            },
        ),
    ));
    source.add_axiom(Axiom::SubClassOf(
        Concept::DataSomeValuesFrom(sensor, DataRange::Datatype(Datatype::Integer)),
        Concept::named(ready),
    ));
    (Arc::new(source), request, ready)
}

#[test]
fn checked_datatype_bridge_keeps_both_original_premises() {
    let (source, request, ready) = integer_bridge_source();
    let program = build(&source);
    let certificate = program
        .subsumption(&source, request, ready, None)
        .unwrap()
        .unwrap();
    assert!(certificate.proves_subsumption(&source, request, ready));
    assert_eq!(certificate.support().len(), 2);

    for &omitted in certificate.support() {
        let mut weakened = Ontology::with_interner(source.interner().clone());
        for (id, axiom) in source.axioms() {
            if id != omitted {
                weakened.add_axiom(axiom.clone());
            }
        }
        let weakened = Arc::new(weakened);
        assert!(
            build(&weakened)
                .subsumption(&weakened, request, ready, None)
                .unwrap()
                .is_none()
        );
    }
}

#[test]
fn checked_datatype_bridge_unfolds_and_supports_exact_definition_axioms() {
    let mut source = Ontology::new();
    let request = source.interner_mut().intern_concept("Request");
    let ready = source.interner_mut().intern_concept("Ready");
    let sensor = source.interner_mut().intern_data_property("sensor");
    let narrow = Datatype::Custom("urn:test:narrow".into());
    let alias = Datatype::Custom("urn:test:alias".into());
    source.add_axiom(Axiom::DatatypeDefinition(
        narrow.clone(),
        DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![
                (Facet::MinInclusive, Literal::int_literal("1")),
                (Facet::MaxInclusive, Literal::int_literal("2")),
            ],
        },
    ));
    source.add_axiom(Axiom::DatatypeDefinition(
        alias.clone(),
        DataRange::Datatype(narrow),
    ));
    source.add_axiom(Axiom::SubClassOf(
        Concept::named(request),
        Concept::DataSomeValuesFrom(sensor, DataRange::Datatype(alias)),
    ));
    source.add_axiom(Axiom::SubClassOf(
        Concept::DataSomeValuesFrom(sensor, DataRange::Datatype(Datatype::Integer)),
        Concept::named(ready),
    ));
    let source = Arc::new(source);
    let program = build(&source);
    let certificate = program
        .subsumption(&source, request, ready, None)
        .unwrap()
        .unwrap();
    assert_eq!(certificate.support().len(), 4);
    drop(certificate);
    let mut program = Arc::try_unwrap(program).unwrap();

    let step = program
        .proofs
        .iter_mut()
        .find(|step| matches!(step.rule, Rule::DatatypeBridge { .. }))
        .unwrap();
    let Rule::DatatypeBridge { bridge } = &mut step.rule else {
        unreachable!();
    };
    bridge.datatype_definitions = Vec::new().into_boxed_slice();
    let mut budget = Budget {
        limits: ImplicationLimits::default(),
        token: None,
        work: 0,
        bytes: 0,
    };
    assert!(matches!(
        super::verify::verify(&program, &source, &mut budget),
        Err(ImplicationMiss::InvalidProof)
    ));
}

#[test]
fn datatype_definition_cycles_and_duplicates_are_not_admitted() {
    for duplicate in [false, true] {
        let mut source = Ontology::new();
        let datatype = Datatype::Custom("urn:test:a".into());
        source.add_axiom(Axiom::DatatypeDefinition(
            datatype.clone(),
            if duplicate {
                DataRange::Datatype(Datatype::Integer)
            } else {
                DataRange::Datatype(datatype.clone())
            },
        ));
        if duplicate {
            source.add_axiom(Axiom::DatatypeDefinition(
                datatype,
                DataRange::Datatype(Datatype::String),
            ));
        }
        assert!(matches!(
            CheckedProgram::build(Arc::new(source), ImplicationLimits::default(), None),
            Err(ImplicationMiss::Unsupported)
        ));
    }
}

#[test]
fn datatype_bridge_replays_equivalence_conjunct_and_range_paths() {
    let mut source = Ontology::new();
    let [request, marker, ready, audited] = ["Request", "Marker", "Ready", "Audited"]
        .map(|name| source.interner_mut().intern_concept(name));
    let sensor = source.interner_mut().intern_data_property("sensor");
    let restricted = DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![
            (Facet::MinInclusive, Literal::int_literal("5")),
            (Facet::MaxInclusive, Literal::int_literal("3")),
        ],
    };
    source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(request),
        Concept::and([
            Concept::named(marker),
            Concept::and([Concept::DataSomeValuesFrom(
                sensor,
                DataRange::Intersection(vec![
                    DataRange::Datatype(Datatype::Int),
                    DataRange::Intersection(vec![restricted]),
                ]),
            )]),
        ]),
    ]));
    source.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::DataSomeValuesFrom(sensor, DataRange::Datatype(Datatype::Integer)),
        Concept::and([Concept::named(ready), Concept::named(audited)]),
    ]));
    let source = Arc::new(source);
    let program = build(&source);
    for target in [ready, audited] {
        let certificate = program
            .subsumption(&source, request, target, None)
            .unwrap()
            .unwrap();
        assert_eq!(certificate.support().len(), 2);
    }
}

#[test]
fn datatype_bridge_declines_mismatches_reversed_axioms_and_bad_ranges() {
    for case in 0..5 {
        let mut source = Ontology::new();
        let request = source.interner_mut().intern_concept("Request");
        let ready = source.interner_mut().intern_concept("Ready");
        let sensor = source.interner_mut().intern_data_property("sensor");
        let other = source.interner_mut().intern_data_property("other");
        let range = match case {
            2 => DataRange::Restriction {
                base: Datatype::Custom("urn:unsupported".into()),
                facets: vec![],
            },
            3 => DataRange::Restriction {
                base: Datatype::Integer,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::string_literal("not-an-integer"),
                )],
            },
            4 => DataRange::Datatype(Datatype::Custom("urn:unsupported".into())),
            _ => DataRange::Restriction {
                base: Datatype::Integer,
                facets: vec![],
            },
        };
        let producer = Concept::DataSomeValuesFrom(sensor, range);
        if case == 1 {
            source.add_axiom(Axiom::SubClassOf(producer, Concept::named(request)));
        } else {
            source.add_axiom(Axiom::SubClassOf(Concept::named(request), producer));
        }
        source.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(
                if case == 0 { other } else { sensor },
                DataRange::Datatype(if matches!(case, 2 | 4) {
                    Datatype::Custom("urn:unsupported".into())
                } else {
                    Datatype::Integer
                }),
            ),
            Concept::named(ready),
        ));
        let source = Arc::new(source);
        assert!(
            build(&source)
                .subsumption(&source, request, ready, None)
                .unwrap()
                .is_none(),
            "invalid bridge case {case} was accepted"
        );
    }
}

#[test]
fn datatype_bridge_checker_rejects_a_corrupt_source_path() {
    let (source, _, _) = integer_bridge_source();
    let mut program = Arc::try_unwrap(build(&source)).unwrap();
    let step = program
        .proofs
        .iter_mut()
        .find(|step| matches!(step.rule, Rule::DatatypeBridge { .. }))
        .unwrap();
    let Rule::DatatypeBridge { bridge } = &mut step.rule else {
        unreachable!();
    };
    bridge.producer_path = vec![usize::MAX].into_boxed_slice();
    let mut budget = Budget {
        limits: ImplicationLimits::default(),
        token: None,
        work: 0,
        bytes: 0,
    };
    assert!(matches!(
        super::verify::verify(&program, &source, &mut budget),
        Err(ImplicationMiss::InvalidProof)
    ));
}
#[test]
fn functional_and_local_maximum_keep_all_original_premises() {
    for local in [false, true] {
        let (s, a, b, _) = fixture(local, 1, false);
        let p = build(&s);
        let proof = p.subsumption(&s, a, b, None).unwrap().unwrap();
        assert!(proof.proves_subsumption(&s, a, b));
        assert_eq!(proof.support().len(), 4);
        for &omit in proof.support() {
            let mut weakened = Ontology::with_interner(s.interner().clone());
            for (id, ax) in s.axioms() {
                if id != omit {
                    weakened.add_axiom(ax.clone());
                }
            }
            let weakened = Arc::new(weakened);
            assert!(
                build(&weakened)
                    .subsumption(&weakened, a, b, None)
                    .unwrap()
                    .is_none()
            );
        }
    }
}
#[test]
fn qualified_maximum_and_maximum_two_do_not_license_universals() {
    for (count, qualified) in [(2, false), (1, true)] {
        let (s, a, b, _) = fixture(true, count, qualified);
        assert!(build(&s).subsumption(&s, a, b, None).unwrap().is_none());
    }
}
#[test]
fn nominal_transitive_paths_need_both_source_premises_and_allow_aliases() {
    let mut s = Ontology::new();
    let a = s.interner_mut().intern_individual("a");
    let b = s.interner_mut().intern_individual("b");
    let r = Role::Atomic(s.interner_mut().intern_role("R"));
    let x = s.interner_mut().intern_concept("X");
    let y = s.interner_mut().intern_concept("Y");
    s.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(x),
        Concept::exists(r, Concept::nominal(a)),
    ]));
    s.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(y),
        Concept::exists(r, Concept::nominal(b)),
    ]));
    s.add_axiom(Axiom::ObjectPropertyAssertion(r, a, b));
    s.add_axiom(Axiom::TransitiveObjectProperty(r));
    let s = Arc::new(s);
    let p = build(&s);
    assert_eq!(
        p.subsumption(&s, x, y, None)
            .unwrap()
            .unwrap()
            .support()
            .len(),
        4
    );
    let mut no_transitive = s.as_ref().clone();
    no_transitive = no_transitive.with_replaced_parts(
        no_transitive.interner().clone(),
        no_transitive.axioms_slice()[..3].to_vec(),
    );
    let no_transitive = Arc::new(no_transitive);
    assert!(
        build(&no_transitive)
            .subsumption(&no_transitive, x, y, None)
            .unwrap()
            .is_none()
    );
    assert!(p.instance(&s, a, y, None).unwrap().is_some());
}
#[test]
fn class_assertions_remain_singleton_facts_and_foreign_sources_are_rejected() {
    let mut s = Ontology::new();
    let a = s.interner_mut().intern_concept("A");
    let b = s.interner_mut().intern_concept("B");
    let n = s.interner_mut().intern_individual("n");
    s.add_axiom(Axiom::ClassAssertion(Concept::named(a), n));
    let s = Arc::new(s);
    let p = build(&s);
    assert!(p.instance(&s, n, a, None).unwrap().is_some());
    assert!(p.subsumption(&s, b, a, None).unwrap().is_none());
    assert!(matches!(
        p.subsumption(&Arc::new(s.as_ref().clone()), b, a, None),
        Err(ImplicationMiss::ForeignSource)
    ));
}
#[test]
fn quotas_and_cancellation_never_publish_partial_programs() {
    let (s, _, _, _) = fixture(false, 1, false);
    for limits in [
        ImplicationLimits {
            nodes: 1,
            ..Default::default()
        },
        ImplicationLimits {
            edges: 1,
            ..Default::default()
        },
        ImplicationLimits {
            work: 1,
            ..Default::default()
        },
        ImplicationLimits {
            bytes: 1,
            ..Default::default()
        },
    ] {
        assert!(matches!(
            CheckedProgram::build(Arc::clone(&s), limits, None),
            Err(ImplicationMiss::Resource)
        ));
    }
    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        CheckedProgram::build(Arc::clone(&s), ImplicationLimits::default(), Some(&token)),
        Err(ImplicationMiss::Cancelled)
    ));
    assert!(matches!(
        build(&s).subsumption(
            &s,
            ConceptName::from_raw(0),
            ConceptName::from_raw(1),
            Some(&token)
        ),
        Err(ImplicationMiss::Cancelled)
    ));
}
#[test]
fn checker_rejects_cycles_missing_premises_foreign_owners_and_wrong_query_maps() {
    let (s, _, _, _) = fixture(true, 1, false);
    for attack in 0..5 {
        let mut p = Arc::try_unwrap(build(&s)).unwrap();
        match attack {
            0 => {
                let id = p
                    .proofs
                    .iter()
                    .position(|s| matches!(s.rule, Rule::Compose { .. }))
                    .unwrap();
                p.proofs[id].rule = Rule::Compose {
                    first: id as u32,
                    second: 0,
                };
            }
            1 => {
                let id = p
                    .proofs
                    .iter()
                    .position(|s| matches!(s.rule, Rule::LocalMaximum { .. }))
                    .unwrap();
                p.proofs[id].rule = Rule::LocalMaximum {
                    bound: u32::MAX,
                    existence: 0,
                    filler: 0,
                };
            }
            2 => {
                let other = build(&s);
                p.expressions[0] = other.expressions[0];
            }
            3 => {
                p.named.insert(ConceptName::from_raw(0), usize::MAX);
            }
            4 => {
                p.relation[0] = u32::MAX - 1;
            }
            _ => unreachable!(),
        }
        let mut budget = Budget {
            limits: ImplicationLimits::default(),
            token: None,
            work: 0,
            bytes: 0,
        };
        assert!(super::verify::verify(&p, &s, &mut budget).is_err());
    }
}

// Tiny independent interpretation oracle. It evaluates predicates directly,
// enumerates role edges and aliased names, and knows nothing of proof rules.
fn eval(
    arena: &OwnedExprArena,
    e: SignedExpr,
    object: usize,
    masks: &[u8],
    edges: u8,
    names: &[usize],
) -> bool {
    let contains = match arena.node(e.id).unwrap() {
        ExprNode::Top => true,
        ExprNode::Bottom => false,
        ExprNode::Named(n) => masks[n.as_u32() as usize] & (1 << object) != 0,
        ExprNode::Nominal(n) => names[n.as_u32() as usize] == object,
        ExprNode::And(cs) => cs
            .iter()
            .all(|&c| eval(arena, c, object, masks, edges, names)),
        ExprNode::Or(cs) => cs
            .iter()
            .any(|&c| eval(arena, c, object, masks, edges, names)),
        ExprNode::Exists(r, f) => {
            (0..2).any(|y| edge(*r, object, y, edges) && eval(arena, *f, y, masks, edges, names))
        }
        ExprNode::Forall(r, f) => {
            (0..2).all(|y| !edge(*r, object, y, edges) || eval(arena, *f, y, masks, edges, names))
        }
        ExprNode::AtLeast(n, r, f) => {
            (0..2)
                .filter(|&y| edge(*r, object, y, edges) && eval(arena, *f, y, masks, edges, names))
                .count() as u64
                >= *n
        }
        ExprNode::AtMost(n, r, f) => {
            (0..2)
                .filter(|&y| edge(*r, object, y, edges) && eval(arena, *f, y, masks, edges, names))
                .count() as u64
                <= *n
        }
        ExprNode::HasSelf(r) => edge(*r, object, object, edges),
    };
    if e.polarity == Polarity::Pos {
        contains
    } else {
        !contains
    }
}
fn edge(r: Role, x: usize, y: usize, edges: u8) -> bool {
    match r {
        Role::Atomic(_) => edges & (1 << (2 * x + y)) != 0,
        Role::Inverse(_) => edges & (1 << (2 * y + x)) != 0,
        Role::Top => true,
    }
}
#[test]
fn every_published_edge_holds_in_exhaustive_two_object_models() {
    for local in [false, true] {
        let (s, _, _, r) = fixture(local, 1, false);
        let p = build(&s);
        let mut accepted = 0;
        for a in 0..4 {
            for b in 0..4 {
                for c in 0..4 {
                    for edges in 0..16 {
                        let masks = [a, b, c];
                        // Independently evaluate the fixture's four source axioms.
                        let in_class = |mask: u8, x| mask & (1u8 << x) != 0;
                        let source_valid = (0..2).all(|x| {
                            !in_class(a, x)
                                || (0..2).any(|y| edge(r, x, y, edges) && in_class(b, y))
                        }) && (0..2).all(|x| !in_class(b, x) || in_class(c, x))
                            && (0..2).all(|x| {
                                if local && !in_class(a, x) {
                                    true
                                } else {
                                    (0..2).filter(|&y| edge(r, x, y, edges)).count() <= 1
                                }
                            })
                            && (0..2).all(|x| {
                                in_class(b, x)
                                    == (0..2).all(|y| !edge(r, x, y, edges) || in_class(c, y))
                            });
                        if !source_valid {
                            continue;
                        }
                        accepted += 1;
                        for proof in &p.proofs {
                            for x in 0..2 {
                                assert!(
                                    !eval(
                                        &p.arena,
                                        p.expressions[proof.left],
                                        x,
                                        &masks,
                                        edges,
                                        &[]
                                    ) || eval(
                                        &p.arena,
                                        p.expressions[proof.right],
                                        x,
                                        &masks,
                                        edges,
                                        &[]
                                    )
                                );
                            }
                        }
                    }
                }
            }
        }
        assert!(accepted > 0);
    }
}

fn concept_value(c: &Concept, x: usize, masks: &[u8], edges: u8, names: &[usize]) -> bool {
    match c {
        Concept::Top => true,
        Concept::Bottom => false,
        Concept::Named(n) => masks[n.as_u32() as usize] & (1 << x) != 0,
        Concept::Nominal(n) => names[n.as_u32() as usize] == x,
        Concept::Not(c) => !concept_value(c, x, masks, edges, names),
        Concept::And(cs) => cs.iter().all(|c| concept_value(c, x, masks, edges, names)),
        Concept::Or(cs) => cs.iter().any(|c| concept_value(c, x, masks, edges, names)),
        Concept::Exists(r, c) => {
            (0..2).any(|y| edge(*r, x, y, edges) && concept_value(c, y, masks, edges, names))
        }
        Concept::Forall(r, c) => {
            (0..2).all(|y| !edge(*r, x, y, edges) || concept_value(c, y, masks, edges, names))
        }
        Concept::AtLeast(n, r, c) => {
            (0..2)
                .filter(|&y| edge(*r, x, y, edges) && concept_value(c, y, masks, edges, names))
                .count()
                >= *n as usize
        }
        Concept::AtMost(n, r, c) => {
            (0..2)
                .filter(|&y| edge(*r, x, y, edges) && concept_value(c, y, masks, edges, names))
                .count()
                <= *n as usize
        }
        Concept::HasSelf(r) => edge(*r, x, x, edges),
        _ => panic!("unsupported tiny oracle source"),
    }
}
#[test]
fn boolean_empty_signed_and_inverse_nominal_rules_hold_with_aliased_names() {
    for inverse in [false, true] {
        let mut s = Ontology::new();
        let a = s.interner_mut().intern_concept("A");
        let b = s.interner_mut().intern_concept("B");
        let c = s.interner_mut().intern_concept("C");
        let d = s.interner_mut().intern_concept("D");
        let o = s.interner_mut().intern_individual("o");
        let q = s.interner_mut().intern_individual("q");
        let r = Role::Atomic(s.interner_mut().intern_role("r"));
        let r = if inverse { r.invert() } else { r };
        s.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::and([Concept::named(b), Concept::not(Concept::named(c))]),
        ]));
        s.add_axiom(Axiom::SubClassOf(
            Concept::or([Concept::named(b), Concept::named(c)]),
            Concept::named(d),
        ));
        s.add_axiom(Axiom::SubClassOf(Concept::and([]), Concept::Top));
        s.add_axiom(Axiom::SubClassOf(Concept::Bottom, Concept::or([])));
        s.add_axiom(Axiom::ObjectPropertyDomain(r, Concept::named(d)));
        s.add_axiom(Axiom::ObjectPropertyAssertion(r, o, q));
        s.add_axiom(Axiom::TransitiveObjectProperty(r));
        s.add_axiom(Axiom::SameIndividual(vec![o, q]));
        s.add_axiom(Axiom::ClassAssertion(Concept::named(b), o));
        // Both quantifier monotonicity rules, including vacuous universals.
        s.add_axiom(Axiom::SubClassOf(
            Concept::exists(r, Concept::named(b)),
            Concept::forall(r, Concept::named(d)),
        ));
        let s = Arc::new(s);
        let p = build(&s);
        let mut models = 0;
        for bits in 0..=255 {
            let masks = [bits & 3, (bits >> 2) & 3, (bits >> 4) & 3, (bits >> 6) & 3];
            for edges in 0..16 {
                for named_bits in 0..4 {
                    let names = [named_bits & 1, (named_bits >> 1) & 1];
                    let ev = |c: &Concept, x| concept_value(c, x, &masks, edges, &names);
                    let valid = s.axioms().all(|(_, ax)| match ax {
                        Axiom::SubClassOf(a, b) => (0..2).all(|x| !ev(a, x) || ev(b, x)),
                        Axiom::EquivalentClasses(cs) => {
                            (0..2).all(|x| cs.iter().all(|c| ev(c, x) == ev(&cs[0], x)))
                        }
                        Axiom::ObjectPropertyDomain(r, c) => {
                            (0..2).all(|x| (0..2).all(|y| !edge(*r, x, y, edges) || ev(c, x)))
                        }
                        Axiom::ObjectPropertyAssertion(r, a, b) => edge(
                            *r,
                            names[a.as_u32() as usize],
                            names[b.as_u32() as usize],
                            edges,
                        ),
                        Axiom::TransitiveObjectProperty(r) => (0..2).all(|x| {
                            (0..2).all(|y| {
                                (0..2).all(|z| {
                                    !edge(*r, x, y, edges)
                                        || !edge(*r, y, z, edges)
                                        || edge(*r, x, z, edges)
                                })
                            })
                        }),
                        Axiom::SameIndividual(ns) => ns
                            .iter()
                            .all(|n| names[n.as_u32() as usize] == names[ns[0].as_u32() as usize]),
                        Axiom::ClassAssertion(c, n) => ev(c, names[n.as_u32() as usize]),
                        _ => panic!("unhandled source"),
                    });
                    if !valid {
                        continue;
                    }
                    models += 1;
                    for step in &p.proofs {
                        for x in 0..2 {
                            assert!(
                                !eval(&p.arena, p.expressions[step.left], x, &masks, edges, &names)
                                    || eval(
                                        &p.arena,
                                        p.expressions[step.right],
                                        x,
                                        &masks,
                                        edges,
                                        &names
                                    )
                            );
                        }
                    }
                }
            }
        }
        assert!(models > 0);
    }
}

#[test]
fn ground_forall_keeps_exact_source_support_across_inverse_edges_and_aliases() {
    for inverse in [false, true] {
        for reversed in [false, true] {
            for negative in [false, true] {
                for alias in [false, true] {
                    let mut source = Ontology::new();
                    let c = source.interner_mut().intern_concept("C");
                    let d = source.interner_mut().intern_concept("D");
                    let origin = source.interner_mut().intern_individual("origin");
                    let target = source.interner_mut().intern_individual("target");
                    let alias_name = source.interner_mut().intern_individual("alias");
                    let r = Role::Atomic(source.interner_mut().intern_role("r"));
                    let r = if inverse { r.invert() } else { r };
                    let filler = if negative {
                        Concept::not(Concept::named(c))
                    } else {
                        Concept::named(c)
                    };
                    source.add_axiom(Axiom::EquivalentClasses(vec![
                        Concept::named(d),
                        filler.clone(),
                    ]));
                    source.add_axiom(Axiom::ClassAssertion(
                        Concept::forall(if reversed { r.invert() } else { r }, filler),
                        if alias { alias_name } else { origin },
                    ));
                    source.add_axiom(if reversed {
                        Axiom::ObjectPropertyAssertion(r, target, origin)
                    } else {
                        Axiom::ObjectPropertyAssertion(r, origin, target)
                    });
                    if alias {
                        source.add_axiom(Axiom::SameIndividual(vec![origin, alias_name]));
                    }
                    let source = Arc::new(source);
                    let p = build(&source);
                    let proof = p.instance(&source, target, d, None).unwrap().unwrap();
                    assert!(proof.proves_instance(&source, target, d));
                    assert!(proof.uses_ground_forall());
                    assert_eq!(proof.support().len(), source.len());
                    assert!(!proof.proves_instance(&source, origin, d));
                    assert!(!proof.proves_instance(&Arc::new(source.as_ref().clone()), target, d));
                    for &omit in proof.support() {
                        let mut weakened = Ontology::with_interner(source.interner().clone());
                        for (id, axiom) in source.axioms() {
                            if id != omit {
                                weakened.add_axiom(axiom.clone());
                            }
                        }
                        let weakened = Arc::new(weakened);
                        assert!(
                            build(&weakened)
                                .instance(&weakened, target, d, None)
                                .unwrap()
                                .is_none()
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn ground_forall_does_not_invent_edges_or_existential_witness_identity() {
    for variant in 0..5 {
        let mut source = Ontology::new();
        let c = source.interner_mut().intern_concept("C");
        let a = source.interner_mut().intern_individual("a");
        let b = source.interner_mut().intern_individual("b");
        let r = Role::Atomic(source.interner_mut().intern_role("r"));
        let s = Role::Atomic(source.interner_mut().intern_role("s"));
        let restriction = if variant == 3 {
            Concept::exists(r, Concept::named(c))
        } else {
            Concept::forall(if variant == 4 { r.invert() } else { r }, Concept::named(c))
        };
        source.add_axiom(Axiom::ClassAssertion(restriction, a));
        if variant != 0 {
            source.add_axiom(if variant == 2 {
                Axiom::ObjectPropertyAssertion(r, b, a)
            } else {
                Axiom::ObjectPropertyAssertion(if variant == 1 { s } else { r }, a, b)
            });
        }
        let source = Arc::new(source);
        assert!(
            build(&source)
                .instance(&source, b, c, None)
                .unwrap()
                .is_none()
        );
    }
}

#[test]
fn ground_forall_checker_rejects_forged_premises_or_assertions() {
    let mut source = Ontology::new();
    let c = source.interner_mut().intern_concept("C");
    let a = source.interner_mut().intern_individual("a");
    let b = source.interner_mut().intern_individual("b");
    let r = Role::Atomic(source.interner_mut().intern_role("r"));
    let s = Role::Atomic(source.interner_mut().intern_role("s"));
    let class_assertion = source.add_axiom(Axiom::ClassAssertion(
        Concept::forall(r, Concept::named(c)),
        a,
    ));
    source.add_axiom(Axiom::ObjectPropertyAssertion(r, a, b));
    let wrong_role = source.add_axiom(Axiom::ObjectPropertyAssertion(s, a, b));
    let wrong_origin = source.add_axiom(Axiom::ObjectPropertyAssertion(r, b, b));
    let wrong_target = source.add_axiom(Axiom::ObjectPropertyAssertion(r, a, a));
    let source = Arc::new(source);
    for attack in 0..9 {
        let mut p = Arc::try_unwrap(build(&source)).unwrap();
        let id = p
            .proofs
            .iter()
            .position(|step| matches!(step.rule, Rule::GroundForall { .. }))
            .unwrap();
        let Rule::GroundForall {
            mut premise,
            mut assertion,
            mut reversed,
        } = p.proofs[id].rule
        else {
            unreachable!()
        };
        match attack {
            0 => premise = id as u32,
            1 => premise = u32::MAX,
            2 => assertion = class_assertion,
            3 => assertion = AxiomId::from_raw(u32::MAX),
            4 => assertion = wrong_role,
            5 => assertion = wrong_origin,
            6 => assertion = wrong_target,
            7 => reversed = !reversed,
            8 => premise = 0, // Reflexivity is not a universal restriction.
            _ => unreachable!(),
        }
        p.proofs[id].rule = Rule::GroundForall {
            premise,
            assertion,
            reversed,
        };
        let mut budget = Budget {
            limits: ImplicationLimits::default(),
            token: None,
            work: 0,
            bytes: 0,
        };
        assert!(
            super::verify::verify(&p, &source, &mut budget).is_err(),
            "accepted attack {attack}"
        );
    }
}

#[test]
fn ground_forall_every_proof_holds_in_two_object_models_including_aliased_names() {
    for role_kind in 0..3 {
        for reversed in [false, true] {
            for negative in [false, true] {
                let mut source = Ontology::new();
                let c = source.interner_mut().intern_concept("C");
                let d = source.interner_mut().intern_concept("D");
                let a = source.interner_mut().intern_individual("a");
                let b = source.interner_mut().intern_individual("b");
                let atomic = Role::Atomic(source.interner_mut().intern_role("r"));
                let r = match role_kind {
                    0 => atomic,
                    1 => atomic.invert(),
                    _ => Role::Top,
                };
                let filler = if negative {
                    Concept::not(Concept::named(c))
                } else {
                    Concept::named(c)
                };
                source.add_axiom(Axiom::EquivalentClasses(vec![
                    Concept::named(d),
                    filler.clone(),
                ]));
                source.add_axiom(Axiom::ClassAssertion(
                    Concept::forall(if reversed { r.invert() } else { r }, filler),
                    a,
                ));
                source.add_axiom(if reversed {
                    Axiom::ObjectPropertyAssertion(r, b, a)
                } else {
                    Axiom::ObjectPropertyAssertion(r, a, b)
                });
                let source = Arc::new(source);
                let p = build(&source);
                assert!(
                    p.instance(&source, b, d, None)
                        .unwrap()
                        .unwrap()
                        .uses_ground_forall()
                );
                let mut models = [0; 2];
                for bits in 0..16 {
                    let masks = [bits & 3, (bits >> 2) & 3];
                    for edges in 0..16 {
                        for addresses in 0..4 {
                            let names = [addresses & 1, (addresses >> 1) & 1];
                            let ev = |c: &Concept, x| concept_value(c, x, &masks, edges, &names);
                            let valid = source.axioms().all(|(_, ax)| match ax {
                                Axiom::EquivalentClasses(cs) => {
                                    (0..2).all(|x| cs.iter().all(|c| ev(c, x) == ev(&cs[0], x)))
                                }
                                Axiom::ClassAssertion(c, n) => ev(c, names[n.as_u32() as usize]),
                                Axiom::ObjectPropertyAssertion(r, x, y) => edge(
                                    *r,
                                    names[x.as_u32() as usize],
                                    names[y.as_u32() as usize],
                                    edges,
                                ),
                                _ => unreachable!(),
                            });
                            if !valid {
                                continue;
                            }
                            models[usize::from(names[0] == names[1])] += 1;
                            for proof in &p.proofs {
                                for x in 0..2 {
                                    assert!(
                                        !eval(
                                            &p.arena,
                                            p.expressions[proof.left],
                                            x,
                                            &masks,
                                            edges,
                                            &names
                                        ) || eval(
                                            &p.arena,
                                            p.expressions[proof.right],
                                            x,
                                            &masks,
                                            edges,
                                            &names
                                        )
                                    );
                                }
                            }
                        }
                    }
                }
                assert!(models.into_iter().all(|n| n > 0));
            }
        }
    }
}

#[test]
fn ground_forall_closes_named_cyclic_definition_depths_without_tbox_shortcuts() {
    for depth in [16, 31, 65] {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("A");
        let b = source.interner_mut().intern_concept("B");
        let classes: Vec<_> = (0..=depth)
            .map(|i| source.interner_mut().intern_concept(&format!("D{i}")))
            .collect();
        let r = Role::Atomic(source.interner_mut().intern_role("r"));
        let n = source.interner_mut().intern_individual("n");
        source.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(classes[0]),
            Concept::and([Concept::named(a), Concept::named(b)]),
        ]));
        for pair in classes.windows(2) {
            source.add_axiom(Axiom::EquivalentClasses(vec![
                Concept::named(pair[1]),
                Concept::and([
                    Concept::forall(r, Concept::named(pair[0])),
                    Concept::exists(r, Concept::named(pair[0])),
                ]),
            ]));
        }
        source.add_axiom(Axiom::ClassAssertion(Concept::named(classes[depth]), n));
        let edge_id = source.add_axiom(Axiom::ObjectPropertyAssertion(r, n, n));
        let source = Arc::new(source);
        let p = build(&source);
        assert_eq!(
            p.named_pairs().into_iter().collect::<BTreeSet<_>>(),
            BTreeSet::from([(classes[0], a), (classes[0], b)])
        );
        assert_eq!(p.named_instances().len(), classes.len() + 2);
        for class in classes.iter().copied().chain([a, b]) {
            let proof = p.instance(&source, n, class, None).unwrap().unwrap();
            assert_eq!(proof.uses_ground_forall(), class != classes[depth]);
            assert!(proof.proves_instance(&source, n, class));
        }
        let mut without_edge = Ontology::with_interner(source.interner().clone());
        for (id, axiom) in source.axioms() {
            if id != edge_id {
                without_edge.add_axiom(axiom.clone());
            }
        }
        let without_edge = Arc::new(without_edge);
        assert!(
            build(&without_edge)
                .instance(&without_edge, n, a, None)
                .unwrap()
                .is_none()
        );
        for limits in [
            ImplicationLimits {
                work: p.stats().work - 1,
                ..Default::default()
            },
            ImplicationLimits {
                bytes: p.stats().charged_bytes - 1,
                ..Default::default()
            },
        ] {
            assert!(matches!(
                CheckedProgram::build(Arc::clone(&source), limits, None),
                Err(ImplicationMiss::Resource)
            ));
        }
    }
}

#[test]
fn noninteger_datatype_bridges_prove_decimal_rational_string_and_temporal_inclusions() {
    use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};

    let lang_string = Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString");
    let positive_cases: Vec<(&str, DataRange, DataRange)> = vec![
        (
            "decimal-subrange",
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("2.50", Datatype::Decimal),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("7.25", Datatype::Decimal),
                    ),
                ],
            },
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("0.0", Datatype::Decimal),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("10.0", Datatype::Decimal),
                    ),
                ],
            },
        ),
        (
            "int-exclusive-to-decimal",
            DataRange::Restriction {
                base: Datatype::Int,
                facets: vec![
                    (Facet::MinExclusive, Literal::int_literal("4")),
                    (Facet::MaxExclusive, Literal::int_literal("8")),
                ],
            },
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("5.0", Datatype::Decimal),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("7.0", Datatype::Decimal),
                    ),
                ],
            },
        ),
        (
            "decimal-to-rational-and-real",
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("0.75", Datatype::Decimal),
                )],
            },
            DataRange::Intersection(vec![
                DataRange::Datatype(Datatype::OwlRational),
                DataRange::Restriction {
                    base: Datatype::OwlReal,
                    facets: vec![(
                        Facet::MinInclusive,
                        Literal::typed("1/2", Datatype::OwlRational),
                    )],
                },
            ]),
        ),
        (
            "rational-subrange",
            DataRange::Restriction {
                base: Datatype::OwlRational,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("1/3", Datatype::OwlRational),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("2/3", Datatype::OwlRational),
                    ),
                ],
            },
            DataRange::Restriction {
                base: Datatype::OwlRational,
                facets: vec![
                    (
                        Facet::MinExclusive,
                        Literal::typed("0/1", Datatype::OwlRational),
                    ),
                    (
                        Facet::MaxExclusive,
                        Literal::typed("1/1", Datatype::OwlRational),
                    ),
                ],
            },
        ),
        (
            "ncname-implicit-minlength-to-string-and-plainliteral",
            DataRange::Datatype(Datatype::NcName),
            DataRange::Intersection(vec![
                DataRange::Datatype(Datatype::Token),
                DataRange::Restriction {
                    base: Datatype::String,
                    facets: vec![(Facet::MinLength, Literal::int_literal("1"))],
                },
                DataRange::Datatype(Datatype::PlainLiteral),
            ]),
        ),
        (
            "token-length-pattern-to-string-window",
            DataRange::Restriction {
                base: Datatype::Token,
                facets: vec![
                    (Facet::Length, Literal::int_literal("6")),
                    (Facet::Pattern, Literal::string_literal("[a-z]{6}")),
                ],
            },
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![
                    (Facet::MinLength, Literal::int_literal("4")),
                    (Facet::MaxLength, Literal::int_literal("8")),
                    (Facet::Pattern, Literal::string_literal("[a-z]{6}")),
                ],
            },
        ),
        (
            "distinct-pattern-language-containment",
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::string_literal("cal[0-9]{3}"))],
            },
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::string_literal(r"\i\c*"))],
            },
        ),
        (
            "pattern-restriction-narrows-to-derived-carrier",
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::string_literal("[a-z]+"))],
            },
            DataRange::Datatype(Datatype::NcName),
        ),
        (
            "pattern-and-length-product-entails-different-pattern",
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![
                    (Facet::Pattern, Literal::string_literal("a*")),
                    (Facet::Length, Literal::int_literal("3")),
                ],
            },
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::string_literal("a{3}"))],
            },
        ),
        (
            "anyuri-length-pattern-window",
            DataRange::Restriction {
                base: Datatype::AnyUri,
                facets: vec![
                    (Facet::Length, Literal::int_literal("6")),
                    (Facet::Pattern, Literal::string_literal("urn:[0-9]{2}")),
                ],
            },
            DataRange::Restriction {
                base: Datatype::AnyUri,
                facets: vec![
                    (Facet::MinLength, Literal::int_literal("4")),
                    (Facet::MaxLength, Literal::int_literal("8")),
                    (Facet::Pattern, Literal::string_literal("urn:[0-9]{2}")),
                ],
            },
        ),
        (
            "anyuri-oneof-to-uri-carrier",
            DataRange::OneOf(vec![
                Literal::typed("relative", Datatype::AnyUri),
                Literal::typed("urn:test:value", Datatype::AnyUri),
            ]),
            DataRange::Datatype(Datatype::AnyUri),
        ),
        (
            "xmlliteral-oneof-to-carrier-and-top",
            DataRange::OneOf(vec![
                Literal::typed("<reading id=\"1\"/>", Datatype::XmlLiteral),
                Literal::typed("<reading id=\"2\"></reading>", Datatype::XmlLiteral),
            ]),
            DataRange::Intersection(vec![
                DataRange::Datatype(Datatype::XmlLiteral),
                DataRange::Datatype(Datatype::RdfsLiteral),
            ]),
        ),
        (
            "plain-literal-langrange-narrowing",
            DataRange::Restriction {
                base: Datatype::PlainLiteral,
                facets: vec![(Facet::LangRange, Literal::string_literal("en-US"))],
            },
            DataRange::Restriction {
                base: Datatype::PlainLiteral,
                facets: vec![(Facet::LangRange, Literal::string_literal("en"))],
            },
        ),
        (
            "langstring-to-plainliteral-wildcard-langrange",
            DataRange::Datatype(lang_string.clone()),
            DataRange::Restriction {
                base: Datatype::PlainLiteral,
                facets: vec![(Facet::LangRange, Literal::string_literal("*"))],
            },
        ),
        (
            "datetimestamp-to-datetime-subrange",
            DataRange::Restriction {
                base: Datatype::DateTimeStamp,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("2026-09-19T00:00:00Z", Datatype::DateTimeStamp),
                    ),
                    (
                        Facet::MaxExclusive,
                        Literal::typed("2026-09-20T00:00:00Z", Datatype::DateTimeStamp),
                    ),
                ],
            },
            DataRange::Restriction {
                base: Datatype::DateTime,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2026-09-19T00:00:00Z", Datatype::DateTime),
                )],
            },
        ),
        (
            "temporal-zoned-strictly-beyond-14h-entails-unzoned",
            DataRange::Restriction {
                base: Datatype::DateTime,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2026-09-19T14:00:01Z", Datatype::DateTime),
                )],
            },
            DataRange::Restriction {
                base: Datatype::DateTime,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2026-09-19T00:00:00", Datatype::DateTime),
                )],
            },
        ),
        (
            "oneof-and-union-to-union-and-top-literal",
            DataRange::Union(vec![
                DataRange::OneOf(vec![
                    Literal::typed("1/3", Datatype::OwlRational),
                    Literal::typed("0.5", Datatype::Decimal),
                ]),
                DataRange::Datatype(Datatype::DateTimeStamp),
            ]),
            DataRange::Intersection(vec![
                DataRange::Union(vec![
                    DataRange::Restriction {
                        base: Datatype::OwlRational,
                        facets: vec![
                            (
                                Facet::MinExclusive,
                                Literal::typed("0/1", Datatype::OwlRational),
                            ),
                            (
                                Facet::MaxExclusive,
                                Literal::typed("1/1", Datatype::OwlRational),
                            ),
                        ],
                    },
                    DataRange::Datatype(Datatype::DateTime),
                ]),
                DataRange::Datatype(Datatype::RdfsLiteral),
            ]),
        ),
        (
            "empty-decimal-restriction-vacuously-implies-target",
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![
                    (
                        Facet::MinInclusive,
                        Literal::typed("5.0", Datatype::Decimal),
                    ),
                    (
                        Facet::MaxInclusive,
                        Literal::typed("2.0", Datatype::Decimal),
                    ),
                ],
            },
            DataRange::Datatype(Datatype::String),
        ),
    ];

    for (label, producer_range, consumer_range) in positive_cases {
        let mut source = Ontology::new();
        let sub = source.interner_mut().intern_concept("Sub");
        let sup = source.interner_mut().intern_concept("Sup");
        let prop = source.interner_mut().intern_data_property("p");
        let sample = source.interner_mut().intern_individual("sample");
        let p_ax = source.add_axiom(Axiom::SubClassOf(
            Concept::Named(sub),
            Concept::DataSomeValuesFrom(prop, producer_range),
        ));
        let c_ax = source.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(prop, consumer_range),
            Concept::Named(sup),
        ));
        let a_ax = source.add_axiom(Axiom::ClassAssertion(Concept::Named(sub), sample));
        let custom_prop = source.interner_mut().intern_data_property("customProp");
        let noise_sub = source.interner_mut().intern_concept("NoiseSub");
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(noise_sub),
            Concept::DataSomeValuesFrom(
                custom_prop,
                DataRange::Datatype(Datatype::Custom("urn:vendor:opaque".into())),
            ),
        ));

        let source = Arc::new(source);
        let program =
            CheckedProgram::build(Arc::clone(&source), ImplicationLimits::default(), None)
                .unwrap_or_else(|error| {
                    panic!("failed to build checked bridge for {label}: {error:?}")
                });
        let sub_proof = program
            .subsumption(&source, sub, sup, None)
            .unwrap()
            .unwrap_or_else(|| panic!("expected checked bridge for {label}"));
        assert!(sub_proof.proves_subsumption(&source, sub, sup), "{label}");
        assert_eq!(
            sub_proof.support().iter().copied().collect::<BTreeSet<_>>(),
            BTreeSet::from([p_ax, c_ax]),
            "exact premise support for {label}"
        );
        let inst_proof = program
            .instance(&source, sample, sup, None)
            .unwrap()
            .unwrap_or_else(|| panic!("expected instance bridge for {label}"));
        assert_eq!(
            inst_proof
                .support()
                .iter()
                .copied()
                .collect::<BTreeSet<_>>(),
            BTreeSet::from([p_ax, c_ax, a_ax]),
            "exact instance support for {label}"
        );
    }
}

#[test]
fn pattern_language_products_are_budgeted_and_replay_checked() {
    let mut source = Ontology::new();
    let sub = source.interner_mut().intern_concept("PatternSub");
    let sup = source.interner_mut().intern_concept("PatternSup");
    let property = source
        .interner_mut()
        .intern_data_property("patternProperty");
    source.add_axiom(Axiom::SubClassOf(
        Concept::Named(sub),
        Concept::DataSomeValuesFrom(
            property,
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::string_literal("cal[0-9]{3}"))],
            },
        ),
    ));
    source.add_axiom(Axiom::SubClassOf(
        Concept::DataSomeValuesFrom(
            property,
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::string_literal(r"\i\c*"))],
            },
        ),
        Concept::Named(sup),
    ));
    let source = Arc::new(source);
    let program = build(&source);
    assert!(
        program
            .subsumption(&source, sub, sup, None)
            .unwrap()
            .is_some()
    );
    assert!(program.stats().charged_bytes >= super::datatype::PATTERN_PRODUCT_ALLOCATION_CHARGE);
    for limits in [
        ImplicationLimits {
            work: program.stats().work - 1,
            ..Default::default()
        },
        ImplicationLimits {
            bytes: program.stats().charged_bytes - 1,
            ..Default::default()
        },
    ] {
        assert!(matches!(
            CheckedProgram::build(Arc::clone(&source), limits, None),
            Err(ImplicationMiss::Resource)
        ));
    }
}

#[test]
fn noninteger_datatype_bridges_reject_unsound_crossings_and_forged_range_proofs() {
    use super::datatype::RangeProof;
    use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};

    let lang_string = Datatype::from_iri("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString");
    let negative_cases: Vec<(&str, DataRange, DataRange)> = vec![
        (
            "float-is-disjoint-from-decimal-and-real",
            DataRange::Datatype(Datatype::Float),
            DataRange::Datatype(Datatype::OwlReal),
        ),
        (
            "double-is-disjoint-from-rational",
            DataRange::Datatype(Datatype::Double),
            DataRange::Datatype(Datatype::OwlRational),
        ),
        (
            "decimal-does-not-subsume-into-integer",
            DataRange::Datatype(Datatype::Decimal),
            DataRange::Datatype(Datatype::Integer),
        ),
        (
            "rational-does-not-subsume-into-decimal",
            DataRange::Datatype(Datatype::OwlRational),
            DataRange::Datatype(Datatype::Decimal),
        ),
        (
            "datetime-does-not-subsume-into-datetimestamp",
            DataRange::Datatype(Datatype::DateTime),
            DataRange::Datatype(Datatype::DateTimeStamp),
        ),
        (
            "temporal-exact-14h-boundary-is-still-incomparable",
            DataRange::Restriction {
                base: Datatype::DateTime,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2026-09-19T14:00:00Z", Datatype::DateTime),
                )],
            },
            DataRange::Restriction {
                base: Datatype::DateTime,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2026-09-19T00:00:00", Datatype::DateTime),
                )],
            },
        ),
        (
            "temporal-unzoned-within-14h-does-not-entail-zoned-on-datetime",
            DataRange::Restriction {
                base: Datatype::DateTime,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2026-09-19T14:00:00", Datatype::DateTime),
                )],
            },
            DataRange::Restriction {
                base: Datatype::DateTime,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2026-09-19T00:00:00Z", Datatype::DateTime),
                )],
            },
        ),
        (
            "untagged-string-never-matches-plainliteral-langrange",
            DataRange::Datatype(Datatype::String),
            DataRange::Restriction {
                base: Datatype::PlainLiteral,
                facets: vec![(Facet::LangRange, Literal::string_literal("*"))],
            },
        ),
        (
            "plainliteral-is-wider-than-string-and-langstring",
            DataRange::Datatype(Datatype::PlainLiteral),
            DataRange::Datatype(Datatype::String),
        ),
        (
            "broad-langrange-does-not-entail-narrower-subtag",
            DataRange::Restriction {
                base: Datatype::PlainLiteral,
                facets: vec![(Facet::LangRange, Literal::string_literal("en"))],
            },
            DataRange::Restriction {
                base: Datatype::PlainLiteral,
                facets: vec![(Facet::LangRange, Literal::string_literal("en-US"))],
            },
        ),
        (
            "near-miss-pattern-is-not-contained",
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::string_literal("cal[0-9]{2}"))],
            },
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::string_literal("cal[0-9]{3}"))],
            },
        ),
        (
            "pattern-with-colon-does-not-narrow-to-ncname",
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::Pattern, Literal::string_literal("a|:"))],
            },
            DataRange::Datatype(Datatype::NcName),
        ),
        (
            "token-allows-empty-string-unlike-ncname",
            DataRange::Datatype(Datatype::Token),
            DataRange::Restriction {
                base: Datatype::String,
                facets: vec![(Facet::MinLength, Literal::int_literal("1"))],
            },
        ),
        (
            "langstring-is-disjoint-from-string",
            DataRange::Datatype(lang_string),
            DataRange::Datatype(Datatype::String),
        ),
        (
            "anyuri-is-disjoint-from-string",
            DataRange::Datatype(Datatype::AnyUri),
            DataRange::Datatype(Datatype::String),
        ),
        (
            "xmlliteral-is-disjoint-from-string",
            DataRange::Datatype(Datatype::XmlLiteral),
            DataRange::Datatype(Datatype::String),
        ),
        (
            "xmlliteral-has-no-pattern-facet",
            DataRange::Restriction {
                base: Datatype::XmlLiteral,
                facets: vec![(Facet::Pattern, Literal::string_literal("reading"))],
            },
            DataRange::Datatype(Datatype::XmlLiteral),
        ),
        (
            "malformed-xmlliteral-oneof-is-unsupported",
            DataRange::OneOf(vec![Literal::typed("<unclosed>", Datatype::XmlLiteral)]),
            DataRange::Datatype(Datatype::XmlLiteral),
        ),
        (
            "datetimestamp-rejects-unzoned-facet-bound",
            DataRange::Restriction {
                base: Datatype::DateTimeStamp,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2026-09-19T00:00:00", Datatype::DateTime),
                )],
            },
            DataRange::Datatype(Datatype::DateTime),
        ),
        (
            "decimal-rejects-inapplicable-pattern-facet",
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![(Facet::Pattern, Literal::string_literal("[0-9]+"))],
            },
            DataRange::Datatype(Datatype::Decimal),
        ),
    ];

    for (label, producer_range, consumer_range) in negative_cases {
        let mut source = Ontology::new();
        let sub = source.interner_mut().intern_concept("Sub");
        let sup = source.interner_mut().intern_concept("Sup");
        let prop = source.interner_mut().intern_data_property("p");
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(sub),
            Concept::DataSomeValuesFrom(prop, producer_range),
        ));
        source.add_axiom(Axiom::SubClassOf(
            Concept::DataSomeValuesFrom(prop, consumer_range),
            Concept::Named(sup),
        ));
        let source = Arc::new(source);
        assert!(
            build(&source)
                .subsumption(&source, sub, sup, None)
                .unwrap()
                .is_none(),
            "unsound bridge accepted for {label}"
        );
    }

    let mut valid_source = Ontology::new();
    let sub = valid_source.interner_mut().intern_concept("Sub");
    let sup = valid_source.interner_mut().intern_concept("Sup");
    let prop = valid_source.interner_mut().intern_data_property("p");
    valid_source.add_axiom(Axiom::SubClassOf(
        Concept::Named(sub),
        Concept::DataSomeValuesFrom(
            prop,
            DataRange::Restriction {
                base: Datatype::Decimal,
                facets: vec![(
                    Facet::MinInclusive,
                    Literal::typed("2.5", Datatype::Decimal),
                )],
            },
        ),
    ));
    valid_source.add_axiom(Axiom::SubClassOf(
        Concept::DataSomeValuesFrom(prop, DataRange::Datatype(Datatype::OwlRational)),
        Concept::Named(sup),
    ));
    let valid_source = Arc::new(valid_source);
    for forged in [
        RangeProof::Reflexive,
        RangeProof::TopLiteral,
        RangeProof::EmptySource,
        RangeProof::DatatypeSubtype,
        RangeProof::RestrictionSubsumes,
        RangeProof::OneOfInclusion,
        RangeProof::IntersectionEliminate {
            index: 0,
            next: Box::new(RangeProof::Reflexive),
        },
        RangeProof::IntersectionIntroduce {
            proofs: vec![RangeProof::Reflexive].into_boxed_slice(),
        },
        RangeProof::UnionIntroduce {
            index: 0,
            next: Box::new(RangeProof::Reflexive),
        },
        RangeProof::UnionEliminate {
            proofs: vec![RangeProof::Reflexive].into_boxed_slice(),
        },
    ] {
        let mut tampered = Arc::try_unwrap(build(&valid_source)).unwrap();
        let step = tampered
            .proofs
            .iter_mut()
            .find(|step| matches!(step.rule, Rule::DatatypeBridge { .. }))
            .unwrap();
        let Rule::DatatypeBridge { bridge } = &mut step.rule else {
            unreachable!();
        };
        bridge.range = forged.clone();
        let mut budget = Budget {
            limits: ImplicationLimits::default(),
            token: None,
            work: 0,
            bytes: 0,
        };
        assert!(
            matches!(
                super::verify::verify(&tampered, &valid_source, &mut budget),
                Err(ImplicationMiss::InvalidProof)
            ),
            "forged RangeProof {forged:?} was accepted"
        );
    }
}
