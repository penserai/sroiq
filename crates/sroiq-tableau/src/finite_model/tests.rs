use super::*;
use sroiq_syntax::{
    Axiom, Concept, IndividualName, Ontology, Role, SubRoleExpression,
    datatype::{DataRange, Datatype, Literal},
};
use std::collections::BTreeSet;
use std::sync::Arc;

fn empty(source: &Ontology, n: usize) -> Interpretation {
    let i = source.interner();
    Interpretation {
        objects: n,
        individuals: vec![0; i.individual_count()],
        classes: vec![vec![false; n]; i.concept_count()],
        roles: vec![BTreeSet::new(); i.role_count()],
        data: vec![BTreeSet::new(); i.data_property_count()],
    }
}
fn valid(source: &Ontology, model: Interpretation) -> bool {
    let limits = CandidateLimits::default();
    let dense = validate_model(
        source,
        UncheckedModel::new(source, model.clone()),
        &limits,
        None,
    )
    .map(|_| ());
    let scalar = validate::validate_scalar(
        source,
        UncheckedModel::new(source, model),
        &Budget::new(&limits, None),
    )
    .map(|_| ());
    assert_eq!(
        dense, scalar,
        "role view changed original-source validation"
    );
    dense.is_ok()
}
fn miss(source: &Ontology) -> CandidateMiss {
    match propose(source, &CandidateLimits::default(), None) {
        CandidateResult::Miss(m) => m,
        CandidateResult::Found(_) => panic!("unexpected candidate"),
    }
}
fn names() -> (Ontology, IndividualName, IndividualName, Concept, Role) {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_individual("urn:a");
    let b = source.interner_mut().intern_individual("urn:b");
    let c = Concept::Named(source.interner_mut().intern_concept("urn:C"));
    let r = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    (source, a, b, c, r)
}

#[test]
fn shared_expression_cache_preserves_original_source_validation() {
    let (mut source, a, _, c, r) = names();
    let compound = Concept::and([c.clone(), Concept::not(c.clone())]);
    source.extend_axioms([
        Axiom::SubClassOf(compound.clone(), Concept::Bottom),
        Axiom::SubClassOf(Concept::and([Concept::not(c.clone()), c]), Concept::Bottom),
        Axiom::ClassAssertion(Concept::at_most(u32::MAX, r, compound), a),
    ]);
    let model = find_model(&source, &CandidateLimits::default(), None).unwrap();
    assert!(model.stats().expression_intern_hits > 0);
    assert!(model.stats().expression_cache_hits > 0);
    assert!(model.stats().expression_nodes > 0);
    assert!(valid(&source, model.interpretation().clone()));
    source.add_axiom(Axiom::ClassAssertion(
        Concept::not(Concept::at_most(u32::MAX, r, Concept::Top)),
        a,
    ));
    // No witness in the bounded domain is not an OWL inconsistency proof.
    assert_eq!(miss(&source), CandidateMiss::BoundedUnsat);
}

#[test]
fn nonempty_domain_and_total_declared_signature() {
    let source = Ontology::new();
    assert_eq!(
        find_model(&source, &CandidateLimits::default(), None)
            .unwrap()
            .interpretation()
            .objects,
        1
    );
    assert!(!valid(&source, empty(&source, 0)));
    let (source, _, _, _, _) = names();
    let m = find_model(&source, &CandidateLimits::default(), None).unwrap();
    assert_eq!(m.interpretation().individuals.len(), 2);
    assert_eq!(m.interpretation().classes.len(), 1);
    assert_eq!(m.interpretation().roles.len(), 1);
}

#[test]
fn large_alias_signature_is_independent_of_object_limit() {
    const NAMES: usize = 2_048;
    let mut source = Ontology::new();
    let names: Vec<_> = (0..NAMES)
        .map(|index| {
            source
                .interner_mut()
                .intern_individual(&format!("urn:alias:{index}"))
        })
        .collect();
    let last = names[NAMES - 1];
    source.add_axiom(Axiom::SameIndividual(names));
    let source = Arc::new(source);

    let limits = CandidateLimits {
        individual_names: NAMES,
        objects: 1,
        ..CandidateLimits::default()
    };
    let model = empty(&source, 1);
    let validated = validate_model(
        &source,
        UncheckedModel::new(&source, model.clone()),
        &limits,
        None,
    )
    .unwrap();
    let owned = Arc::new(validated.into_owned(Arc::clone(&source)).unwrap());
    assert!(
        owned
            .witness(
                &source,
                ModelQuery::NotInstance(last, &Concept::Bottom),
                &QueryLimits::default(),
                None,
            )
            .unwrap()
            .is_some()
    );

    let below_signature = CandidateLimits {
        individual_names: NAMES - 1,
        ..limits.clone()
    };
    assert!(matches!(
        validate_model(
            &source,
            UncheckedModel::new(&source, model.clone()),
            &below_signature,
            None
        ),
        Err(ModelRejection::Resource(CandidateMiss::Budget))
    ));

    let mut out_of_range = model.clone();
    out_of_range.individuals[NAMES - 1] = 1;
    assert!(matches!(
        validate_model(
            &source,
            UncheckedModel::new(&source, out_of_range),
            &limits,
            None
        ),
        Err(ModelRejection::Malformed)
    ));

    let mut unequal = model;
    unequal.objects = 2;
    unequal.individuals[NAMES - 1] = 1;
    let two_objects = CandidateLimits {
        objects: 2,
        ..limits
    };
    assert!(matches!(
        validate_model(
            &source,
            UncheckedModel::new(&source, unequal),
            &two_objects,
            None
        ),
        Err(ModelRejection::Violated(_))
    ));
}

#[test]
fn every_certificate_field_is_checked() {
    let (mut source, a, b, c, r) = names();
    let p = source.interner_mut().intern_data_property("urn:p");
    source.extend_axioms([
        Axiom::ClassAssertion(c, a),
        Axiom::ObjectPropertyAssertion(r, a, b),
        Axiom::DataPropertyAssertion(p, a, Literal::int_literal("1")),
        Axiom::DifferentIndividuals(vec![a, b]),
    ]);
    let m = find_model(&source, &CandidateLimits::default(), None)
        .unwrap()
        .interpretation()
        .clone();
    let mut mutations: Vec<Interpretation> = vec![];
    let mut x = m.clone();
    x.objects = 0;
    mutations.push(x);
    let mut x = m.clone();
    x.individuals.pop();
    mutations.push(x);
    let mut x = m.clone();
    x.individuals[0] = 999;
    mutations.push(x);
    let mut x = m.clone();
    x.individuals[1] = x.individuals[0];
    mutations.push(x);
    let mut x = m.clone();
    x.classes.clear();
    mutations.push(x);
    let mut x = m.clone();
    x.classes[0].pop();
    mutations.push(x);
    let mut x = m.clone();
    x.classes[0][0] = false;
    mutations.push(x);
    let mut x = m.clone();
    x.roles[0].clear();
    mutations.push(x);
    let mut x = m.clone();
    x.roles[0].insert((0, 999));
    mutations.push(x);
    let mut x = m.clone();
    x.roles.push(BTreeSet::new());
    mutations.push(x);
    let mut x = m.clone();
    x.data[0].clear();
    mutations.push(x);
    let mut x = m.clone();
    x.data[0].insert((999, 1));
    mutations.push(x);
    for (index, x) in mutations.into_iter().enumerate() {
        assert!(!valid(&source, x), "corruption {index}");
    }
    let different_source = source.clone();
    assert!(matches!(
        validate_model(
            &different_source,
            UncheckedModel::new(&source, m),
            &CandidateLimits::default(),
            None
        ),
        Err(ModelRejection::SourceMismatch)
    ));
}

#[test]
fn builtins_are_fixed_even_when_only_declared() {
    let mut source = Ontology::new();
    source
        .interner_mut()
        .intern_concept("http://www.w3.org/2002/07/owl#Thing");
    source
        .interner_mut()
        .intern_concept("http://www.w3.org/2002/07/owl#Nothing");
    source
        .interner_mut()
        .intern_role("http://www.w3.org/2002/07/owl#topObjectProperty");
    source
        .interner_mut()
        .intern_role("http://www.w3.org/2002/07/owl#bottomObjectProperty");
    let m = find_model(&source, &CandidateLimits::default(), None)
        .unwrap()
        .interpretation()
        .clone();
    assert_eq!(m.classes, vec![vec![true], vec![false]]);
    assert_eq!(m.roles[0], BTreeSet::from([(0, 0)]));
    for k in 0..4 {
        let mut bad = m.clone();
        match k {
            0 => bad.classes[0][0] = false,
            1 => bad.classes[1][0] = true,
            2 => bad.roles[0].clear(),
            _ => {
                bad.roles[1].insert((0, 0));
            }
        }
        assert!(!valid(&source, bad));
    }
    let bottom = source
        .interner_mut()
        .intern_data_property("http://www.w3.org/2002/07/owl#bottomDataProperty");
    let a = source.interner_mut().intern_individual("urn:a");
    source.add_axiom(Axiom::DataPropertyAssertion(
        bottom,
        a,
        Literal::int_literal("1"),
    ));
    assert!(find_model(&source, &CandidateLimits::default(), None).is_err());
}

#[test]
fn import_closure_and_unsupported_grammar_fail_closed() {
    let (mut source, _, _, _, r) = names();
    source.add_import("urn:missing");
    assert_eq!(miss(&source), CandidateMiss::UnresolvedImports);
    assert!(!valid(&source, empty(&source, 2)));
    assert!(!source.mark_import_resolved("urn:unrelated"));
    assert!(source.mark_import_resolved("urn:missing"));
    assert!(find_model(&source, &CandidateLimits::default(), None).is_ok());
    source.add_axiom(Axiom::HasKey(Concept::Bottom, vec![r], vec![]));
    assert_eq!(miss(&source), CandidateMiss::Unsupported);
    assert!(!valid(&source, empty(&source, 2)));
    let mut other = Ontology::new();
    let p = other.interner_mut().intern_data_property("urn:p");
    // Vacuous antecedents must not hide unsupported class constructors.
    other.add_axiom(Axiom::SubClassOf(
        Concept::Bottom,
        Concept::data_exists(p, DataRange::Datatype(Datatype::String)),
    ));
    assert_eq!(miss(&other), CandidateMiss::Unsupported);
    assert!(!valid(&other, empty(&other, 1)));
}

#[test]
fn string_property_range_accepts_only_empty_integer_relations() {
    let mut source = Ontology::new();
    let p = source.interner_mut().intern_data_property("p");
    source.add_axiom(Axiom::DataPropertyRange(
        p,
        DataRange::Datatype(Datatype::String),
    ));
    let mut model = empty(&source, 1);
    assert!(valid(&source, model.clone()));
    model.data[p.as_u32() as usize].insert((0, 1));
    assert!(!valid(&source, model));
    source.add_axiom(Axiom::DataPropertyRange(
        p,
        DataRange::Datatype(Datatype::Custom("unknown".into())),
    ));
    assert!(!valid(&source, empty(&source, 1)));
}

#[test]
fn optional_edges_produce_a_model_where_mandatory_graph_cannot() {
    let (mut source, a, b, _, r) = names();
    source.extend_axioms([
        Axiom::DifferentIndividuals(vec![a, b]),
        Axiom::ClassAssertion(Concept::exists(r, Concept::Nominal(b)), a),
    ]);
    let m = find_model(&source, &CandidateLimits::default(), None).unwrap();
    assert!(m.interpretation().roles[0].contains(&(0, 1)));
    let mut fixed = m.interpretation().clone();
    fixed.roles[0].clear();
    assert!(!valid(&source, fixed));
}

#[test]
fn forced_equality_recloses_mandatory_edges() {
    let (mut source, a, b, c, r) = names();
    let d = source.interner_mut().intern_individual("urn:d");
    let s = Role::Atomic(source.interner_mut().intern_role("urn:s"));
    source.extend_axioms([
        Axiom::ObjectPropertyAssertion(r, a, b),
        Axiom::ObjectPropertyAssertion(r, a, d),
        Axiom::FunctionalObjectProperty(r),
        Axiom::InverseObjectProperties(r, s),
        Axiom::ClassAssertion(c.clone(), b),
        Axiom::ClassAssertion(c, d),
    ]);
    let m = find_model(&source, &CandidateLimits::default(), None).unwrap();
    assert_eq!(
        m.interpretation().individuals[1],
        m.interpretation().individuals[2]
    );
    assert!(m.interpretation().roles[1].contains(&(1, 0)));
}

fn candidate_miss_then_consistent(source: Ontology) {
    assert_eq!(miss(&source), CandidateMiss::BoundedUnsat);
    assert_eq!(
        crate::AlchReasoner::new(source)
            .unwrap()
            .check_consistency(),
        crate::Consistency::Consistent
    );
}

#[test]
fn finite_misses_do_not_refute_fresh_objects_or_unproposed_merges_or_edges() {
    let (mut source, a, _, _, r) = names();
    source.add_axiom(Axiom::ClassAssertion(
        Concept::at_least(3, r, Concept::Top),
        a,
    ));
    candidate_miss_then_consistent(source);

    let (mut source, a, b, _, _) = names();
    source.add_axiom(Axiom::ClassAssertion(Concept::Nominal(b), a));
    candidate_miss_then_consistent(source);

    let (mut source, a, b, c, r) = names();
    source.extend_axioms([
        Axiom::ClassAssertion(Concept::not(c.clone()), a),
        Axiom::ClassAssertion(c.clone(), b),
        Axiom::ClassAssertion(Concept::exists(r, c), a),
    ]);
    candidate_miss_then_consistent(source);
}

#[test]
fn injective_successor_with_predecessor_free_root_has_only_infinite_models() {
    let mut source = Ontology::new();
    let root = source.interner_mut().intern_individual("urn:root");
    let r = Role::Atomic(source.interner_mut().intern_role("urn:successor"));
    source.extend_axioms([
        Axiom::SubClassOf(Concept::Top, Concept::exists(r, Concept::Top)),
        Axiom::FunctionalObjectProperty(r),
        Axiom::InverseFunctionalObjectProperty(r),
        Axiom::ClassAssertion(Concept::at_most(0, r.invert(), Concept::Top), root),
    ]);
    assert_eq!(miss(&source), CandidateMiss::BoundedUnsat);
    // In finite sets an injective total endofunction is surjective, violating
    // the root condition. Enumerate all candidate relations on carriers 1..3.
    for n in 1..=3 {
        for bits in 0..(1usize << (n * n)) {
            let mut m = empty(&source, n);
            m.roles[0] = (0..n)
                .flat_map(|x| (0..n).map(move |y| (x, y)))
                .filter(|&(x, y)| bits & (1 << (x * n + y)) != 0)
                .collect();
            assert!(!valid(&source, m));
        }
    }
    let result = crate::AlchReasoner::new(source)
        .unwrap()
        .check_consistency();
    assert_ne!(
        result,
        crate::Consistency::Inconsistent,
        "bounded miss must not supply a refutation"
    );
}

#[test]
fn object_and_data_values_stay_distinct_and_integer_identity_is_exact() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_individual("urn:1");
    let p = source.interner_mut().intern_data_property("urn:p");
    source.extend_axioms([
        Axiom::DataPropertyAssertion(p, a, Literal::int_literal("+001")),
        Axiom::DataPropertyAssertion(
            p,
            a,
            Literal {
                lexical: "1".into(),
                datatype: Datatype::UnsignedByte,
                lang: None,
            },
        ),
        Axiom::FunctionalDataProperty(p),
        Axiom::DataPropertyRange(p, DataRange::Datatype(Datatype::PositiveInteger)),
    ]);
    let m = find_model(&source, &CandidateLimits::default(), None).unwrap();
    assert_eq!(m.interpretation().data[0], BTreeSet::from([(0, 1)]));
    let mut bad = m.interpretation().clone();
    bad.data[0].insert((0, 2));
    assert!(!valid(&source, bad));
    source.add_axiom(Axiom::NegativeDataPropertyAssertion(
        p,
        a,
        Literal::int_literal("1"),
    ));
    assert_eq!(miss(&source), CandidateMiss::BoundedUnsat);
}

#[test]
fn cardinality_circuits_count_objects_not_distinct_boolean_formulas() {
    let limits = CandidateLimits::default();
    for bits in 0..4u32 {
        for k in 0..=6u64 {
            for expected in [false, true] {
                let budget = Budget::new(&limits, None);
                let mut cnf = cnf::Cnf::new(&budget).unwrap();
                let a = cnf.fresh().unwrap();
                let b = cnf.fresh().unwrap();
                let formula = cnf.at_least(k, vec![a, a, b, 1, -1]).unwrap();
                cnf.add(vec![if bits & 1 != 0 { a } else { -a }]).unwrap();
                cnf.add(vec![if bits & 2 != 0 { b } else { -b }]).unwrap();
                cnf.add(vec![if expected { formula } else { -formula }])
                    .unwrap();
                let count = 1 + 2 * u64::from(bits & 1 != 0) + u64::from(bits & 2 != 0);
                assert_eq!(
                    sat::solve(&cnf.flat, cnf.variables, &budget).is_ok(),
                    expected == (count >= k)
                );
            }
        }
    }
}

#[test]
fn cardinality_vacuity_self_and_inverse_have_direct_semantics() {
    let (mut source, a, b, c, r) = names();
    source.extend_axioms([
        Axiom::DifferentIndividuals(vec![a, b]),
        Axiom::ClassAssertion(c.clone(), a),
        Axiom::ClassAssertion(c.clone(), b),
        Axiom::ObjectPropertyAssertion(r, a, a),
        Axiom::ObjectPropertyAssertion(r, a, b),
        Axiom::ClassAssertion(Concept::exactly(2, r, c), a),
        Axiom::ClassAssertion(Concept::HasSelf(r), a),
        Axiom::ClassAssertion(Concept::forall(r, Concept::Bottom), b),
        Axiom::ClassAssertion(Concept::exists(r.invert(), Concept::Nominal(a)), b),
    ]);
    assert!(find_model(&source, &CandidateLimits::default(), None).is_ok());
    source.add_axiom(Axiom::ClassAssertion(
        Concept::at_least(u32::MAX, r, Concept::Top),
        a,
    ));
    assert_eq!(miss(&source), CandidateMiss::BoundedUnsat);
}

#[test]
fn source_axioms_and_rbox_corruptions_are_all_checked() {
    let (mut source, a, b, c, r) = names();
    let d = source.interner_mut().intern_individual("urn:d");
    let s = Role::Atomic(source.interner_mut().intern_role("urn:s"));
    source.extend_axioms([
        Axiom::ObjectPropertyAssertion(r, a, b),
        Axiom::ObjectPropertyAssertion(r, b, d),
        Axiom::TransitiveObjectProperty(r),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s),
        Axiom::ObjectPropertyDomain(s, c.clone()),
        Axiom::ObjectPropertyRange(s, c),
        Axiom::DifferentIndividuals(vec![a, b, d]),
        Axiom::IrreflexiveObjectProperty(r),
        Axiom::AsymmetricObjectProperty(r),
    ]);
    let m = find_model(&source, &CandidateLimits::default(), None)
        .unwrap()
        .interpretation()
        .clone();
    for (r, edge) in [(0, (0, 2)), (1, (0, 1)), (1, (0, 2))] {
        let mut bad = m.clone();
        bad.roles[r].remove(&edge);
        assert!(!valid(&source, bad));
    }
    let mut bad = m.clone();
    bad.roles[0].insert((1, 0));
    assert!(!valid(&source, bad));
    let mut bad = m;
    bad.classes[0][2] = false;
    assert!(!valid(&source, bad));
}

#[test]
fn duplicate_disjoint_classes_and_properties_are_not_deduplicated() {
    let (mut source, a, b, c, r) = names();
    source.extend_axioms([
        Axiom::ClassAssertion(c.clone(), a),
        Axiom::DisjointClasses(vec![c.clone(), c]),
    ]);
    assert_eq!(miss(&source), CandidateMiss::BoundedUnsat);
    let mut other = Ontology::with_interner(source.interner().clone());
    other.extend_axioms([
        Axiom::ObjectPropertyAssertion(r, a, b),
        Axiom::DisjointObjectProperties(vec![r, r]),
    ]);
    assert_eq!(miss(&other), CandidateMiss::BoundedUnsat);
}

#[test]
fn structural_resource_limits_decline_without_partial_acceptance() {
    let (mut source, a, b, _, r) = names();
    source.add_axiom(Axiom::ClassAssertion(
        Concept::exists(r, Concept::Nominal(b)),
        a,
    ));
    for kind in 0..11 {
        let mut limits = CandidateLimits::default();
        match kind {
            0 => limits.individual_names = 0,
            1 => limits.objects = 0,
            2 => limits.axioms = 0,
            3 => limits.source_nodes = 0,
            4 => limits.edges = 0,
            5 => limits.variables = 0,
            6 => limits.clauses = 0,
            7 => limits.cnf_literals = 0,
            8 => limits.expression_cells = 0,
            9 => limits.operations = 0,
            _ => limits.time = Duration::ZERO,
        }
        assert!(
            matches!(
                propose(&source, &limits, None),
                CandidateResult::Miss(CandidateMiss::Budget)
            ),
            "boundary {kind}"
        );
    }
}

#[test]
fn source_list_and_certificate_edge_limits_precede_iteration() {
    let (mut source, a, _, _, _) = names();
    source.add_axiom(Axiom::SameIndividual(vec![a; 17]));
    let limits = CandidateLimits {
        source_nodes: 16,
        ..CandidateLimits::default()
    };
    assert!(matches!(
        propose(&source, &limits, None),
        CandidateResult::Miss(CandidateMiss::Budget)
    ));
    assert!(matches!(
        validate_model(
            &source,
            UncheckedModel::new(&source, empty(&source, 2)),
            &limits,
            None
        ),
        Err(ModelRejection::Resource(CandidateMiss::Budget))
    ));
    let (source, _, _, _, _) = names();
    let mut model = empty(&source, 2);
    model.roles[0] = BTreeSet::from([(0, 0), (0, 1)]);
    let limits = CandidateLimits {
        edges: 1,
        ..CandidateLimits::default()
    };
    assert!(matches!(
        validate_model(&source, UncheckedModel::new(&source, model), &limits, None),
        Err(ModelRejection::Resource(CandidateMiss::Budget))
    ));
}

#[test]
fn cancellation_covers_preparation_and_validation() {
    let (mut source, a, _, c, r) = names();
    for _ in 0..1000 {
        source.add_axiom(Axiom::ClassAssertion(Concept::forall(r, c.clone()), a));
    }
    for cut in 0..=3 {
        assert!(matches!(
            propose(
                &source,
                &CandidateLimits::default(),
                Some(&CancellationToken::after_checks(cut))
            ),
            CandidateResult::Miss(CandidateMiss::Cancelled)
        ));
        assert!(matches!(
            validate_model(
                &source,
                UncheckedModel::new(&source, empty(&source, 2)),
                &CandidateLimits::default(),
                Some(&CancellationToken::after_checks(cut))
            ),
            Err(ModelRejection::Resource(CandidateMiss::Cancelled))
        ));
    }
}

fn pigeonhole(pigeons: usize, holes: usize) -> (Vec<i32>, usize) {
    let variable = |p, h| (2 + p * holes + h) as i32;
    let mut flat = vec![1, 0];
    for p in 0..pigeons {
        for h in 0..holes {
            flat.push(variable(p, h));
        }
        flat.push(0);
    }
    for h in 0..holes {
        for a in 0..pigeons {
            for b in a + 1..pigeons {
                flat.extend([-variable(a, h), -variable(b, h), 0]);
            }
        }
    }
    (flat, 1 + pigeons * holes)
}

#[test]
fn sat_memory_exhaustion_propagation_and_in_search_cancellation_are_misses() {
    let (clauses, variables) = pigeonhole(12, 11);
    for bytes in [0, 1, 64, 1024, 8192] {
        let limits = CandidateLimits {
            sat_bytes: bytes,
            ..CandidateLimits::default()
        };
        assert_eq!(
            sat::solve(&clauses, variables, &Budget::new(&limits, None)),
            Err(CandidateMiss::Budget)
        );
        // Every failed solve releases its arena; subsequent solves still work.
        assert!(sat::solve(&[1, 0], 1, &Budget::new(&CandidateLimits::default(), None)).is_ok());
    }
    let limits = CandidateLimits {
        propagations: 1,
        ..CandidateLimits::default()
    };
    assert_eq!(
        sat::solve(&clauses, variables, &Budget::new(&limits, None)),
        Err(CandidateMiss::SolverUnknown)
    );
    let limits = CandidateLimits {
        propagations: u64::MAX,
        time: Duration::from_secs(2),
        ..CandidateLimits::default()
    };
    let token = CancellationToken::after_checks(100);
    assert_eq!(
        sat::solve(&clauses, variables, &Budget::new(&limits, Some(&token))),
        Err(CandidateMiss::Cancelled)
    );
    let limits = CandidateLimits {
        time: Duration::from_millis(10),
        propagations: u64::MAX,
        ..limits
    };
    let started = Instant::now();
    assert_eq!(
        sat::solve(&clauses, variables, &Budget::new(&limits, None)),
        Err(CandidateMiss::Budget)
    );
    assert!(started.elapsed() < Duration::from_secs(1));
}

// Independently enumerate two-object interpretations. This oracle is scalar,
// recursive and uncached; it knows nothing about SAT literals or evaluator rows.
fn truth(c: &Concept, x: usize, bits: u8, edges: u8, map: &[usize]) -> bool {
    let edge = |r: Role, a: usize, b: usize| {
        let (a, b) = if r.is_inverse() { (b, a) } else { (a, b) };
        edges & (1u8 << (2 * a + b)) != 0
    };
    match c {
        Concept::Top => true,
        Concept::Bottom => false,
        Concept::Named(n) => bits & (1 << (n.as_u32() as usize * 2 + x)) != 0,
        Concept::Nominal(n) => map[n.as_u32() as usize] == x,
        Concept::Not(c) => !truth(c, x, bits, edges, map),
        Concept::And(cs) => cs.iter().all(|c| truth(c, x, bits, edges, map)),
        Concept::Or(cs) => cs.iter().any(|c| truth(c, x, bits, edges, map)),
        Concept::Exists(r, c) => (0..2).any(|y| edge(*r, x, y) && truth(c, y, bits, edges, map)),
        Concept::Forall(r, c) => (0..2).all(|y| !edge(*r, x, y) || truth(c, y, bits, edges, map)),
        Concept::AtLeast(k, r, c) => {
            (0..2)
                .filter(|&y| edge(*r, x, y) && truth(c, y, bits, edges, map))
                .count() as u64
                >= u64::from(*k)
        }
        Concept::AtMost(k, r, c) => {
            (0..2)
                .filter(|&y| edge(*r, x, y) && truth(c, y, bits, edges, map))
                .count() as u64
                <= u64::from(*k)
        }
        Concept::HasSelf(r) => edge(*r, x, x),
        _ => panic!("oracle fragment"),
    }
}

#[test]
fn validator_agrees_with_exhaustive_two_object_oracle() {
    let (base, a, b, c, r) = names();
    let expressions = [
        c.clone(),
        Concept::not(c.clone()),
        Concept::Nominal(b),
        Concept::exists(r, c.clone()),
        Concept::forall(r, c.clone()),
        Concept::exists(r.invert(), Concept::Nominal(a)),
        Concept::forall(r.invert(), Concept::not(c.clone())),
        Concept::HasSelf(r),
        Concept::at_least(0, r, c.clone()),
        Concept::at_least(1, r, c.clone()),
        Concept::at_least(2, r, c.clone()),
        Concept::at_most(0, r, c.clone()),
        Concept::at_most(1, r, c.clone()),
        Concept::at_most(u32::MAX, r, c.clone()),
        Concept::not(Concept::exists(r, Concept::not(c.clone()))),
        Concept::and([Concept::Nominal(a), Concept::forall(r, c.clone())]),
        Concept::or([Concept::Nominal(b), Concept::exists(r.invert(), c)]),
        Concept::And(vec![]),
        Concept::Or(vec![]),
    ];
    for expression in expressions {
        let mut source = base.clone();
        source.add_axiom(Axiom::ClassAssertion(expression.clone(), a));
        for bits in 0..4u8 {
            for edges in 0..16u8 {
                for map_bits in 0..4usize {
                    let map = vec![map_bits & 1, map_bits >> 1];
                    let mut model = empty(&source, 2);
                    model.individuals = map.clone();
                    model.classes[0] = vec![bits & 1 != 0, bits & 2 != 0];
                    model.roles[0] = (0..2)
                        .flat_map(|x| (0..2).map(move |y| (x, y)))
                        .filter(|&(x, y)| edges & (1 << (2 * x + y)) != 0)
                        .collect();
                    assert_eq!(
                        valid(&source, model),
                        truth(&expression, map[0], bits, edges, &map),
                        "{expression:?}, {bits}, {edges}, {map:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_source_model_is_never_reused_for_a_false_query_denial() {
    let (mut source, a, _, c, _) = names();
    source.add_axiom(Axiom::ClassAssertion(c.clone(), a));
    assert!(find_model(&source, &CandidateLimits::default(), None).is_ok());
    let compiled = crate::CompiledOntology::compile(source).unwrap();
    let extension = compiled.extend_with_augmentation(Axiom::ClassAssertion(Concept::not(c), a));
    assert_ne!(
        extension.source_axiom_count as usize,
        extension.source_ontology.len()
    );
    let session = crate::ReasonerSession::from_compiled(std::sync::Arc::new(extension));
    assert_eq!(
        session.check_consistency(),
        crate::Consistency::Inconsistent
    );
}

#[test]
fn all_object_role_axioms_agree_with_exhaustive_relation_oracle() {
    let (mut base, a, b, _, r) = names();
    let s = Role::Atomic(base.interner_mut().intern_role("urn:s"));
    let edge = |bits: u8, x: usize, y: usize| bits & (1 << (2 * x + y)) != 0;
    let transpose = |bits: u8| (bits & 9) | ((bits & 2) << 1) | ((bits & 4) >> 1);
    for left in 0..16u8 {
        for right in 0..16u8 {
            let checks = [
                (Axiom::ReflexiveObjectProperty(r), left & 9 == 9),
                (Axiom::IrreflexiveObjectProperty(r), left & 9 == 0),
                (Axiom::SymmetricObjectProperty(r), left == transpose(left)),
                (
                    Axiom::AsymmetricObjectProperty(r),
                    left & transpose(left) == 0,
                ),
                (
                    Axiom::FunctionalObjectProperty(r),
                    (left & 3).count_ones() <= 1 && (left & 12).count_ones() <= 1,
                ),
                (
                    Axiom::InverseFunctionalObjectProperty(r),
                    (left & 5).count_ones() <= 1 && (left & 10).count_ones() <= 1,
                ),
                (
                    Axiom::InverseObjectProperties(r, s),
                    left == transpose(right),
                ),
                (Axiom::EquivalentObjectProperties(vec![r, s]), left == right),
                (
                    Axiom::DisjointObjectProperties(vec![r, s]),
                    left & right == 0,
                ),
                (
                    Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s),
                    left & !right == 0,
                ),
                (
                    Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r.invert()), s),
                    transpose(left) & !right == 0,
                ),
                (
                    Axiom::SubObjectPropertyOf(SubRoleExpression::Role(Role::Top), r),
                    left == 15,
                ),
                (
                    Axiom::NegativeObjectPropertyAssertion(Role::Top, a, b),
                    false,
                ),
                (
                    Axiom::NegativeObjectPropertyAssertion(r, a, b),
                    !edge(left, 0, 1),
                ),
                (
                    Axiom::TransitiveObjectProperty(r),
                    (0..2).all(|x| {
                        (0..2).all(|y| {
                            (0..2)
                                .all(|z| !edge(left, x, y) || !edge(left, y, z) || edge(left, x, z))
                        })
                    }),
                ),
                (
                    Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(vec![r, s]), s),
                    (0..2).all(|x| {
                        (0..2).all(|y| {
                            (0..2).all(|z| {
                                !edge(left, x, y) || !edge(right, y, z) || edge(right, x, z)
                            })
                        })
                    }),
                ),
            ];
            for (axiom, expected) in checks {
                let mut source = base.clone();
                source.add_axiom(axiom.clone());
                let mut model = empty(&source, 2);
                model.individuals = vec![0, 1];
                for (index, bits) in [left, right].into_iter().enumerate() {
                    model.roles[index] = (0..2)
                        .flat_map(|x| (0..2).map(move |y| (x, y)))
                        .filter(|&(x, y)| edge(bits, x, y))
                        .collect();
                }
                assert_eq!(
                    valid(&source, model),
                    expected,
                    "{axiom:?}: {left:04b}/{right:04b}"
                );
            }
        }
    }
}

#[test]
fn nine_object_nominal_counting_certificate_checks_without_tableau() {
    let mut source = Ontology::new();
    let d = source.interner_mut().intern_individual("urn:d");
    let p = Role::Atomic(source.interner_mut().intern_role("urn:p"));
    let q = Role::Atomic(source.interner_mut().intern_role("urn:q"));
    let r = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    let n = Concept::exists(p, Concept::Nominal(d));
    source.extend_axioms([
        Axiom::FunctionalObjectProperty(q),
        Axiom::EquivalentClasses(vec![
            Concept::Nominal(d),
            Concept::exactly(6, r.invert(), Concept::Top),
        ]),
        Axiom::EquivalentClasses(vec![
            n.clone(),
            Concept::exactly(3, q.invert(), Concept::Top),
        ]),
        Axiom::EquivalentClasses(vec![
            Concept::exists(q, n),
            Concept::exists(r, Concept::Nominal(d)),
        ]),
    ]);
    let mut model = empty(&source, 9);
    model.roles[0] = BTreeSet::from([(1, 0), (2, 0)]);
    model.roles[1] = (3..9).map(|x| (x, if x < 6 { 1 } else { 2 })).collect();
    model.roles[2] = (3..9).map(|x| (x, 0)).collect();
    assert!(valid(&source, model.clone()));
    model.roles[1].remove(&(3, 1));
    assert!(!valid(&source, model));
    assert_eq!(miss(&source), CandidateMiss::BoundedUnsat);
}

#[test]
fn session_portfolio_misses_fall_back_and_private_overlays_are_preserved() {
    let (mut source, a, _, _, r) = names();
    for i in 0..14 {
        source
            .interner_mut()
            .intern_individual(&format!("urn:unused{i}"));
    }
    for i in 0..64 {
        let left = Concept::Named(source.interner_mut().intern_concept(&format!("urn:A{i}")));
        let right = Concept::Named(source.interner_mut().intern_concept(&format!("urn:B{i}")));
        source.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::or([left, right])));
    }
    source.add_axiom(Axiom::ClassAssertion(
        Concept::at_least(3, r, Concept::Top),
        a,
    ));
    assert_eq!(miss(&source), CandidateMiss::BoundedUnsat);
    let session = crate::ReasonerSession::from_ontology(source).unwrap();
    assert!(
        session
            .compiled()
            .absorbed
            .iter()
            .filter(|c| c.head.len() > 1)
            .count()
            >= 32
    );
    assert_eq!(session.check_consistency(), crate::Consistency::Consistent);
    let extended = session
        .compiled()
        .extend_with_augmentation(Axiom::ClassAssertion(Concept::Bottom, a));
    let denied = crate::ReasonerSession::from_compiled(std::sync::Arc::new(extended));
    assert_eq!(denied.check_consistency(), crate::Consistency::Inconsistent);
    assert_eq!(
        session.check_consistency_with_cancel(&CancellationToken::after_checks(0)),
        Err(crate::Cancelled)
    );
}

#[test]
fn solvers_are_reentrant_and_models_do_not_leak_across_threads() {
    std::thread::scope(|scope| {
        for index in 0..8 {
            scope.spawn(move || {
                for _ in 0..25 {
                    let (mut source, a, _, c, _) = names();
                    let asserted = if index % 2 == 0 {
                        c.clone()
                    } else {
                        Concept::not(c.clone())
                    };
                    source.add_axiom(Axiom::ClassAssertion(asserted, a));
                    let model = find_model(&source, &CandidateLimits::default(), None).unwrap();
                    assert_eq!(model.interpretation().classes[0][0], index % 2 == 0);
                }
            });
        }
    });
}

#[test]
fn native_failure_phase_accounting_survives_oom_unknown_and_cancellation() {
    let (clauses, variables) = pigeonhole(12, 11);
    for (memory, propagations, cancel) in [
        (0, 100_000, false),
        (1024, 100_000, false),
        (1 << 24, 1, false),
        (1 << 24, u64::MAX, true),
    ] {
        let limits = CandidateLimits {
            sat_bytes: memory,
            propagations,
            time: Duration::from_secs(2),
            ..CandidateLimits::default()
        };
        let token = CancellationToken::after_checks(100);
        let budget = Budget::new(&limits, cancel.then_some(&token));
        let start = Instant::now();
        assert!(sat::solve(&clauses, variables, &budget).is_err());
        let costs = CandidateCosts::from_array(budget.phase_ns());
        // Immediate rejection can have zero-duration load and teardown at the
        // platform clock's resolution. C transition tests prove their order.
        assert_eq!(costs.native_extract_ns, 0);
        assert_eq!(costs.model_extract_ns, 0);
        assert!(u128::from(costs.total_ns()) <= start.elapsed().as_nanos());
        let budget = Budget::new(&limits, None);
        assert_eq!(
            sat::solve(&[i32::MIN, 0], 1, &budget),
            Err(CandidateMiss::Rejected)
        );
        let costs = CandidateCosts::from_array(budget.phase_ns());
        assert_eq!(costs.native_load_ns, 0);
        assert_eq!(costs.native_teardown_ns, 0);
    }
}

#[test]
fn bounded_children_inherit_private_admission_and_charge_the_parent() {
    let parent_limits = CandidateLimits {
        operations: 100,
        rust_bytes: 100,
        ..CandidateLimits::default()
    };
    let parent = Budget::new(&parent_limits, None).with_role_names_limit(8_192);
    parent.charge(10).unwrap();
    parent.allocate(20).unwrap();
    let child_limits = CandidateLimits {
        operations: 90,
        rust_bytes: 80,
        ..parent_limits.clone()
    };
    let child = parent.bounded_child(&child_limits);
    assert_eq!(child.role_names_limit, 8_192);
    child.charge(30).unwrap();
    child.allocate(40).unwrap();
    child.copied_cnf_bytes.set(12);
    parent.absorb_child(&child).unwrap();
    assert_eq!(parent.work.get(), 40);
    assert_eq!(parent.bytes.get(), 60);
    assert_eq!(parent.copied_cnf_bytes.get(), 12);
}
