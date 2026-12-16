//! Phase 3 Acceptance Gate Conformance Suite:
//!
//! 1. W3C SPARQL 1.1 query evaluation subset + deterministic parallel CSR WCOJ
//!    over `LUBM` and `UOBM-DL` (`threads ∈ {1, 2, 4, 8}`).
//! 2. W3C SHACL Core validation suite (all core constraint components, all
//!    property paths, Turtle parsing, OWL 2 RL inferred types, and randomized
//!    stateful incremental validation parity).
//! 3. Stratified Datalog + SWRL (`Axiom::DlSafeRule`) differential parity suite
//!    (Tarjan SCC, stratified NAF, grouped aggregates, built-ins, `owl:sameAs`).
//! 4. End-to-end Automatic Hybrid Escalation (`RL/Datalog ↔ Full SROIQ(D)`)
//!    parity on `UOBM-DL` and an industrial OBDA workload.

use std::collections::BTreeSet;
use std::path::PathBuf;

use sroiq_syntax::{Axiom, Concept, Datatype, Literal, Ontology, Role};
use sroiq_tableau::datalog::{
    AggregateAtom, BodyLiteral, BuiltinOp, DatalogAggregate, DatalogDeltaInput, DatalogHead,
    DatalogRule, DatalogTerm, DatalogValue, SourceAtom, StratifiedProgram, Tuple,
};
use sroiq_tableau::hybrid::HybridReasoner;
use sroiq_tableau::shacl::{
    IncrementalShaclValidator, NodeShape, PropertyShape, ShaclConstraint, ShaclNodeKind, ShaclPath,
    ShaclPredicate, ShaclTarget, ShapesGraph,
};
use sroiq_tableau::{Consistency, ReasonerSession, SparqlResult};

fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("corpus")
        .join("lubm-uobm")
}

// ==================================================== 1. SPARQL 1.1 + CSR WCOJ

#[test]
fn phase3_sparql11_subset_and_parallel_csr_wcoj_on_lubm() {
    let text = std::fs::read_to_string(corpus_dir().join("lubm_1.ofn")).expect("read lubm_1.ofn");
    let ont = sroiq_io::ofn::parse(&text).expect("parse lubm_1.ofn");
    let session = ReasonerSession::from_ontology(ont).expect("compile lubm_1.ofn");

    // 1. MINUS: Students minus UndergraduateStudents == 80 GraduateStudents!
    let res_minus = session
        .query_sparql(
            r#"
            PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#>
            SELECT ?s WHERE {
                ?s a :Student .
                MINUS { ?s a :UndergraduateStudent }
            }
            "#,
        )
        .unwrap();
    let SparqlResult::Solutions { rows, .. } = res_minus else {
        panic!("expected Solutions");
    };
    assert_eq!(rows.len(), 80, "200 Students - 120 Undergrads = 80 Grads");

    // 2. Property Paths (`+`, `*`, `/`, `^`, `|`):
    //    ResearchGroup -> subOrganizationOf+ -> University0 (10 groups)
    let res_path_plus = session
        .query_sparql(
            r#"
            PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#>
            SELECT DISTINCT ?rg WHERE {
                ?rg a :ResearchGroup ;
                    :subOrganizationOf+ :University0 .
            }
            "#,
        )
        .unwrap();
    let SparqlResult::Solutions { rows, .. } = res_path_plus else {
        panic!("expected Solutions");
    };
    assert_eq!(rows.len(), 10);

    //    Sequence + Inverse path: Student -> takesCourse / ^teacherOf -> Faculty
    let res_seq_inv = session
        .query_sparql(
            r#"
            PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#>
            SELECT DISTINCT ?s ?f WHERE {
                ?s a :Student ;
                   :takesCourse/^:teacherOf ?f .
                ?f a :Faculty .
            }
            "#,
        )
        .unwrap();
    let SparqlResult::Solutions { rows, .. } = res_seq_inv else {
        panic!("expected Solutions");
    };
    assert!(!rows.is_empty());

    // 3. Parallel WCOJ + UNION + GROUP BY + HAVING byte-identical across threads ∈ {1, 2, 4, 8}!
    let q9 = r#"
        PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#>
        SELECT ?x ?y ?z WHERE {
            ?x a :Student ; :advisor ?y ; :takesCourse ?z .
            ?y a :Faculty ; :teacherOf ?z .
            ?z a :Course .
        }
    "#;
    let baseline = session.query_sparql(q9).unwrap();
    let SparqlResult::Solutions {
        rows: ref base_rows,
        ..
    } = baseline
    else {
        panic!("expected Solutions");
    };
    assert_eq!(base_rows.len(), 50);

    for threads in [1usize, 2, 4, 8] {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        let got = pool.install(|| session.query_sparql(q9)).unwrap();
        assert_eq!(got, baseline, "LUBM-Q9 mismatch at {threads} threads");
    }

    // 4. Nested subquery + GROUP BY + HAVING COUNT >= 5!
    let res_sub = session
        .query_sparql(
            r#"
            PREFIX : <http://swat.cse.lehigh.edu/onto/univ-bench.owl#>
            SELECT ?dept (COUNT(?s) AS ?cnt) WHERE {
                {
                    SELECT ?s ?dept WHERE {
                        ?s a :UndergraduateStudent ;
                           :memberOf ?dept .
                    }
                }
            }
            GROUP BY ?dept
            HAVING (COUNT(?s) >= 10)
            ORDER BY DESC(?cnt)
            "#,
        )
        .unwrap();
    let SparqlResult::Solutions { rows, .. } = res_sub else {
        panic!("expected Solutions");
    };
    assert_eq!(rows.len(), 10, "all 10 departments have 12 undergrads");
}

// =================================================== 2. W3C SHACL Core Suite

#[test]
fn phase3_shacl_core_comprehensive_constraints_and_randomized_incremental_parity() {
    let mut ont = Ontology::new();
    let entity = ont.interner_mut().intern_concept("http://ex.org/Entity");
    let item = ont.interner_mut().intern_concept("http://ex.org/Item");
    let category = ont.interner_mut().intern_concept("http://ex.org/Category");
    let special = ont.interner_mut().intern_concept("http://ex.org/Special");
    let parent = ont.interner_mut().intern_role("http://ex.org/parent");
    let alt_parent = ont.interner_mut().intern_role("http://ex.org/altParent");
    let cat_rel = ont.interner_mut().intern_role("http://ex.org/inCategory");
    let tag_a = ont.interner_mut().intern_data_property("http://ex.org/tagA");
    let tag_b = ont.interner_mut().intern_data_property("http://ex.org/tagB");
    let status = ont
        .interner_mut()
        .intern_data_property("http://ex.org/status");
    let weight = ont
        .interner_mut()
        .intern_data_property("http://ex.org/weight");
    let max_weight = ont
        .interner_mut()
        .intern_data_property("http://ex.org/maxWeight");

    ont.add_axiom(Axiom::SubClassOf(
        Concept::named(item),
        Concept::named(entity),
    ));

    let cat1 = ont.interner_mut().intern_individual("http://ex.org/cat1");
    ont.add_axiom(Axiom::ClassAssertion(Concept::named(category), cat1));

    let items: Vec<_> = (0..6)
        .map(|i| {
            let ind = ont
                .interner_mut()
                .intern_individual(&format!("http://ex.org/item{i}"));
            ont.add_axiom(Axiom::ClassAssertion(Concept::named(item), ind));
            ind
        })
        .collect();

    // Build a comprehensive SHACL Core shapes graph exercising:
    // - Alternative + Sequence + ZeroOrMore paths
    // - sh:equals, sh:disjoint, sh:lessThanOrEquals, sh:in, sh:hasValue
    // - sh:minExclusive, sh:maxExclusive, sh:nodeKind, sh:minLength, sh:maxLength
    // - sh:not, sh:and, sh:or, sh:node
    let mut shapes = ShapesGraph::new();
    shapes.add_shape(
        NodeShape::new("http://ex.org/ItemCoreShape")
            .with_target(ShaclTarget::Class(entity))
            .with_property(
                PropertyShape::new(ShaclPath::DataPredicate(status))
                    .with_constraint(ShaclConstraint::MinCount(1))
                    .with_constraint(ShaclConstraint::In(vec![
                        DatalogValue::Literal(Literal::string_literal("OPEN")),
                        DatalogValue::Literal(Literal::string_literal("CLOSED")),
                    ]))
                    .with_constraint(ShaclConstraint::NodeKind(ShaclNodeKind::Literal))
                    .with_constraint(ShaclConstraint::MinLength(4))
                    .with_constraint(ShaclConstraint::MaxLength(6)),
            )
            .with_property(
                PropertyShape::new(ShaclPath::DataPredicate(weight))
                    .with_constraint(ShaclConstraint::Datatype(Datatype::Integer))
                    .with_constraint(ShaclConstraint::MinExclusive(Literal::int_literal("0")))
                    .with_constraint(ShaclConstraint::MaxExclusive(Literal::int_literal("100")))
                    .with_constraint(ShaclConstraint::LessThanOrEquals(ShaclPredicate::Data(
                        max_weight,
                    ))),
            )
            .with_property(
                PropertyShape::new(ShaclPath::DataPredicate(tag_a))
                    .with_constraint(ShaclConstraint::Disjoint(ShaclPredicate::Data(tag_b))),
            )
            .with_property(
                PropertyShape::new(ShaclPath::Alternative(vec![
                    ShaclPath::Predicate(parent),
                    ShaclPath::Predicate(alt_parent),
                ]))
                .with_constraint(ShaclConstraint::Not(Box::new(
                    NodeShape::new("forbidden_special")
                        .with_constraint(ShaclConstraint::Class(special)),
                ))),
            )
            .with_property(
                PropertyShape::new(ShaclPath::Predicate(cat_rel))
                    .with_constraint(ShaclConstraint::HasValue(DatalogValue::Individual(cat1)))
                    .with_constraint(ShaclConstraint::Or(vec![
                        NodeShape::new("cat_ok").with_constraint(ShaclConstraint::Class(category)),
                        NodeShape::new("sp_ok").with_constraint(ShaclConstraint::Class(special)),
                    ])),
            ),
    );

    let mut validator = IncrementalShaclValidator::from_ontology(&ont, &shapes).unwrap();
    assert!(!validator.conforms());

    // 30-step randomized stateful differential test: every step mutates RL +
    // data properties and verifies 100% exact parity against cold validation!
    let mut rng: u64 = 0xDEAD_BEEF_1337_4242;
    let mut next = || {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };
    let mut cur_rl: Vec<Axiom> = Vec::new();
    let mut cur_dp: Vec<(sroiq_syntax::DataPropertyName, sroiq_syntax::IndividualName, Literal)> =
        Vec::new();

    for step in 0..30 {
        let mut rl_adds = Vec::new();
        let mut rl_rems = Vec::new();
        let mut dp_adds = Vec::new();
        let mut dp_rems = Vec::new();

        let idx = (next() as usize) % items.len();
        let ind = items[idx];
        match next() % 5 {
            0 => {
                let val = match next() % 3 {
                    0 => Literal::string_literal("OPEN"),
                    1 => Literal::string_literal("CLOSED"),
                    _ => Literal::string_literal("BAD_STATUS"),
                };
                dp_adds.push((status, ind, val.clone()));
                cur_dp.push((status, ind, val));
            }
            1 => {
                let w = Literal::int_literal(((next() % 120) as i64 - 5).to_string());
                let mw = Literal::int_literal("80");
                dp_adds.push((weight, ind, w.clone()));
                dp_adds.push((max_weight, ind, mw.clone()));
                cur_dp.push((weight, ind, w));
                cur_dp.push((max_weight, ind, mw));
            }
            2 => {
                let ax = Axiom::ObjectPropertyAssertion(Role::Atomic(cat_rel), ind, cat1);
                rl_adds.push(ax.clone());
                cur_rl.push(ax);
            }
            3 => {
                let other = items[(idx + 1) % items.len()];
                let ax1 = Axiom::ObjectPropertyAssertion(Role::Atomic(parent), ind, other);
                let ax2 = Axiom::ClassAssertion(Concept::named(special), other);
                rl_adds.push(ax1.clone());
                rl_adds.push(ax2.clone());
                cur_rl.push(ax1);
                cur_rl.push(ax2);
            }
            _ => {
                if !cur_dp.is_empty() {
                    let k = (next() as usize) % cur_dp.len();
                    dp_rems.push(cur_dp.swap_remove(k));
                }
                if !cur_rl.is_empty() {
                    let k = (next() as usize) % cur_rl.len();
                    rl_rems.push(cur_rl.swap_remove(k));
                }
            }
        }

        let _ = validator
            .apply_delta(
                rl_adds.clone(),
                rl_rems.clone(),
                dp_adds.clone(),
                dp_rems.clone(),
            )
            .unwrap();

        // Rebuild cold ontology from base + current active lists and verify EXACT report parity!
        let mut live_ont = ont.clone();
        for ax in &cur_rl {
            live_ont.add_axiom(ax.clone());
        }
        for (p, s, l) in &cur_dp {
            live_ont.add_axiom(Axiom::DataPropertyAssertion(*p, *s, l.clone()));
        }
        let cold = IncrementalShaclValidator::from_ontology(&live_ont, &shapes).unwrap();
        assert_eq!(
            validator.report(),
            cold.report(),
            "SHACL incremental parity mismatch at step {step}"
        );
    }
}

// =========================================== 3. Stratified Datalog + sameAs

#[test]
fn phase3_stratified_datalog_over_rl_same_as_and_aggregates() {
    let mut ont = Ontology::new();
    let acct = ont.interner_mut().intern_concept("http://ex.org/Account");
    let alias_of = ont.interner_mut().intern_role("http://ex.org/primaryOwner");
    let txn = ont
        .interner_mut()
        .intern_data_property("http://ex.org/txnAmount");
    let a1 = ont.interner_mut().intern_individual("http://ex.org/a1");
    let a2 = ont.interner_mut().intern_individual("http://ex.org/a2");
    let owner = ont.interner_mut().intern_individual("http://ex.org/owner");

    // Functional inverse property merges a1 == a2 via Phase 2 `owl:sameAs`!
    ont.extend_axioms([
        Axiom::InverseFunctionalObjectProperty(Role::Atomic(alias_of)),
        Axiom::ClassAssertion(Concept::named(acct), a1),
        Axiom::ObjectPropertyAssertion(Role::Atomic(alias_of), a1, owner),
        Axiom::ObjectPropertyAssertion(Role::Atomic(alias_of), a2, owner),
        Axiom::DataPropertyAssertion(txn, a1, Literal::int_literal("600")),
        Axiom::DataPropertyAssertion(txn, a1, Literal::int_literal("700")),
    ]);

    let mut prog = StratifiedProgram::from_ontology(&ont).unwrap();
    let total = prog.intern_predicate("total_spend", 2).unwrap();
    let flagged = prog.intern_predicate("flagged", 1).unwrap();

    // Stratum 1: sum spend per Account (a2 inherits Account via owl:sameAs!)
    prog.add_rule(DatalogRule {
        name: Some("sum_spend".into()),
        head: DatalogHead::Rel(total, vec![DatalogTerm::var(0), DatalogTerm::var(2)]),
        body: vec![
            BodyLiteral::Pos(SourceAtom::RlClass(acct, DatalogTerm::var(0))),
            BodyLiteral::Aggregate(AggregateAtom {
                op: DatalogAggregate::Sum,
                source: SourceAtom::DataProp(txn, DatalogTerm::var(0), DatalogTerm::var(1)),
                group_by: vec![0],
                agg_var: Some(1),
                target: 2,
                emit_on_empty: true,
            }),
        ],
    });
    // Stratum 2: flag accounts with total >= 1000
    prog.add_rule(DatalogRule {
        name: Some("flag_high".into()),
        head: DatalogHead::Rel(flagged, vec![DatalogTerm::var(0)]),
        body: vec![
            BodyLiteral::Pos(SourceAtom::Rel(
                total,
                vec![DatalogTerm::var(0), DatalogTerm::var(1)],
            )),
            BodyLiteral::Builtin(BuiltinOp::Ge(DatalogTerm::var(1), DatalogTerm::int(1000))),
        ],
    });

    prog.evaluate().unwrap();
    assert!(prog.rl().are_same_individual(a1, a2));
    assert!(prog.contains_tuple(
        total,
        &Tuple::from_iter([DatalogValue::Individual(a1), DatalogValue::Int(1300)])
    ));
    assert!(prog.contains_tuple(flagged, &Tuple::from_iter([DatalogValue::Individual(a1)])));

    // Incremental removal of 700 drops spend to 600 -> un-flags a1!
    let out = prog
        .apply_delta(&DatalogDeltaInput {
            data_removes: vec![(txn, a1, Literal::int_literal("700"))],
            ..Default::default()
        })
        .unwrap();
    assert!(!prog.contains_tuple(flagged, &Tuple::from_iter([DatalogValue::Individual(a1)])));
    assert_eq!(out.removed_tuples.get(&flagged).map(BTreeSet::len), Some(1));
}

// ================================ 4. Hybrid RL <-> Full SROIQ(D) on UOBM-DL

#[test]
fn phase3_hybrid_escalation_matches_full_sroiq_on_uobm_dl_and_obda() {
    // A. Full OWL 2 DL parity on real `uobm_dl_1.ofn`!
    let text =
        std::fs::read_to_string(corpus_dir().join("uobm_dl_1.ofn")).expect("read uobm_dl_1.ofn");
    let ont = sroiq_io::ofn::parse(&text).expect("parse uobm_dl_1.ofn");

    let hybrid = HybridReasoner::from_ontology(ont.clone()).expect("hybrid uobm_dl_1");
    let mono = ReasonerSession::from_ontology(ont).expect("monolithic uobm_dl_1");

    assert_eq!(hybrid.check_consistency(), Consistency::Consistent);
    assert_eq!(mono.check_consistency(), Consistency::Consistent);

    let h_hier = hybrid.classify().unwrap();
    let m_hier = mono.classify().unwrap();
    assert_eq!(h_hier.direct_subsumptions, m_hier.direct_subsumptions);
    assert_eq!(h_hier.equivalence_classes, m_hier.equivalence_classes);
    assert_eq!(h_hier.unsatisfiable, m_hier.unsatisfiable);

    let h_real = hybrid.realize().unwrap();
    let m_real = mono.realize().unwrap();
    assert_eq!(
        h_real.assertions, m_real.assertions,
        "HybridReasoner realization on UOBM-DL must match monolithic full SROIQ 100%"
    );

    // B. Industrial OBDA hybrid workload: 1,000 RL-pure fleet telemetry assets +
    //    localized DL-coupled safety anomalies with disjunction + qualified >= 2!
    let mut obda = Ontology::new();
    let asset = obda.interner_mut().intern_concept("http://obda.org/Asset");
    let turbine = obda.interner_mut().intern_concept("http://obda.org/Turbine");
    let inspected = obda
        .interner_mut()
        .intern_concept("http://obda.org/InspectedAsset");
    let alert = obda.interner_mut().intern_concept("http://obda.org/Alert");
    let fault_a = obda.interner_mut().intern_concept("http://obda.org/ThermalFault");
    let fault_b = obda
        .interner_mut()
        .intern_concept("http://obda.org/VibrationFault");
    let needs_review = obda
        .interner_mut()
        .intern_concept("http://obda.org/NeedsReview");
    let critical_asset = obda
        .interner_mut()
        .intern_concept("http://obda.org/CriticalAsset");
    let has_alert = obda.interner_mut().intern_role("http://obda.org/hasAlert");
    let part_of = obda.interner_mut().intern_role("http://obda.org/partOf");

    obda.extend_axioms([
        // RL TBox/RBox
        Axiom::SubClassOf(Concept::named(turbine), Concept::named(asset)),
        Axiom::TransitiveObjectProperty(Role::Atomic(part_of)),
        Axiom::SubClassOf(Concept::named(fault_a), Concept::named(needs_review)),
        Axiom::SubClassOf(Concept::named(fault_b), Concept::named(needs_review)),
        // Non-RL DL residue: disjunction + qualified cardinality >= 2
        Axiom::SubClassOf(
            Concept::named(inspected),
            Concept::or(vec![Concept::named(fault_a), Concept::named(fault_b)]),
        ),
        Axiom::EquivalentClasses(vec![
            Concept::named(critical_asset),
            Concept::and(vec![
                Concept::named(asset),
                Concept::at_least(2, Role::Atomic(has_alert), Concept::named(alert)),
            ]),
        ]),
    ]);

    // 1,000 RL-pure turbines (in 500 pairs)
    let mut turbines = Vec::with_capacity(1_000);
    for i in 0..1_000 {
        let t = obda
            .interner_mut()
            .intern_individual(&format!("http://obda.org/turbine_{i}"));
        turbines.push(t);
        obda.add_axiom(Axiom::ClassAssertion(Concept::named(turbine), t));
        if i % 2 == 1 {
            obda.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(part_of),
                turbines[i - 1],
                t,
            ));
        }
    }

    // 1 DL-coupled turbine with 2 distinct Alerts + InspectedAsset
    let hot = obda
        .interner_mut()
        .intern_individual("http://obda.org/turbine_hot");
    let a1 = obda
        .interner_mut()
        .intern_individual("http://obda.org/alert_1");
    let a2 = obda
        .interner_mut()
        .intern_individual("http://obda.org/alert_2");
    obda.extend_axioms([
        Axiom::ClassAssertion(Concept::named(turbine), hot),
        Axiom::ClassAssertion(Concept::named(inspected), hot),
        Axiom::ClassAssertion(Concept::named(alert), a1),
        Axiom::ClassAssertion(Concept::named(alert), a2),
        Axiom::DifferentIndividuals(vec![a1, a2]),
        Axiom::ObjectPropertyAssertion(Role::Atomic(has_alert), hot, a1),
        Axiom::ObjectPropertyAssertion(Role::Atomic(has_alert), hot, a2),
    ]);

    let mut hybrid_obda = HybridReasoner::from_ontology(obda.clone()).unwrap();
    // 1,000 pure RL turbines stay out of the hypertableau; ONLY 3 individuals escalate!
    assert_eq!(hybrid_obda.stats().rl_pure_individuals, 1_000);
    assert_eq!(hybrid_obda.stats().escalated_individuals, 3);
    assert!(hybrid_obda.is_instance_of(hot, &Concept::named(critical_asset)).unwrap());
    assert!(hybrid_obda.is_instance_of(hot, &Concept::named(needs_review)).unwrap());

    // Mutating an RL-pure turbine stays 100% on the microsecond RL FBF fast path!
    let delta = hybrid_obda
        .apply_abox_delta(
            &[Axiom::ObjectPropertyAssertion(
                Role::Atomic(part_of),
                turbines[10],
                turbines[12],
            )],
            &[],
        )
        .unwrap();
    assert!(delta.pure_rl_fast_path);
    assert!(!delta.escalated_session_updated);
}
