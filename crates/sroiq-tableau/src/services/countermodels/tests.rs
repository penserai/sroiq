use super::*;

#[test]
fn expanded_large_source_work_stays_out_of_public_candidate_limits() {
    let public = CandidateLimits::default();
    let private = large_model_limits();
    assert_eq!(public.operations, 50_000_000);
    assert_eq!(public.propagations, 10_000_000);
    assert_eq!(private.operations, 80_000_000);
    assert_eq!(private.propagations, 40_000_000);
    assert_eq!(private.time, public.time);
    assert_eq!(private.rust_bytes, public.rust_bytes);
    assert_eq!(private.sat_bytes, public.sat_bytes);
}
use crate::finite_model::{Interpretation, UncheckedModel, validate_model};
use crate::precondition::AboxDelta;
use sroiq_syntax::{Role, SubRoleExpression};
use std::collections::BTreeSet;

fn large_tbox_fixture() -> (Ontology, ConceptName, ConceptName) {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:large:A");
    let b = o.interner_mut().intern_concept("urn:large:B");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:large:r"));
    for n in 0..257 {
        o.interner_mut()
            .intern_role(&format!("urn:large:unused-{n}"));
    }
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::Named(a),
        Concept::Named(b),
    ]));
    while o.len() < 10_000 {
        o.add_axiom(Axiom::SubClassOf(
            Concept::Named(a),
            Concept::exists(r, Concept::Named(b)),
        ));
    }
    (o, a, b)
}

#[test]
fn large_tbox_checked_countermodels_answer_and_reuse_public_queries() {
    let (o, a, b) = large_tbox_fixture();
    let session = ReasonerSession::from_ontology(o).unwrap();
    let positive = Concept::Named(a);
    let negative = Concept::Named(b);
    let query = ModelQuery::NotSubsumed(&positive, &negative);
    assert!(session.large_model_source());
    assert!(
        matches!(
            session.prepare_query_countermodel(query, &CandidateLimits::default(), None),
            Err(CandidateMiss::Budget)
        ),
        "ordinary candidate admission remains unchanged"
    );
    assert!(session.model_witness(query, None).unwrap());
    let before = session.countermodel_stats();
    assert_eq!(before.conditioned_witnesses, 1);
    assert_eq!(session.cached_countermodels()[0].object_count(), 2);
    assert_eq!(
        session.is_named_subsumed_by(a, b).unwrap(),
        SubsumptionResult::NotSubsumed
    );
    assert!(session.model_witness(query, None).unwrap());
    let after = session.countermodel_stats();
    assert_eq!(after.program_builds, before.program_builds);
    assert_eq!(after.conditioned_attempts, before.conditioned_attempts);
    assert_eq!(after.sub_fallbacks, 0);
}

#[test]
fn large_locality_model_is_reusable_only_for_its_validated_source() {
    let mut o = Ontology::new();
    let unrelated = Concept::Named(o.interner_mut().intern_concept("urn:unused"));
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    o.extend_axioms([
        Axiom::DisjointClasses(vec![Concept::Named(a), Concept::Named(b)]),
        Axiom::SubClassOf(Concept::Named(a), Concept::exists(r, Concept::Named(b))),
    ]);
    while o.len() < 10_000 {
        o.add_axiom(Axiom::SubClassOf(unrelated.clone(), Concept::Bottom));
    }
    let session = ReasonerSession::from_ontology(o.clone()).unwrap();
    let positive = Concept::Named(a);
    let negative = Concept::Named(b);
    let query = ModelQuery::NotSubsumed(&positive, &negative);
    assert!(session.model_witness(query, None).unwrap());
    let model = Arc::clone(&session.cached_countermodels()[0]);
    assert!(Arc::ptr_eq(
        model.source(),
        &session.compiled().source_ontology
    ));
    assert_eq!(
        session.is_named_subsumed_by(a, b).unwrap(),
        SubsumptionResult::NotSubsumed
    );
    o.add_axiom(Axiom::SubClassOf(positive, negative));
    let changed = ReasonerSession::from_ontology(o).unwrap();
    assert!(matches!(
        changed.retain_countermodel(model),
        Err(ModelRejection::SourceMismatch)
    ));
    assert_eq!(
        changed.is_named_subsumed_by(a, b).unwrap(),
        SubsumptionResult::Subsumed
    );
}

#[test]
fn large_tbox_model_misses_never_refute_and_cannot_cross_source_edits() {
    let (mut o, a, b) = large_tbox_fixture();
    let session = ReasonerSession::from_ontology(o.clone()).unwrap();
    let positive = Concept::Named(a);
    let negative = Concept::Named(b);
    let query = ModelQuery::NotSubsumed(&positive, &negative);
    assert!(session.model_witness(query, None).unwrap());
    let old = Arc::clone(&session.cached_countermodels()[0]);
    o.add_axiom(Axiom::SubClassOf(positive.clone(), negative.clone()));
    let changed = ReasonerSession::from_ontology(o).unwrap();
    assert!(matches!(
        changed.retain_countermodel(old),
        Err(ModelRejection::SourceMismatch)
    ));
    assert!(!changed.model_witness(query, None).unwrap());
    assert_eq!(
        changed.is_named_subsumed_by(a, b).unwrap(),
        SubsumptionResult::Subsumed
    );
    // A model that inhabits A cannot prove B is empty just because one of its
    // objects lies outside B. B is inhabited at the existential witness.
    assert!(session.is_named_satisfiable(b).unwrap().is_satisfiable());
}

#[test]
fn large_tbox_model_cancellation_and_disabled_policies_preserve_fallback() {
    let (o, a, b) = large_tbox_fixture();
    let session = ReasonerSession::from_ontology(o).unwrap();
    let positive = Concept::Named(a);
    let negative = Concept::Named(b);
    let query = ModelQuery::NotSubsumed(&positive, &negative);
    let token = CancellationToken::after_checks(5);
    assert!(matches!(
        session.model_witness(query, Some(&token)),
        Err(ReasonerError::Cancelled)
    ));
    assert!(session.cached_countermodels().is_empty());
    assert!(
        session
            .model_witness(query, Some(&CancellationToken::new()))
            .unwrap()
    );
    let limited = session
        .clone()
        .with_reasoning_limits(ReasoningLimits::new(1, 1, 1, 1, 1, 1));
    assert!(!limited.large_model_source());
    let disabled = session.clone().with_conditioned_models(false);
    assert!(!disabled.model_witness(query, None).unwrap());
    let disabled = session.with_finite_models(false);
    assert!(!disabled.model_witness(query, None).unwrap());
    assert!(disabled.cached_countermodels().is_empty());
}

fn fixture() -> (
    ReasonerSession,
    ConceptName,
    ConceptName,
    ConceptName,
    IndividualName,
) {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let c = o.interner_mut().intern_concept("urn:C");
    let alice = o.interner_mut().intern_individual("urn:alice");
    o.extend_axioms([
        Axiom::ClassAssertion(Concept::Named(a), alice),
        Axiom::SubClassOf(
            Concept::Named(a),
            Concept::Or(vec![Concept::Named(b), Concept::Named(c)]),
        ),
    ]);
    (
        ReasonerSession::from_ontology(o)
            .unwrap()
            .with_checked_type_extensions(false)
            .with_finite_models(true)
            .with_countermodel_reuse(true)
            .with_countermodel_capacity(MAX_MODELS),
        a,
        b,
        c,
        alice,
    )
}

#[test]
fn conditioned_denials_extend_the_model_collection_without_entailing_model_truth() {
    let (session, a, b, c, alice) = fixture();
    let session = session.with_conditioned_models(true);
    session
        .retain_countermodel(checked(&session, true))
        .unwrap();
    let witness = session
        .prepare_query_countermodel(
            ModelQuery::NotInstance(alice, &Concept::Named(b)),
            &CandidateLimits::default(),
            None,
        )
        .unwrap();
    assert!(!witness.model().interpretation().classes[b.as_u32() as usize][witness.object()]);
    assert!(witness.model().interpretation().classes[c.as_u32() as usize][witness.object()]);
    assert_eq!(session.cached_countermodels().len(), 2);
    assert!(matches!(
        session.prepare_query_countermodel(
            ModelQuery::NotInstance(alice, &Concept::Named(a)),
            &CandidateLimits::default(),
            None
        ),
        Err(CandidateMiss::BoundedUnsat)
    ));
    assert!(session.is_instance_of(alice, &Concept::Named(a)).unwrap());
    assert!(!session.is_instance_of(alice, &Concept::Named(b)).unwrap());
    assert!(!session.is_instance_of(alice, &Concept::Named(c)).unwrap());
    let stats = session.countermodel_stats();
    assert_eq!(stats.program_builds as usize, MAX_SMALL_FRESH_OBJECTS + 1);
    assert_eq!(stats.conditioned_witnesses, 1);
    assert_eq!(
        stats.bounded_unsat_misses as usize,
        MAX_SMALL_FRESH_OBJECTS + 1
    );
    // Direct denials add a private native overlay without cloning the
    // immutable prepared CNF into request-local Rust storage.
    assert_eq!(stats.copied_cnf_bytes, 0);
    assert!(stats.retained_bytes <= MAX_RETAINED_BYTES);
    assert!(stats.retained_program_bytes <= MAX_PROGRAM_BYTES);
}

#[test]
fn preparation_cancellation_limits_and_busy_solver_slots_are_retryable() {
    let (session, _, b, _, alice) = fixture();
    let session = session.with_conditioned_models(true);
    session
        .countermodels
        .solvers
        .store(MAX_SOLVERS, Ordering::Release);
    let (send, receive) = std::sync::mpsc::channel();
    let waiting = {
        let session = session.clone();
        std::thread::spawn(move || {
            let query = Concept::Named(b);
            let result = session
                .prepare_query_countermodel(
                    ModelQuery::NotInstance(alice, &query),
                    &CandidateLimits::default(),
                    None,
                )
                .map(drop);
            send.send(result).unwrap();
        })
    };
    assert_eq!(
        receive.recv_timeout(Duration::from_millis(20)),
        Err(std::sync::mpsc::RecvTimeoutError::Timeout)
    );
    assert!(session.cached_candidate_program().is_none());
    session.countermodels.solvers.store(0, Ordering::Release);
    session.countermodels.solver_available.notify_all();
    assert_eq!(
        receive.recv_timeout(Duration::from_secs(2)).unwrap(),
        Ok(())
    );
    waiting.join().unwrap();
    assert!(session.cached_candidate_program().is_some());
    let (session, _, b, _, alice) = fixture();
    let session = session.with_conditioned_models(true);
    let query = Concept::Named(b);
    let query = ModelQuery::NotInstance(alice, &query);
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    assert!(matches!(
        session.prepare_query_countermodel(query, &CandidateLimits::default(), Some(&cancelled)),
        Err(CandidateMiss::Cancelled)
    ));
    let limits = CandidateLimits {
        operations: 0,
        ..CandidateLimits::default()
    };
    assert!(matches!(
        session.prepare_query_countermodel(query, &limits, None),
        Err(CandidateMiss::Budget)
    ));
    assert!(session.cached_candidate_program().is_none());
    assert_eq!(session.countermodels.solvers.load(Ordering::Acquire), 0);
    session
        .prepare_query_countermodel(query, &CandidateLimits::default(), None)
        .unwrap();
    let program = session.cached_candidate_program().unwrap();
    assert!(Arc::ptr_eq(
        program.source(),
        &session.compiled().source_ontology
    ));
    assert_eq!(session.countermodels.solvers.load(Ordering::Acquire), 0);
}

#[test]
fn waiting_conditioned_query_rechecks_a_model_published_while_queued() {
    let (session, _, b, _, alice) = fixture();
    let session = session.with_conditioned_models(true);
    session
        .countermodels
        .solvers
        .store(MAX_SOLVERS, Ordering::Release);
    let (send, receive) = std::sync::mpsc::channel();
    let waiting = {
        let session = session.clone();
        std::thread::spawn(move || {
            let query = Concept::Named(b);
            let result = session
                .prepare_query_countermodel(
                    ModelQuery::NotInstance(alice, &query),
                    &CandidateLimits::default(),
                    None,
                )
                .map(drop);
            send.send(result).unwrap();
        })
    };
    assert_eq!(
        receive.recv_timeout(Duration::from_millis(20)),
        Err(std::sync::mpsc::RecvTimeoutError::Timeout)
    );
    session
        .retain_countermodel(checked(&session, false))
        .unwrap();
    session.countermodels.solvers.store(0, Ordering::Release);
    session.countermodels.solver_available.notify_all();
    assert_eq!(
        receive.recv_timeout(Duration::from_secs(2)).unwrap(),
        Ok(())
    );
    waiting.join().unwrap();
    let stats = session.countermodel_stats();
    assert_eq!(stats.post_wait_rechecks, 1);
    assert_eq!(stats.post_wait_witnesses, 1);
    assert_eq!(stats.conditioned_attempts, 0);
}

#[test]
fn source_edits_detach_programs_and_failed_edits_preserve_both_snapshots() {
    let (mut session, _, b, _, alice) = fixture();
    session = session.with_conditioned_models(true);
    session
        .prepare_query_countermodel(
            ModelQuery::NotInstance(alice, &Concept::Named(b)),
            &CandidateLimits::default(),
            None,
        )
        .unwrap();
    let programs: Vec<_> = (0..=MAX_SMALL_FRESH_OBJECTS)
        .map(|extra| {
            session
                .candidate_program(&Budget::new(&CandidateLimits::default(), None), extra)
                .unwrap()
        })
        .collect();
    let program = Arc::clone(&programs[0]);
    let model = session.cached_countermodel().unwrap();
    let sibling = session.clone();
    let delta = AboxDelta {
        adds: vec![Axiom::ClassAssertion(Concept::Named(b), alice)],
        removes: vec![],
    };
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    assert!(matches!(
        session.apply_abox_delta_with_cancel(&delta, &cancelled),
        Err(ReasonerError::Cancelled)
    ));
    assert!(Arc::ptr_eq(
        &session.cached_candidate_program().unwrap(),
        &program
    ));
    assert!(Arc::ptr_eq(&session.cached_countermodel().unwrap(), &model));
    for (extra, program) in programs.iter().enumerate() {
        assert!(Arc::ptr_eq(
            &session.cached_program_for(extra).unwrap(),
            program
        ));
    }
    session.apply_abox_delta(&delta).unwrap();
    for (extra, program) in programs.iter().enumerate() {
        assert!(session.cached_program_for(extra).is_none());
        assert!(Arc::ptr_eq(
            &sibling.cached_program_for(extra).unwrap(),
            program
        ));
        assert!(matches!(
            program.find_model(
                &session.compiled().source_ontology,
                &CandidateLimits::default(),
                None
            ),
            Err(CandidateMiss::Rejected)
        ));
    }
    assert!(session.cached_candidate_program().is_none());
    assert!(session.cached_countermodels().is_empty());
    assert!(matches!(
        program.find_model(
            &session.compiled().source_ontology,
            &CandidateLimits::default(),
            None
        ),
        Err(CandidateMiss::Rejected)
    ));
    assert!(Arc::ptr_eq(
        &sibling.cached_candidate_program().unwrap(),
        &program
    ));
    assert!(matches!(
        session.prepare_query_countermodel(
            ModelQuery::NotInstance(alice, &Concept::Named(b)),
            &CandidateLimits::default(),
            None
        ),
        Err(CandidateMiss::BoundedUnsat)
    ));
    sibling
        .prepare_query_countermodel(
            ModelQuery::NotInstance(alice, &Concept::Named(b)),
            &CandidateLimits::default(),
            None,
        )
        .unwrap();
}
#[test]
fn collection_deduplication_eviction_and_snapshot_release_are_bounded() {
    let (session, _, _, _, _) = fixture();
    let mut session = session.with_countermodel_coverage(false);
    session.intern_concepts(&["urn:D", "urn:E", "urn:Unused"]);
    let source = Arc::clone(&session.compiled().source_ontology);
    let mut first_weak = None;
    for pattern in 0usize..12 {
        let base = checked(&session, pattern & 1 != 0);
        let mut interpretation = base.interpretation().into_owned();
        for (bit, name) in ["urn:D", "urn:E", "urn:Unused"].into_iter().enumerate() {
            interpretation.classes
                [source.interner().get_concept(name).unwrap().as_u32() as usize][0] =
                pattern & (2 << bit) != 0;
        }
        let model = Arc::new(
            validate_model(
                &source,
                UncheckedModel::new(&source, interpretation),
                &CandidateLimits::default(),
                None,
            )
            .unwrap()
            .into_owned(Arc::clone(&source))
            .unwrap(),
        );
        if pattern == 0 {
            first_weak = Some(Arc::downgrade(&model));
        }
        session.retain_countermodel(Arc::clone(&model)).unwrap();
        session.retain_countermodel(model).unwrap();
        assert!(session.cached_countermodels().len() <= MAX_MODELS);
    }
    assert!(first_weak.unwrap().upgrade().is_none());
    assert_eq!(session.cached_countermodels().len(), MAX_MODELS);
    assert_eq!(session.countermodel_stats().evictions, 4);
    let weak = Arc::downgrade(&session.cached_countermodel().unwrap());
    let sibling = session.clone();
    drop(session);
    assert!(weak.upgrade().is_some());
    drop(sibling);
    assert!(weak.upgrade().is_none());
}

#[test]
fn immutable_program_concurrent_opposite_queries_have_isolated_cancellation() {
    let (session, _, b, _, alice) = fixture();
    let session = session.with_conditioned_models(true);
    let source = &session.compiled().source_ontology;
    let program =
        PreparedCandidate::prepare(Arc::clone(source), &CandidateLimits::default(), None).unwrap();
    std::thread::scope(|scope| {
        for worker in 0..8 {
            let program = &program;
            scope.spawn(move || {
                let concept = Concept::Named(b);
                let token = CancellationToken::new();
                if worker == 0 {
                    token.cancel();
                }
                let query = if worker & 1 == 0 {
                    ModelQuery::Satisfiable(&concept)
                } else {
                    ModelQuery::NotInstance(alice, &concept)
                };
                let result =
                    program.find_witness(source, query, &CandidateLimits::default(), Some(&token));
                if worker == 0 {
                    assert!(matches!(result, Err(CandidateMiss::Cancelled)));
                } else {
                    assert!(result.is_ok());
                }
            });
        }
    });
}

#[test]
fn selected_inverse_portfolio_completes_full_tasks_and_replays_positive_supports() {
    use crate::closure_discovery::{DiscoveryOptions, NamedConsequence, SupportVerification};
    let mut o = Ontology::new();
    let root = o.interner_mut().intern_concept("urn:Root");
    let p = o.interner_mut().intern_concept("urn:P");
    let groups: Vec<_> = (0..8)
        .map(|g| ["A", "B", "C"].map(|c| o.interner_mut().intern_concept(&format!("urn:{c}{g}"))))
        .collect();
    let individuals: Vec<_> = (0..16)
        .map(|i| o.interner_mut().intern_individual(&format!("urn:i{i}")))
        .collect();
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    let ri = Role::Atomic(o.interner_mut().intern_role("urn:ri"));
    o.extend_axioms([
        Axiom::SubClassOf(Concept::Named(root), Concept::Named(p)),
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::exists(r, Concept::Named(root)),
        ),
        Axiom::FunctionalObjectProperty(r),
        Axiom::InverseFunctionalObjectProperty(r),
        Axiom::ObjectPropertyDomain(r, Concept::Named(root)),
        Axiom::ObjectPropertyRange(r, Concept::Named(root)),
        Axiom::InverseObjectProperties(r, ri),
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::at_least(1, ri, Concept::Named(root)),
        ),
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::at_most(1, ri, Concept::Named(root)),
        ),
        Axiom::DifferentIndividuals(individuals.clone()),
    ]);
    for (g, &[a, b, c]) in groups.iter().enumerate() {
        let or = |x, y| Concept::or([Concept::Named(x), Concept::Named(y)]);
        o.extend_axioms([
            Axiom::SubClassOf(Concept::Named(root), or(a, b)),
            Axiom::SubClassOf(Concept::Named(a), or(c, groups[(g + 1) % 8][1])),
            Axiom::SubClassOf(Concept::Named(b), or(c, groups[(g + 1) % 8][0])),
            Axiom::SubClassOf(
                Concept::Named(c),
                or(groups[(g + 2) % 8][1], groups[(g + 3) % 8][0]),
            ),
            Axiom::SubClassOf(Concept::Named(a), Concept::Named(p)),
        ]);
    }
    for (i, &a) in individuals.iter().enumerate() {
        o.extend_axioms([
            Axiom::ClassAssertion(Concept::Named(root), a),
            Axiom::ObjectPropertyAssertion(r, a, individuals[(i + 1) % 16]),
        ]);
    }
    for (compact, capacity) in [(false, MAX_MODELS), (true, MAX_MODEL_CAPACITY)] {
        for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
            let session = ReasonerSession::from_ontology(o.clone())
                .unwrap()
                .with_conditioned_models(true)
                .with_compact_countermodels(compact)
                .with_countermodel_capacity(capacity)
                .with_forall_mode(mode);
            assert!(session.conditioned_model_selected());
            let hierarchy = session.classify_with_threads(2).unwrap();
            assert!(hierarchy.unsatisfiable.is_empty());
            assert_eq!(hierarchy.direct_subsumptions.len(), 9);
            let realization = session.realize_with_threads(2).unwrap();
            assert_eq!(
                realization.assertions,
                individuals.iter().map(|&i| (root, i)).collect()
            );
            let report = session
                .discover_closures(DiscoveryOptions::default())
                .unwrap();
            assert!(report.complete(), "{report:?}");
            assert_eq!(report.closures.len(), 16);
            assert!(report.countermodel_non_entailments > 0);
            for closure in report.closures {
                assert!(
                    matches!(closure.consequence, NamedConsequence::Instance {class, ..} if class == p)
                );
                assert_eq!(
                    closure.verify_against(&o).unwrap(),
                    SupportVerification::Verified
                );
            }
            let stats = session.countermodel_stats();
            assert_eq!(stats.program_builds, 2);
            assert!(stats.conditioned_witnesses > 0);
            assert_eq!(stats.model_capacity, capacity);
            assert!(stats.retained_models <= capacity);
            assert!(stats.retained_bytes <= MAX_RETAINED_BYTES);
            if compact {
                assert_eq!(stats.compact_models, stats.retained_models);
            }
        }
    }
}

fn checked(session: &ReasonerSession, b_selected: bool) -> Arc<OwnedValidatedModel> {
    let source = &session.compiled().source_ontology;
    let i = source.interner();
    let mut m = Interpretation {
        objects: 1,
        individuals: vec![0; i.individual_count()],
        classes: vec![vec![false]; i.concept_count()],
        roles: vec![BTreeSet::new(); i.role_count()],
        data: vec![BTreeSet::new(); i.data_property_count()],
    };
    let index = |name| i.get_concept(name).unwrap().as_u32() as usize;
    m.classes[index("urn:A")][0] = true;
    for name in ["urn:D", "urn:E"] {
        if let Some(c) = i.get_concept(name) {
            m.classes[c.as_u32() as usize][0] = true;
        }
    }
    m.classes[index(if b_selected { "urn:B" } else { "urn:C" })][0] = true;
    Arc::new(
        validate_model(
            source,
            UncheckedModel::new(source, m),
            &CandidateLimits::default(),
            None,
        )
        .unwrap()
        .into_owned(Arc::clone(source))
        .unwrap(),
    )
}

fn joint_refinement_fixture(
    exclusive_targets: bool,
) -> (
    ReasonerSession,
    ConceptName,
    ConceptName,
    ConceptName,
    ConceptName,
    Arc<OwnedValidatedModel>,
) {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("urn:joint:A");
    let b = ontology.interner_mut().intern_concept("urn:joint:B");
    let c = ontology.interner_mut().intern_concept("urn:joint:C");
    let entailed = ontology.interner_mut().intern_concept("urn:joint:entailed");
    let role = ontology.interner_mut().intern_role("urn:joint:r");
    let role = Role::Atomic(role);
    ontology.extend_axioms([
        Axiom::SubClassOf(Concept::Named(a), Concept::exists(role, Concept::Top)),
        Axiom::SubClassOf(Concept::Named(a), Concept::Named(entailed)),
        Axiom::IrreflexiveObjectProperty(role),
    ]);
    if exclusive_targets {
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(a),
            Concept::or([Concept::Named(b), Concept::Named(c)]),
        ));
    }
    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_checked_type_extensions(false)
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_countermodel_capacity(MAX_MODELS)
        .with_retained_sat(false)
        .with_conditioned_models(true);
    let source = &session.compiled().source_ontology;
    let signature = source.interner();
    let mut interpretation = Interpretation {
        objects: 2,
        individuals: vec![],
        classes: vec![vec![false; 2]; signature.concept_count()],
        roles: vec![BTreeSet::new(); signature.role_count()],
        data: vec![BTreeSet::new(); signature.data_property_count()],
    };
    for class in [a, b, c, entailed] {
        interpretation.classes[class.as_u32() as usize][0] = true;
    }
    interpretation.roles[role.name().unwrap().as_u32() as usize].insert((0, 1));
    let model = Arc::new(
        validate_model(
            source,
            UncheckedModel::new(source, interpretation),
            &CandidateLimits::default(),
            None,
        )
        .unwrap()
        .into_owned(Arc::clone(source))
        .unwrap(),
    );
    (session, a, b, c, entailed, model)
}

#[test]
fn joint_refinement_excludes_entailed_types_and_checks_every_denial() {
    let (session, a, b, c, entailed, model) = joint_refinement_fixture(false);
    session.retain_countermodel(model).unwrap();
    let limits = CandidateLimits::default();
    let budget = Budget::new(&limits, None);
    let left = Concept::Named(a);
    let right = Concept::Named(b);
    let targets = session
        .joint_refinement_targets(ModelQuery::NotSubsumed(&left, &right), &budget, None)
        .unwrap();
    assert!(targets.contains(&(left.clone(), Concept::Named(b))));
    assert!(targets.contains(&(left.clone(), Concept::Named(c))));
    assert!(!targets.contains(&(left.clone(), Concept::Named(entailed))));

    let refined = session
        .unrestricted_extended_program(&budget)
        .unwrap()
        .classification_model_with_budget(&session.compiled().source_ontology, &targets, &budget)
        .unwrap();
    for (sub, sup) in &targets {
        assert!(
            refined
                .witness_with_budget(
                    &session.compiled().source_ontology,
                    ModelQuery::NotSubsumed(sub, sup),
                    &budget,
                )
                .unwrap()
                .is_some()
        );
    }
}

#[test]
fn concurrent_joint_refinement_publishes_once_and_waiters_reuse_it() {
    let (session, a, b, c, entailed, model) = joint_refinement_fixture(false);
    session.retain_countermodel(model).unwrap();
    assert!(matches!(
        session.checked_subsumption(a, entailed, None),
        Ok(Some(_))
    ));
    let preparation_limits = CandidateLimits::default();
    let preparation_budget = Budget::new(&preparation_limits, None);
    session.candidate_program(&preparation_budget, 0).unwrap();
    session
        .unrestricted_extended_program(&preparation_budget)
        .unwrap();
    let blocker = session
        .countermodels
        .joint_refiner_waiting(&preparation_budget)
        .unwrap();
    let barrier = Arc::new(std::sync::Barrier::new(3));
    let workers: Vec<_> = [b, c]
        .into_iter()
        .map(|sup| {
            let session = session.clone();
            let barrier = Arc::clone(&barrier);
            std::thread::spawn(move || {
                let sub = Concept::Named(a);
                let sup = Concept::Named(sup);
                barrier.wait();
                session.prepare_query_countermodel(
                    ModelQuery::NotSubsumed(&sub, &sup),
                    &CandidateLimits::default(),
                    None,
                )
            })
        })
        .collect();
    barrier.wait();
    std::thread::sleep(Duration::from_millis(20));
    drop(blocker);
    for worker in workers {
        worker.join().unwrap().unwrap();
    }
    let stats = session.countermodel_stats();
    assert_eq!(stats.joint_refinement_attempts, 1);
    assert_eq!(stats.joint_refinement_models, 1, "{stats:?}");
    assert!(stats.joint_refinement_waits >= 1, "{stats:?}");
    assert_eq!(stats.joint_refinement_reuses, 1);
    assert_eq!(stats.conditioned_programs[2].attempts, 1);
}

#[test]
fn failed_joint_refinement_falls_back_without_inventing_entailment() {
    let (session, a, b, c, _, model) = joint_refinement_fixture(true);
    session.retain_countermodel(model).unwrap();
    let left = Concept::Named(a);
    let right = Concept::Named(b);
    let preparation_limits = CandidateLimits::default();
    let program = session
        .unrestricted_extended_program(&Budget::new(&preparation_limits, None))
        .unwrap();
    let limits = CandidateLimits {
        // One guarded denial fits, while the conservative two-target private
        // admission does not. The optimization must then use its exact single
        // query fallback rather than treating the joint miss as a theorem.
        variables: program.base_shape().0 + 3,
        ..CandidateLimits::default()
    };
    let witness = session
        .prepare_query_countermodel(ModelQuery::NotSubsumed(&left, &right), &limits, None)
        .unwrap();
    assert!(witness.model().class_member(c, witness.object()));
    let stats = session.countermodel_stats();
    assert_eq!(stats.joint_refinement_attempts, 1);
    assert_eq!(stats.joint_refinement_models, 0);
    assert_eq!(stats.joint_refinement_fallbacks, 1);
    assert_eq!(
        session.is_subsumed_by(&left, &right).unwrap(),
        SubsumptionResult::NotSubsumed
    );
}

#[test]
fn cancelled_joint_refinement_wait_is_retryable() {
    let (session, ..) = joint_refinement_fixture(false);
    let lease = session
        .countermodels
        .joint_refiner_waiting(&Budget::new(&CandidateLimits::default(), None))
        .unwrap();
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    assert!(matches!(
        session
            .countermodels
            .joint_refiner_waiting(&Budget::new(&CandidateLimits::default(), Some(&cancelled))),
        Err(CandidateMiss::Cancelled)
    ));
    drop(lease);
    assert!(
        session
            .countermodels
            .joint_refiner_waiting(&Budget::new(&CandidateLimits::default(), None))
            .is_ok()
    );
}

#[test]
fn model_truth_is_not_entailment_and_negative_witnesses_are_inspectable() {
    for choice in [false, true] {
        let (session, a, b, c, alice) = fixture();
        // Isolate retained-model reuse and tableau fallback from both source
        // implications and newly proposed query-conditioned models.
        let session = session
            .with_positive_implications(false)
            .with_conditioned_models(false);
        session
            .retain_countermodel(checked(&session, choice))
            .unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert_eq!(
            session.is_satisfiable(&Concept::Named(a)).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        // Unasserted alternatives exercise ordinary tableau fallback. The
        // retained model's false alternative is never promoted merely because
        // the other is true in that one model.
        for class in [b, c] {
            assert_eq!(
                session.is_satisfiable(&Concept::Named(class)).unwrap(),
                SatisfiabilityResult::Satisfiable
            );
        }
        assert_eq!(
            session.is_satisfiable(&Concept::Bottom).unwrap(),
            SatisfiabilityResult::Unsatisfiable
        );
        assert!(!session.is_instance_of(alice, &Concept::Named(b)).unwrap());
        assert!(!session.is_instance_of(alice, &Concept::Named(c)).unwrap());
        assert!(session.is_instance_of(alice, &Concept::Named(a)).unwrap());
        assert_eq!(
            session
                .is_subsumed_by(&Concept::Named(a), &Concept::Named(b))
                .unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(
            session
                .is_subsumed_by(
                    &Concept::Named(a),
                    &Concept::Or(vec![Concept::Named(b), Concept::Named(c)])
                )
                .unwrap(),
            SubsumptionResult::Subsumed
        );
        let false_name = if choice { c } else { b };
        let query = Concept::Named(false_name);
        let witness = session
            .countermodel_witness(
                ModelQuery::NotInstance(alice, &query),
                &QueryLimits::default(),
                None,
            )
            .unwrap()
            .unwrap();
        assert_eq!(witness.object(), 0);
        assert!(Arc::ptr_eq(
            witness.model().source(),
            &session.compiled().source_ontology
        ));
        let stats = session.countermodel_stats();
        assert!(stats.instance_hits >= 2);
        assert!(stats.instance_fallbacks >= 2);
        assert_eq!(stats.satisfiable_hits, 0);
        assert!(stats.sat_fallbacks > 0);
        assert!(stats.consistency_hits > 0 && stats.retained_bytes > 0);
    }
}

#[test]
fn cloned_sessions_share_one_model_but_new_snapshots_and_modes_detach_it() {
    let (session, a, _, _, alice) = fixture();
    let model = checked(&session, true);
    session.retain_countermodel(Arc::clone(&model)).unwrap();
    let sibling = session.clone();
    assert!(Arc::ptr_eq(&sibling.cached_countermodel().unwrap(), &model));
    // Each vocabulary family changes the source snapshot, even if IDs stay put.
    for kind in 0..4 {
        let mut changed = sibling.clone();
        match kind {
            0 => {
                changed.intern_concepts(&["urn:new-class"]);
            }
            1 => {
                changed.intern_individuals(&["urn:new-individual"]);
            }
            2 => {
                changed.intern_roles(&["urn:new-role"]);
            }
            _ => {
                changed.intern_data_properties(&["urn:new-data"]);
            }
        }
        assert!(changed.cached_countermodel().is_none());
        assert!(matches!(
            changed.retain_countermodel(Arc::clone(&model)),
            Err(ModelRejection::SourceMismatch)
        ));
        assert!(sibling.cached_countermodel().is_some());
    }
    let replacement =
        ReasonerSession::from_ontology((*session.compiled().source_ontology).clone()).unwrap();
    assert!(matches!(
        replacement.retain_countermodel(Arc::clone(&model)),
        Err(ModelRejection::SourceMismatch)
    ));
    for disabled in [
        session.clone().with_countermodel_reuse(false),
        session.clone().with_finite_models(false),
        session.clone().with_population_reasoning(false),
    ] {
        assert!(disabled.cached_countermodel().is_none());
        assert_eq!(disabled.countermodel_stats().retained_bytes, 0);
        assert!(disabled.is_instance_of(alice, &Concept::Named(a)).unwrap());
    }
    // A second model cannot make the store grow indefinitely.
    session
        .retain_countermodel(checked(&session, false))
        .unwrap();
    assert!(Arc::ptr_eq(&session.cached_countermodel().unwrap(), &model));
}

#[test]
fn query_denials_cannot_use_a_weaker_base_model_for_consistency() {
    let (session, a, _, _, alice) = fixture();
    let model = checked(&session, true);
    let augmented = session
        .compiled()
        .extend_with_augmentation(Axiom::ClassAssertion(
            Concept::Not(Box::new(Concept::Named(a))),
            alice,
        ));
    let private = ReasonerSession::from_compiled(Arc::new(augmented));
    assert!(matches!(
        private.retain_countermodel(model),
        Err(ModelRejection::SourceMismatch)
    ));
    assert!(matches!(
        private.prepare_countermodel(&CandidateLimits::default(), None),
        Err(CandidateMiss::Unsupported)
    ));
    assert_eq!(private.check_consistency(), Consistency::Inconsistent);
}

#[test]
fn added_and_retracted_abox_facts_invalidate_models_atomically() {
    let (mut session, _, b, _, alice) = fixture();
    let model = checked(&session, false);
    session.retain_countermodel(Arc::clone(&model)).unwrap();
    let before = session.clone();
    let assertion = Axiom::ClassAssertion(Concept::Named(b), alice);
    let delta = AboxDelta {
        adds: vec![assertion.clone()],
        removes: vec![],
    };
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    assert!(matches!(
        session.apply_abox_delta_with_cancel(&delta, &cancelled),
        Err(ReasonerError::Cancelled)
    ));
    assert!(Arc::ptr_eq(&session.cached_countermodel().unwrap(), &model));
    session.apply_abox_delta(&delta).unwrap();
    assert!(session.cached_countermodel().is_none());
    assert!(session.is_instance_of(alice, &Concept::Named(b)).unwrap());
    assert!(!before.is_instance_of(alice, &Concept::Named(b)).unwrap());
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![assertion],
        })
        .unwrap();
    assert!(session.cached_countermodel().is_none());
    assert!(!session.is_instance_of(alice, &Concept::Named(b)).unwrap());
}

#[test]
fn cancelled_attempts_and_budget_misses_never_poison_the_store() {
    let (session, a, b, _, alice) = fixture();
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    assert!(matches!(
        session.prepare_countermodel(&CandidateLimits::default(), Some(&cancelled)),
        Err(CandidateMiss::Cancelled)
    ));
    assert!(session.cached_countermodel().is_none());
    let limits = CandidateLimits {
        operations: 0,
        ..CandidateLimits::default()
    };
    assert!(matches!(
        session.prepare_countermodel(&limits, None),
        Err(CandidateMiss::Budget)
    ));
    assert!(session.cached_countermodel().is_none());
    let model = session
        .prepare_countermodel(&CandidateLimits::default(), None)
        .unwrap();
    assert!(Arc::ptr_eq(&session.cached_countermodel().unwrap(), &model));
    session.is_satisfiable(&Concept::Named(a)).unwrap();
    session
        .is_subsumed_by(&Concept::Named(a), &Concept::Named(b))
        .unwrap();
    assert!(matches!(
        session.is_named_satisfiable_with_cancel(a, &cancelled),
        Err(ReasonerError::Cancelled)
    ));
    assert!(matches!(
        session.is_named_subsumed_by_with_cancel(a, b, &cancelled),
        Err(ReasonerError::Cancelled)
    ));
    assert!(matches!(
        session.is_instance_of_with_cancel(alice, &Concept::Named(b), &cancelled),
        Err(ReasonerError::Cancelled)
    ));
    let limits = QueryLimits {
        operations: 0,
        ..QueryLimits::default()
    };
    assert!(
        session
            .countermodel_witness(ModelQuery::Satisfiable(&Concept::Named(a)), &limits, None)
            .unwrap()
            .is_none()
    );
    assert!(session.is_instance_of(alice, &Concept::Named(a)).unwrap());
    assert!(session.countermodel_stats().query_rejections > 0);
}

#[test]
fn declaration_heavy_quotient_is_ephemeral_checked_and_observable() {
    let mut ontology = Ontology::new();
    let class = ontology.interner_mut().intern_concept("urn:AliasClass");
    let names: Vec<_> = (0..1_024)
        .map(|index| {
            ontology
                .interner_mut()
                .intern_individual(&format!("urn:alias:{index}"))
        })
        .collect();
    ontology.extend_axioms([
        Axiom::SameIndividual(names.clone()),
        Axiom::ClassAssertion(Concept::Named(class), names[0]),
    ]);
    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true);
    let limits = CandidateLimits {
        individual_names: names.len(),
        objects: 2,
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    };
    let model = session.prepare_countermodel(&limits, None).unwrap();
    assert_eq!(model.object_count(), 1);
    assert!(
        model
            .interpretation()
            .individuals
            .iter()
            .all(|&object| object == 0)
    );
    assert!(session.cached_candidate_program().is_none());
    assert!(Arc::ptr_eq(&session.cached_countermodel().unwrap(), &model));
    let stats = session.countermodel_stats();
    assert_eq!(stats.quotient_attempts, 1);
    assert_eq!(stats.quotient_found, 1);
    assert_eq!(stats.quotient_misses, 0);
    assert_eq!(stats.program_builds, 0);
    assert_eq!(stats.retained_program_bytes, 0);
    assert!(Arc::ptr_eq(
        &session.prepare_countermodel(&limits, None).unwrap(),
        &model
    ));
    assert_eq!(session.countermodel_stats().quotient_attempts, 1);

    let mut inconsistent = Ontology::new();
    let names: Vec<_> = (0..512)
        .map(|index| {
            inconsistent
                .interner_mut()
                .intern_individual(&format!("urn:conflict:{index}"))
        })
        .collect();
    inconsistent.extend_axioms([
        Axiom::SameIndividual(names.clone()),
        Axiom::DifferentIndividuals(vec![names[0], names[names.len() - 1]]),
    ]);
    let session = ReasonerSession::from_ontology(inconsistent)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true);
    assert!(matches!(
        session.prepare_countermodel(&limits, None),
        Err(CandidateMiss::BoundedUnsat)
    ));
    assert!(session.cached_countermodel().is_none());
    let stats = session.countermodel_stats();
    assert_eq!(stats.quotient_attempts, 1);
    assert_eq!(stats.quotient_found, 0);
    assert_eq!(stats.quotient_misses, 1);
    assert_eq!(stats.quotient_bounded_unsat, 1);
}

#[test]
fn declaration_heavy_conditioned_quotient_is_ephemeral_checked_and_observable() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("urn:A");
    let b = ontology.interner_mut().intern_concept("urn:B");
    let c = ontology.interner_mut().intern_concept("urn:C");
    let names: Vec<_> = (0..1_024)
        .map(|index| {
            ontology
                .interner_mut()
                .intern_individual(&format!("urn:conditioned-alias:{index}"))
        })
        .collect();
    ontology.extend_axioms([
        Axiom::SameIndividual(names.clone()),
        Axiom::ClassAssertion(Concept::Named(a), names[0]),
        Axiom::SubClassOf(
            Concept::Named(a),
            Concept::or([Concept::Named(b), Concept::Named(c)]),
        ),
    ]);
    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_checked_type_extensions(false)
        .with_positive_implications(false)
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true);
    assert!(session.quotient_model_source());
    assert!(session.finite_model_selected());
    assert!(session.conditioned_model_selected());
    let limits = CandidateLimits {
        individual_names: names.len(),
        objects: 4,
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    };
    let a = Concept::Named(a);
    let b = Concept::Named(b);
    let query = ModelQuery::NotSubsumed(&a, &b);
    let witness = session
        .prepare_query_countermodel(query, &limits, None)
        .unwrap();
    assert!(Arc::ptr_eq(
        witness.model().source(),
        &session.compiled().source_ontology
    ));
    assert!(
        witness
            .model()
            .witness(
                &session.compiled().source_ontology,
                query,
                &QueryLimits::default(),
                None,
            )
            .unwrap()
            .is_some()
    );
    assert!(session.cached_candidate_program().is_none());
    let stats = session.countermodel_stats();
    assert_eq!(stats.conditioned_quotient.attempts, 1);
    assert_eq!(stats.conditioned_quotient.witnesses, 1);
    assert_eq!(stats.conditioned_quotient.misses, 0);
    assert_eq!(stats.conditioned_subsumption.witnesses, 1);
    assert_eq!(stats.program_builds, 0);
    assert_eq!(stats.retained_program_bytes, 0);

    assert!(matches!(
        session.prepare_query_countermodel(
            ModelQuery::NotInstance(names[names.len() - 1], &a),
            &limits,
            None,
        ),
        Err(CandidateMiss::BoundedUnsat)
    ));
    let stats = session.countermodel_stats();
    assert_eq!(stats.conditioned_quotient.attempts, 2);
    assert_eq!(stats.conditioned_quotient.bounded_unsat, 1);
    assert_eq!(stats.conditioned_instance.bounded_unsat, 1);
    assert!(session.cached_candidate_program().is_none());
    assert_eq!(stats.retained_program_bytes, 0);
}

#[test]
fn declaration_heavy_public_tasks_and_edit_history_use_checked_quotients() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("urn:A");
    let b = ontology.interner_mut().intern_concept("urn:B");
    let c = ontology.interner_mut().intern_concept("urn:C");
    let names: Vec<_> = (0..512)
        .map(|index| {
            ontology
                .interner_mut()
                .intern_individual(&format!("urn:public-alias:{index}"))
        })
        .collect();
    ontology.extend_axioms([
        Axiom::SameIndividual(names.clone()),
        Axiom::ClassAssertion(Concept::Named(a), names[0]),
        Axiom::SubClassOf(
            Concept::Named(a),
            Concept::or([Concept::Named(b), Concept::Named(c)]),
        ),
    ]);
    let mut session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_checked_type_extensions(false)
        .with_positive_implications(false)
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true);
    assert!(session.finite_model_selected());
    let hierarchy = session.classify().unwrap();
    assert!(!hierarchy.direct_subsumptions.contains(&(a, b)));
    assert!(!hierarchy.direct_subsumptions.contains(&(a, c)));
    let realization = session.realize().unwrap();
    for &individual in &names {
        assert!(realization.assertions.contains(&(a, individual)));
        assert!(!realization.assertions.contains(&(b, individual)));
        assert!(!realization.assertions.contains(&(c, individual)));
    }
    assert!(session.countermodel_stats().conditioned_quotient.witnesses > 0);
    assert!(session.cached_candidate_program().is_none());
    assert_eq!(session.countermodel_stats().retained_program_bytes, 0);

    let asserted_b = Axiom::ClassAssertion(Concept::Named(b), names[0]);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![asserted_b.clone()],
            removes: vec![],
        })
        .unwrap();
    let added = session.realize().unwrap();
    for &individual in &names {
        assert!(added.assertions.contains(&(a, individual)));
        assert!(added.assertions.contains(&(b, individual)));
        assert!(!added.assertions.contains(&(c, individual)));
    }
    assert!(session.cached_candidate_program().is_none());

    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![asserted_b],
        })
        .unwrap();
    let retracted = session.realize().unwrap();
    assert_eq!(retracted.assertions, realization.assertions);
    assert!(session.cached_candidate_program().is_none());
    assert_eq!(session.countermodel_stats().retained_program_bytes, 0);
}

#[test]
fn declaration_heavy_semantic_conflicts_reach_public_conditioned_search() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("urn:A");
    let names: Vec<_> = (0..512)
        .map(|index| {
            ontology
                .interner_mut()
                .intern_individual(&format!("urn:semantic-public:{index}"))
        })
        .collect();
    ontology.extend_axioms([
        Axiom::ClassAssertion(Concept::Named(a), names[0]),
        Axiom::ClassAssertion(Concept::not(Concept::Named(a)), names[1]),
    ]);
    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_checked_type_extensions(false)
        .with_positive_implications(false)
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true);
    assert!(session.quotient_model_source());
    assert!(session.finite_model_selected());
    let limits = CandidateLimits {
        individual_names: names.len(),
        objects: 2,
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    };
    let a = Concept::Named(a);
    let query = ModelQuery::NotInstance(names[1], &a);
    let witness = session
        .prepare_query_countermodel(query, &limits, None)
        .unwrap();
    assert_eq!(witness.model().object_count(), 2);
    assert!(
        witness
            .model()
            .witness(
                &session.compiled().source_ontology,
                query,
                &QueryLimits::default(),
                None,
            )
            .unwrap()
            .is_some()
    );
    let stats = session.countermodel_stats();
    assert_eq!(stats.conditioned_quotient.attempts, 1);
    assert_eq!(stats.conditioned_quotient.witnesses, 1);
    assert_eq!(stats.program_builds, 0);
    assert_eq!(stats.retained_program_bytes, 0);
    assert!(session.cached_candidate_program().is_none());

    let realization = session.realize().unwrap();
    assert!(
        realization
            .assertions
            .contains(&(a.as_named().unwrap(), names[0]))
    );
    assert!(
        !realization
            .assertions
            .contains(&(a.as_named().unwrap(), names[1]))
    );
}

#[test]
fn declaration_heavy_hidden_domain_uses_an_alternate_checked_partition() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("urn:DomainClass");
    let role = Role::Atomic(ontology.interner_mut().intern_role("urn:domain-role"));
    let names: Vec<_> = (0..512)
        .map(|index| {
            ontology
                .interner_mut()
                .intern_individual(&format!("urn:alternate-public:{index}"))
        })
        .collect();
    ontology.extend_axioms([
        Axiom::ObjectPropertyDomain(role, Concept::Named(a)),
        Axiom::ObjectPropertyAssertion(role, names[0], names[0]),
        Axiom::ClassAssertion(Concept::not(Concept::Named(a)), names[1]),
    ]);
    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_checked_type_extensions(false)
        .with_positive_implications(false)
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true);
    assert!(session.quotient_model_source());
    let limits = CandidateLimits {
        individual_names: names.len(),
        objects: 2,
        time: std::time::Duration::from_secs(10),
        ..CandidateLimits::default()
    };
    let query_concept = Concept::Named(a);
    let query = ModelQuery::NotInstance(names[1], &query_concept);
    let witness = session
        .prepare_query_countermodel(query, &limits, None)
        .unwrap();
    assert_eq!(witness.model().object_count(), 2);
    assert!(
        witness
            .model()
            .witness(
                &session.compiled().source_ontology,
                query,
                &QueryLimits::default(),
                None,
            )
            .unwrap()
            .is_some()
    );
    let stats = session.countermodel_stats();
    assert_eq!(stats.conditioned_quotient.attempts, 1);
    assert_eq!(stats.conditioned_quotient.witnesses, 1);
    assert_eq!(stats.program_builds, 0);
    assert_eq!(stats.retained_program_bytes, 0);
    assert!(session.cached_candidate_program().is_none());

    let realization = session.realize().unwrap();
    assert!(realization.assertions.contains(&(a, names[0])));
    assert!(!realization.assertions.contains(&(a, names[1])));
}

#[test]
fn a_later_validated_model_can_resolve_a_previous_cached_unknown() {
    let (session, a, _, c, _) = fixture();
    session
        .sat_cache
        .insert(a, CacheEntry::Ready(SatisfiabilityResult::Unknown));
    session
        .sub_cache
        .insert((a, c), CacheEntry::Ready(SubsumptionResult::Unknown));
    session
        .retain_countermodel(checked(&session, true))
        .unwrap();
    assert_eq!(
        session.is_satisfiable(&Concept::Named(a)).unwrap(),
        SatisfiabilityResult::Satisfiable
    );
    assert_eq!(
        session
            .is_subsumed_by(&Concept::Named(a), &Concept::Named(c))
            .unwrap(),
        SubsumptionResult::NotSubsumed
    );
    assert!(matches!(
        session.check_consistency_with_cancel(&CancellationToken::after_checks(1)),
        Err(crate::Cancelled)
    ));
    assert!(matches!(
        session.prepare_countermodel(
            &CandidateLimits::default(),
            Some(&CancellationToken::after_checks(1))
        ),
        Err(CandidateMiss::Cancelled)
    ));
}

#[test]
fn independent_validation_and_retention_limits_reject_corruption() {
    let (session, _, _, _, _) = fixture();
    let model = checked(&session, true);
    let source = model.source();
    let mut broken = model.interpretation().into_owned();
    broken.classes[0][0] = false;
    assert!(matches!(
        validate_model(
            source,
            UncheckedModel::new(source, broken),
            &CandidateLimits::default(),
            None
        ),
        Err(ModelRejection::Violated(_))
    ));
    // Oversized spare capacity cannot hide behind a small logical signature.
    let mut oversized = model.interpretation().into_owned();
    oversized
        .individuals
        .reserve(MAX_RETAINED_BYTES / std::mem::size_of::<usize>() + 1);
    let owned = Arc::new(
        validate_model(
            source,
            UncheckedModel::new(source, oversized),
            &CandidateLimits::default(),
            None,
        )
        .unwrap()
        .into_owned(Arc::clone(source))
        .unwrap(),
    );
    assert!(matches!(
        session.retain_countermodel(owned),
        Err(ModelRejection::Resource(CandidateMiss::Budget))
    ));
    assert!(session.cached_countermodel().is_none());
}

#[test]
fn concurrent_preparation_never_holds_a_solver_lock_or_caches_a_miss() {
    let (session, _, _, _, _) = fixture();
    // Simulate an in-flight solver without tying this test to SAT timings.
    session
        .countermodels
        .preparing
        .store(true, Ordering::Release);
    assert!(matches!(
        session.prepare_countermodel(&CandidateLimits::default(), None),
        Err(CandidateMiss::SolverUnknown)
    ));
    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        session.prepare_countermodel(&CandidateLimits::default(), Some(&token)),
        Err(CandidateMiss::Cancelled)
    ));
    assert_eq!(session.countermodel_stats().attempts, 0);
    session
        .countermodels
        .preparing
        .store(false, Ordering::Release);
    let model = session
        .prepare_countermodel(&CandidateLimits::default(), None)
        .unwrap();
    std::thread::scope(|scope| {
        for _ in 0..8 {
            scope.spawn(|| {
                assert!(Arc::ptr_eq(
                    &session
                        .prepare_countermodel(&CandidateLimits::default(), None)
                        .unwrap(),
                    &model
                ));
            });
        }
    });
    assert_eq!(session.countermodel_stats().attempts, 1);
}

#[test]
fn a_finite_miss_for_an_infinite_only_model_reaches_the_tableau() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_individual("urn:root");
    let c = o.interner_mut().intern_concept("urn:C");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    o.extend_axioms([
        Axiom::SubClassOf(Concept::Top, Concept::Exists(r, Box::new(Concept::Top))),
        Axiom::FunctionalObjectProperty(r),
        Axiom::InverseFunctionalObjectProperty(r),
        Axiom::ClassAssertion(Concept::at_most(0, r.invert(), Concept::Top), a),
        Axiom::ClassAssertion(Concept::Named(c), a),
    ]);
    let session = ReasonerSession::from_ontology(o).unwrap();
    assert!(
        session
            .prepare_countermodel(&CandidateLimits::default(), None)
            .is_err()
    );
    assert!(session.cached_countermodel().is_none());
    assert_ne!(session.check_consistency(), Consistency::Inconsistent);
}

#[test]
fn complete_classification_and_realization_match_both_model_choices() {
    let (reference, _, _, _, _) = fixture();
    let h = reference.classify_with_threads(2).unwrap();
    let r = reference.realize_with_threads(2).unwrap();
    for choice in [false, true] {
        for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
            let (session, _, _, _, _) = fixture();
            let session = session.with_forall_mode(mode);
            session
                .retain_countermodel(checked(&session, choice))
                .unwrap();
            let public = session.classify_with_threads(2).unwrap();
            assert_eq!(public.direct_subsumptions, h.direct_subsumptions);
            let got = SessionClassifier::from_session(&session)
                .with_algo(ClassifyAlgo::Matrix)
                .with_pseudo_merge(false)
                .run()
                .unwrap();
            assert_eq!(got.equivalence_classes, h.equivalence_classes);
            assert_eq!(got.direct_subsumptions, h.direct_subsumptions);
            assert_eq!(got.unsatisfiable, h.unsatisfiable);
            assert_eq!(
                session.realize_with_threads(2).unwrap().assertions,
                r.assertions
            );
            let stats = session.countermodel_stats();
            assert!(stats.subsumption_hits > 0, "{stats:?}");
        }
    }
}

#[test]
fn fast_taxonomy_edits_drop_the_old_model_even_with_lazy_source_sync() {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:A");
    let b = o.interner_mut().intern_concept("urn:B");
    let alice = o.interner_mut().intern_individual("urn:alice");
    o.add_axiom(Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)));
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    let model = session
        .prepare_countermodel(&CandidateLimits::default(), None)
        .unwrap();
    assert!(session.cached_countermodel().is_some());
    let sibling = session.clone();
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(a), alice)],
            removes: vec![],
        })
        .unwrap();
    assert!(session.cached_countermodel().is_none());
    assert!(matches!(
        session.retain_countermodel(model),
        Err(ModelRejection::SourceMismatch)
    ));
    assert!(session.is_instance_of(alice, &Concept::Named(b)).unwrap());
    assert!(!sibling.is_instance_of(alice, &Concept::Named(a)).unwrap());
}

#[test]
fn changed_functional_equality_and_inverse_queries_use_the_new_model() {
    let mut o = Ontology::new();
    let root = o.interner_mut().intern_individual("urn:root");
    let a = o.interner_mut().intern_individual("urn:a");
    let b = o.interner_mut().intern_individual("urn:b");
    let r = Role::Atomic(o.interner_mut().intern_role("urn:r"));
    o.extend_axioms([
        Axiom::FunctionalObjectProperty(r),
        Axiom::ObjectPropertyAssertion(r, root, a),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), r),
    ]);
    let mut session = ReasonerSession::from_ontology(o).unwrap();
    session
        .prepare_countermodel(&CandidateLimits::default(), None)
        .unwrap();
    let old = session.clone();
    assert!(!old.is_instance_of(b, &Concept::Nominal(a)).unwrap());
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(r, root, b)],
            removes: vec![],
        })
        .unwrap();
    assert!(session.cached_countermodel().is_none());
    session
        .prepare_countermodel(&CandidateLimits::default(), None)
        .unwrap();
    assert!(session.is_instance_of(b, &Concept::Nominal(a)).unwrap());
    assert!(
        session
            .is_instance_of(
                a,
                &Concept::Exists(r.invert(), Box::new(Concept::Nominal(root)))
            )
            .unwrap()
    );
    assert!(!old.is_instance_of(b, &Concept::Nominal(a)).unwrap());
}

#[test]
fn discovery_rejects_model_counterexamples_and_replays_every_positive_support() {
    use crate::closure_discovery::{DiscoveryOptions, SupportVerification};
    let (session, a, _, _, _) = fixture();
    let mut o = (*session.compiled().source_ontology).clone();
    let d = o.interner_mut().intern_concept("urn:D");
    let e = o.interner_mut().intern_concept("urn:E");
    o.extend_axioms([
        Axiom::SubClassOf(Concept::Named(a), Concept::Named(d)),
        Axiom::SubClassOf(Concept::Named(d), Concept::Named(e)),
    ]);
    let reference = ReasonerSession::from_ontology(o.clone())
        .unwrap()
        .with_countermodel_reuse(false);
    let baseline = reference
        .discover_closures(DiscoveryOptions::default())
        .unwrap();
    assert!(baseline.complete() && !baseline.closures.is_empty());
    for choice in [false, true] {
        let session = ReasonerSession::from_ontology(o.clone()).unwrap();
        session
            .retain_countermodel(checked(&session, choice))
            .unwrap();
        let got = session
            .discover_closures(DiscoveryOptions::default())
            .unwrap();
        assert!(got.complete());
        assert_eq!(got.candidates_considered, baseline.candidates_considered);
        assert_eq!(got.non_entailments, baseline.non_entailments);
        assert_eq!(
            got.closures
                .iter()
                .map(|c| (&c.consequence, &c.support))
                .collect::<Vec<_>>(),
            baseline
                .closures
                .iter()
                .map(|c| (&c.consequence, &c.support))
                .collect::<Vec<_>>()
        );
        assert!(got.countermodel_non_entailments > 0);
        assert_eq!(
            got.source_refutations + got.countermodel_non_entailments,
            baseline.source_refutations
        );
        for closure in &got.closures {
            assert_eq!(
                closure.verify_against(&o).unwrap(),
                SupportVerification::Verified
            );
        }
    }
}

#[test]
fn failed_or_midflight_cancelled_edits_preserve_the_original_model() {
    let (original, _, b, _, alice) = fixture();
    let model = checked(&original, false);
    original.retain_countermodel(Arc::clone(&model)).unwrap();
    let invalid = AboxDelta {
        adds: vec![Axiom::SubClassOf(Concept::Top, Concept::Bottom)],
        removes: vec![],
    };
    let mut changed = original.clone();
    assert!(changed.apply_abox_delta(&invalid).is_err());
    assert!(Arc::ptr_eq(&changed.cached_countermodel().unwrap(), &model));
    let delta = AboxDelta {
        adds: vec![Axiom::ClassAssertion(Concept::Named(b), alice)],
        removes: vec![],
    };
    let mut cancelled = 0;
    for checks in 1..12 {
        let mut changed = original.clone();
        match changed.apply_abox_delta_with_cancel(&delta, &CancellationToken::after_checks(checks))
        {
            Err(ReasonerError::Cancelled) => {
                cancelled += 1;
                assert!(Arc::ptr_eq(&changed.cached_countermodel().unwrap(), &model));
                assert!(Arc::ptr_eq(
                    &changed.compiled().source_ontology,
                    &original.compiled().source_ontology
                ));
            }
            Ok(_) => {
                assert!(changed.cached_countermodel().is_none());
            }
            Err(error) => panic!("unexpected update failure: {error:?}"),
        }
    }
    assert!(cancelled >= 3);
}

#[test]
fn specialized_prefix_proposes_free_objects_and_broader_fallback_changes_fixed_choices() {
    let (session, a, b, c, alice) = fixture();
    let session = session
        .with_conditioned_models(true)
        .with_positive_implications(true);
    session
        .retain_countermodel(checked(&session, true))
        .unwrap();
    let limits = CandidateLimits::default();
    session
        .candidate_program(&Budget::new(&limits, None), 0)
        .unwrap();
    let extended = session
        .candidate_program(&Budget::new(&limits, None), 1)
        .unwrap();
    session
        .specialize_cached_prefix(&Budget::new(&limits, None))
        .unwrap();
    let prefix = session.cached_program_for(1).unwrap();
    assert!(prefix.is_prefix_specialized());
    assert!(prefix.cnf_bytes() < extended.cnf_bytes());
    let unrestricted = session
        .unrestricted_extended_program(&Budget::new(&limits, None))
        .unwrap();
    assert!(Arc::ptr_eq(&unrestricted, &extended));
    let concept_a = Concept::Named(a);
    let concept_b = Concept::Named(b);
    let query = ModelQuery::NotSubsumed(&concept_a, &concept_b);
    let witness = session
        .prepare_query_countermodel(query, &limits, None)
        .unwrap();
    assert_eq!(witness.model().interpretation().objects, 2);
    assert!(witness.model().interpretation().classes[a.as_u32() as usize][witness.object()]);
    assert!(!witness.model().interpretation().classes[b.as_u32() as usize][witness.object()]);
    assert_eq!(session.countermodel_stats().prefix_witnesses, 1);
    // Changing a named individual's fixed prefix choices requires the ordinary
    // template. The prefix's UNSAT must not become an entailed instance result.
    let concept_b = Concept::Named(b);
    let query = ModelQuery::NotInstance(alice, &concept_b);
    assert!(matches!(
        prefix.find_witness(&session.compiled().source_ontology, query, &limits, None),
        Err(CandidateMiss::BoundedUnsat)
    ));
    let witness = session
        .prepare_query_countermodel(query, &limits, None)
        .unwrap();
    assert!(!witness.model().interpretation().classes[b.as_u32() as usize][witness.object()]);
    assert!(witness.model().interpretation().classes[c.as_u32() as usize][witness.object()]);
    assert!(!session.is_instance_of(alice, &Concept::Named(b)).unwrap());
    assert!(session.countermodel_stats().retained_program_bytes <= MAX_PROGRAM_BYTES);
    assert!(session.cached_program_for(0).is_some());
    assert!(
        session
            .cached_program_for(1)
            .unwrap()
            .is_prefix_specialized()
    );
}

#[test]
fn prefix_specialization_checks_identity_budgets_cancellation_and_alias_inverse_edges() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("A");
    let b = source.interner_mut().intern_concept("B");
    let x = source.interner_mut().intern_individual("x");
    let y = source.interner_mut().intern_individual("y");
    let r = source.interner_mut().intern_role("r");
    source.extend_axioms([
        Axiom::SameIndividual(vec![x, y]),
        Axiom::ClassAssertion(Concept::named(a), x),
        Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, y),
        Axiom::FunctionalObjectProperty(Role::Inverse(r)),
    ]);
    let session = ReasonerSession::from_ontology(source).unwrap();
    let limits = CandidateLimits::default();
    let model = session.prepare_countermodel(&limits, None).unwrap();
    assert_eq!(
        model.interpretation().individuals[0],
        model.interpretation().individuals[1]
    );
    let extended = PreparedCandidate::prepare_with_fresh_objects(
        session.compiled().source_ontology.clone(),
        1,
        &limits,
        None,
    )
    .unwrap();
    let prefix = extended.specialize_prefix(&model, &limits, None).unwrap();
    let concept = Concept::named(b);
    let witness = prefix
        .find_witness(
            &session.compiled().source_ontology,
            ModelQuery::Satisfiable(&concept),
            &limits,
            None,
        )
        .unwrap();
    let m = witness.model().interpretation();
    assert_eq!(m.individuals[0], m.individuals[1]);
    assert!(m.roles[r.as_u32() as usize].contains(&(m.individuals[0], m.individuals[1])));
    let other = PreparedCandidate::prepare_with_fresh_objects(
        Arc::new(session.compiled().source_ontology.as_ref().clone()),
        1,
        &limits,
        None,
    )
    .unwrap();
    assert!(matches!(
        other.specialize_prefix(&model, &limits, None),
        Err(CandidateMiss::Rejected)
    ));
    assert!(matches!(
        prefix.specialize_prefix(&model, &limits, None),
        Err(CandidateMiss::Rejected)
    ));
    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        extended.specialize_prefix(&model, &limits, Some(&token)),
        Err(CandidateMiss::Cancelled)
    ));
    for constrained in [
        CandidateLimits {
            operations: 0,
            ..limits.clone()
        },
        CandidateLimits {
            rust_bytes: 0,
            ..limits.clone()
        },
    ] {
        assert!(matches!(
            extended.specialize_prefix(&model, &constrained, None),
            Err(CandidateMiss::Budget)
        ));
    }
    assert!(extended.specialize_prefix(&model, &limits, None).is_ok());
}

#[test]
fn unrestricted_clause_reduction_preserves_all_tiny_named_query_verdicts() {
    let (session, a, b, c, alice) = fixture();
    let session = session
        .with_conditioned_models(true)
        .with_positive_implications(true);
    let limits = CandidateLimits::default();
    let original =
        PreparedCandidate::prepare(session.compiled().source_ontology.clone(), &limits, None)
            .unwrap();
    session
        .candidate_program(&Budget::new(&limits, None), 0)
        .unwrap();
    session
        .reduce_cached_program(&Budget::new(&limits, None))
        .unwrap();
    let reduced = session.cached_program_for(0).unwrap();
    assert!(reduced.is_clause_reduced());
    assert!(!reduced.is_prefix_specialized());
    let source = &session.compiled().source_ontology;
    let compare = |query| {
        let before = original.find_witness(source, query, &limits, None);
        let after = reduced.find_witness(source, query, &limits, None);
        match (before, after) {
            (Ok(_), Ok(_))
            | (Err(CandidateMiss::BoundedUnsat), Err(CandidateMiss::BoundedUnsat)) => (),
            (before, after) => {
                panic!("query-space changed: {query:?}, before {before:?}, after {after:?}")
            }
        }
    };
    let concepts = [
        Concept::Top,
        Concept::Bottom,
        Concept::named(a),
        Concept::named(b),
        Concept::named(c),
    ];
    for a in &concepts {
        compare(ModelQuery::Satisfiable(a));
        compare(ModelQuery::NotInstance(alice, a));
        for b in &concepts {
            compare(ModelQuery::NotSubsumed(a, b));
        }
    }
    assert_eq!(session.countermodel_stats().clause_reductions, 1);
    session
        .reduce_cached_program(&Budget::new(&limits, None))
        .unwrap();
    assert_eq!(session.countermodel_stats().clause_reductions, 1);
}

#[test]
fn compact_automatic_witnesses_are_reused_without_positive_model_entailments() {
    let (session, a, b, c, alice) = fixture();
    let session = session
        .with_conditioned_models(true)
        .with_compact_countermodels(true)
        .with_countermodel_capacity(32);
    let first = session
        .prepare_countermodel(&CandidateLimits::default(), None)
        .unwrap();
    assert!(first.is_compact());
    let query = Concept::Named(b);
    let witness = session
        .prepare_query_countermodel(
            ModelQuery::NotInstance(alice, &query),
            &CandidateLimits::default(),
            None,
        )
        .unwrap();
    assert!(witness.model().is_compact());
    assert!(Arc::ptr_eq(
        witness.model().source(),
        &session.compiled().source_ontology
    ));
    let attempts = session.countermodel_stats().conditioned_attempts;
    let second = session
        .prepare_query_countermodel(
            ModelQuery::NotInstance(alice, &query),
            &CandidateLimits::default(),
            None,
        )
        .unwrap();
    assert!(Arc::ptr_eq(witness.model(), second.model()));
    assert_eq!(session.countermodel_stats().conditioned_attempts, attempts);
    assert!(session.is_instance_of(alice, &Concept::Named(a)).unwrap());
    assert!(!session.is_instance_of(alice, &Concept::Named(b)).unwrap());
    assert!(!session.is_instance_of(alice, &Concept::Named(c)).unwrap());
    let stats = session.countermodel_stats();
    assert_eq!(stats.compact_models, stats.retained_models);
    assert!(stats.packing_attempts > 0);
    assert_eq!(stats.packing_misses, 0);
    assert_eq!(stats.model_capacity, 32);
    let detached = session.clone().with_compact_countermodels(false);
    assert_eq!(detached.countermodel_stats().retained_models, 0);
    assert!(session.cached_countermodel().is_some());
}
#[test]
fn explicit_model_capacity_is_bounded_and_zero_prevents_admission() {
    let (session, _, _, _, _) = fixture();
    let no_models = session.clone().with_countermodel_capacity(0);
    let model = no_models
        .prepare_countermodel(&CandidateLimits::default(), None)
        .unwrap();
    assert!(no_models.cached_countermodels().is_empty());
    assert_eq!(
        no_models.retain_countermodel(model),
        Err(ModelRejection::Resource(CandidateMiss::Budget))
    );
    assert_eq!(
        session
            .clone()
            .with_countermodel_capacity(usize::MAX)
            .countermodel_stats()
            .model_capacity,
        MAX_MODEL_CAPACITY
    );
    assert_eq!(session.countermodel_stats().model_capacity, MAX_MODELS);
}

#[test]
fn carrier_program_slots_share_bounded_accounting_and_exact_snapshot_ownership() {
    let (session, _, _, _, _) = fixture();
    let limits = CandidateLimits::default();
    let mut programs = Vec::new();
    for additional in 0..=MAX_SMALL_FRESH_OBJECTS {
        let program = session
            .candidate_program(&Budget::new(&limits, None), additional)
            .unwrap();
        assert!(Arc::ptr_eq(
            program.source(),
            &session.compiled().source_ontology
        ));
        assert!(Arc::ptr_eq(
            &program,
            &session
                .candidate_program(&Budget::new(&limits, None), additional)
                .unwrap()
        ));
        programs.push(program);
    }
    let stats = session.countermodel_stats();
    assert_eq!(stats.program_builds as usize, MAX_SMALL_FRESH_OBJECTS + 1);
    assert_eq!(
        stats.retained_program_bytes,
        programs.iter().map(|p| p.estimated_bytes()).sum::<usize>()
    );
    assert!(stats.retained_program_bytes <= MAX_PROGRAM_BYTES);
    assert!(matches!(
        session.candidate_program(&Budget::new(&limits, None), MAX_SMALL_FRESH_OBJECTS + 1),
        Err(CandidateMiss::Unsupported)
    ));
    assert!(
        session
            .cached_program_for(MAX_SMALL_FRESH_OBJECTS + 1)
            .is_none()
    );
    assert_eq!(
        session.countermodel_stats().program_builds,
        stats.program_builds
    );
    assert_eq!(
        session.countermodel_stats().retained_program_bytes,
        stats.retained_program_bytes
    );
    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        session.candidate_program(&Budget::new(&limits, Some(&token)), 3),
        Err(CandidateMiss::Cancelled)
    ));
    assert_eq!(
        session.countermodel_stats().retained_program_bytes,
        stats.retained_program_bytes
    );
}

#[test]
fn declined_carrier_builds_leave_no_partial_cached_program() {
    let (session, _, _, _, _) = fixture();
    let limits = CandidateLimits {
        objects: 2,
        ..CandidateLimits::default()
    };
    assert!(matches!(
        session.candidate_program(&Budget::new(&limits, None), 2),
        Err(CandidateMiss::Budget)
    ));
    assert!(session.cached_program_for(2).is_none());
    assert_eq!(session.countermodel_stats().retained_program_bytes, 0);
    assert_eq!(session.countermodel_stats().program_builds, 0);
    let limits = CandidateLimits::default();
    assert!(
        session
            .candidate_program(&Budget::new(&limits, None), 2)
            .is_ok()
    );
    assert_eq!(session.countermodel_stats().program_builds, 1);
}

fn modal_carrier_fixture(
    depth: usize,
) -> (ReasonerSession, Vec<ConceptName>, ConceptName, ConceptName) {
    let mut o = Ontology::new();
    let a = o.interner_mut().intern_concept("urn:carrier-test:left");
    let b = o.interner_mut().intern_concept("urn:carrier-test:right");
    let levels: Vec<_> = (0..=depth)
        .map(|k| {
            o.interner_mut()
                .intern_concept(&format!("urn:carrier-test:level-{k}"))
        })
        .collect();
    let r = Role::Atomic(o.interner_mut().intern_role("urn:carrier-test:edge"));
    let root = o.interner_mut().intern_individual("urn:carrier-test:root");
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(levels[0]),
        Concept::and([Concept::Named(a), Concept::Named(b)]),
    ]));
    for pair in levels.windows(2) {
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(pair[1]),
            Concept::and([
                Concept::forall(r, Concept::Named(pair[0])),
                Concept::exists(r, Concept::Named(pair[0])),
            ]),
        ]));
    }
    o.extend_axioms([
        Axiom::ClassAssertion(Concept::Named(levels[depth]), root),
        Axiom::ObjectPropertyAssertion(r, root, root),
    ]);
    (ReasonerSession::from_ontology(o).unwrap(), levels, a, b)
}

#[test]
fn small_source_carriers_supply_checked_depth_denials_and_preserve_positive_fallback() {
    for depth in [16, 31] {
        let (session, levels, a, b) = modal_carrier_fixture(depth);
        assert!(session.small_model_source());
        assert!(session.conditioned_model_selected());
        let left = Concept::Named(levels[0]);
        for right in [12, depth - 1] {
            let right = Concept::Named(levels[right]);
            let query = ModelQuery::NotSubsumed(&left, &right);
            let witness = session
                .prepare_query_countermodel(query, &CandidateLimits::default(), None)
                .unwrap();
            assert!(Arc::ptr_eq(
                witness.model().source(),
                &session.compiled().source_ontology
            ));
            assert!(witness.model().object_count() <= MAX_SMALL_FRESH_OBJECTS + 1);
            assert!(
                witness
                    .model()
                    .witness(
                        &session.compiled().source_ontology,
                        query,
                        &QueryLimits::default(),
                        None
                    )
                    .unwrap()
                    .is_some()
            );
            assert_eq!(
                session.is_subsumed_by(&left, &right).unwrap(),
                SubsumptionResult::NotSubsumed
            );
        }
        for right in [a, b] {
            let right = Concept::Named(right);
            assert!(matches!(
                session.prepare_query_countermodel(
                    ModelQuery::NotSubsumed(&left, &right),
                    &CandidateLimits::default(),
                    None
                ),
                Err(CandidateMiss::BoundedUnsat)
            ));
            assert_eq!(
                session.is_subsumed_by(&left, &right).unwrap(),
                SubsumptionResult::Subsumed
            );
        }
        assert!(session.countermodel_stats().retained_program_bytes <= MAX_PROGRAM_BYTES);
        assert!(session.countermodel_stats().retained_models <= MAX_MODELS);
    }
}

#[test]
fn moderate_source_carriers_can_witness_three_disjoint_objects() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("urn:moderate:A");
    let b = ontology.interner_mut().intern_concept("urn:moderate:B");
    let c = ontology.interner_mut().intern_concept("urn:moderate:C");
    let role = Role::Atomic(ontology.interner_mut().intern_role("urn:moderate:r"));
    ontology.extend_axioms([
        Axiom::SubClassOf(Concept::Named(a), Concept::exists(role, Concept::Named(b))),
        Axiom::SubClassOf(Concept::Named(a), Concept::exists(role, Concept::Named(c))),
        Axiom::DisjointClasses(vec![
            Concept::Named(a),
            Concept::Named(b),
            Concept::Named(c),
        ]),
    ]);
    for index in 0..126 {
        let padding = ontology
            .interner_mut()
            .intern_concept(&format!("urn:moderate:padding:{index}"));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(padding),
            Concept::Named(padding),
        ));
    }
    for index in 0..214 {
        ontology
            .interner_mut()
            .intern_role(&format!("urn:moderate:padding-role:{index}"));
    }
    assert!(ontology.len() > 128);
    assert_eq!(ontology.interner().role_count(), 215);

    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true)
        .with_conditioned_models(true)
        .with_positive_implications(true);
    assert!(!session.small_model_source());
    assert!(session.moderate_conditioned_model_source());
    let query = Concept::Named(a);
    let witness = session
        .prepare_query_countermodel(
            ModelQuery::Satisfiable(&query),
            &CandidateLimits::default(),
            None,
        )
        .unwrap();
    assert!(witness.model().object_count() >= 3);
    assert!(witness.model().class_member(a, witness.object()));
    assert!(session.countermodel_stats().clause_reductions >= 2);
}

#[test]
fn moderate_carrier_order_reaches_domain_boundaries_before_linear_gaps() {
    assert_eq!(
        MODERATE_FRESH_OBJECT_ORDER,
        [0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]
    );
    let mut sorted = MODERATE_FRESH_OBJECT_ORDER;
    sorted.sort_unstable();
    assert_eq!(sorted, std::array::from_fn(|index| index));
}

#[test]
fn global_disjunction_admits_checked_consistency_before_tableau_branching() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("urn:global:A");
    let b = ontology.interner_mut().intern_concept("urn:global:B");
    let c = ontology.interner_mut().intern_concept("urn:global:C");
    ontology.extend_axioms([
        Axiom::SubClassOf(
            Concept::Top,
            Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
        ),
        Axiom::SubClassOf(
            Concept::Top,
            Concept::Or(vec![Concept::Named(b), Concept::Named(c)]),
        ),
    ]);
    for index in 0..127 {
        let padding = ontology
            .interner_mut()
            .intern_concept(&format!("urn:global:padding:{index}"));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(padding),
            Concept::Named(padding),
        ));
    }

    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_finite_models(true)
        .with_countermodel_reuse(true);
    assert!(!session.small_model_source());
    assert!(
        session
            .compiled()
            .absorbed
            .iter()
            .filter(|clause| clause.head.len() > 1)
            .count()
            < 32
    );
    assert!(
        session
            .compiled()
            .absorbed
            .iter()
            .any(|clause| { clause.body.is_empty() && clause.head.len() > 1 })
    );
    assert!(session.finite_model_selected());
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(session.cached_countermodel().is_some());
}

#[test]
fn a_carrier_miss_does_not_reset_the_request_work_budget() {
    let (session, a, _, _, alice) = fixture();
    let session = session.with_conditioned_models(true);
    let limits = CandidateLimits::default();
    let a = Concept::Named(a);
    let query = ModelQuery::NotInstance(alice, &a);
    let mut largest_single_attempt = 0;
    for additional in 0..=MAX_SMALL_FRESH_OBJECTS {
        let program = session
            .candidate_program(&Budget::new(&limits, None), additional)
            .unwrap();
        let budget = Budget::new(&limits, None);
        assert!(matches!(
            program.witness_with_budget(&session.compiled().source_ontology, query, &budget),
            Err(CandidateMiss::BoundedUnsat)
        ));
        largest_single_attempt = largest_single_attempt.max(budget.work.get());
    }
    assert!(largest_single_attempt > 0);
    let limited = CandidateLimits {
        operations: largest_single_attempt,
        ..limits
    };
    // Each individual solve fits this amount of work; their sum does not.
    // Resetting a budget after each bounded miss would incorrectly exhaust the
    // whole portfolio and return BoundedUnsat rather than the required Budget.
    assert!(matches!(
        session.prepare_query_countermodel(query, &limited, None),
        Err(CandidateMiss::Budget)
    ));
    assert!(session.cached_countermodels().is_empty());
    assert_eq!(session.countermodels.solvers.load(Ordering::Acquire), 0);
    assert!(matches!(
        session.prepare_query_countermodel(query, &CandidateLimits::default(), None),
        Err(CandidateMiss::BoundedUnsat)
    ));
}

#[test]
fn disabling_model_reuse_preserves_small_source_consistency_proposals() {
    let (session, _, _, _, _) = fixture();
    let session = session.with_countermodel_reuse(false);
    assert!(session.small_model_source());
    assert!(session.finite_model_selected());
    assert!(!session.conditioned_model_selected());
    assert_eq!(session.check_consistency(), Consistency::Consistent);
    assert!(session.cached_countermodels().is_empty());
    assert!(session.cached_candidate_program().is_none());
    let stats = session.countermodel_stats();
    assert_eq!(stats.found, 1);
    assert_eq!(stats.retained_models, 0);
    assert_eq!(stats.retained_program_bytes, 0);
}

#[test]
fn realization_releases_native_search_but_preserves_checked_models_and_programs() {
    let (session, a, _, _, alice) = fixture();
    let session = session.with_retained_sat(true);
    let limits = CandidateLimits::default();
    let program = session
        .candidate_program(&Budget::new(&limits, None), 0)
        .unwrap();
    let query = Concept::Named(a);
    let witness = session
        .countermodels
        .native
        .witness(
            session.countermodels.native_epoch,
            &program,
            &session.compiled().source_ontology,
            ModelQuery::Satisfiable(&query),
            &Budget::new(&limits, None),
        )
        .unwrap();
    session
        .retain_countermodel(Arc::clone(witness.model()))
        .unwrap();
    assert_eq!(session.countermodel_stats().retained_sat.idle, 1);
    assert_eq!(session.release_idle_search(), 1);
    assert!(Arc::ptr_eq(
        &program,
        &session.cached_candidate_program().unwrap()
    ));
    assert_eq!(session.cached_countermodels().len(), 1);
    session
        .countermodels
        .native
        .witness(
            session.countermodels.native_epoch,
            &program,
            &session.compiled().source_ontology,
            ModelQuery::Satisfiable(&query),
            &Budget::new(&limits, None),
        )
        .unwrap();
    assert_eq!(session.countermodel_stats().retained_sat.idle, 1);
    session.realize_with_threads(1).unwrap();
    assert_eq!(session.countermodel_stats().retained_sat.owners, 0);
    assert!(!session.cached_countermodels().is_empty());
    assert!(session.cached_candidate_program().is_some());
    assert!(session.is_instance_of(alice, &query).unwrap());
}

#[test]
fn coverage_edits_clear_and_policy_changes_detach_exact_source_and_late_admissions() {
    let (session, _, b, _, alice) = fixture();
    let mut session = session.with_countermodel_coverage(true);
    let model = checked(&session, false);
    session.retain_countermodel(Arc::clone(&model)).unwrap();
    assert_eq!(session.countermodel_stats().coverage.indexed_models, 1);
    let sibling = session.clone();
    let query = Concept::Named(b);
    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        session.countermodel_witness(
            ModelQuery::NotInstance(alice, &query),
            &QueryLimits::default(),
            Some(&token)
        ),
        Err(ReasonerError::Cancelled)
    ));
    assert!(
        session
            .countermodel_witness(
                ModelQuery::NotInstance(alice, &query),
                &QueryLimits::default(),
                None
            )
            .unwrap()
            .is_some()
    );
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(query.clone(), alice)],
            removes: vec![],
        })
        .unwrap();
    assert!(matches!(
        session.retain_countermodel(Arc::clone(&model)),
        Err(ModelRejection::SourceMismatch)
    ));
    assert!(session.cached_countermodels().is_empty());
    assert_eq!(session.countermodel_stats().coverage.index_bytes, 0);
    assert!(
        session
            .countermodel_witness(
                ModelQuery::NotInstance(alice, &query),
                &QueryLimits::default(),
                None
            )
            .unwrap()
            .is_none()
    );
    assert!(
        sibling
            .countermodel_witness(
                ModelQuery::NotInstance(alice, &query),
                &QueryLimits::default(),
                None
            )
            .unwrap()
            .is_some()
    );
    let mut cleared = sibling.clone();
    cleared.invalidate_query_caches();
    assert_eq!(cleared.countermodel_stats().coverage.index_bytes, 0);
    // A delayed same-source publication belongs only to the cleared store.
    cleared.retain_countermodel(Arc::clone(&model)).unwrap();
    assert_eq!(cleared.countermodel_stats().coverage.indexed_models, 1);
    assert_eq!(sibling.countermodel_stats().coverage.indexed_models, 1);
    let disabled = cleared.with_countermodel_coverage(false);
    assert_eq!(disabled.countermodel_stats().coverage.index_bytes, 0);
    assert!(disabled.cached_countermodels().is_empty());
}

#[test]
fn nested_compiled_views_do_not_stale_the_callers_cached_native_program() {
    let (session, a, _, _, _) = fixture();
    let session = session.with_retained_sat(true);
    let limits = CandidateLimits::default();
    let query = Concept::Named(a);
    let solve = |view: &ReasonerSession, program: &Arc<PreparedCandidate>| {
        view.countermodels
            .native
            .witness(
                view.countermodels.native_epoch,
                program,
                &view.compiled().source_ontology,
                ModelQuery::Satisfiable(&query),
                &Budget::new(&limits, None),
            )
            .unwrap();
    };
    let parent_program = session
        .candidate_program(&Budget::new(&limits, None), 0)
        .unwrap();
    solve(&session, &parent_program);
    let child = session.fork_for_compiled(Arc::clone(session.compiled()));
    let child_program = child
        .candidate_program(&Budget::new(&limits, None), 0)
        .unwrap();
    solve(&child, &child_program);
    let grandchild = child.fork_for_compiled(Arc::clone(child.compiled()));
    let grandchild_program = grandchild
        .candidate_program(&Budget::new(&limits, None), 0)
        .unwrap();
    solve(&grandchild, &grandchild_program);
    assert!(session.countermodel_stats().retained_sat.owners <= 2);
    drop(grandchild);
    solve(&child, &child_program);
    drop(child);
    solve(&session, &parent_program);
    solve(&session, &parent_program);
    assert!(Arc::ptr_eq(
        &parent_program,
        &session.cached_candidate_program().unwrap()
    ));
    let stats = session.countermodel_stats().retained_sat;
    assert_eq!(stats.stale, 0);
    assert!(stats.reused >= 1);
    assert_eq!(stats.idle, 1);
    assert_eq!(stats.owners, 1);
}

#[test]
fn counterexample_closure_survives_eviction_without_fabricating_a_model_witness() {
    let (session, _, b, c, _) = fixture();
    let session = session
        .with_countermodel_capacity(1)
        .with_conditioned_models(false)
        .with_positive_implications(false);
    session
        .retain_countermodel(checked(&session, true))
        .unwrap();
    session
        .retain_countermodel(checked(&session, false))
        .unwrap();
    assert_eq!(session.cached_countermodels().len(), 1);
    for query in [
        ModelQuery::Satisfiable(&Concept::Named(b)),
        ModelQuery::NotSubsumed(&Concept::Named(b), &Concept::Named(c)),
    ] {
        assert!(
            session
                .countermodel_witness(query, &QueryLimits::default(), None)
                .unwrap()
                .is_none()
        );
        assert!(session.model_witness(query, None).unwrap());
    }
    assert_eq!(session.countermodel_stats().conditioned_attempts, 0);
    let facts = session.countermodel_stats().checked_counterexamples;
    assert!(facts.enabled && facts.hits >= 2 && facts.derived_facts > 0);
    assert!(facts.bytes <= 128 * 1024);
}

#[test]
fn counterexample_closure_detaches_on_edits_and_preserves_sibling_authority() {
    let (session, _, b, _, alice) = fixture();
    let mut session = session.with_conditioned_models(false);
    session
        .retain_countermodel(checked(&session, true))
        .unwrap();
    let sibling = session.clone();
    let query = Concept::Named(b);
    assert!(
        session
            .model_witness(ModelQuery::Satisfiable(&query), None)
            .unwrap()
    );
    let delta = AboxDelta {
        adds: vec![Axiom::ClassAssertion(
            Concept::Not(Box::new(query.clone())),
            alice,
        )],
        removes: vec![],
    };
    session.apply_abox_delta_with_threads(&delta, 1).unwrap();
    assert!(!session.countermodel_stats().checked_counterexamples.enabled);
    assert!(
        !session
            .model_witness(ModelQuery::Satisfiable(&query), None)
            .unwrap()
    );
    assert!(
        sibling
            .model_witness(ModelQuery::Satisfiable(&query), None)
            .unwrap()
    );
    session
        .apply_abox_delta_with_threads(
            &AboxDelta {
                adds: vec![],
                removes: delta.adds,
            },
            1,
        )
        .unwrap();
    assert!(!session.countermodel_stats().checked_counterexamples.enabled);
    assert!(
        !session
            .model_witness(ModelQuery::Satisfiable(&query), None)
            .unwrap()
    );
}

#[test]
fn counterexample_closure_foreign_source_store_cannot_supply_query_authority() {
    let (session, _, b, _, _) = fixture();
    let session = session.with_conditioned_models(false);
    session
        .retain_countermodel(checked(&session, true))
        .unwrap();
    let mut foreign = ReasonerSession::from_ontology((*session.compiled().source_ontology).clone())
        .unwrap()
        .with_conditioned_models(false);
    foreign.countermodels = Arc::clone(&session.countermodels); // deliberate owner violation
    assert!(
        !foreign
            .model_witness(ModelQuery::Satisfiable(&Concept::Named(b)), None)
            .unwrap()
    );
    assert!(
        session
            .model_witness(ModelQuery::Satisfiable(&Concept::Named(b)), None)
            .unwrap()
    );
    assert!(
        session
            .countermodel_stats()
            .checked_counterexamples
            .source_rejections
            > 0
    );
}

#[test]
fn counterexample_closure_cancelled_hit_is_retryable() {
    let (session, _, b, _, _) = fixture();
    let session = session.with_conditioned_models(false);
    session
        .retain_countermodel(checked(&session, true))
        .unwrap();
    let token = CancellationToken::new();
    token.cancel();
    assert!(matches!(
        session.model_witness(ModelQuery::Satisfiable(&Concept::Named(b)), Some(&token)),
        Err(ReasonerError::Cancelled)
    ));
    assert!(
        session
            .model_witness(ModelQuery::Satisfiable(&Concept::Named(b)), None)
            .unwrap()
    );
}

#[test]
fn counterexample_closure_respects_explicit_reuse_and_finite_model_policies() {
    for policy in 0..3 {
        let (session, _, b, _, _) = fixture();
        let session = session.with_conditioned_models(false);
        session
            .retain_countermodel(checked(&session, true))
            .unwrap();
        let disabled = match policy {
            0 => session.with_countermodel_reuse(false),
            1 => session.with_finite_models(false),
            _ => session.with_countermodel_capacity(0),
        };
        assert!(
            !disabled
                .model_witness(ModelQuery::Satisfiable(&Concept::Named(b)), None)
                .unwrap()
        );
        assert!(
            !disabled
                .countermodel_stats()
                .checked_counterexamples
                .enabled
        );
    }
}

#[test]
fn counterexample_closure_concurrent_queries_and_eviction_keep_both_validated_facts() {
    let (session, _, b, c, _) = fixture();
    let session = session
        .with_countermodel_capacity(1)
        .with_conditioned_models(false);
    session
        .retain_countermodel(checked(&session, true))
        .unwrap();
    session
        .retain_countermodel(checked(&session, false))
        .unwrap();
    std::thread::scope(|scope| {
        for worker in 0..4 {
            let session = &session;
            scope.spawn(move || {
                for i in 0..32 {
                    session
                        .retain_countermodel(checked(session, (worker + i) % 2 == 0))
                        .unwrap();
                    for (a, b) in [(b, c), (c, b)] {
                        assert!(
                            session
                                .model_witness(
                                    ModelQuery::NotSubsumed(&Concept::Named(a), &Concept::Named(b)),
                                    None
                                )
                                .unwrap()
                        );
                    }
                }
            });
        }
    });
    assert_eq!(session.cached_countermodels().len(), 1);
    assert!(session.countermodel_stats().checked_counterexamples.hits >= 256);
}

#[test]
fn counterexample_closure_vocabulary_replacement_detaches_every_source_kind() {
    for kind in 0..4 {
        let (session, _, b, _, _) = fixture();
        let mut session = session.with_conditioned_models(false);
        session
            .retain_countermodel(checked(&session, true))
            .unwrap();
        let sibling = session.clone();
        let old = Arc::clone(&session.compiled().source_ontology);
        match kind {
            0 => {
                session.intern_concepts(&["urn:new-class"]);
            }
            1 => {
                session.intern_individuals(&["urn:new-individual"]);
            }
            2 => {
                session.intern_roles(&["urn:new-role"]);
            }
            _ => {
                session.intern_data_properties(&["urn:new-data"]);
            }
        }
        assert!(!Arc::ptr_eq(&old, &session.compiled().source_ontology));
        assert!(!session.countermodel_stats().checked_counterexamples.enabled);
        assert!(
            !session
                .model_witness(ModelQuery::Satisfiable(&Concept::Named(b)), None)
                .unwrap()
        );
        assert!(
            sibling
                .model_witness(ModelQuery::Satisfiable(&Concept::Named(b)), None)
                .unwrap()
        );
    }
}

#[test]
fn counterexample_closure_empty_vocabulary_calls_keep_an_unchanged_source() {
    let (mut session, _, b, _, _) = fixture();
    session
        .retain_countermodel(checked(&session, true))
        .unwrap();
    let old = Arc::clone(&session.compiled().source_ontology);
    session.intern_concepts(&[]);
    session.intern_data_properties(&[]);
    assert!(Arc::ptr_eq(&old, &session.compiled().source_ontology));
    assert!(
        session
            .model_witness(ModelQuery::Satisfiable(&Concept::Named(b)), None)
            .unwrap()
    );
    assert!(session.countermodel_stats().checked_counterexamples.enabled);
}

#[test]
fn counterexample_closure_initialization_budget_and_cancel_misses_are_retryable() {
    for miss in 0..3 {
        let (session, _, b, _, _) = fixture();
        let model = checked(&session, true);
        let source = &session.compiled().source_ontology;
        let mut limits = CandidateLimits::default();
        let token = CancellationToken::new();
        match miss {
            0 => limits.rust_bytes = 0,
            1 => limits.operations = 0,
            _ => token.cancel(),
        }
        let budget = Budget::new(&limits, Some(&token));
        session
            .countermodels
            .remember_checked_facts(source, &model, Some(&budget));
        assert!(session.countermodels.checked_facts.get().is_none());
        assert!(!session.countermodel_stats().checked_counterexamples.enabled);
        session
            .countermodels
            .remember_checked_facts(source, &model, None);
        assert!(session.countermodels.checked_facts.get().is_some());
        assert!(
            session
                .model_witness(ModelQuery::Satisfiable(&Concept::Named(b)), None)
                .unwrap()
        );
    }
    let (session, _, _, _, _) = fixture();
    let (foreign, _, _, _, _) = fixture();
    session.countermodels.remember_checked_facts(
        &session.compiled().source_ontology,
        &checked(&foreign, true),
        None,
    );
    assert!(session.countermodels.checked_facts.get().is_none());
}

#[test]
fn conditioned_circuit_breaker_opens_after_sustained_misses_and_still_uses_retained_models() {
    let mut ontology = Ontology::new();
    let a = ontology.interner_mut().intern_concept("A");
    let b = ontology.interner_mut().intern_concept("B");
    ontology.add_axiom(Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)));

    let session = ReasonerSession::from_ontology(ontology)
        .unwrap()
        .with_finite_models(true)
        .with_conditioned_models(true)
        .with_countermodel_reuse(true);

    // Below streak or time threshold: circuit stays closed.
    assert!(!session.conditioned_circuit_open());
    session
        .countermodels
        .conditioned_miss_streak
        .store(CONDITIONED_CIRCUIT_BREAKER_MIN_STREAK - 1, Ordering::Relaxed);
    session
        .countermodels
        .conditioned_miss_streak_ns
        .store(CONDITIONED_CIRCUIT_BREAKER_MIN_NS, Ordering::Relaxed);
    assert!(!session.conditioned_circuit_open());

    // Reaching both streak and time thresholds opens the circuit.
    session
        .countermodels
        .conditioned_miss_streak
        .store(CONDITIONED_CIRCUIT_BREAKER_MIN_STREAK, Ordering::Relaxed);
    assert!(session.conditioned_circuit_open());

    // While open, automatic `model_witness` does not launch new conditioned SAT
    // attempts, and explicit `prepare_query_countermodel` still works and resets
    // the streak on a witness hit.
    let before = session.countermodel_stats().conditioned_attempts;
    let _ = session
        .model_witness(ModelQuery::Satisfiable(&Concept::Named(a)), None)
        .unwrap();
    assert_eq!(session.countermodel_stats().conditioned_attempts, before);

    assert!(
        session
            .prepare_query_countermodel(
                ModelQuery::Satisfiable(&Concept::Named(a)),
                &CandidateLimits::default(),
                None,
            )
            .is_ok()
    );
    assert!(!session.conditioned_circuit_open());
}
