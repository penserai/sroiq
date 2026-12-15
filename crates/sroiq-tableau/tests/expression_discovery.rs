//! Expression mining must preserve witness identity, lift original-source
//! definition supports, isolate private symbols, and certify old-signature facts.

use std::collections::BTreeSet;

use sroiq_syntax::datatype::{DataRange, Datatype};
use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology, Role, SubRoleExpression,
};
use sroiq_tableau::closure_discovery::SupportVerification;
use sroiq_tableau::expression_discovery::{
    ExpressionConsequence, ExpressionDiscoveryOptions, ExpressionDiscoveryReport,
    VerifiedExpressionClosure, discover_expressions, discover_expressions_with_cancel,
};
use sroiq_tableau::{
    CancellationToken, Consistency, EntailmentQuery, ReasonerError, ReasonerSession,
};

struct Lens {
    ontology: Ontology,
    classes: [ConceptName; 7],
    individuals: [IndividualName; 3],
    roles: [Role; 3],
    ids: [AxiomId; 12],
}

fn lens() -> Lens {
    let mut ontology = Ontology::new();
    let classes = ["Alpha", "Beta", "X", "Y", "Signal", "Hyp", "Split"].map(|name| {
        ontology
            .interner_mut()
            .intern_concept(&format!("urn:sroiq:shared-witness-lens:{name}"))
    });
    let individuals = ["alpha", "beta", "split"].map(|name| {
        ontology
            .interner_mut()
            .intern_individual(&format!("urn:sroiq:shared-witness-lens:{name}"))
    });
    let roles = ["obs", "supports", "investigates"].map(|name| {
        Role::Atomic(
            ontology
                .interner_mut()
                .intern_role(&format!("urn:sroiq:shared-witness-lens:{name}")),
        )
    });
    let [alpha, beta, x, y, signal, hyp, split] = classes.map(Concept::Named);
    let [obs, supports, investigates] = roles;
    // Exactly the corpus ontology's source order, without loading its workload.
    let axioms = [
        Axiom::SubClassOf(alpha.clone(), Concept::exists(obs, x.clone())),
        Axiom::SubClassOf(beta.clone(), Concept::exists(obs, y.clone())),
        Axiom::SubClassOf(x.clone(), signal.clone()),
        Axiom::SubClassOf(y.clone(), signal.clone()),
        Axiom::SubClassOf(x, Concept::exists(supports, hyp.clone())),
        Axiom::SubClassOf(y, Concept::exists(supports, hyp.clone())),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(vec![obs, supports]), investigates),
        Axiom::SubClassOf(split.clone(), Concept::exists(obs, signal)),
        Axiom::SubClassOf(
            split.clone(),
            Concept::exists(obs, Concept::exists(supports, hyp)),
        ),
        Axiom::ClassAssertion(alpha, individuals[0]),
        Axiom::ClassAssertion(beta, individuals[1]),
        Axiom::ClassAssertion(split, individuals[2]),
    ];
    let ids = axioms.map(|axiom| ontology.add_axiom(axiom));
    Lens {
        ontology,
        classes,
        individuals,
        roles,
        ids,
    }
}

impl Lens {
    fn expression(&self) -> Concept {
        Concept::exists(
            self.roles[0],
            Concept::and([
                Concept::Named(self.classes[4]),
                Concept::exists(self.roles[1], Concept::Named(self.classes[5])),
            ]),
        )
    }

    fn subsumption(&self, class: usize) -> ExpressionConsequence {
        ExpressionConsequence::Subsumption {
            sub: Concept::Named(self.classes[class]),
            sup: self.expression(),
        }
    }

    fn instance(&self, individual: usize) -> ExpressionConsequence {
        ExpressionConsequence::Instance {
            individual: self.individuals[individual],
            class: self.expression(),
        }
    }

    fn chain(&self) -> ExpressionConsequence {
        ExpressionConsequence::Subsumption {
            sub: self.expression(),
            sup: Concept::exists(self.roles[2], Concept::Named(self.classes[5])),
        }
    }

    fn assert_original_vocabulary(&self, expression: &Concept) {
        match expression {
            Concept::Named(name) => assert!(self.classes.contains(name)),
            Concept::Not(child) => {
                assert!(matches!(child.as_ref(), Concept::Named(_)));
                self.assert_original_vocabulary(child);
            }
            Concept::And(children) => {
                for child in children {
                    self.assert_original_vocabulary(child);
                }
            }
            Concept::Exists(role, child) | Concept::Forall(role, child) => {
                assert!(self.roles.contains(role) || self.roles.contains(&role.invert()));
                self.assert_original_vocabulary(child);
            }
            other => panic!("expression outside the promised source grammar: {other:?}"),
        }
    }
}

fn query(consequence: &ExpressionConsequence) -> EntailmentQuery {
    match consequence {
        ExpressionConsequence::Subsumption { sub, sup } => EntailmentQuery::Subsumption {
            sub: sub.clone(),
            sup: sup.clone(),
        },
        ExpressionConsequence::Instance { individual, class } => EntailmentQuery::Instance {
            individual: *individual,
            concept: class.clone(),
        },
    }
}

fn normalized(expression: &Concept) -> Concept {
    match expression {
        Concept::And(children) => {
            let mut children: Vec<_> = children.iter().map(normalized).collect();
            children.sort_by_cached_key(|child| format!("{child:?}"));
            Concept::and(children)
        }
        Concept::Not(child) => Concept::not(normalized(child)),
        Concept::Exists(role, child) => Concept::exists(*role, normalized(child)),
        Concept::Forall(role, child) => Concept::forall(*role, normalized(child)),
        _ => expression.clone(),
    }
}

fn same_consequence(left: &ExpressionConsequence, right: &ExpressionConsequence) -> bool {
    match (left, right) {
        (
            ExpressionConsequence::Subsumption { sub: a, sup: b },
            ExpressionConsequence::Subsumption { sub: c, sup: d },
        ) => normalized(a) == normalized(c) && normalized(b) == normalized(d),
        (
            ExpressionConsequence::Instance {
                individual: a,
                class: b,
            },
            ExpressionConsequence::Instance {
                individual: c,
                class: d,
            },
        ) => a == c && normalized(b) == normalized(d),
        _ => false,
    }
}

fn subset(source: &Ontology, selected: &BTreeSet<AxiomId>) -> Ontology {
    let mut result = Ontology::with_interner(source.interner().clone());
    for (id, axiom) in source.axioms() {
        result.add_axiom(if selected.contains(&id) {
            axiom.clone()
        } else {
            Axiom::SubClassOf(Concept::Top, Concept::Top)
        });
    }
    result
}

fn find<'a>(
    report: &'a ExpressionDiscoveryReport,
    expected: &ExpressionConsequence,
) -> &'a VerifiedExpressionClosure {
    report
        .closures
        .iter()
        .find(|entry| same_consequence(&entry.consequence, expected))
        .unwrap_or_else(|| {
            panic!(
                "missing {expected:?}; closures={}, candidates={}, unknown={}, replay_failures={}, missing_proofs={}, candidate_limit={}, result_limit={}, budget={:?}",
                report.closures.len(),
                report.candidates_considered,
                report.unknown_candidates,
                report.replay_failures,
                report.missing_proofs,
                report.candidate_limit_reached,
                report.result_limit_reached,
                report.budget
            )
        })
}

fn check_certificate(source: &Ontology, entry: &VerifiedExpressionClosure, required: &[AxiomId]) {
    let expected = required.iter().copied().collect();
    assert_eq!(entry.support, expected, "{}", entry.proof.render());
    assert_eq!(entry.certified_support(), &expected);
    let query_id = AxiomId::from_raw(source.len() as u32);
    assert!(!entry.support.contains(&query_id));
    let mut with_query = entry.support.clone();
    with_query.insert(query_id);
    assert_eq!(entry.proof.used_axioms(), with_query);
    assert_eq!(entry.proof.ontology.len(), source.len() + 1);
    match &entry.consequence {
        ExpressionConsequence::Subsumption { sub, sup } => {
            let Some(Axiom::ClassAssertion(denial, probe)) = entry.proof.ontology.axiom(query_id)
            else {
                panic!("subsumption proof omitted its query");
            };
            assert_eq!(
                denial,
                &Concept::and([sub.clone(), Concept::not(sup.clone())])
            );
            assert!(
                entry
                    .proof
                    .ontology
                    .interner()
                    .is_anonymous_individual(*probe)
            );
        }
        ExpressionConsequence::Instance { individual, class } => {
            assert_eq!(
                entry.proof.ontology.axiom(query_id),
                Some(&Axiom::ClassAssertion(
                    Concept::not(class.clone()),
                    *individual
                ))
            );
        }
    }
    let replay = subset(source, &entry.support);
    assert_eq!(
        ReasonerSession::from_ontology(replay.clone())
            .unwrap()
            .check_consistency(),
        Consistency::Consistent
    );
    assert!(query(&entry.consequence).evaluate(&replay).unwrap());
    assert_eq!(
        entry.verify_against(source).unwrap(),
        SupportVerification::Verified
    );
    for necessary in required {
        let mut reduced = entry.support.clone();
        reduced.remove(necessary);
        assert!(
            !query(&entry.consequence)
                .evaluate(&subset(source, &reduced))
                .unwrap(),
            "removing {necessary:?} must permit a countermodel to {:?}",
            entry.consequence
        );
    }
}

#[test]
fn finite_models_distinguish_correlated_from_separate_existential_witnesses() {
    let mut split_models = 0_u32;
    let mut split_countermodels = 0_u32;
    let mut functional_split_models = 0_u32;
    for signal in 0_u16..8 {
        for hyp in 0_u16..8 {
            for obs in 0_u16..8 {
                for supports in 0_u16..512 {
                    let has_hyp = (0..3).fold(0_u16, |mask, node| {
                        if ((supports >> (3 * node)) & 7) & hyp != 0 {
                            mask | (1 << node)
                        } else {
                            mask
                        }
                    });
                    if obs & signal == 0 || obs & has_hyp == 0 {
                        continue;
                    }
                    split_models += 1;
                    let lens_holds = obs & signal & has_hyp != 0;
                    if !lens_holds {
                        split_countermodels += 1;
                    }
                    if obs.count_ones() <= 1 {
                        functional_split_models += 1;
                        assert!(
                            lens_holds,
                            "one observation must satisfy both existential requirements"
                        );
                    }
                }
            }
        }
    }
    assert!(split_models > split_countermodels && split_countermodels > 0);
    assert!(functional_split_models > 0);

    let obs = [0b0110_u8, 0, 0b1000, 0];
    let supports = [0_u8, 0, 0b1000, 0b1000];
    let investigates = [0b1000_u8, 0, 0b1000, 0];
    let signal = 0b1010_u8;
    let hyp = 0b1000_u8;
    let x = 0b1000_u8;
    let y = x;
    let alpha = 0b0100_u8;
    let beta = alpha;
    let split = 0b0001_u8;
    let exists = |relation: &[u8; 4], extension: u8| {
        relation
            .iter()
            .enumerate()
            .fold(0_u8, |mask, (node, targets)| {
                if targets & extension != 0 {
                    mask | (1 << node)
                } else {
                    mask
                }
            })
    };
    let subset_of = |left: u8, right: u8| left & !right == 0;
    assert!(subset_of(alpha, exists(&obs, x)));
    assert!(subset_of(beta, exists(&obs, y)));
    for intermediate in [x, y] {
        assert!(subset_of(intermediate, signal));
        assert!(subset_of(intermediate, exists(&supports, hyp)));
    }
    assert!(subset_of(split, exists(&obs, signal)));
    assert!(subset_of(split, exists(&obs, exists(&supports, hyp))));
    for (from, targets) in obs.iter().enumerate() {
        let composition = (0..4)
            .filter(|middle| targets & (1 << middle) != 0)
            .fold(0, |edges, middle| edges | supports[middle]);
        assert!(subset_of(composition, investigates[from]));
    }
    let shared_witness = exists(&obs, signal & exists(&supports, hyp));
    assert!(subset_of(alpha | beta, shared_witness));
    assert!(!subset_of(split, shared_witness));
}

#[test]
fn shared_witness_expression_is_mined_and_its_connections_have_exact_replayable_support() {
    let f = lens();
    let report = discover_expressions(&f.ontology, ExpressionDiscoveryOptions::default()).unwrap();
    assert!(report.base_checked);
    assert_eq!(report.base_consistency, Consistency::Consistent);
    assert!(report.matches_source(&f.ontology));
    let candidate = report
        .expressions
        .iter()
        .find(|candidate| normalized(&candidate.expression) == normalized(&f.expression()))
        .expect("the shared-witness expression must be harvested from source consequences");
    assert_eq!(candidate.cost, 7);
    assert_eq!(candidate.modal_depth, 2);
    for candidate in &report.expressions {
        assert!(candidate.cost <= 12 && candidate.modal_depth <= 2);
        f.assert_original_vocabulary(&candidate.expression);
    }
    for (consequence, required) in [
        (f.subsumption(0), vec![f.ids[0], f.ids[2], f.ids[4]]),
        (f.subsumption(1), vec![f.ids[1], f.ids[3], f.ids[5]]),
        (f.instance(0), vec![f.ids[0], f.ids[2], f.ids[4], f.ids[9]]),
        (f.instance(1), vec![f.ids[1], f.ids[3], f.ids[5], f.ids[10]]),
        (f.chain(), vec![f.ids[6]]),
    ] {
        check_certificate(&f.ontology, find(&report, &consequence), &required);
    }
    for negative in [f.subsumption(6), f.instance(2)] {
        assert!(!query(&negative).evaluate(&f.ontology).unwrap());
        assert!(
            report
                .closures
                .iter()
                .all(|entry| !same_consequence(&entry.consequence, &negative))
        );
    }
    for entry in &report.closures {
        assert!(!entry.support.is_empty());
        assert!(
            entry
                .support
                .iter()
                .all(|id| f.ontology.axiom(*id).is_some())
        );
        match &entry.consequence {
            ExpressionConsequence::Subsumption { sub, sup } => {
                assert_ne!(normalized(sub), normalized(sup));
                f.assert_original_vocabulary(sub);
                f.assert_original_vocabulary(sup);
            }
            ExpressionConsequence::Instance { individual, class } => {
                assert!(f.individuals.contains(individual));
                f.assert_original_vocabulary(class);
            }
        }
    }
}

#[test]
fn functional_observation_correlates_the_two_split_witnesses_with_its_own_support() {
    let mut f = lens();
    let functionality = f
        .ontology
        .add_axiom(Axiom::FunctionalObjectProperty(f.roles[0]));
    let report = discover_expressions(&f.ontology, ExpressionDiscoveryOptions::default()).unwrap();
    assert_eq!(report.base_consistency, Consistency::Consistent);
    check_certificate(
        &f.ontology,
        find(&report, &f.subsumption(6)),
        &[f.ids[7], f.ids[8], functionality],
    );
    check_certificate(
        &f.ontology,
        find(&report, &f.instance(2)),
        &[f.ids[7], f.ids[8], f.ids[11], functionality],
    );
}

#[test]
fn expression_certificates_lift_eliminated_definition_origins_and_replay_cleanly() {
    let mut ontology = Ontology::new();
    let [a, b, c, d] = ["A", "B", "C", "D"].map(|n| ontology.interner_mut().intern_concept(n));
    let r = Role::Atomic(ontology.interner_mut().intern_role("r"));
    let ind = ontology.interner_mut().intern_individual("i");
    // Acyclic definitions eliminated by DefinitionPreparation::Adaptive:
    // A ≡ B, B ≡ ∃r.C, C ⊑ D, and A(i) -> implies (∃r.D)(i) and A ⊑ ∃r.D.
    let def_a = ontology.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(a),
        Concept::Named(b),
    ]));
    let def_b = ontology.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(b),
        Concept::exists(r, Concept::Named(c)),
    ]));
    let sub_cd = ontology.add_axiom(Axiom::SubClassOf(Concept::Named(c), Concept::Named(d)));
    let fact_ai = ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(a), ind));

    let report = discover_expressions(&ontology, ExpressionDiscoveryOptions::default()).unwrap();
    assert!(report.complete(), "{report:?}");
    let target_expr = Concept::exists(r, Concept::Named(d));
    let sub_query = ExpressionConsequence::Subsumption {
        sub: Concept::Named(a),
        sup: target_expr.clone(),
    };
    let inst_query = ExpressionConsequence::Instance {
        individual: ind,
        class: target_expr,
    };
    check_certificate(
        &ontology,
        find(&report, &sub_query),
        &[def_a, def_b, sub_cd],
    );
    check_certificate(
        &ontology,
        find(&report, &inst_query),
        &[def_a, def_b, sub_cd, fact_ai],
    );
}

#[test]
fn private_normalization_symbols_never_leak_into_expression_harvesting_or_queries() {
    let mut ontology = Ontology::new();
    let pub_a = ontology.interner_mut().intern_concept("urn:A");
    let pub_b = ontology.interner_mut().intern_concept("urn:B");
    let priv_c = ontology
        .interner_mut()
        .intern_private_concept("urn:private:C");
    let pub_r = Role::Atomic(ontology.interner_mut().intern_role("urn:r"));
    let priv_s = Role::Atomic(ontology.interner_mut().intern_anonymous_role());
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(pub_a),
        Concept::exists(pub_r, Concept::Named(pub_b)),
    ));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(pub_a),
        Concept::Named(priv_c),
    ));
    ontology.add_axiom(Axiom::SubClassOf(
        Concept::Named(pub_a),
        Concept::exists(priv_s, Concept::Named(pub_b)),
    ));
    let report = discover_expressions(&ontology, ExpressionDiscoveryOptions::default()).unwrap();
    assert_eq!(report.base_consistency, Consistency::Consistent);
    for candidate in &report.expressions {
        let debug = format!("{:?}", candidate.expression);
        assert!(!debug.contains(&format!("{priv_c:?}")), "{debug}");
        assert!(!debug.contains(&format!("{priv_s:?}")), "{debug}");
    }
    for closure in &report.closures {
        let debug = format!("{:?}", closure.consequence);
        assert!(!debug.contains(&format!("{priv_c:?}")), "{debug}");
        assert!(!debug.contains(&format!("{priv_s:?}")), "{debug}");
    }
}

#[test]
fn expression_discovery_observes_cooperative_cancellation_and_retries_cleanly() {
    let f = lens();
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    let err = discover_expressions_with_cancel(
        &f.ontology,
        ExpressionDiscoveryOptions::default(),
        Some(&cancelled),
    )
    .unwrap_err();
    assert!(matches!(err, ReasonerError::Cancelled));

    let fresh = CancellationToken::new();
    let session = ReasonerSession::from_ontology(f.ontology.clone()).unwrap();
    let report = session
        .discover_expressions_with_cancel(ExpressionDiscoveryOptions::default(), Some(&fresh))
        .unwrap();
    assert_eq!(report.base_consistency, Consistency::Consistent);
    let cert = find(&report, &f.subsumption(0));
    assert!(matches!(
        cert.verify_against_with_cancel(&f.ontology, Some(&cancelled)),
        Err(ReasonerError::Cancelled)
    ));
    assert_eq!(
        cert.verify_against_with_cancel(&f.ontology, Some(&fresh))
            .unwrap(),
        SupportVerification::Verified
    );
}

#[test]
fn expression_certificates_reject_tampering_and_stale_snapshots_then_recompute() {
    let f = lens();
    let report = discover_expressions(&f.ontology, ExpressionDiscoveryOptions::default()).unwrap();
    let entry = find(&report, &f.subsumption(0));
    let mut tampered = entry.clone();
    tampered.support.remove(&f.ids[4]);
    assert_ne!(
        tampered.verify_against(&f.ontology).unwrap(),
        SupportVerification::Verified
    );
    tampered = entry.clone();
    tampered
        .support
        .insert(AxiomId::from_raw(f.ontology.len() as u32));
    assert_eq!(
        tampered.verify_against(&f.ontology).unwrap(),
        SupportVerification::InvalidSupport
    );
    tampered = entry.clone();
    tampered.consequence = f.subsumption(6);
    assert_ne!(
        tampered.verify_against(&f.ontology).unwrap(),
        SupportVerification::Verified
    );

    let mut removed_ids: BTreeSet<_> = f.ontology.axioms().map(|(id, _)| id).collect();
    removed_ids.remove(&f.ids[4]);
    let removed = subset(&f.ontology, &removed_ids);
    let mut renamed = f.ontology.clone();
    renamed
        .interner_mut()
        .intern_concept("urn:unrelated-new-name");
    let mut reordered = Ontology::with_interner(f.ontology.interner().clone());
    reordered.extend_axioms(
        f.ontology
            .axioms()
            .map(|(_, axiom)| axiom.clone())
            .collect::<Vec<_>>()
            .into_iter()
            .rev(),
    );
    for changed in [&removed, &renamed, &reordered] {
        assert!(!report.matches_source(changed));
        assert_eq!(
            entry.verify_against(changed).unwrap(),
            SupportVerification::SnapshotMismatch
        );
    }
    let recomputed = discover_expressions(&removed, ExpressionDiscoveryOptions::default()).unwrap();
    assert!(
        recomputed
            .closures
            .iter()
            .all(|new| !same_consequence(&new.consequence, &f.subsumption(0)))
    );
    assert!(!query(&f.subsumption(0)).evaluate(&removed).unwrap());
    let restored =
        discover_expressions(&f.ontology, ExpressionDiscoveryOptions::default()).unwrap();
    check_certificate(
        &f.ontology,
        find(&restored, &f.subsumption(0)),
        &[f.ids[0], f.ids[2], f.ids[4]],
    );
}

#[test]
fn a_selected_disjunct_never_certifies_its_private_existential_consequence() {
    let mut ontology = Ontology::new();
    let [a, b, c, d, e] =
        ["A", "B", "C", "D", "E"].map(|n| ontology.interner_mut().intern_concept(n));
    let r = Role::Atomic(ontology.interner_mut().intern_role("r"));
    let individual = ontology.interner_mut().intern_individual("a");
    ontology.extend_axioms([
        Axiom::SubClassOf(
            Concept::Named(a),
            Concept::or([Concept::Named(b), Concept::Named(c)]),
        ),
        Axiom::SubClassOf(Concept::Named(b), Concept::exists(r, Concept::Named(d))),
        Axiom::SubClassOf(Concept::Named(c), Concept::exists(r, Concept::Named(e))),
        Axiom::ClassAssertion(Concept::Named(a), individual),
    ]);
    let report = discover_expressions(&ontology, ExpressionDiscoveryOptions::default()).unwrap();
    assert_eq!(report.base_consistency, Consistency::Consistent);
    for filler in [d, e] {
        let expression = Concept::exists(r, Concept::Named(filler));
        for negative in [
            ExpressionConsequence::Subsumption {
                sub: Concept::Named(a),
                sup: expression.clone(),
            },
            ExpressionConsequence::Instance {
                individual,
                class: expression,
            },
        ] {
            assert!(!query(&negative).evaluate(&ontology).unwrap());
            assert!(
                report
                    .closures
                    .iter()
                    .all(|entry| !same_consequence(&entry.consequence, &negative))
            );
        }
    }
}

#[test]
fn inconsistent_and_unknown_sources_do_not_produce_expression_discoveries() {
    let mut inconsistent = Ontology::new();
    let a = inconsistent.interner_mut().intern_individual("a");
    inconsistent.add_axiom(Axiom::ClassAssertion(Concept::Bottom, a));
    let report =
        discover_expressions(&inconsistent, ExpressionDiscoveryOptions::default()).unwrap();
    assert!(report.base_checked);
    assert_eq!(report.base_consistency, Consistency::Inconsistent);
    assert!(report.closures.is_empty());

    let mut unknown = Ontology::new();
    let a = unknown.interner_mut().intern_individual("a");
    let p = unknown.interner_mut().intern_data_property("p");
    unknown.add_axiom(Axiom::ClassAssertion(
        Concept::DataSomeValuesFrom(
            p,
            DataRange::Datatype(Datatype::Custom("urn:unsupported".into())),
        ),
        a,
    ));
    let report = discover_expressions(&unknown, ExpressionDiscoveryOptions::default()).unwrap();
    assert!(report.base_checked);
    assert_eq!(report.base_consistency, Consistency::Unknown);
    assert!(report.closures.is_empty());
    assert!(!report.complete());
}

#[test]
fn empty_antecedents_do_not_become_new_expression_connections() {
    let mut ontology = Ontology::new();
    let [empty, b, c] = ["Empty", "B", "C"].map(|n| ontology.interner_mut().intern_concept(n));
    let r = Role::Atomic(ontology.interner_mut().intern_role("r"));
    ontology.extend_axioms([
        Axiom::SubClassOf(Concept::Named(empty), Concept::Bottom),
        Axiom::SubClassOf(Concept::Named(empty), Concept::Named(b)),
        Axiom::SubClassOf(Concept::Named(b), Concept::exists(r, Concept::Named(c))),
    ]);
    let report = discover_expressions(&ontology, ExpressionDiscoveryOptions::default()).unwrap();
    assert_eq!(report.base_consistency, Consistency::Consistent);
    assert!(report.unsatisfiable_antecedents > 0);
    assert!(report.closures.iter().all(|entry| !matches!(
        &entry.consequence, ExpressionConsequence::Subsumption { sub, .. } if sub == &Concept::Named(empty)
    )));
}

#[test]
fn zero_budgets_leave_explicitly_incomplete_reports_without_unchecked_certificates() {
    let f = lens();
    for options in [
        ExpressionDiscoveryOptions {
            max_reasoner_calls: 0,
            ..Default::default()
        },
        ExpressionDiscoveryOptions {
            max_candidates: 0,
            ..Default::default()
        },
        ExpressionDiscoveryOptions {
            max_results: 0,
            ..Default::default()
        },
        ExpressionDiscoveryOptions {
            max_retained_proof_nodes: 0,
            ..Default::default()
        },
        ExpressionDiscoveryOptions {
            max_expressions: 0,
            ..Default::default()
        },
    ] {
        let report = discover_expressions(&f.ontology, options).unwrap();
        assert!(report.closures.is_empty());
        assert!(
            !report.complete(),
            "a zero budget cannot certify procedure completion: {report:?}"
        );
        assert!(report.budget.reasoner_calls <= options.max_reasoner_calls);
        assert!(report.budget.retained_proof_nodes <= options.max_retained_proof_nodes);
        if options.max_reasoner_calls == 0 {
            assert!(!report.base_checked);
        }
    }
}
