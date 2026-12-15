//! Integration tests for long incremental ABox edit histories, atomic
//! cancellation rollback, tombstone/overlay bounding, and canonical
//! explanation / minimal-justification stability across permutations,
//! edit/retract cycles, and concurrent callers.

use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, Concept, IndividualName, Ontology, Role};
use sroiq_tableau::precondition::AboxDelta;
use sroiq_tableau::{
    CancellationToken, Consistency, EntailmentQuery, ReasonerError, ReasonerSession,
    canonical_justification_set, find_all_minimal_justifications, find_one_minimal_justification,
    render_canonical_justification,
};
use std::collections::BTreeSet;
use std::sync::Arc;

fn realization_iri_pairs(session: &ReasonerSession) -> BTreeSet<(String, String)> {
    let r = session.realize().unwrap();
    let interner = session.compiled().source_ontology.interner();
    r.assertions
        .iter()
        .map(|&(c, i)| {
            (
                interner.resolve_concept(c).unwrap().to_owned(),
                interner.resolve_individual(i).unwrap().to_owned(),
            )
        })
        .collect()
}

fn baseline_iri_pairs(session: &ReasonerSession) -> BTreeSet<(String, String)> {
    let r = session
        .incremental_baseline()
        .expect("baseline initialized");
    let interner = session.compiled().source_ontology.interner();
    r.assertions
        .iter()
        .map(|&(c, i)| {
            (
                interner.resolve_concept(c).unwrap().to_owned(),
                interner.resolve_individual(i).unwrap().to_owned(),
            )
        })
        .collect()
}

fn apply_edit_to_oracle_vec(live: &mut Vec<Axiom>, delta: &AboxDelta) {
    let mut adds = delta.adds.clone();
    let mut removes = delta.removes.clone();
    // Cancel matching pairs inside `delta` first, matching `apply_abox_delta`.
    let mut i = 0;
    while i < removes.len() {
        if let Some(pos) = adds.iter().position(|a| a == &removes[i]) {
            adds.remove(pos);
            removes.remove(i);
        } else {
            i += 1;
        }
    }
    for rem in removes {
        if let Some(pos) = live.iter().rposition(|a| a == &rem) {
            live.remove(pos);
        }
    }
    live.extend(adds);
}

#[test]
fn absent_and_repeated_removals_never_poison_future_additions_or_grow_overlay() {
    for expressive in [false, true] {
        let mut base = Ontology::new();
        let sensor = base.interner_mut().intern_concept("urn:hist:Sensor");
        let active = base.interner_mut().intern_concept("urn:hist:ActiveSensor");
        let backup = base.interner_mut().intern_concept("urn:hist:BackupSensor");
        let s0 = base.interner_mut().intern_individual("urn:hist:s0");
        let s1 = base.interner_mut().intern_individual("urn:hist:s1");

        base.add_axiom(Axiom::SubClassOf(
            Concept::named(active),
            Concept::named(sensor),
        ));
        if expressive {
            base.add_axiom(Axiom::SubClassOf(
                Concept::named(backup),
                Concept::or([Concept::named(sensor), Concept::named(active)]),
            ));
        } else {
            base.add_axiom(Axiom::SubClassOf(
                Concept::named(backup),
                Concept::named(sensor),
            ));
        }
        let base_assertion = Axiom::ClassAssertion(Concept::named(active), s0);
        base.add_axiom(base_assertion.clone());
        let base_len = base.len();

        let mut session = ReasonerSession::from_ontology(base).unwrap();
        session.apply_abox_delta(&AboxDelta::empty()).unwrap();

        // 1. Remove an unasserted fact `ActiveSensor(s1)` 40 times, then add it once.
        let unasserted = Axiom::ClassAssertion(Concept::named(active), s1);
        for _ in 0..40 {
            let d = session
                .apply_abox_delta(&AboxDelta {
                    adds: vec![],
                    removes: vec![unasserted.clone()],
                })
                .unwrap();
            assert!(d.added.is_empty() && d.removed.is_empty());
        }
        assert_eq!(session.current_ontology().len(), base_len);

        let added_s1 = session
            .apply_abox_delta(&AboxDelta {
                adds: vec![unasserted.clone()],
                removes: vec![],
            })
            .unwrap();
        assert!(
            added_s1.added.contains(&(active, s1)),
            "spurious prior removals must not swallow a subsequent addition: {added_s1:?}"
        );
        // Retract `s1` so we return to `base`.
        session
            .apply_abox_delta(&AboxDelta {
                adds: vec![],
                removes: vec![unasserted],
            })
            .unwrap();

        // 2. Toggle removal (including duplicate removals) + re-assertion of
        //    the base assertion `ActiveSensor(s0)` 60 times; live ontology size
        //    must return to exact `base_len` with zero accumulated tombstones.
        for _ in 0..60 {
            let rem1 = session
                .apply_abox_delta(&AboxDelta {
                    adds: vec![],
                    removes: vec![base_assertion.clone(), base_assertion.clone()],
                })
                .unwrap();
            assert!(rem1.removed.contains(&(active, s0)));
            assert_eq!(session.current_ontology().len(), base_len - 1);

            let readd = session
                .apply_abox_delta(&AboxDelta {
                    adds: vec![base_assertion.clone()],
                    removes: vec![],
                })
                .unwrap();
            assert!(readd.added.contains(&(active, s0)));
            assert_eq!(session.current_ontology().len(), base_len);
        }
    }
}

#[test]
fn five_hundred_step_edit_history_with_cancellations_matches_from_scratch_oracle() {
    for expressive in [false, true] {
        let mut base = Ontology::new();
        let device = base.interner_mut().intern_concept("urn:stream:Device");
        let gateway = base.interner_mut().intern_concept("urn:stream:Gateway");
        let monitored = base.interner_mut().intern_concept("urn:stream:Monitored");
        let critical = base.interner_mut().intern_concept("urn:stream:Critical");
        let fallback = base.interner_mut().intern_concept("urn:stream:Fallback");
        let connected = Role::Atomic(base.interner_mut().intern_role("urn:stream:connectedTo"));

        base.add_axiom(Axiom::SubClassOf(
            Concept::named(gateway),
            Concept::named(device),
        ));
        base.add_axiom(Axiom::ObjectPropertyDomain(
            connected,
            Concept::named(monitored),
        ));
        base.add_axiom(Axiom::ObjectPropertyRange(
            connected,
            Concept::named(gateway),
        ));
        base.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(device), Concept::named(monitored)]),
            Concept::named(critical),
        ));
        if expressive {
            base.add_axiom(Axiom::SubClassOf(
                Concept::named(fallback),
                Concept::or([Concept::named(device), Concept::named(gateway)]),
            ));
        } else {
            base.add_axiom(Axiom::SubClassOf(
                Concept::named(fallback),
                Concept::named(device),
            ));
        }

        let individuals: Vec<IndividualName> = (0..12)
            .map(|idx| {
                base.interner_mut()
                    .intern_individual(&format!("urn:stream:node{idx}"))
            })
            .collect();
        // Seed two base assertions that later steps will retract and re-add.
        base.add_axiom(Axiom::ClassAssertion(
            Concept::named(device),
            individuals[0],
        ));
        base.add_axiom(Axiom::ObjectPropertyAssertion(
            connected,
            individuals[0],
            individuals[1],
        ));

        let interner_snapshot = base.interner().clone();
        let mut oracle_axioms: Vec<Axiom> = base.axioms_slice().to_vec();
        let mut session = ReasonerSession::from_ontology(base.clone()).unwrap();
        session.apply_abox_delta(&AboxDelta::empty()).unwrap();

        let mut rng_state: u64 = if expressive {
            0x9E37_79B9_7F4A_7C15
        } else {
            0xD1B5_4A32_D192_ED03
        };
        let mut next_u64 = || {
            rng_state ^= rng_state << 13;
            rng_state ^= rng_state >> 7;
            rng_state ^= rng_state << 17;
            rng_state
        };

        const STEPS: usize = 500;
        for step in 0..STEPS {
            let pick = next_u64();
            let a = individuals[(pick as usize) % individuals.len()];
            let b = individuals[((pick >> 8) as usize) % individuals.len()];
            let cls = match (pick >> 16) % 4 {
                0 => device,
                1 => gateway,
                2 => monitored,
                _ => fallback,
            };
            let candidate = if (pick >> 24) & 1 == 0 {
                Axiom::ClassAssertion(Concept::named(cls), a)
            } else {
                Axiom::ObjectPropertyAssertion(connected, a, b)
            };

            let delta = match step % 5 {
                0 | 1 => AboxDelta {
                    adds: vec![candidate],
                    removes: vec![],
                },
                2 => AboxDelta {
                    adds: vec![],
                    removes: vec![candidate],
                },
                3 => {
                    // Remove an existing ABox assertion (if any) and add a new one.
                    let existing_abox = oracle_axioms
                        .iter()
                        .rfind(|ax| {
                            matches!(
                                ax,
                                Axiom::ClassAssertion(..) | Axiom::ObjectPropertyAssertion(..)
                            )
                        })
                        .cloned();
                    AboxDelta {
                        adds: vec![candidate],
                        removes: existing_abox.into_iter().collect(),
                    }
                }
                _ => {
                    // Self-cancelling pair + real edit in one batch.
                    let noop = Axiom::ClassAssertion(Concept::named(gateway), b);
                    AboxDelta {
                        adds: vec![noop.clone(), candidate],
                        removes: vec![noop],
                    }
                }
            };

            // Every 20th step, inject a pre-cancelled attempt first and verify
            // exact snapshot + baseline atomicity before applying for real.
            if step % 20 == 0 {
                let before_clone = session.clone();
                let before_pairs = baseline_iri_pairs(&session);
                let before_axioms = session.current_ontology().len();
                let tripped = CancellationToken::new();
                tripped.cancel();
                assert!(matches!(
                    session.apply_abox_delta_with_cancel(&delta, &tripped),
                    Err(ReasonerError::Cancelled)
                ));
                assert_eq!(baseline_iri_pairs(&session), before_pairs);
                assert_eq!(session.current_ontology().len(), before_axioms);
                assert_eq!(baseline_iri_pairs(&before_clone), before_pairs);
            }

            session.apply_abox_delta(&delta).unwrap();
            apply_edit_to_oracle_vec(&mut oracle_axioms, &delta);

            if (step + 1) % 50 == 0 || step + 1 == STEPS {
                let oracle_ontology =
                    base.with_replaced_parts(interner_snapshot.clone(), oracle_axioms.clone());
                let oracle_session = ReasonerSession::from_ontology(oracle_ontology).unwrap();
                assert_eq!(
                    baseline_iri_pairs(&session),
                    realization_iri_pairs(&oracle_session),
                    "mismatch at step {} (expressive={expressive})",
                    step + 1
                );
                assert_eq!(
                    realization_iri_pairs(&session),
                    realization_iri_pairs(&oracle_session),
                    "direct session realize mismatch at step {} (expressive={expressive})",
                    step + 1
                );
                assert_eq!(
                    session.current_ontology().len(),
                    oracle_axioms.len(),
                    "overlay drifted from live axiom count at step {}",
                    step + 1
                );
            }
        }
    }
}

fn build_permuted_multi_justification_ontology(order: &[usize]) -> Ontology {
    let mut o = Ontology::new();
    let trigger = o.interner_mut().intern_concept("urn:exp:Trigger");
    let hazard = o.interner_mut().intern_concept("urn:exp:Hazard");
    let med = o.interner_mut().intern_concept("urn:exp:Medication");
    let condition = o.interner_mut().intern_concept("urn:exp:Condition");
    let alert = o.interner_mut().intern_concept("urn:exp:Alert");
    let decoy = o.interner_mut().intern_concept("urn:exp:Decoy");
    let unrelated_a = o.interner_mut().intern_concept("urn:exp:UnrelatedA");
    let unrelated_b = o.interner_mut().intern_concept("urn:exp:UnrelatedB");
    let takes = Role::Atomic(o.interner_mut().intern_role("urn:exp:takes"));
    let treats_badly = Role::Atomic(o.interner_mut().intern_role("urn:exp:conflictsWith"));
    let risk_link = Role::Atomic(o.interner_mut().intern_role("urn:exp:hasRiskTarget"));

    let axioms = [
        // Path 1 (role chain + existential):
        // Trigger ⊑ ∃takes.Medication, Medication ⊑ ∃conflictsWith.Condition,
        // takes ∘ conflictsWith ⊑ hasRiskTarget, ∃hasRiskTarget.Condition ⊑ Alert, Alert ⊑ Hazard
        Axiom::SubClassOf(
            Concept::named(trigger),
            Concept::exists(takes, Concept::named(med)),
        ),
        Axiom::SubClassOf(
            Concept::named(med),
            Concept::exists(treats_badly, Concept::named(condition)),
        ),
        Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Chain(vec![takes, treats_badly]),
            risk_link,
        ),
        Axiom::SubClassOf(
            Concept::exists(risk_link, Concept::named(condition)),
            Concept::named(alert),
        ),
        Axiom::SubClassOf(Concept::named(alert), Concept::named(hazard)),
        // Path 2 (disjunction + disjointness):
        // Trigger ⊑ Hazard ⊔ Decoy, DisjointClasses(Trigger, Decoy)
        Axiom::SubClassOf(
            Concept::named(trigger),
            Concept::or([Concept::named(hazard), Concept::named(decoy)]),
        ),
        Axiom::DisjointClasses(vec![Concept::named(trigger), Concept::named(decoy)]),
        // Path 3 (overlapping case analysis sharing Alert ⊑ Hazard and Trigger ⊑ Hazard ⊔ Decoy):
        // Decoy ⊑ Alert
        Axiom::SubClassOf(Concept::named(decoy), Concept::named(alert)),
        // Irrelevant noise axiom that must never appear in any minimal justification.
        Axiom::SubClassOf(Concept::named(unrelated_a), Concept::named(unrelated_b)),
    ];

    for &idx in order {
        o.add_axiom(axioms[idx].clone());
    }
    o
}

#[test]
fn explanations_and_minimal_justifications_are_stable_across_permutations_edits_and_threads() {
    let permutations: [&[usize]; 6] = [
        &[0, 1, 2, 3, 4, 5, 6, 7, 8],
        &[8, 7, 6, 5, 4, 3, 2, 1, 0],
        &[5, 6, 0, 8, 1, 2, 3, 4, 7],
        &[2, 0, 8, 6, 4, 7, 1, 5, 3],
        &[7, 3, 1, 5, 0, 8, 6, 2, 4],
        &[4, 8, 2, 7, 6, 1, 3, 5, 0],
    ];

    let mut reference_all: Option<BTreeSet<Vec<String>>> = None;
    for perm in permutations {
        let o = build_permuted_multi_justification_ontology(perm);
        let trigger = o.interner().get_concept("urn:exp:Trigger").unwrap();
        let hazard = o.interner().get_concept("urn:exp:Hazard").unwrap();
        let unrelated_a = o.interner().get_concept("urn:exp:UnrelatedA").unwrap();
        let decoy = o.interner().get_concept("urn:exp:Decoy").unwrap();
        let query = EntailmentQuery::NamedSubsumption {
            sub: trigger,
            sup: hazard,
        };

        let raw_justs = find_all_minimal_justifications(&o, &query, 16).unwrap();
        assert_eq!(
            raw_justs.len(),
            3,
            "expected exactly 3 overlapping minimal justifications under permutation {perm:?}, got {raw_justs:?}"
        );
        for j in &raw_justs {
            for &id in j {
                assert!(
                    !matches!(
                        o.axiom(id),
                        Some(Axiom::SubClassOf(Concept::Named(lhs), _)) if *lhs == unrelated_a
                    ),
                    "irrelevant noise axiom leaked into minimal justification: {j:?}"
                );
            }
        }
        let canonical = canonical_justification_set(&o, &raw_justs);
        if let Some(expected) = &reference_all {
            assert_eq!(
                &canonical, expected,
                "permutation {perm:?} changed HSDT set"
            );
        } else {
            reference_all = Some(canonical);
        }

        // Proof source_axiom_ids must never leak synthetic query assumptions.
        let session = ReasonerSession::from_ontology(o.clone()).unwrap();
        let proof = session
            .explain_named_subsumption(trigger, hazard)
            .unwrap()
            .unwrap();
        let source_ids = proof.source_axiom_ids(&o);
        assert!(!source_ids.is_empty());
        assert!(source_ids.iter().all(|id| o.axiom(*id).is_some()));

        // Subset ontology with ONLY Path 1 has a unique minimal justification;
        // verify `render_canonical_justification` is byte-identical across permutations.
        let path1_only = o.clone();
        let keep_ids: BTreeSet<_> = path1_only
            .axioms()
            .filter_map(|(id, ax)| match ax {
                Axiom::DisjointClasses(_) => None,
                Axiom::SubClassOf(_, Concept::Or(_)) => None,
                Axiom::SubClassOf(Concept::Named(lhs), _)
                    if *lhs == decoy || *lhs == unrelated_a =>
                {
                    None
                }
                _ => Some(id),
            })
            .collect();
        let mut filtered = Ontology::with_interner(path1_only.interner().clone());
        for (id, ax) in path1_only.axioms() {
            if keep_ids.contains(&id) {
                filtered.add_axiom(ax.clone());
            }
        }
        let single = find_one_minimal_justification(&filtered, &query)
            .unwrap()
            .unwrap();
        let rendered = render_canonical_justification(&filtered, &single);
        assert_eq!(
            rendered.lines().count(),
            5,
            "unique 5-axiom chain justification expected: {rendered}"
        );
    }

    let expected_set = reference_all.unwrap();

    // Verify session-level explanations across incremental ABox edit + retract
    // cycles and concurrent reader threads.
    let mut base = build_permuted_multi_justification_ontology(&[0, 1, 2, 3, 4, 5, 6, 7, 8]);
    let trigger = base.interner().get_concept("urn:exp:Trigger").unwrap();
    let hazard = base.interner().get_concept("urn:exp:Hazard").unwrap();
    let patient = base.interner_mut().intern_individual("urn:exp:patient1");
    let mut session = ReasonerSession::from_ontology(base).unwrap();

    let inst_query = EntailmentQuery::Instance {
        individual: patient,
        concept: Concept::named(hazard),
    };
    assert!(
        session
            .find_one_minimal_justification(&inst_query)
            .unwrap()
            .is_none()
    );

    // Edit 1: assert `Trigger(patient1)` -> now 3 minimal justifications of `Hazard(patient1)`
    // (Paths 1, 2, and 3, each combined with `Trigger(patient1)`).
    let assert_trigger = Axiom::ClassAssertion(Concept::named(trigger), patient);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![assert_trigger.clone()],
            removes: vec![],
        })
        .unwrap();

    // Concurrent callers querying explanations & HSDT justifications on clones of `session`.
    let shared = Arc::new(session.clone());
    let mut workers = Vec::new();
    for _ in 0..4 {
        let s = Arc::clone(&shared);
        let q = inst_query.clone();
        workers.push(std::thread::spawn(move || {
            let live = s.current_ontology();
            let justs = s.find_all_minimal_justifications(&q, 16).unwrap();
            let proof = s
                .explain_instance(patient, &Concept::named(hazard))
                .unwrap()
                .unwrap();
            assert!(
                proof
                    .source_axiom_ids(&live)
                    .iter()
                    .all(|id| live.axiom(*id).is_some())
            );
            canonical_justification_set(&live, &justs)
        }));
    }
    let first_thread_set = workers.pop().unwrap().join().unwrap();
    assert_eq!(first_thread_set.len(), 3);
    for w in workers {
        assert_eq!(w.join().unwrap(), first_thread_set);
    }

    // Edit 2: also assert direct `Hazard(patient1)` -> adds a 4th singleton justification!
    let assert_direct = Axiom::ClassAssertion(Concept::named(hazard), patient);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![assert_direct.clone()],
            removes: vec![],
        })
        .unwrap();
    let four_justs = session
        .find_all_minimal_justifications(&inst_query, 16)
        .unwrap();
    assert_eq!(four_justs.len(), 4);

    // Edit 3: retract `Hazard(patient1)` -> must return to the exact 3-justification set!
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![assert_direct],
        })
        .unwrap();
    let restored_justs = session
        .find_all_minimal_justifications(&inst_query, 16)
        .unwrap();
    assert_eq!(
        canonical_justification_set(&session.current_ontology(), &restored_justs),
        first_thread_set
    );

    // Edit 4: retract `Trigger(patient1)` -> `Hazard(patient1)` is no longer entailed,
    // while TBox justifications for `Trigger ⊑ Hazard` remain identical to `expected_set`.
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![assert_trigger],
        })
        .unwrap();
    assert!(
        session
            .find_one_minimal_justification(&inst_query)
            .unwrap()
            .is_none()
    );
    let tbox_justs = session
        .find_all_minimal_justifications(
            &EntailmentQuery::NamedSubsumption {
                sub: trigger,
                sup: hazard,
            },
            16,
        )
        .unwrap();
    assert_eq!(
        canonical_justification_set(&session.current_ontology(), &tbox_justs),
        expected_set
    );

    // Uncertainty preservation: an ontology with an unsupported custom datatype
    // must return `Err(IncompleteReasoning)` from explanation & justification APIs,
    // never `Ok(None)`.
    let mut uncertain = Ontology::new();
    let dp = uncertain.interner_mut().intern_data_property("urn:exp:dp");
    let ind = uncertain.interner_mut().intern_individual("urn:exp:u");
    let cls = uncertain.interner_mut().intern_concept("urn:exp:C");
    uncertain.add_axiom(Axiom::DataPropertyAssertion(
        dp,
        ind,
        Literal::typed("42", Datatype::Integer),
    ));
    uncertain.add_axiom(Axiom::ClassAssertion(
        Concept::DataAllValuesFrom(
            dp,
            DataRange::Datatype(Datatype::Custom("urn:vendor:unknownType".into())),
        ),
        ind,
    ));
    let uncertain_session = ReasonerSession::from_ontology(uncertain).unwrap();
    assert_eq!(uncertain_session.check_consistency(), Consistency::Unknown);
    assert!(matches!(
        uncertain_session.explain_inconsistency(),
        Err(ReasonerError::IncompleteReasoning)
    ));
    assert!(matches!(
        uncertain_session.find_one_minimal_justification(&EntailmentQuery::Instance {
            individual: ind,
            concept: Concept::named(cls),
        }),
        Err(ReasonerError::IncompleteReasoning)
    ));
}
