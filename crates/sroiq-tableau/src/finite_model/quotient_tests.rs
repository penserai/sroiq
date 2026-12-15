use super::*;
use crate::CancellationToken;
use crate::finite_model::{CandidateLimits, ModelQuery};
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use std::time::Duration;

fn limits() -> CandidateLimits {
    CandidateLimits {
        objects: 8,
        time: Duration::from_secs(10),
        ..CandidateLimits::default()
    }
}

#[test]
fn declaration_heavy_aliases_produce_a_checked_small_model() {
    let mut source = Ontology::new();
    let class = source.interner_mut().intern_concept("urn:AliasClass");
    let names: Vec<_> = (0..2_048)
        .map(|index| {
            source
                .interner_mut()
                .intern_individual(&format!("urn:alias:{index}"))
        })
        .collect();
    source.extend_axioms([
        Axiom::SameIndividual(names.clone()),
        Axiom::ClassAssertion(Concept::Named(class), names[0]),
    ]);
    let source = Arc::new(source);
    let limits = limits();
    let budget = Budget::new(&limits, None);
    let model = quotient_model_with_budget(&source, &budget).unwrap();
    let interpretation = model.interpretation();
    assert_eq!(interpretation.objects, 1);
    assert_eq!(interpretation.individuals, vec![0; 2_048]);
    assert!(interpretation.classes[class.as_u32() as usize][0]);
    assert!(
        model
            .witness_with_budget(
                &source,
                ModelQuery::NotInstance(names[2_047], &Concept::Bottom),
                &budget,
            )
            .unwrap()
            .is_some()
    );
}

#[test]
fn declaration_heavy_quotients_condition_every_query_shape() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("urn:A");
    let b = source.interner_mut().intern_concept("urn:B");
    let c = source.interner_mut().intern_concept("urn:C");
    let names: Vec<_> = (0..1_024)
        .map(|index| {
            source
                .interner_mut()
                .intern_individual(&format!("urn:query-alias:{index}"))
        })
        .collect();
    source.extend_axioms([
        Axiom::SameIndividual(names.clone()),
        Axiom::ClassAssertion(Concept::Named(a), names[0]),
        Axiom::SubClassOf(
            Concept::Named(a),
            Concept::or([Concept::Named(b), Concept::Named(c)]),
        ),
    ]);
    assert!(quotient_source_admissible(&source));
    let source = Arc::new(source);
    let limits = limits();
    let a = Concept::Named(a);
    let b = Concept::Named(b);
    let queries = [
        ModelQuery::Satisfiable(&a),
        ModelQuery::NotSubsumed(&a, &b),
        ModelQuery::NotInstance(names[1_023], &b),
    ];
    for query in queries {
        let budget = Budget::new(&limits, None);
        let witness = quotient_witness_with_budget(&source, query, &budget).unwrap();
        assert!(Arc::ptr_eq(witness.model().source(), &source));
        assert!(
            witness
                .model()
                .witness_with_budget(&source, query, &budget)
                .unwrap()
                .is_some()
        );
    }
    assert!(matches!(
        quotient_witness_with_budget(
            &source,
            ModelQuery::NotInstance(names[1_023], &a),
            &Budget::new(&limits, None),
        ),
        Err(CandidateMiss::BoundedUnsat)
    ));
}

#[test]
fn automatic_quotient_admission_is_narrow_and_signature_bounded() {
    let mut source = Ontology::new();
    for index in 0..257 {
        source
            .interner_mut()
            .intern_individual(&format!("urn:admitted:{index}"));
    }
    assert!(quotient_source_admissible(&source));

    let mut boundary = Ontology::new();
    for index in 0..256 {
        boundary
            .interner_mut()
            .intern_individual(&format!("urn:boundary:{index}"));
    }
    assert!(!quotient_source_admissible(&boundary));

    source
        .interner_mut()
        .intern_data_property("urn:unsupported-for-automatic-dispatch");
    assert!(!quotient_source_admissible(&source));
}

#[test]
fn direct_named_semantics_merge_and_separate_quotient_components() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_concept("urn:A");
    let b = source.interner_mut().intern_concept("urn:B");
    let c = source.interner_mut().intern_concept("urn:C");
    let names: Vec<_> = (0..512)
        .map(|index| {
            source
                .interner_mut()
                .intern_individual(&format!("urn:semantic:{index}"))
        })
        .collect();
    source.extend_axioms([
        Axiom::ClassAssertion(Concept::Named(a), names[0]),
        Axiom::ClassAssertion(Concept::not(Concept::Named(a)), names[1]),
        Axiom::DisjointClasses(vec![Concept::Named(b), Concept::Named(c)]),
        Axiom::ClassAssertion(Concept::Named(b), names[2]),
        Axiom::ClassAssertion(Concept::Named(c), names[3]),
        Axiom::ClassAssertion(Concept::Nominal(names[5]), names[4]),
        Axiom::ClassAssertion(Concept::not(Concept::Nominal(names[7])), names[6]),
    ]);
    assert!(quotient_source_admissible(&source));
    let source = Arc::new(source);
    let limit = limits();
    let model = quotient_model_with_budget(&source, &Budget::new(&limit, None)).unwrap();
    let individuals = &model.interpretation().individuals;
    assert_ne!(individuals[0], individuals[1]);
    assert_ne!(individuals[2], individuals[3]);
    assert_eq!(individuals[4], individuals[5]);
    assert_ne!(individuals[6], individuals[7]);
}

#[test]
fn semantic_conflict_inside_an_equality_component_is_a_bounded_miss() {
    let mut source = Ontology::new();
    let class = source.interner_mut().intern_concept("urn:Clash");
    let left = source.interner_mut().intern_individual("urn:clash:left");
    let right = source.interner_mut().intern_individual("urn:clash:right");
    source.extend_axioms([
        Axiom::SameIndividual(vec![left, right]),
        Axiom::ClassAssertion(Concept::Named(class), left),
        Axiom::ClassAssertion(Concept::not(Concept::Named(class)), right),
    ]);
    assert!(matches!(
        proposed_mapping(&source, &Budget::new(&limits(), None)),
        Err(CandidateMiss::BoundedUnsat)
    ));
}

#[test]
fn hidden_domain_distinction_uses_a_query_ranked_alternate_partition() {
    let mut source = Ontology::new();
    let class = source.interner_mut().intern_concept("urn:DomainClass");
    let role = Role::Atomic(source.interner_mut().intern_role("urn:domain-role"));
    let names: Vec<_> = (0..512)
        .map(|index| {
            source
                .interner_mut()
                .intern_individual(&format!("urn:hidden-domain:{index}"))
        })
        .collect();
    source.extend_axioms([
        Axiom::ObjectPropertyDomain(role, Concept::Named(class)),
        Axiom::ObjectPropertyAssertion(role, names[0], names[0]),
        Axiom::ClassAssertion(Concept::not(Concept::Named(class)), names[1]),
    ]);
    let limit = CandidateLimits {
        objects: 2,
        time: Duration::from_secs(10),
        ..CandidateLimits::default()
    };
    let proposal = proposed_mapping(&source, &Budget::new(&limit, None)).unwrap();
    assert_eq!(proposal.objects, 1);
    let primary = Mapping {
        individuals: proposal.individuals.clone(),
        objects: proposal.objects,
    };
    let source_ranked = alternate_mappings(
        &source,
        &proposal.components,
        &proposal.conflicts,
        &proposal.colors,
        &primary,
        limit.objects,
        None,
        &Budget::new(&limit, None),
    )
    .unwrap();
    assert!(!source_ranked.is_empty());
    let source_ranked = &source_ranked[0];
    assert_ne!(source_ranked.individuals[0], source_ranked.individuals[2]);
    assert_eq!(source_ranked.individuals[1], source_ranked.individuals[2]);

    let query_ranked = alternate_mappings(
        &source,
        &proposal.components,
        &proposal.conflicts,
        &proposal.colors,
        &primary,
        limit.objects,
        Some(names[1].as_u32() as usize),
        &Budget::new(&limit, None),
    )
    .unwrap();
    let query_ranked = &query_ranked[0];
    assert_eq!(query_ranked.individuals[0], query_ranked.individuals[2]);
    assert_ne!(query_ranked.individuals[1], query_ranked.individuals[2]);

    let source = Arc::new(source);
    let primary = PreparedCandidate::prepare_mapped_with_budget(
        Arc::clone(&source),
        &proposal.individuals,
        proposal.objects,
        0,
        &Budget::new(&limit, None),
    )
    .unwrap();
    assert!(matches!(
        primary.model_with_budget(&source, None, &Budget::new(&limit, None)),
        Err(CandidateMiss::BoundedUnsat)
    ));
    let model = quotient_model_with_budget(&source, &Budget::new(&limit, None)).unwrap();
    assert_eq!(model.object_count(), 2);
    let class = Concept::Named(class);
    let witness = quotient_witness_with_budget(
        &source,
        ModelQuery::NotInstance(names[1], &class),
        &Budget::new(&limit, None),
    )
    .unwrap();
    assert_eq!(witness.model().object_count(), 2);

    let one_object = CandidateLimits {
        objects: 1,
        ..limit
    };
    assert!(matches!(
        quotient_model_with_budget(&source, &Budget::new(&one_object, None)),
        Err(CandidateMiss::BoundedUnsat)
    ));
}

#[test]
fn cumulative_refinement_represents_three_hidden_domain_classes() {
    let mut source = Ontology::new();
    let class_a = source.interner_mut().intern_concept("urn:HiddenA");
    let class_b = source.interner_mut().intern_concept("urn:HiddenB");
    let role_a = Role::Atomic(source.interner_mut().intern_role("urn:hidden-role-a"));
    let role_b = Role::Atomic(source.interner_mut().intern_role("urn:hidden-role-b"));
    let a = source.interner_mut().intern_individual("urn:hidden:a");
    let b = source.interner_mut().intern_individual("urn:hidden:b");
    let c = source.interner_mut().intern_individual("urn:hidden:c");
    source.extend_axioms([
        Axiom::ObjectPropertyDomain(role_a, Concept::Named(class_a)),
        Axiom::ObjectPropertyAssertion(role_a, a, a),
        Axiom::ClassAssertion(Concept::not(Concept::Named(class_a)), b),
        Axiom::ClassAssertion(Concept::not(Concept::Named(class_a)), c),
        Axiom::ObjectPropertyDomain(role_b, Concept::Named(class_b)),
        Axiom::ObjectPropertyAssertion(role_b, b, b),
        Axiom::ClassAssertion(Concept::not(Concept::Named(class_b)), a),
        Axiom::ClassAssertion(Concept::not(Concept::Named(class_b)), c),
    ]);
    let source = Arc::new(source);
    let three_objects = CandidateLimits {
        objects: 3,
        time: Duration::from_secs(10),
        ..CandidateLimits::default()
    };
    let model = quotient_model_with_budget(&source, &Budget::new(&three_objects, None)).unwrap();
    assert_eq!(model.object_count(), 3);
    let individuals = &model.interpretation().individuals;
    assert_ne!(
        individuals[a.as_u32() as usize],
        individuals[b.as_u32() as usize]
    );
    assert_ne!(
        individuals[a.as_u32() as usize],
        individuals[c.as_u32() as usize]
    );
    assert_ne!(
        individuals[b.as_u32() as usize],
        individuals[c.as_u32() as usize]
    );

    let two_objects = CandidateLimits {
        objects: 2,
        ..three_objects
    };
    assert!(matches!(
        quotient_model_with_budget(&source, &Budget::new(&two_objects, None)),
        Err(CandidateMiss::BoundedUnsat)
    ));
}

#[test]
fn exact_fallback_colors_an_adversarial_bipartite_crown() {
    let mut source = Ontology::new();
    let mut left = Vec::new();
    let mut right = Vec::new();
    // Interleaving gives every equal-degree component the classic greedy-worst
    // crown order: L0,R0,L1,R1,... . The graph is nevertheless bipartite.
    for index in 0..4 {
        left.push(
            source
                .interner_mut()
                .intern_individual(&format!("urn:crown:left:{index}")),
        );
        right.push(
            source
                .interner_mut()
                .intern_individual(&format!("urn:crown:right:{index}")),
        );
    }
    for (left_index, &left_name) in left.iter().enumerate() {
        for (right_index, &right_name) in right.iter().enumerate() {
            if left_index != right_index {
                source.add_axiom(Axiom::DifferentIndividuals(vec![left_name, right_name]));
            }
        }
    }
    let limit = CandidateLimits {
        objects: 2,
        ..limits()
    };
    let proposal = proposed_mapping(&source, &Budget::new(&limit, None)).unwrap();
    assert_eq!(proposal.objects, 2);
    let left_color = proposal.individuals[left[0].as_u32() as usize];
    let right_color = proposal.individuals[right[0].as_u32() as usize];
    assert_ne!(left_color, right_color);
    for &name in &left {
        assert_eq!(proposal.individuals[name.as_u32() as usize], left_color);
    }
    for &name in &right {
        assert_eq!(proposal.individuals[name.as_u32() as usize], right_color);
    }

    let source = Arc::new(source);
    let model = quotient_model_with_budget(&source, &Budget::new(&limit, None)).unwrap();
    assert_eq!(model.object_count(), 2);
}

#[test]
fn exact_coloring_matches_an_independent_small_graph_oracle() {
    let vertices = 5usize;
    let pairs: Vec<_> = (0..vertices)
        .flat_map(|left| (left + 1..vertices).map(move |right| (left, right)))
        .collect();
    for mask in 0usize..1 << pairs.len() {
        let mut conflicts = vec![BTreeSet::new(); vertices];
        for (bit, &(left, right)) in pairs.iter().enumerate() {
            if mask & (1 << bit) != 0 {
                conflicts[left].insert(right);
                conflicts[right].insert(left);
            }
        }
        for max_objects in 1usize..=3 {
            let oracle = (0..max_objects.pow(vertices as u32)).any(|mut assignment| {
                let mut colors = [0usize; 5];
                for color in &mut colors {
                    *color = assignment % max_objects;
                    assignment /= max_objects;
                }
                pairs.iter().enumerate().all(|(bit, &(left, right))| {
                    mask & (1 << bit) == 0 || colors[left] != colors[right]
                })
            });
            let limit = CandidateLimits {
                operations: 1_000_000,
                time: Duration::from_secs(10),
                ..limits()
            };
            let mut colors = vec![usize::MAX; vertices];
            let actual = exact_coloring(
                &conflicts,
                max_objects,
                &mut colors,
                0,
                &Budget::new(&limit, None),
            )
            .unwrap();
            assert_eq!(actual, oracle, "mask={mask:#x}, colors={max_objects}");
            if actual {
                for &(left, right) in &pairs {
                    if conflicts[left].contains(&right) {
                        assert_ne!(colors[left], colors[right]);
                    }
                }
            }
        }
    }
}

#[test]
fn two_object_quotients_complete_512_1024_and_2048_name_diagnostics() {
    for names in [512usize, 1_024, 2_048] {
        let mut source = Ontology::new();
        let class = source.interner_mut().intern_concept("urn:Side");
        let individuals: Vec<_> = (0..names)
            .map(|index| {
                source
                    .interner_mut()
                    .intern_individual(&format!("urn:diagnostic:{names}:{index}"))
            })
            .collect();
        let middle = names / 2;
        source.extend_axioms([
            Axiom::SameIndividual(individuals[..middle].to_vec()),
            Axiom::SameIndividual(individuals[middle..].to_vec()),
            Axiom::DifferentIndividuals(vec![individuals[0], individuals[middle]]),
            Axiom::ClassAssertion(Concept::Named(class), individuals[0]),
            Axiom::ClassAssertion(Concept::not(Concept::Named(class)), individuals[middle]),
        ]);
        let source = Arc::new(source);
        let limits = CandidateLimits::default();
        let budget = Budget::new(&limits, None);
        let model = quotient_model_with_budget(&source, &budget).unwrap();
        assert_eq!(model.object_count(), 2, "{names} names");
        let interpretation = model.interpretation();
        assert_eq!(
            interpretation.individuals[individuals[0].as_u32() as usize],
            interpretation.individuals[individuals[middle - 1].as_u32() as usize]
        );
        assert_ne!(
            interpretation.individuals[individuals[0].as_u32() as usize],
            interpretation.individuals[individuals[middle].as_u32() as usize]
        );
    }
}

#[test]
fn disequality_and_irreflexivity_color_named_components() {
    let mut source = Ontology::new();
    let left = source.interner_mut().intern_individual("urn:left");
    let left_alias = source.interner_mut().intern_individual("urn:left-alias");
    let right = source.interner_mut().intern_individual("urn:right");
    let role = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    source.extend_axioms([
        Axiom::SameIndividual(vec![left, left_alias]),
        Axiom::DifferentIndividuals(vec![left, right]),
        Axiom::ObjectPropertyAssertion(role.invert(), right, left),
        Axiom::IrreflexiveObjectProperty(role),
    ]);
    let source = Arc::new(source);
    let limits = limits();
    let budget = Budget::new(&limits, None);
    let model = quotient_model_with_budget(&source, &budget).unwrap();
    let interpretation = model.interpretation();
    let left_object = interpretation.individuals[left.as_u32() as usize];
    let right_object = interpretation.individuals[right.as_u32() as usize];
    assert_eq!(interpretation.objects, 2);
    assert_eq!(
        left_object,
        interpretation.individuals[left_alias.as_u32() as usize]
    );
    assert_ne!(left_object, right_object);
    assert!(
        interpretation.roles[role.name().unwrap().as_u32() as usize]
            .contains(&(left_object, right_object))
    );
}

#[test]
fn bounded_fresh_carriers_complete_cardinality_after_quotienting() {
    let mut source = Ontology::new();
    let root = source.interner_mut().intern_individual("urn:root");
    let target = source.interner_mut().intern_individual("urn:target");
    let role = Role::Atomic(source.interner_mut().intern_role("urn:r"));
    source.extend_axioms([
        Axiom::DifferentIndividuals(vec![root, target]),
        Axiom::ObjectPropertyAssertion(role, root, target),
        Axiom::ClassAssertion(Concept::at_least(2, role, Concept::Top), root),
    ]);
    let source = Arc::new(source);
    let limits = limits();
    let budget = Budget::new(&limits, None);
    let model = quotient_model_with_budget(&source, &budget).unwrap();
    assert_eq!(model.object_count(), 3);
}

#[test]
fn explicit_mapping_rejects_malformed_equality_and_functional_images() {
    let mut source = Ontology::new();
    let a = source.interner_mut().intern_individual("urn:a");
    let b = source.interner_mut().intern_individual("urn:b");
    source.add_axiom(Axiom::SameIndividual(vec![a, b]));
    let source = Arc::new(source);
    assert!(matches!(
        PreparedCandidate::prepare_with_mapping(
            Arc::clone(&source),
            &[0, 2],
            2,
            0,
            &limits(),
            None,
        ),
        Err(CandidateMiss::Rejected)
    ));
    assert!(matches!(
        PreparedCandidate::prepare_with_mapping(
            Arc::clone(&source),
            &[0, 1],
            2,
            0,
            &limits(),
            None,
        ),
        Err(CandidateMiss::BoundedUnsat)
    ));
    let one_object = CandidateLimits {
        objects: 1,
        ..limits()
    };
    assert!(matches!(
        PreparedCandidate::prepare_with_mapping(
            Arc::clone(&source),
            &[0, 0],
            2,
            0,
            &one_object,
            None,
        ),
        Err(CandidateMiss::Budget)
    ));

    let mut source = Ontology::new();
    let a = source.interner_mut().intern_individual("urn:a");
    let b = source.interner_mut().intern_individual("urn:b");
    let c = source.interner_mut().intern_individual("urn:c");
    let role = Role::Atomic(source.interner_mut().intern_role("urn:functional"));
    source.extend_axioms([
        Axiom::FunctionalObjectProperty(role),
        Axiom::ObjectPropertyAssertion(role, a, b),
        Axiom::ObjectPropertyAssertion(role, a, c),
    ]);
    let source = Arc::new(source);
    assert!(matches!(
        PreparedCandidate::prepare_with_mapping(source, &[0, 1, 2], 3, 0, &limits(), None,),
        Err(CandidateMiss::BoundedUnsat)
    ));
}

#[test]
fn small_equality_and_disequality_graphs_match_an_independent_oracle() {
    let pairs = [(0usize, 1usize), (0, 2), (1, 2)];
    for same_mask in 0u8..8 {
        for different_mask in 0u8..8 {
            let mut source = Ontology::new();
            let names: Vec<_> = (0..3)
                .map(|index| {
                    source
                        .interner_mut()
                        .intern_individual(&format!("urn:i:{index}"))
                })
                .collect();
            for (bit, &(left, right)) in pairs.iter().enumerate() {
                if same_mask & (1 << bit) != 0 {
                    source.add_axiom(Axiom::SameIndividual(vec![names[left], names[right]]));
                }
                if different_mask & (1 << bit) != 0 {
                    source.add_axiom(Axiom::DifferentIndividuals(vec![names[left], names[right]]));
                }
            }
            let mut closure = [[false; 3]; 3];
            for (index, row) in closure.iter_mut().enumerate() {
                row[index] = true;
            }
            for (bit, &(left, right)) in pairs.iter().enumerate() {
                if same_mask & (1 << bit) != 0 {
                    closure[left][right] = true;
                    closure[right][left] = true;
                }
            }
            for middle in 0..3 {
                for left in 0..3 {
                    for right in 0..3 {
                        closure[left][right] |= closure[left][middle] && closure[middle][right];
                    }
                }
            }
            let inconsistent = pairs.iter().enumerate().any(|(bit, &(left, right))| {
                different_mask & (1 << bit) != 0 && closure[left][right]
            });
            let limit = CandidateLimits {
                objects: 3,
                ..limits()
            };
            let budget = Budget::new(&limit, None);
            match proposed_mapping(&source, &budget) {
                Err(CandidateMiss::BoundedUnsat) => assert!(inconsistent),
                Ok(proposal) => {
                    assert!(!inconsistent);
                    assert!(proposal.objects <= 3);
                    for (bit, &(left, right)) in pairs.iter().enumerate() {
                        if same_mask & (1 << bit) != 0 {
                            assert_eq!(proposal.individuals[left], proposal.individuals[right]);
                        }
                        if different_mask & (1 << bit) != 0 {
                            assert_ne!(proposal.individuals[left], proposal.individuals[right]);
                        }
                    }
                }
                other => panic!("unexpected proposal result: {other:?}"),
            }
        }
    }
}

#[test]
fn proposal_limits_and_cancellation_publish_nothing() {
    let mut source = Ontology::new();
    source.interner_mut().intern_individual("urn:a");
    let source = Arc::new(source);
    let cancelled = CancellationToken::new();
    cancelled.cancel();
    assert!(matches!(
        quotient_model_with_budget(&source, &Budget::new(&limits(), Some(&cancelled))),
        Err(CandidateMiss::Cancelled)
    ));
    let no_names = CandidateLimits {
        individual_names: 0,
        ..limits()
    };
    assert!(matches!(
        quotient_model_with_budget(&source, &Budget::new(&no_names, None)),
        Err(CandidateMiss::Budget)
    ));
    let no_objects = CandidateLimits {
        objects: 0,
        ..limits()
    };
    assert!(matches!(
        quotient_model_with_budget(&source, &Budget::new(&no_objects, None)),
        Err(CandidateMiss::Budget)
    ));
    let no_rust_memory = CandidateLimits {
        rust_bytes: 0,
        ..limits()
    };
    assert!(matches!(
        quotient_model_with_budget(&source, &Budget::new(&no_rust_memory, None)),
        Err(CandidateMiss::Budget)
    ));
}
