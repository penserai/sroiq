use super::{certificate::*, *};
use crate::population::Limits;
use sroiq_syntax::{Axiom, AxiomId, Concept, Ontology, Role};

fn fixture(m: u32, n: u32, aliases: bool, named: bool) -> Arc<Ontology> {
    let mut o = Ontology::new();
    let d = o.interner_mut().intern_individual("d");
    let p = Role::Atomic(o.interner_mut().intern_role("p"));
    let q = Role::Atomic(o.interner_mut().intern_role("q"));
    let r = Role::Atomic(o.interner_mut().intern_role("r"));
    let (qi, ri) = if aliases {
        let qi = Role::Atomic(o.interner_mut().intern_role("qi"));
        let ri = Role::Atomic(o.interner_mut().intern_role("ri"));
        o.extend_axioms([
            Axiom::InverseObjectProperties(q, qi),
            Axiom::InverseObjectProperties(r, ri),
        ]);
        (qi, ri)
    } else {
        (q.invert(), r.invert())
    };
    let point = if named {
        let name = o.interner_mut().intern_concept("Point");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(name),
            Concept::Nominal(d),
        ]));
        Concept::Named(name)
    } else {
        Concept::Nominal(d)
    };
    let group_definition = Concept::exists(p, point.clone());
    let group = if named {
        let name = o.interner_mut().intern_concept("Group");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            group_definition,
            Concept::Named(name),
        ]));
        Concept::Named(name)
    } else {
        group_definition
    };
    o.extend_axioms([
        Axiom::FunctionalObjectProperty(q),
        Axiom::EquivalentClasses(vec![
            point.clone(),
            Concept::and([
                Concept::at_least(m, ri, Concept::Top),
                Concept::at_most(m, ri, Concept::Top),
            ]),
        ]),
        Axiom::EquivalentClasses(vec![
            group.clone(),
            Concept::and([
                Concept::at_least(n, qi, Concept::Top),
                Concept::at_most(n, qi, Concept::Top),
            ]),
        ]),
    ]);
    let fibre = Concept::exists(r, point);
    let grouping = Concept::exists(q, group);
    if named {
        let l = o.interner_mut().intern_concept("L");
        o.extend_axioms([
            Axiom::EquivalentClasses(vec![Concept::Named(l), fibre]),
            Axiom::EquivalentClasses(vec![grouping, Concept::Named(l)]),
        ]);
    } else {
        o.add_axiom(Axiom::EquivalentClasses(vec![grouping, fibre]));
    }
    Arc::new(o)
}

#[test]
fn direct_inverse_alias_and_named_expression_paths_certify_only_nondivisible_sizes() {
    for m in 1..=12 {
        for n in 1..=6 {
            for aliases in [false, true] {
                for named in [false, true] {
                    let source = fixture(m, n, aliases, named);
                    let result = derive(source.clone(), Limits::default());
                    assert!(!result.budget_miss);
                    assert_eq!(
                        result.verified.is_some(),
                        m % n != 0,
                        "{m}/{n}, aliases {aliases}, named {named}"
                    );
                    if let Some(verified) = result.verified {
                        assert!(
                            verify::verify(
                                &source,
                                verified.certificate().clone(),
                                Limits::default()
                            )
                            .is_ok()
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn exact_source_certificates_survive_normalization_limits_without_using_partial_clauses() {
    use crate::services::{ReasonerSession, explain_inconsistency};
    use crate::{AlchReasoner, CancellationToken, CompiledOntology, Consistency, ForallMode};
    for aliases in [false, true] {
        for named in [false, true] {
            let source = fixture(u32::MAX, 2, aliases, named);
            let compiled = Arc::new(
                CompiledOntology::compile_with_definition_elimination((*source).clone(), true)
                    .unwrap(),
            );
            assert!(compiled.clausifier_state.normalization_error.is_some());
            let certificate = compiled.population.divisibility.as_ref().unwrap();
            assert_eq!(certificate.certificate().dividend, u64::from(u32::MAX));
            for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
                let mut reasoner = AlchReasoner::for_compiled(compiled.clone())
                    .with_forall_mode(mode)
                    .with_population_reasoning(true);
                assert_eq!(reasoner.check_consistency(), Consistency::Inconsistent);
                assert_eq!(reasoner.search_profile().population_clashes, 1);
                assert_eq!(reasoner.search_profile().saturation_iterations, 0);
            }
            let session =
                ReasonerSession::from_compiled(compiled.clone()).with_population_reasoning(true);
            assert_eq!(session.check_consistency(), Consistency::Inconsistent);
            assert!(session.classify().is_err());
            assert!(session.cached_countermodel().is_none());
            let token = CancellationToken::new();
            token.cancel();
            assert!(session.check_consistency_with_cancel(&token).is_err());
            assert_eq!(
                session.with_population_reasoning(false).check_consistency(),
                Consistency::Unknown
            );
            let proof = explain_inconsistency(&source).unwrap().unwrap();
            assert_eq!(proof.used_axioms().len(), certificate.support().len());
            // Equal bytes do not authorize rebinding a certificate to another
            // source owner, and no partial clause may replace that certificate.
            let mut rebound = (*compiled).clone();
            rebound.source_ontology = Arc::new((*compiled.source_ontology).clone());
            assert_eq!(
                AlchReasoner::for_compiled(Arc::new(rebound))
                    .with_population_reasoning(true)
                    .check_consistency(),
                Consistency::Unknown
            );
            let mut weakened = Ontology::with_interner(source.interner().clone());
            weakened.extend_axioms(
                source
                    .axioms()
                    .filter(|(_, a)| !matches!(a, Axiom::FunctionalObjectProperty(_)))
                    .map(|(_, a)| a.clone()),
            );
            assert!(matches!(
                CompiledOntology::compile_with_definition_elimination(weakened, true),
                Err(crate::ReasonerError::Normalization { .. })
            ));
        }
    }
}

#[test]
fn missing_source_premises_decline_without_guessing_a_finite_model() {
    let source = fixture(5, 3, true, true);
    let verified = derive(source.clone(), Limits::default()).verified.unwrap();
    for removed in verified.support() {
        let mut o = Ontology::with_interner(source.interner().clone());
        o.extend_axioms(
            source
                .axioms()
                .filter(|(id, _)| id != removed)
                .map(|(_, a)| a.clone()),
        );
        assert!(
            derive(Arc::new(o), Limits::default()).verified.is_none(),
            "removed {removed:?}"
        );
    }
    // One-way totality does not prove that a group's other predecessors are
    // in the bounded fibre. With M=1,N=3, two outside sources make a model.
    let source = fixture(1, 3, false, false);
    let mut weak = Ontology::with_interner(source.interner().clone());
    for (_, ax) in source.axioms() {
        if let Axiom::EquivalentClasses(parts) = ax {
            if matches!(parts.as_slice(), [Concept::Exists(..), Concept::Exists(..)]) {
                weak.add_axiom(Axiom::SubClassOf(parts[1].clone(), parts[0].clone()));
                continue;
            }
        }
        weak.add_axiom(ax.clone());
    }
    assert!(derive(Arc::new(weak), Limits::default()).verified.is_none());
}

#[test]
fn every_certificate_component_is_replayed_and_corruptions_are_rejected() {
    let source = fixture(5, 3, true, true);
    let valid = derive(source.clone(), Limits::default())
        .verified
        .unwrap()
        .certificate()
        .clone();
    let mut mutations = Vec::new();
    let mut c = valid.clone();
    c.source = Arc::new((*source).clone());
    mutations.push(c);
    let mut c = valid.clone();
    c.dividend = u64::MAX;
    c.remainder = c.dividend % c.divisor;
    mutations.push(c);
    let mut c = valid.clone();
    c.divisor = 0;
    mutations.push(c);
    let mut c = valid.clone();
    c.remainder = 0;
    mutations.push(c);
    let mut c = valid.clone();
    c.point_degree.count += 1;
    c.dividend += 1;
    c.remainder = c.dividend % c.divisor;
    mutations.push(c);
    let mut c = valid.clone();
    c.group_degree.count += 1;
    c.divisor += 1;
    c.remainder = c.dividend % c.divisor;
    mutations.push(c);
    let mut c = valid.clone();
    c.point_degree.axiom = valid.functionality.axiom;
    mutations.push(c);
    let mut c = valid.clone();
    c.point_degree.minimum_path = c.point_degree.maximum_path.clone();
    mutations.push(c);
    let mut c = valid.clone();
    c.group_degree.source = DegreeSource::Assertion;
    mutations.push(c);
    let mut c = valid.clone();
    c.group_degree.filler = c.group_degree.subject.clone();
    mutations.push(c);
    let mut c = valid.clone();
    c.partition.steps.pop();
    mutations.push(c);
    let mut c = valid.clone();
    c.partition.steps[0].reason = EqualityReason::Source(valid.functionality.axiom);
    mutations.push(c);
    let mut c = valid.clone();
    c.partition.steps[0].from = Concept::Top;
    mutations.push(c);
    let mut c = valid.clone();
    c.point_is_singleton.steps.clear();
    mutations.push(c);
    let mut c = valid.clone();
    c.fibre_filler_is_singleton.to = Concept::Top;
    mutations.push(c);
    let mut c = valid.clone();
    c.fibre_role.to = c.fibre_role.to.invert();
    mutations.push(c);
    let mut c = valid.clone();
    c.group_equality.to = Concept::Top;
    mutations.push(c);
    let mut c = valid.clone();
    c.group_role.inverse_axiom = Some(AxiomId::from_raw(u32::MAX));
    mutations.push(c);
    let mut c = valid.clone();
    c.functionality.axiom = valid.point_degree.axiom;
    mutations.push(c);
    let mut c = valid.clone();
    c.functionality.role_equality.from = c.functionality.role_equality.from.invert();
    mutations.push(c);
    for (index, c) in mutations.into_iter().enumerate() {
        assert!(
            verify::verify(&source, c, Limits::default()).is_err(),
            "mutation {index}"
        );
    }
    assert!(
        derive(
            source.clone(),
            Limits {
                work: 0,
                ..Limits::default()
            }
        )
        .verified
        .is_none()
    );
    assert!(
        verify::verify(
            &source,
            valid,
            Limits {
                certificate_steps: 0,
                ..Limits::default()
            }
        )
        .is_err()
    );
}

#[test]
fn resource_caps_cover_equality_ledgers_and_source_degree_vectors() {
    let source = fixture(5, 3, true, true);
    let valid = derive(source.clone(), Limits::default())
        .verified
        .unwrap()
        .certificate()
        .clone();
    for limits in [
        Limits {
            axioms: 0,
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
            work: 0,
            ..Limits::default()
        },
        Limits {
            certificate_steps: 0,
            ..Limits::default()
        },
        Limits {
            expression_nodes: 2,
            ..Limits::default()
        },
    ] {
        let result = derive(source.clone(), limits);
        assert!(result.verified.is_none());
        assert!(result.budget_miss);
        assert!(verify::verify(&source, valid.clone(), limits).is_err());
    }

    // Even equality-only ontologies obey the ledger cap, independently of
    // graph traversal or whether any degree facts could yield a proposal.
    let mut equalities = Ontology::new();
    let a = Concept::Named(equalities.interner_mut().intern_concept("A"));
    let b = Concept::Named(equalities.interner_mut().intern_concept("B"));
    for _ in 0..5 {
        equalities.add_axiom(Axiom::EquivalentClasses(vec![a.clone(), b.clone()]));
    }
    let result = derive(
        Arc::new(equalities),
        Limits {
            facts: 4,
            ..Limits::default()
        },
    );
    assert!(result.verified.is_none());
    assert!(result.budget_miss);

    // Indexed degree replay must also reject oversized source vectors.
    let mut oversized = Ontology::with_interner(source.interner().clone());
    for (id, axiom) in source.axioms() {
        let mut axiom = axiom.clone();
        if id == valid.point_degree.axiom {
            let Axiom::EquivalentClasses(parts) = &mut axiom else {
                unreachable!()
            };
            parts.resize(Limits::default().expression_nodes + 1, Concept::Top);
        }
        oversized.add_axiom(axiom);
    }
    let oversized = Arc::new(oversized);
    let mut proposed = valid;
    proposed.source = oversized.clone();
    assert_eq!(
        verify::verify(&oversized, proposed, Limits::default()).unwrap_err(),
        crate::population::verify::Rejected::Budget
    );
}

fn replace_nominals(c: &Concept, replacement: &Concept) -> Concept {
    match c {
        Concept::Nominal(_) => replacement.clone(),
        Concept::And(cs) => Concept::And(
            cs.iter()
                .map(|c| replace_nominals(c, replacement))
                .collect(),
        ),
        Concept::Exists(r, c) => Concept::exists(*r, replace_nominals(c, replacement)),
        Concept::AtLeast(n, r, c) => Concept::at_least(*n, *r, replace_nominals(c, replacement)),
        Concept::AtMost(n, r, c) => Concept::at_most(*n, *r, replace_nominals(c, replacement)),
        _ => c.clone(),
    }
}

fn with_nominal_expression(source: &Ontology, replacement: &Concept) -> Ontology {
    let mut result = Ontology::with_interner(source.interner().clone());
    result.extend_axioms(source.axioms().map(|(_, ax)| {
        match ax {
            Axiom::EquivalentClasses(cs) => Axiom::EquivalentClasses(
                cs.iter()
                    .map(|c| replace_nominals(c, replacement))
                    .collect(),
            ),
            _ => ax.clone(),
        }
    }));
    result
}

#[test]
fn singleton_boolean_wrappers_have_explicit_checked_equality_steps() {
    let source = fixture(3, 2, false, false);
    let d = source.interner().get_individual("d").unwrap();
    let wrapped = Concept::And(vec![Concept::Or(vec![Concept::Nominal(d)])]);
    let source = Arc::new(with_nominal_expression(&source, &wrapped));
    let verified = derive(source.clone(), Limits::default()).verified.unwrap();
    let c = verified.certificate();
    assert!(
        c.point_is_singleton
            .steps
            .iter()
            .any(|s| s.reason == EqualityReason::UnaryBoolean)
    );
    assert!(
        c.fibre_filler_is_singleton
            .steps
            .iter()
            .any(|s| s.reason == EqualityReason::UnaryBoolean)
    );
    assert!(verify::verify(&source, c.clone(), Limits::default()).is_ok());
    // Source equality is not an unchecked Boolean identity, and a multi-member
    // union cannot be unwrapped even when its names are permitted to alias.
    let mut bad = c.clone();
    bad.partition.steps[0].reason = EqualityReason::UnaryBoolean;
    assert!(verify::verify(&source, bad, Limits::default()).is_err());
    let mut bad = c.clone();
    bad.point_is_singleton.steps[0].to = Concept::Or(vec![Concept::Nominal(d), Concept::Top]);
    assert!(verify::verify(&source, bad, Limits::default()).is_err());
}

#[test]
fn multiple_nominals_do_not_supply_an_exact_singleton_population() {
    use crate::finite_model::{CandidateLimits, Interpretation, UncheckedModel, validate_model};
    let mut source = (*fixture(3, 2, false, false)).clone();
    let d = source.interner().get_individual("d").unwrap();
    let e = source.interner_mut().intern_individual("e");
    let source = Arc::new(with_nominal_expression(
        &source,
        &Concept::Or(vec![Concept::Nominal(d), Concept::Nominal(e)]),
    ));
    assert!(derive(source.clone(), Limits::default()).verified.is_none());
    // Interpret d and e separately: two three-object fibres give six objects,
    // which partition into three blocks of size two. No unique-name axiom.
    let model = Interpretation {
        objects: 11,
        individuals: vec![0, 1],
        classes: Vec::new(),
        roles: vec![
            [(8, 0), (9, 0), (10, 0)].into_iter().collect(),
            [(2, 8), (3, 8), (4, 9), (5, 9), (6, 10), (7, 10)]
                .into_iter()
                .collect(),
            [(2, 0), (3, 0), (4, 0), (5, 1), (6, 1), (7, 1)]
                .into_iter()
                .collect(),
        ],
        data: Vec::new(),
    };
    assert!(
        validate_model(
            &source,
            UncheckedModel::new(&source, model),
            &CandidateLimits::default(),
            None
        )
        .is_ok()
    );
}

#[test]
fn uniform_block_theorem_holds_for_every_small_role_interpretation() {
    // Every possible q relation, including extra edges to targets outside G.
    // This checks the partition theorem independently of source extraction.
    for l in 0u8..8 {
        for g in 0u8..8 {
            for q in 0u16..512 {
                for n in 1..=3 {
                    let edge = |x: usize, y: usize| q & (1 << (x * 3 + y)) != 0;
                    let functional = (0..3).all(|x| (0..3).filter(|&y| edge(x, y)).count() <= 1);
                    let cover = (0..3).all(|x| {
                        ((l & (1 << x)) != 0) == (0..3).any(|y| g & (1 << y) != 0 && edge(x, y))
                    });
                    let degrees = (0..3)
                        .all(|y| g & (1 << y) == 0 || (0..3).filter(|&x| edge(x, y)).count() == n);
                    if functional && cover && degrees {
                        assert_eq!(l.count_ones(), (n as u32) * g.count_ones());
                    }
                }
            }
        }
    }
}

fn checked_model(source: &Ontology, objects: usize, edges: &[&[(usize, usize)]]) -> bool {
    use crate::finite_model::{CandidateLimits, Interpretation, UncheckedModel, validate_model};
    let model = Interpretation {
        objects,
        individuals: vec![0; source.interner().individual_count()],
        classes: vec![vec![false; objects]; source.interner().concept_count()],
        roles: edges
            .iter()
            .map(|es| es.iter().copied().collect())
            .collect(),
        data: Vec::new(),
    };
    validate_model(
        source,
        UncheckedModel::new(source, model),
        &CandidateLimits::default(),
        None,
    )
    .is_ok()
}

#[test]
fn actual_source_models_refute_totality_only_and_nonfunctional_shortcuts() {
    let source = fixture(1, 3, false, false);
    let mut weak = Ontology::with_interner(source.interner().clone());
    for (_, ax) in source.axioms() {
        if let Axiom::EquivalentClasses(parts) = ax {
            if matches!(parts.as_slice(), [Concept::Exists(..), Concept::Exists(..)]) {
                weak.add_axiom(Axiom::SubClassOf(parts[1].clone(), parts[0].clone()));
                continue;
            }
        }
        weak.add_axiom(ax.clone());
    }
    // d=0, L={1}, G={2}, with two counted predecessors outside L.
    assert!(checked_model(
        &weak,
        5,
        &[&[(2, 0)], &[(1, 2), (3, 2), (4, 2)], &[(1, 0)]]
    ));
    assert!(derive(Arc::new(weak), Limits::default()).verified.is_none());
    let source = fixture(3, 2, false, false);
    let mut weak = Ontology::with_interner(source.interner().clone());
    weak.extend_axioms(
        source
            .axioms()
            .filter(|(_, ax)| !matches!(ax, Axiom::FunctionalObjectProperty(_)))
            .map(|(_, ax)| ax.clone()),
    );
    // Two size-two blocks overlap at object 1. All three fibre members are
    // covered, but their group memberships no longer form a partition.
    assert!(checked_model(
        &weak,
        6,
        &[
            &[(4, 0), (5, 0)],
            &[(1, 4), (1, 5), (2, 4), (3, 5)],
            &[(1, 0), (2, 0), (3, 0)]
        ]
    ));
    assert!(derive(Arc::new(weak), Limits::default()).verified.is_none());
}

#[test]
fn assertion_and_subclass_degree_syntax_and_inverse_functionality_are_source_checked() {
    let source = fixture(5, 3, false, false);
    let q = Role::Atomic(source.interner().get_role("q").unwrap());
    for assertion in [false, true] {
        let mut o = Ontology::with_interner(source.interner().clone());
        for (_, axiom) in source.axioms() {
            match axiom {
                Axiom::FunctionalObjectProperty(_) => {
                    o.add_axiom(Axiom::InverseFunctionalObjectProperty(q.invert()));
                }
                Axiom::EquivalentClasses(parts) if matches!(parts[1], Concept::And(_)) => {
                    if let Concept::Nominal(d) = parts[0] {
                        if assertion {
                            o.add_axiom(Axiom::ClassAssertion(parts[1].clone(), d));
                        } else {
                            o.add_axiom(Axiom::SubClassOf(parts[0].clone(), parts[1].clone()));
                        }
                    } else {
                        o.add_axiom(Axiom::SubClassOf(parts[0].clone(), parts[1].clone()));
                    }
                }
                _ => {
                    o.add_axiom(axiom.clone());
                }
            }
        }
        let source = Arc::new(o);
        let certificate = derive(source.clone(), Limits::default()).verified.unwrap();
        assert!(
            verify::verify(
                &source,
                certificate.certificate().clone(),
                Limits::default()
            )
            .is_ok()
        );
    }
}
