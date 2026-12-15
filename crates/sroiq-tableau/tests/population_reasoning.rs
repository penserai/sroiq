use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology, Role};
use sroiq_tableau::{
    AlchReasoner, CompiledOntology, Consistency, ForallMode, Proof, ReasonerSession,
    SatisfiabilityResult, SubsumptionResult,
};
use std::{collections::BTreeSet, sync::Arc};

fn fixture() -> (Ontology, [ConceptName; 5]) {
    let mut o = Ontology::new();
    let [u, d, a, b, c] =
        ["U", "D", "A", "B", "C"].map(|name| o.interner_mut().intern_concept(name));
    let nominal = o.interner_mut().intern_individual("slot");
    for (from, to, name) in [
        (u, d, "ud"),
        (d, a, "da"),
        (a, b, "ab"),
        (b, c, "bc"),
        (c, b, "cb"),
    ] {
        let role = Role::Atomic(o.interner_mut().intern_role(name));
        o.add_axiom(Axiom::SubClassOf(
            Concept::Named(from),
            Concept::exists(role, Concept::Named(to)),
        ));
        o.add_axiom(Axiom::InverseFunctionalObjectProperty(role));
    }
    o.extend_axioms([
        Axiom::SubClassOf(Concept::Named(a), Concept::Nominal(nominal)),
        Axiom::EquivalentClasses(vec![
            Concept::Named(u),
            Concept::or([Concept::Named(b), Concept::Named(c)]),
        ]),
        Axiom::DisjointClasses(vec![Concept::Named(b), Concept::Named(c)]),
    ]);
    (o, [u, d, a, b, c])
}

fn proof(reasoner: &AlchReasoner) -> Proof {
    Proof {
        root: reasoner
            .witness_clash
            .or_else(|| reasoner.tableau.clashes.last().copied())
            .unwrap(),
        graph: reasoner.tableau.proof.clone(),
        ontology: (*reasoner.compiled.source_ontology).clone(),
        clause_sources: reasoner
            .compiled
            .absorbed
            .iter()
            .map(|c| c.source_axiom)
            .collect(),
        source_origins: reasoner.compiled.source_origins.clone(),
    }
}

#[test]
fn empty_base_is_consistent_and_all_five_nonempty_classes_close_immediately() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        for counting in [false, true] {
            let (o, classes) = fixture();
            let base = Arc::new(CompiledOntology::compile(o.clone()).unwrap());
            assert_eq!(base.population.empty.len(), 5);
            assert_eq!(
                AlchReasoner::for_compiled(base.clone())
                    .with_forall_mode(mode)
                    .with_counting_search(counting)
                    .check_consistency(),
                Consistency::Consistent
            );
            for class in classes {
                let mut extended = (*base).clone();
                let individual = extended
                    .clausifier_state
                    .interner
                    .intern_anonymous_individual();
                extended = extended.extend_with_augmentation(Axiom::ClassAssertion(
                    Concept::Named(class),
                    individual,
                ));
                assert!(Arc::ptr_eq(&base.population, &extended.population));
                let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
                    .with_forall_mode(mode)
                    .with_counting_search(counting)
                    .with_population_reasoning(true);
                assert_eq!(
                    reasoner.check_consistency(),
                    Consistency::Inconsistent,
                    "class {class:?}, {mode:?}, counting {counting}"
                );
                // U can be unfolded to B or C before a named fact is asserted.
                // Both close by certified lemmas, without witness enumeration.
                assert!(reasoner.search_profile().alternatives_tried < 4);
                assert!(reasoner.search_profile().population_clashes > 0);
                assert!(reasoner.search_profile().saturation_iterations < 10);
                let p = proof(&reasoner);
                assert!(p.render().contains("source-certified finite population"));
                let used = p.used_axioms();
                let mut support =
                    Ontology::with_interner(reasoner.compiled.clausifier_state.interner.clone());
                support.extend_axioms(
                    o.axioms()
                        .filter(|(id, _)| used.contains(id))
                        .map(|(_, ax)| ax.clone()),
                );
                support.add_axiom(Axiom::ClassAssertion(Concept::Named(class), individual));
                assert_eq!(
                    AlchReasoner::new(support)
                        .unwrap()
                        .with_population_reasoning(false)
                        .with_forall_mode(mode)
                        .check_consistency(),
                    Consistency::Inconsistent
                );
            }
        }
    }
}

#[test]
fn empty_membership_from_a_chosen_disjunct_preserves_branch_rollback() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let (mut o, [_, _, _, _, c]) = fixture();
        let good = o.interner_mut().intern_concept("Good");
        let root = o.interner_mut().intern_individual("root");
        let expensive = Role::Atomic(o.interner_mut().intern_role("good-witnesses"));
        o.add_axiom(Axiom::SubClassOf(
            Concept::Named(good),
            Concept::exists(
                expensive,
                Concept::exists(expensive, Concept::exists(expensive, Concept::Top)),
            ),
        ));
        // Good's deeper witness continuation makes C the sparse-first choice.
        o.add_axiom(Axiom::ClassAssertion(
            Concept::or([Concept::Named(c), Concept::Named(good)]),
            root,
        ));
        let mut reasoner = AlchReasoner::new(o).unwrap().with_forall_mode(mode);
        assert_eq!(reasoner.check_consistency(), Consistency::Consistent);
        assert!(reasoner.search_profile().population_clashes > 0);
        assert!(reasoner.search_profile().cdbj_retries > 0);
        let population_proofs: Vec<_> = reasoner
            .tableau
            .proof
            .iter()
            .filter(|(_, node)| {
                matches!(
                    node.justification,
                    sroiq_tableau::proof::Justification::PopulationEmpty { .. }
                )
            })
            .collect();
        assert!(!population_proofs.is_empty());
        assert!(
            population_proofs
                .iter()
                .all(|(_, node)| !node.deps.is_empty())
        );
    }
}

#[test]
fn named_and_complex_probes_reuse_source_lemmas_and_strip_query_assumptions() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let (mut o, [_, _, _, _, c]) = fixture();
        let good = o.interner_mut().intern_concept("Good");
        let session = ReasonerSession::from_ontology(o.clone())
            .unwrap()
            .with_forall_mode(mode)
            .with_population_reasoning(true);
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert_eq!(
            session.is_satisfiable(&Concept::Named(c)).unwrap(),
            SatisfiabilityResult::Unsatisfiable
        );
        assert_eq!(
            session
                .is_satisfiable(&Concept::and([Concept::Named(c), Concept::Named(good)]))
                .unwrap(),
            SatisfiabilityResult::Unsatisfiable
        );
        assert_eq!(
            session.is_named_subsumed_by(c, good).unwrap(),
            SubsumptionResult::Subsumed
        );
        assert_eq!(
            session.is_satisfiable(&Concept::Named(good)).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        let explanation = sroiq_tableau::services::explain_unsatisfiability(&o, &Concept::Named(c))
            .unwrap()
            .unwrap();
        // Public explanations retain the query premise; source-only consumers
        // strip it after origin lifting, as the minimizer/discovery APIs do.
        assert!(
            explanation
                .used_axioms()
                .iter()
                .any(|id| id.as_u32() == o.len() as u32)
        );
        let source_support: BTreeSet<_> = explanation
            .used_axioms()
            .into_iter()
            .filter(|id| id.as_u32() < (o.len() as u32))
            .collect();
        let expected: BTreeSet<_> = session.compiled().population.empty[&c]
            .support()
            .iter()
            .copied()
            .collect();
        assert_eq!(source_support, expected);
    }
}

#[test]
fn original_population_support_is_not_expanded_as_executable_origin_ids() {
    let (mut o, [_, _, _, _, c]) = fixture();
    let root = o.interner_mut().intern_individual("root");
    o.add_axiom(Axiom::ClassAssertion(Concept::Named(c), root));
    let mut reasoner = AlchReasoner::new(o).unwrap();
    assert_eq!(reasoner.check_consistency(), Consistency::Inconsistent);
    let mut p = proof(&reasoner);
    let originals = reasoner.compiled.population.empty[&c].support();
    let collision = originals[0];
    let unrelated = sroiq_syntax::AxiomId::from_raw(10_000);
    let mut origins = sroiq_normalize::definitions::SourceOrigins::default();
    origins.record(collision, BTreeSet::from([unrelated]));
    p.source_origins = Arc::new(origins);
    let used = p.used_axioms();
    assert!(used.contains(&collision));
    assert!(!used.contains(&unrelated));
}

#[test]
fn new_source_snapshots_reverify_and_removed_bounds_invalidate_lemmas() {
    let (o, [_, _, _, _, c]) = fixture();
    let base = CompiledOntology::compile(o.clone()).unwrap();
    let (extended, _) = base.with_extended_concepts(&["Unused"]);
    assert!(!Arc::ptr_eq(&base.population, &extended.population));
    assert!(extended.population.empty.contains_key(&c));
    for lemma in extended.population.empty.values() {
        assert!(Arc::ptr_eq(
            &lemma.certificate().source,
            &extended.source_ontology
        ));
    }
    let mut reduced = Ontology::with_interner(o.interner().clone());
    reduced.extend_axioms(
        o.axioms()
            .filter(|(_, ax)| !matches!(ax, Axiom::SubClassOf(_, Concept::Nominal(_))))
            .map(|(_, ax)| ax.clone()),
    );
    let reduced = CompiledOntology::compile(reduced).unwrap();
    assert!(reduced.population.empty.is_empty());
    let incompatible = base.population.empty[&c].certificate().clone();
    assert!(
        sroiq_tableau::population::verify::verify(
            &reduced.source_ontology,
            incompatible,
            sroiq_tableau::population::Limits::default()
        )
        .is_err()
    );
}

fn fibre_fixture(m: u32, n: u32, aliases: bool) -> Ontology {
    let mut o = Ontology::new();
    let d = o.interner_mut().intern_individual("d");
    let point = Concept::Nominal(d);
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
    let group = Concept::exists(p, point.clone());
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
        Axiom::EquivalentClasses(vec![Concept::exists(q, group), Concept::exists(r, point)]),
    ]);
    o
}

#[test]
fn fibre_refutations_enter_the_proof_system_without_object_search() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        for aliases in [false, true] {
            for (m, n) in [(1, 2), (3, 2), (5, 3), (7, 4), (25, 7), (101, 13)] {
                let o = fibre_fixture(m, n, aliases);
                let mut reasoner = AlchReasoner::new(o.clone()).unwrap().with_forall_mode(mode);
                assert_eq!(reasoner.check_consistency(), Consistency::Inconsistent);
                assert_eq!(reasoner.search_profile().saturation_iterations, 0);
                assert_eq!(reasoner.search_profile().alternatives_tried, 0);
                assert_eq!(reasoner.search_profile().population_clashes, 1);
                let p = proof(&reasoner);
                assert!(p.render().contains("source-certified finite fibre"));
                let support: BTreeSet<_> = reasoner
                    .compiled
                    .population
                    .divisibility
                    .as_ref()
                    .unwrap()
                    .support()
                    .iter()
                    .copied()
                    .collect();
                assert_eq!(p.used_axioms(), support);
                let session = ReasonerSession::from_compiled(reasoner.compiled.clone())
                    .with_forall_mode(mode)
                    .with_population_reasoning(true);
                assert_eq!(session.check_consistency(), Consistency::Inconsistent);
            }
        }
    }
}

#[test]
fn disabling_population_dispatch_keeps_tableau_completion_and_valid_sat_answers() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        for enabled in [false, true] {
            for (m, n) in [(1, 1), (4, 2), (6, 3), (1, 2)] {
                let o = fibre_fixture(m, n, false);
                let mut reasoner = AlchReasoner::new(o)
                    .unwrap()
                    .with_forall_mode(mode)
                    .with_population_reasoning(enabled);
                assert_eq!(
                    reasoner.check_consistency(),
                    if m % n == 0 {
                        Consistency::Consistent
                    } else {
                        Consistency::Inconsistent
                    }
                );
                if !enabled {
                    assert_eq!(reasoner.search_profile().population_clashes, 0);
                }
            }
        }
    }
}
