use super::*;

fn fixture() -> (AlchReasoner, ConceptName, ConceptName) {
    let mut source = Ontology::new();
    let [root, a, b, excluded] =
        ["Root", "A", "B", "Excluded"].map(|s| source.interner_mut().intern_concept(s));
    let role = Role::Atomic(source.interner_mut().intern_role("r"));
    source.extend_axioms([
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::AtLeast(2, role, Box::new(Concept::Top)),
        ),
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::Forall(
                role,
                Box::new(Concept::or([Concept::Named(a), Concept::Named(b)])),
            ),
        ),
        Axiom::SubClassOf(
            Concept::Named(root),
            Concept::AtMost(1, role, Box::new(Concept::Named(b))),
        ),
        Axiom::SubClassOf(
            Concept::Named(excluded),
            Concept::Forall(role, Box::new(Concept::not(Concept::Named(a)))),
        ),
    ]);
    let reasoner = AlchReasoner::new(source)
        .unwrap()
        .with_population_reasoning(true);
    let excluded = *reasoner.compiled.definitions.iter().find(|(_, d)| matches!(d,
        Definition::Forall(r, Concept::Not(inner)) if *r == role && matches!(&**inner, Concept::Named(c) if *c == a))).unwrap().0;
    (reasoner, root, excluded)
}
fn atom(c: ConceptName, n: NodeId) -> GroundAtom {
    GroundAtom::Concept {
        c,
        n,
        polarity: Polarity::Pos,
    }
}
fn land(reasoner: &mut AlchReasoner, atom: GroundAtom, dep: u32) {
    reasoner.tableau.assert_ground(
        atom,
        DependencySet::singleton(dep),
        Justification::Asserted {
            axiom: AxiomId::from_raw(0),
        },
    );
}
#[test]
fn cover_clash_keeps_both_branch_dependencies_and_drops_stale_events_after_rollback() {
    for reverse in [false, true] {
        let (mut reasoner, root, excluded) = fixture();
        let n = reasoner.tableau.create_blockable_node();
        let mark = reasoner.tableau.mark();
        let checkpoint = reasoner.tableau.proof.checkpoint();
        let ni_checkpoint = reasoner.tableau.ni_state.checkpoint();
        let mut facts = [(atom(root, n), 40), (atom(excluded, n), 41)];
        if reverse {
            facts.reverse();
        }
        for (fact, dep) in facts {
            land(&mut reasoner, fact, dep);
            reasoner.try_successor_cover_clash(fact);
        }
        let clash = *reasoner.tableau.clashes.last().unwrap();
        assert_eq!(
            reasoner.tableau.proof.deps_of(clash),
            DependencySet::singleton(40).union(&DependencySet::singleton(41))
        );
        reasoner.reset_to_mark(mark, checkpoint, ni_checkpoint);
        land(&mut reasoner, atom(root, n), 40);
        assert!(!reasoner.try_successor_cover_clash(atom(excluded, n)));
        assert!(!reasoner.tableau.is_inconsistent());
    }
}
#[test]
fn cover_clash_requires_same_node_and_preserves_merge_dependencies() {
    let (mut reasoner, root, excluded) = fixture();
    let a = reasoner.tableau.create_blockable_node();
    let b = reasoner.tableau.create_blockable_node();
    land(&mut reasoner, atom(root, a), 40);
    land(&mut reasoner, atom(excluded, b), 41);
    assert!(!reasoner.try_successor_cover_clash(atom(root, a)));
    assert!(!reasoner.try_successor_cover_clash(atom(excluded, b)));
    reasoner
        .tableau
        .merge_with_cause(b, a, DependencySet::singleton(43));
    assert!(reasoner.try_successor_cover_clash(atom(root, a)));
    let deps = reasoner
        .tableau
        .proof
        .deps_of(*reasoner.tableau.clashes.last().unwrap());
    assert_eq!(
        deps,
        DependencySet::singleton(40)
            .union(&DependencySet::singleton(41))
            .union(&DependencySet::singleton(43))
    );
}
#[test]
fn identical_axioms_in_a_different_source_cannot_authorize_a_cover_clash() {
    let (mut reasoner, root, excluded) = fixture();
    let mut compiled = (*reasoner.compiled).clone();
    compiled.population = Arc::new(crate::population::derive(
        Arc::new((*compiled.source_ontology).clone()),
        crate::population::Limits::default(),
    ));
    reasoner.compiled = Arc::new(compiled);
    let n = reasoner.tableau.create_blockable_node();
    land(&mut reasoner, atom(root, n), 40);
    land(&mut reasoner, atom(excluded, n), 41);
    assert!(!reasoner.try_successor_cover_clash(atom(excluded, n)));
}

#[test]
fn cancelled_cover_clash_is_atomic_and_retryable() {
    let (mut reasoner, root, excluded) = fixture();
    let n = reasoner.tableau.create_blockable_node();
    land(&mut reasoner, atom(root, n), 40);
    land(&mut reasoner, atom(excluded, n), 41);
    let trail_checkpoint = reasoner.tableau.trail.len();
    let proof_checkpoint = reasoner.tableau.proof.checkpoint();
    let clash_checkpoint = reasoner.tableau.clashes.len();
    reasoner.active_cancel_token = Some(crate::CancellationToken::after_checks(1));

    assert!(reasoner.try_successor_cover_clash(atom(root, n)));

    assert!(reasoner.bulk_rule_cancelled);
    assert_eq!(reasoner.tableau.trail.len(), trail_checkpoint);
    assert_eq!(reasoner.tableau.proof.checkpoint(), proof_checkpoint);
    assert_eq!(reasoner.tableau.clashes.len(), clash_checkpoint);
    assert_eq!(reasoner.retained_rule_scratch_records, 0);
    assert_eq!(reasoner.search_profile.successor_cover_clashes, 0);

    reasoner.active_cancel_token = None;
    reasoner.bulk_rule_cancelled = false;
    assert!(reasoner.try_successor_cover_clash(atom(root, n)));
    assert_eq!(reasoner.tableau.proof.checkpoint(), proof_checkpoint + 1);
    assert_eq!(reasoner.tableau.clashes.len(), clash_checkpoint + 1);
    assert_eq!(reasoner.retained_rule_scratch_records, 0);
    assert_eq!(reasoner.search_profile.successor_cover_clashes, 1);
}

#[test]
fn cover_candidates_respect_request_retained_work() {
    let (mut reasoner, root, excluded) = fixture();
    let n = reasoner.tableau.create_blockable_node();
    land(&mut reasoner, atom(root, n), 40);
    land(&mut reasoner, atom(excluded, n), 41);
    let proof_checkpoint = reasoner.tableau.proof.checkpoint();
    let defaults = ReasoningLimits::default();
    reasoner.reasoning_limits = ReasoningLimits::new(
        defaults.max_tableau_nodes(),
        defaults.max_saturation_iterations(),
        defaults.max_proof_nodes(),
        defaults.max_open_branches(),
        0,
        defaults.max_forall_tokens(),
    );

    assert!(reasoner.try_successor_cover_clash(atom(root, n)));

    assert_eq!(reasoner.tableau.proof.checkpoint(), proof_checkpoint);
    assert!(reasoner.tableau.clashes.is_empty());
    assert_eq!(reasoner.retained_rule_scratch_records, 0);
    assert_eq!(
        reasoner.last_resource_halt,
        Some(ResourceLimitKind::RetainedFirings)
    );
    assert_eq!(reasoner.search_profile.successor_cover_clashes, 0);
}
