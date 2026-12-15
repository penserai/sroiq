use super::*;
use crate::finite_model::{Interpretation, UncheckedModel, validate_model};
use crate::precondition::AboxDelta;
use sroiq_syntax::{Axiom, Concept, Ontology};

fn session_with_model() -> (ReasonerSession, Axiom) {
    let mut source = Ontology::new();
    let [a, b, c] = ["A", "B", "C"].map(|name| source.interner_mut().intern_concept(name));
    let x = source.interner_mut().intern_individual("x");
    let asserted = Axiom::ClassAssertion(Concept::Named(a), x);
    source.extend_axioms([
        Axiom::SubClassOf(
            Concept::Named(a),
            Concept::or([Concept::Named(b), Concept::Named(c)]),
        ),
        asserted.clone(),
    ]);
    let compiled = Arc::new(CompiledOntology::compile(source).unwrap());
    let source = Arc::clone(&compiled.source_ontology);
    let owner = Arc::clone(&source);
    let model = Arc::new(
        validate_model(
            source.as_ref(),
            UncheckedModel::new(
                source.as_ref(),
                Interpretation {
                    objects: 1,
                    individuals: vec![0],
                    classes: vec![vec![true], vec![true], vec![false]],
                    roles: vec![],
                    data: vec![],
                },
            ),
            &CandidateLimits::default(),
            None,
        )
        .unwrap()
        .into_owned(owner)
        .unwrap(),
    );
    let session = ReasonerSession::from_compiled(compiled)
        .with_finite_models(true)
        .with_countermodel_reuse(true);
    session.retain_countermodel(model).unwrap();
    (session, asserted)
}

#[test]
fn staged_edits_revalidate_and_retain_target_owned_models() {
    for remove in [false, true] {
        let (mut session, asserted) = session_with_model();
        let old_source = Arc::clone(&session.compiled().source_ontology);
        let delta = if remove {
            AboxDelta {
                adds: vec![],
                removes: vec![asserted],
            }
        } else {
            AboxDelta {
                adds: vec![asserted],
                removes: vec![],
            }
        };
        session.apply_abox_delta(&delta).unwrap();
        let models = session.cached_countermodels();
        assert_eq!(models.len(), 1);
        assert!(Arc::ptr_eq(
            models[0].source(),
            &session.compiled().source_ontology
        ));
        assert!(!Arc::ptr_eq(models[0].source(), &old_source));
        let stats = session.countermodel_stats();
        assert_eq!(stats.edit_proposal_attempts, 1);
        assert_eq!(stats.edit_proposal_accepted, 1);
        assert_eq!(stats.edit_proposal_rejected, 0);
        if !remove {
            let names = session.compiled().source_ontology.interner();
            let x = names.get_individual("x").unwrap();
            let c = names.get_concept("C").unwrap();
            assert!(
                session
                    .countermodel_witness(
                        ModelQuery::NotInstance(x, &Concept::Named(c)),
                        &QueryLimits::default(),
                        None,
                    )
                    .unwrap()
                    .is_some()
            );
            assert_eq!(session.countermodel_stats().instance_hits, 1);
        }
    }
}

#[test]
fn invalidated_proposal_is_a_miss_and_does_not_fail_the_edit() {
    let (mut session, _) = session_with_model();
    let c = session
        .compiled()
        .source_ontology
        .interner()
        .get_concept("C")
        .unwrap();
    let x = session
        .compiled()
        .source_ontology
        .interner()
        .get_individual("x")
        .unwrap();
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(c), x)],
            removes: vec![],
        })
        .unwrap();
    assert!(session.cached_countermodels().is_empty());
    let stats = session.countermodel_stats();
    assert_eq!(stats.edit_proposal_attempts, 1);
    assert_eq!(stats.edit_proposal_accepted, 0);
    assert_eq!(stats.edit_proposal_rejected, 1);
}

#[test]
fn explicit_transport_disablement_leaves_the_target_store_cold() {
    let (session, asserted) = session_with_model();
    let mut session = session.with_countermodel_edit_proposals(false);
    session
        .apply_abox_delta(&AboxDelta {
            adds: vec![asserted],
            removes: vec![],
        })
        .unwrap();
    assert!(session.cached_countermodels().is_empty());
    let stats = session.countermodel_stats();
    assert_eq!(stats.edit_proposal_attempts, 0);
    assert_eq!(stats.edit_proposal_accepted, 0);
}
