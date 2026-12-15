//! Queued rules retain the equalities that move their subjects and premises.
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, CompiledOntology, Consistency, ForallMode};
use std::sync::Arc;

#[test]
fn queued_restrictions_keep_nominal_choice_dependencies_after_merges() {
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        for (all_conflict, direction, aliases) in [false, true].into_iter().flat_map(|conflict| {
            (0..2).flat_map(move |direction| {
                [false, true].map(move |aliases| (conflict, direction, aliases))
            })
        }) {
            let mut source = Ontology::new();
            let p = source.interner_mut().intern_concept("P");
            let r = Role::Atomic(source.interner_mut().intern_role("r"));
            let anchor = source.interner_mut().intern_individual("anchor");
            let other = source.interner_mut().intern_individual("other");
            source.add_axiom(Axiom::DifferentIndividuals(vec![anchor, other]));
            let r = if direction == 0 { r } else { r.invert() };
            source.add_axiom(if direction == 0 {
                Axiom::FunctionalObjectProperty(r)
            } else {
                Axiom::InverseFunctionalObjectProperty(r.invert())
            });
            let mut choices = Vec::new();
            for i in 0..16 {
                let slot = source.interner_mut().intern_individual(&format!("slot{i}"));
                let choice = if aliases {
                    let alias = source
                        .interner_mut()
                        .intern_individual(&format!("alias{i}"));
                    source.add_axiom(Axiom::SameIndividual(vec![slot, alias]));
                    alias
                } else {
                    slot
                };
                choices.push(Concept::Nominal(choice));
                source.add_axiom(Axiom::ObjectPropertyAssertion(
                    r,
                    slot,
                    if i < 15 || all_conflict {
                        other
                    } else {
                        anchor
                    },
                ));
            }
            let root = source.interner_mut().intern_individual("root");
            source.extend_axioms([
                Axiom::ClassAssertion(Concept::Named(p), root),
                Axiom::SubClassOf(
                    Concept::Named(p),
                    Concept::exists(r, Concept::Nominal(anchor)),
                ),
            ]);
            let choice_axiom =
                source.add_axiom(Axiom::SubClassOf(Concept::Named(p), Concept::or(choices)));
            for eliminate in [false, true] {
                let compiled = Arc::new(
                    CompiledOntology::compile_with_definition_elimination(
                        source.clone(),
                        eliminate,
                    )
                    .unwrap(),
                );
                let mut retries = Vec::new();
                for enabled in [false, true] {
                    let report = AlchReasoner::for_compiled(Arc::clone(&compiled))
                        .with_forall_mode(mode)
                        .with_counting_search(enabled)
                        .check_consistency_report();
                    assert_eq!(
                        report.verdict,
                        if all_conflict {
                            Consistency::Inconsistent
                        } else {
                            Consistency::Consistent
                        },
                        "mode={mode:?} enabled={enabled} direction={direction} aliases={aliases} eliminate={eliminate}: {report:?}"
                    );
                    retries.push(report.search_profile.cdbj_retries);
                }
                if !all_conflict {
                    assert!(
                        retries[0] > 0,
                        "source order must exercise a rejected merge"
                    );
                    assert!(
                        retries[1] > 0,
                        "compatible last alternative must be retried"
                    );
                }
            }
            let explanation = sroiq_tableau::services::explain_inconsistency(&source).unwrap();
            if all_conflict {
                assert!(
                    explanation.unwrap().used_axioms().contains(&choice_axiom),
                    "the finite enumeration is necessary for this refutation"
                );
            } else {
                assert!(
                    explanation.is_none(),
                    "a satisfiable source must have no refutation"
                );
            }
        }
    }
}
