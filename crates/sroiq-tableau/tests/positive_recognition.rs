//! Positive antecedents are recognized by joins, without redundant choices.
use std::sync::Arc;

use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::{AlchReasoner, CompiledOntology, Consistency};

#[test]
fn positive_nested_antecedents_recognize_membership_without_branching() {
    for forbid_recognized in [false, true] {
        let mut ontology = Ontology::new();
        let guard = ontology.interner_mut().intern_concept("Guard");
        let filler = ontology.interner_mut().intern_concept("Filler");
        let recognized = ontology.interner_mut().intern_concept("Recognized");
        let r = Role::Atomic(ontology.interner_mut().intern_role("r"));
        let s = Role::Inverse(ontology.interner_mut().intern_role("s"));
        let t = Role::Atomic(ontology.interner_mut().intern_role("t"));
        let b = ontology.interner_mut().intern_individual("b");
        let c = ontology.interner_mut().intern_individual("c");
        let antecedent = Concept::and([
            Concept::named(guard),
            Concept::exists(
                r,
                Concept::and([
                    Concept::named(filler),
                    Concept::exists(s, Concept::or([Concept::Nominal(c), Concept::HasSelf(t)])),
                ]),
            ),
        ]);
        ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(recognized),
            antecedent,
        ]));
        for index in 0..16 {
            let a = ontology
                .interner_mut()
                .intern_individual(&format!("a{index}"));
            ontology.add_axiom(Axiom::ClassAssertion(Concept::named(guard), a));
            if index == 0 {
                ontology.add_axiom(Axiom::ObjectPropertyAssertion(r, a, b));
                if forbid_recognized {
                    ontology.add_axiom(Axiom::ClassAssertion(
                        Concept::not(Concept::named(recognized)),
                        a,
                    ));
                }
            }
        }
        ontology.add_axiom(Axiom::ClassAssertion(Concept::named(filler), b));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(s, b, c));
        // Preserve the actual recognition rules rather than eliminating the
        // named definition or dispatching a finite-model proposal.
        let compiled = CompiledOntology::compile_with_definition_elimination(ontology, false)
            .expect("compile positive recognition fixture");
        let mut reasoner = AlchReasoner::for_compiled(Arc::new(compiled));
        let report = reasoner.check_consistency_report();
        assert_eq!(
            report.verdict,
            if forbid_recognized {
                Consistency::Inconsistent
            } else {
                Consistency::Consistent
            }
        );
        assert_eq!(report.search_profile.branch_points, 0, "{report:?}");
    }
}
