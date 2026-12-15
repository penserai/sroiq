//! A canonical class cycle does not identify an existential witness with its
//! predecessor. A genuine reflexive role provides the contrasting case.
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::ReasonerSession;
use std::collections::BTreeSet;

#[test]
fn classification_distinguishes_same_class_from_same_object() {
    for reflexive in [false, true] {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(a), Concept::exists(r, Concept::named(a))),
            Axiom::SubClassOf(Concept::named(a), Concept::forall(r, Concept::named(b))),
            Axiom::SubClassOf(Concept::exists(r, Concept::named(b)), Concept::named(c)),
        ]);
        if reflexive {
            o.add_axiom(Axiom::ReflexiveObjectProperty(r));
        }
        let session = ReasonerSession::from_ontology(o).unwrap();
        let h = session.classify().unwrap();
        let mut reached = BTreeSet::new();
        let mut pending = vec![a];
        while let Some(class) = pending.pop() {
            if !reached.insert(class) {
                continue;
            }
            pending.extend(
                h.direct_subsumptions
                    .iter()
                    .filter_map(|&(sub, sup)| (sub == class).then_some(sup)),
            );
            for group in &h.equivalence_classes {
                if group.contains(&class) {
                    pending.extend(group.iter().copied());
                }
            }
        }
        assert_eq!(reached.contains(&b), reflexive);
        assert!(reached.contains(&c));
        assert!(!h.unsatisfiable.contains(&a));
        assert_eq!(
            session.is_named_subsumed_by(a, b).unwrap().holds(),
            reflexive
        );
    }
}
