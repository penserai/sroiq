//! Absorbed definitions can leave an entailed name absent from root labels.
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::ForallMode;
use sroiq_tableau::services::{ClassifyAlgo, classify_with_algo_forall_merge};

#[test]
fn classification_recognizes_a_more_specific_universal_restriction() {
    let mut o = Ontology::new();
    let r = Role::Atomic(o.interner_mut().intern_role("topping"));
    let pizza = o.interner_mut().intern_concept("Pizza");
    let vegetarian = o.interner_mut().intern_concept("Vegetarian");
    let margherita = o.interner_mut().intern_concept("Margherita");
    let cheese = o.interner_mut().intern_concept("Cheese");
    let mozzarella = o.interner_mut().intern_concept("Mozzarella");
    o.add_axiom(Axiom::SubClassOf(
        Concept::Named(mozzarella),
        Concept::Named(cheese),
    ));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::Named(vegetarian),
        Concept::and([
            Concept::Named(pizza),
            Concept::Forall(r, Box::new(Concept::Named(cheese))),
        ]),
    ]));
    o.add_axiom(Axiom::SubClassOf(
        Concept::Named(margherita),
        Concept::and([
            Concept::Named(pizza),
            Concept::Forall(r, Box::new(Concept::Named(mozzarella))),
        ]),
    ));
    for mode in [ForallMode::FullBfs, ForallMode::Incremental] {
        let matrix =
            classify_with_algo_forall_merge(&o, ClassifyAlgo::Matrix, mode, false).unwrap();
        let optimized =
            classify_with_algo_forall_merge(&o, ClassifyAlgo::EnhancedTraversal, mode, true)
                .unwrap();
        assert!(
            matrix
                .direct_subsumptions
                .contains(&(margherita, vegetarian))
        );
        assert_eq!(optimized.direct_subsumptions, matrix.direct_subsumptions);
        assert_eq!(optimized.unsatisfiable, matrix.unsatisfiable);
    }
}
