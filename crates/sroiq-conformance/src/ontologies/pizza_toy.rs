//! Pizza-toy fixture — a real-world-shaped ontology that
//! exercises full SROIQ semantics on a small enough scale to
//! curate `expected.txt` by hand.
//!
//! Covers:
//! - Multi-level concept hierarchy (Pizza ▷ NamedPizza ▷
//!   Margherita / AmericanHot).
//! - DisjointClasses of three siblings.
//! - Equivalent class with intersection + multiple existentials
//!   (`Margherita ≡ NamedPizza ⊓ ∃hasTopping.Mozzarella ⊓
//!    ∃hasTopping.Tomato`).
//! - Sub-property axiom (`hasSpicyTopping ⊑ hasTopping`).
//!
//! All axioms are in OWL 2 EL, so this fixture exercises the EL
//! fast-path classifier alongside the SROIQ tableau as a
//! correctness check.

use sroiq_syntax::{Axiom, Concept, Ontology, Role};

pub const NAME: &str = "pizza-toy";
pub const NAMESPACE: &str = "http://sroiq-corpus/pizza-toy#";

pub fn build() -> Ontology {
    let mut o = Ontology::new();
    let iri = |s: &str| format!("{NAMESPACE}{s}");

    let pizza = o.interner_mut().intern_concept(&iri("Pizza"));
    let named_pizza = o.interner_mut().intern_concept(&iri("NamedPizza"));
    let margherita = o.interner_mut().intern_concept(&iri("Margherita"));
    let american_hot = o.interner_mut().intern_concept(&iri("AmericanHot"));
    let topping = o.interner_mut().intern_concept(&iri("Topping"));
    let cheese = o.interner_mut().intern_concept(&iri("CheeseTopping"));
    let veg = o.interner_mut().intern_concept(&iri("VegetableTopping"));
    let meat = o.interner_mut().intern_concept(&iri("MeatTopping"));
    let spicy = o.interner_mut().intern_concept(&iri("SpicyTopping"));
    let mozzarella = o.interner_mut().intern_concept(&iri("Mozzarella"));
    let tomato = o.interner_mut().intern_concept(&iri("Tomato"));
    let pepperoni = o.interner_mut().intern_concept(&iri("Pepperoni"));
    let jalapeno = o.interner_mut().intern_concept(&iri("Jalapeno"));
    let has_topping = o.interner_mut().intern_role(&iri("hasTopping"));
    let has_spicy_topping = o.interner_mut().intern_role(&iri("hasSpicyTopping"));

    // Concept hierarchy.
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(named_pizza),
        Concept::named(pizza),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(margherita),
        Concept::named(named_pizza),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(american_hot),
        Concept::named(named_pizza),
    ));

    // Topping kinds.
    for c in [cheese, veg, meat, spicy] {
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::named(topping),
        ));
    }
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(mozzarella),
        Concept::named(cheese),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(tomato),
        Concept::named(veg),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(pepperoni),
        Concept::named(meat),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(pepperoni),
        Concept::named(spicy),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(jalapeno),
        Concept::named(veg),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(jalapeno),
        Concept::named(spicy),
    ));

    // Cheese / vegetable / meat toppings are pairwise disjoint.
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(cheese),
        Concept::named(veg),
        Concept::named(meat),
    ]));

    // Sub-property: spicy topping is a kind of topping.
    o.add_axiom(Axiom::SubObjectPropertyOf(
        sroiq_syntax::SubRoleExpression::Role(Role::Atomic(has_spicy_topping)),
        Role::Atomic(has_topping),
    ));

    // Definitions: Margherita and AmericanHot via toppings.
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(margherita),
        Concept::and([
            Concept::named(named_pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(mozzarella)),
            Concept::exists(Role::Atomic(has_topping), Concept::named(tomato)),
        ]),
    ]));
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(american_hot),
        Concept::and([
            Concept::named(named_pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(mozzarella)),
            Concept::exists(Role::Atomic(has_topping), Concept::named(pepperoni)),
            Concept::exists(Role::Atomic(has_topping), Concept::named(jalapeno)),
        ]),
    ]));

    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_yields_the_expected_axiom_count() {
        let o = build();
        // 13 SubClassOf + 1 DisjointClasses + 1 SubObjectPropertyOf
        // + 2 EquivalentClasses = 17 axioms.
        assert_eq!(o.len(), 17);
    }

    #[test]
    fn parity_with_ofn_constants() {
        let o = build();
        let i = o.interner();
        let iri = |s: &str| format!("{NAMESPACE}{s}");
        for n in [
            "Pizza",
            "NamedPizza",
            "Margherita",
            "AmericanHot",
            "Topping",
            "CheeseTopping",
            "VegetableTopping",
            "MeatTopping",
            "SpicyTopping",
            "Mozzarella",
            "Tomato",
            "Pepperoni",
            "Jalapeno",
        ] {
            assert!(i.get_concept(&iri(n)).is_some(), "missing {n}");
        }
        for r in ["hasTopping", "hasSpicyTopping"] {
            assert!(i.get_role(&iri(r)).is_some(), "missing role {r}");
        }
    }
}
