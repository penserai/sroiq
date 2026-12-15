//! Mirror of `corpus/pizza/ontology.ofn` — the
//! Manchester-style Pizza fixture.
//!
//! See `corpus/pizza/README.md` for the canonical-facts known
//! divergence from HermiT and the regen workflow.

use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};

pub const NAME: &str = "pizza";
pub const NAMESPACE: &str = "http://sroiq-corpus/pizza#";

pub fn build() -> Ontology {
    let mut o = Ontology::new();
    let iri = |s: &str| format!("{NAMESPACE}{s}");

    let mut intern = |s: &str| {
        let name = iri(s);
        o.interner_mut().intern_concept(&name)
    };

    // Top-level food.
    let food = intern("Food");
    let pizza = intern("Pizza");
    let pizza_base = intern("PizzaBase");
    let pizza_topping = intern("PizzaTopping");
    let ice_cream = intern("IceCream");
    // Bases.
    let thin = intern("ThinAndCrispyBase");
    let deep = intern("DeepPanBase");
    // Topping families.
    let cheese = intern("CheeseTopping");
    let veg = intern("VegetableTopping");
    let meat = intern("MeatTopping");
    let fish = intern("FishTopping");
    let herb = intern("HerbSpiceTopping");
    // Specific toppings.
    let mozz = intern("MozzarellaTopping");
    let parm = intern("ParmesanTopping");
    let tomato = intern("TomatoTopping");
    let onion = intern("OnionTopping");
    let mushroom = intern("MushroomTopping");
    let jalapeno = intern("JalapenoPepperTopping");
    let pepperoni = intern("PepperoniTopping");
    let beef = intern("HotSpicedBeefTopping");
    let tuna = intern("TunaTopping");
    let anchovies = intern("AnchoviesTopping");
    // Pizza categories.
    let named_pizza = intern("NamedPizza");
    let margherita = intern("Margherita");
    let american_hot = intern("AmericanHot");
    let fiorentina = intern("Fiorentina");
    let veg_pizza = intern("VegetarianPizza");
    let meaty_pizza = intern("MeatyPizza");
    let cheesy_pizza = intern("CheesyPizza");
    // Roles.
    let has_ingredient = o.interner_mut().intern_role(&iri("hasIngredient"));
    let has_topping = o.interner_mut().intern_role(&iri("hasTopping"));
    let has_base = o.interner_mut().intern_role(&iri("hasBase"));

    // Food taxonomy.
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(pizza),
        Concept::named(food),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(pizza_base),
        Concept::named(food),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(pizza_topping),
        Concept::named(food),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(ice_cream),
        Concept::named(food),
    ));
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(pizza),
        Concept::named(pizza_base),
        Concept::named(pizza_topping),
        Concept::named(ice_cream),
    ]));

    // Bases.
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(thin),
        Concept::named(pizza_base),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(deep),
        Concept::named(pizza_base),
    ));
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(thin),
        Concept::named(deep),
    ]));

    // Topping families.
    for c in [cheese, veg, meat, fish, herb] {
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::named(pizza_topping),
        ));
    }
    o.add_axiom(Axiom::DisjointClasses(vec![
        Concept::named(cheese),
        Concept::named(veg),
        Concept::named(meat),
        Concept::named(fish),
        Concept::named(herb),
    ]));

    // Specific toppings.
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(mozz),
        Concept::named(cheese),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(parm),
        Concept::named(cheese),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(tomato),
        Concept::named(veg),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(onion),
        Concept::named(veg),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(mushroom),
        Concept::named(veg),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(jalapeno),
        Concept::named(veg),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(pepperoni),
        Concept::named(meat),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(beef),
        Concept::named(meat),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(tuna),
        Concept::named(fish),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(anchovies),
        Concept::named(fish),
    ));

    // Role hierarchy.
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(has_topping)),
        Role::Atomic(has_ingredient),
    ));
    o.add_axiom(Axiom::SubObjectPropertyOf(
        SubRoleExpression::Role(Role::Atomic(has_base)),
        Role::Atomic(has_ingredient),
    ));

    // NamedPizza ⊑ Pizza, Pizza ⊑ ∃hasBase.PizzaBase.
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(named_pizza),
        Concept::named(pizza),
    ));
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(pizza),
        Concept::exists(Role::Atomic(has_base), Concept::named(pizza_base)),
    ));

    // Margherita.
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(margherita),
        Concept::and([
            Concept::named(named_pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(mozz)),
            Concept::exists(Role::Atomic(has_topping), Concept::named(tomato)),
            Concept::forall(
                Role::Atomic(has_topping),
                Concept::or([Concept::named(mozz), Concept::named(tomato)]),
            ),
        ]),
    ]));

    // AmericanHot.
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(american_hot),
        Concept::and([
            Concept::named(named_pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(mozz)),
            Concept::exists(Role::Atomic(has_topping), Concept::named(tomato)),
            Concept::exists(Role::Atomic(has_topping), Concept::named(pepperoni)),
            Concept::exists(Role::Atomic(has_topping), Concept::named(jalapeno)),
            Concept::forall(
                Role::Atomic(has_topping),
                Concept::or([
                    Concept::named(mozz),
                    Concept::named(tomato),
                    Concept::named(pepperoni),
                    Concept::named(jalapeno),
                ]),
            ),
        ]),
    ]));

    // Fiorentina.
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(fiorentina),
        Concept::and([
            Concept::named(named_pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(mozz)),
            Concept::exists(Role::Atomic(has_topping), Concept::named(tomato)),
            Concept::exists(Role::Atomic(has_topping), Concept::named(parm)),
            Concept::forall(
                Role::Atomic(has_topping),
                Concept::or([
                    Concept::named(mozz),
                    Concept::named(tomato),
                    Concept::named(parm),
                ]),
            ),
        ]),
    ]));

    // VegetarianPizza ≡ Pizza ⊓ ∀hT.(Veg ⊔ Cheese).
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(veg_pizza),
        Concept::and([
            Concept::named(pizza),
            Concept::forall(
                Role::Atomic(has_topping),
                Concept::or([Concept::named(veg), Concept::named(cheese)]),
            ),
        ]),
    ]));

    // MeatyPizza ≡ Pizza ⊓ ∃hT.MeatTopping.
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(meaty_pizza),
        Concept::and([
            Concept::named(pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(meat)),
        ]),
    ]));

    // CheesyPizza ≡ Pizza ⊓ ∃hT.CheeseTopping.
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(cheesy_pizza),
        Concept::and([
            Concept::named(pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(cheese)),
        ]),
    ]));

    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parity_with_ofn_axiom_count() {
        let o = build();
        // 4 SubClassOf (food taxonomy) + 1 DisjointClasses
        // + 2 SubClassOf (bases) + 1 DisjointClasses
        // + 5 SubClassOf (topping families) + 1 DisjointClasses
        // + 10 SubClassOf (specific toppings)
        // + 2 SubObjectPropertyOf
        // + 2 SubClassOf (NamedPizza ⊑ Pizza, Pizza ⊑ ∃hasBase)
        // + 6 EquivalentClasses
        // = 34 axioms total.
        assert_eq!(o.len(), 34);
    }
}
