//! Mirror of `corpus/existentials-toy/ontology.ofn`.
//!
//! Adds an existential restriction and a class equivalence so the structural
//! transformer's `Definition::Exists` path is exercised end-to-end.

use sroiq_syntax::{Axiom, Concept, Ontology, Role};

pub const NAME: &str = "existentials-toy";
pub const NAMESPACE: &str = "http://sroiq-corpus/existentials-toy#";

pub fn build() -> Ontology {
    let mut o = Ontology::new();
    let iri = |s: &str| format!("{NAMESPACE}{s}");

    let person = o.interner_mut().intern_concept(&iri("Person"));
    let has_friend_class = o.interner_mut().intern_concept(&iri("HasFriend"));
    let has_friend = o.interner_mut().intern_role(&iri("hasFriend"));
    let alice = o.interner_mut().intern_individual(&iri("alice"));
    let bob = o.interner_mut().intern_individual(&iri("bob"));
    let carol = o.interner_mut().intern_individual(&iri("carol"));

    // EquivalentClasses(:HasFriend
    //   ObjectIntersectionOf(:Person ObjectSomeValuesFrom(:hasFriend :Person)))
    o.add_axiom(Axiom::EquivalentClasses(vec![
        Concept::named(has_friend_class),
        Concept::and([
            Concept::named(person),
            Concept::exists(Role::Atomic(has_friend), Concept::named(person)),
        ]),
    ]));

    // ClassAssertion(:Person :alice)
    o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
    // ClassAssertion(:Person :bob)
    o.add_axiom(Axiom::ClassAssertion(Concept::named(person), bob));
    // ClassAssertion(:Person :carol)
    o.add_axiom(Axiom::ClassAssertion(Concept::named(person), carol));
    // ObjectPropertyAssertion(:hasFriend :alice :bob)
    o.add_axiom(Axiom::ObjectPropertyAssertion(
        Role::Atomic(has_friend),
        alice,
        bob,
    ));

    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_yields_five_axioms() {
        let o = build();
        assert_eq!(o.len(), 5);
    }

    #[test]
    fn parity_with_ofn() {
        let o = build();
        let i = o.interner();
        let iri = |s: &str| format!("{NAMESPACE}{s}");
        assert_eq!(i.concept_count(), 2);
        assert_eq!(i.role_count(), 1);
        assert_eq!(i.individual_count(), 3);
        assert!(i.get_concept(&iri("Person")).is_some());
        assert!(i.get_concept(&iri("HasFriend")).is_some());
        assert!(i.get_role(&iri("hasFriend")).is_some());
    }
}
