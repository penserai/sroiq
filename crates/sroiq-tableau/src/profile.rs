//! OWL 2 profile detection (PLAN §3 Phase 6).
//!
//! Recognises which OWL 2 profile a given ontology lies in. The
//! immediately useful profile is **EL** — OWL 2 EL has a
//! polynomial-time completion-rule classifier (Baader/Brandt/Lutz
//! 2005; ELK 2011) and is the home of every biomedical ontology
//! anyone cares about (SNOMED CT, NCI Thesaurus, large fragments of
//! Gene Ontology). Detecting the profile lets the service layer
//! route classification to the matching fast path instead of always
//! using the full SROIQ tableau.
//!
//! Other profiles (RL, QL) are recognised here too even though we
//! don't yet have dedicated reasoners for them — the predicates are
//! cheap to write and the API is symmetric.
//!
//! Profile membership is **purely syntactic**: an axiom-by-axiom
//! and concept-by-concept walk, no reasoner round-trip. A `false`
//! result is *conservative* — the ontology might be semantically
//! equivalent to a profile-bound one, but we report what's
//! syntactically there.

use sroiq_syntax::{Axiom, Concept, Ontology, Role, SubRoleExpression};

/// The OWL 2 profile a syntactic classifier can recognise.
///
/// Profiles are *not* nested as a strict lattice — for example,
/// EL and QL are incomparable on disjointness axioms — so this enum
/// flags all matching profiles. Use [`detect_profiles`] to compute.
#[derive(Copy, Clone, Eq, PartialEq, Debug, Default)]
pub struct Profiles {
    /// OWL 2 EL: existential restrictions, conjunction, ⊥, role chains
    /// in RBox. Polynomial-time classification via completion rules.
    pub el: bool,
    /// OWL 2 RL: forward-chaining rule-shaped fragment. Decidable in
    /// PTIME via Datalog rewriting.
    pub rl: bool,
    /// OWL 2 QL: query rewriting fragment. Subsumption in AC0 over
    /// the data; supports CQ answering via SQL-style rewrites.
    pub ql: bool,
}

impl Profiles {
    /// `true` iff the ontology lies in *some* profile.
    pub fn any(&self) -> bool {
        self.el || self.rl || self.ql
    }
}

// ---------------------------------------------------------------- EL

/// `true` iff `c` is a concept expression in OWL 2 EL syntax.
///
/// EL allows: ⊤, ⊥, named classes, nominals `{a}`, conjunction `⊓`,
/// existential restrictions `∃R.C`, and `∃R.Self`. Everything else
/// (disjunction, general negation, universal restrictions, number
/// restrictions, inverse roles in restrictions) is excluded.
pub fn is_concept_in_el(c: &Concept) -> bool {
    match c {
        Concept::Top | Concept::Bottom | Concept::Named(_) => true,
        Concept::And(parts) => parts.iter().all(is_concept_in_el),
        Concept::Exists(r, inner) => is_role_in_el(*r) && is_concept_in_el(inner),
        // OWL 2 EL spec also admits Nominal({a}) and HasSelf(R), but
        // the v1 EL classifier's `normalize` cannot decompose either:
        // they hit `name_or_fresh`'s catch-all arm and recurse
        // forever. Reporting them as out-of-EL routes such axioms
        // through the SROIQ tableau (correct, just slower) and
        // protects the strict / relaxed classify entry points from
        // stack-overflow on real-world ABox-heavy DL ontologies that
        // mix in a few `HasSelf` or `{nominal}` constraints
        // (OWL2Bench-DL is the motivating case).
        Concept::Nominal(_) | Concept::HasSelf(_) => false,
        Concept::Or(_)
        | Concept::Not(_)
        | Concept::Forall(_, _)
        | Concept::AtLeast(_, _, _)
        | Concept::AtMost(_, _, _)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

/// `true` iff `r` is a role expression in OWL 2 EL syntax.
///
/// EL roles are atomic only — no inverses, no universal role.
pub fn is_role_in_el(r: Role) -> bool {
    matches!(r, Role::Atomic(_))
}

/// `true` iff `axiom` is in OWL 2 EL syntax.
pub fn is_axiom_in_el(axiom: &Axiom) -> bool {
    match axiom {
        Axiom::SubClassOf(lhs, rhs) => is_concept_in_el(lhs) && is_concept_in_el(rhs),
        Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
            parts.iter().all(is_concept_in_el)
        }
        Axiom::SubObjectPropertyOf(lhs, rhs) => {
            let lhs_ok = match lhs {
                SubRoleExpression::Role(r) => is_role_in_el(*r),
                SubRoleExpression::Chain(rs) => rs.iter().all(|r| is_role_in_el(*r)),
            };
            // `SubObjectPropertyOf(_, owl:topObjectProperty)` is a semantic tautology.
            lhs_ok && (is_role_in_el(*rhs) || *rhs == Role::Top)
        }
        Axiom::EquivalentObjectProperties(rs) => rs.iter().all(|r| is_role_in_el(*r)),
        Axiom::TransitiveObjectProperty(r) | Axiom::ReflexiveObjectProperty(r) => is_role_in_el(*r),
        Axiom::ObjectPropertyDomain(r, c) | Axiom::ObjectPropertyRange(r, c) => {
            is_role_in_el(*r) && is_concept_in_el(c)
        }
        Axiom::ClassAssertion(c, _) => is_concept_in_el(c),
        Axiom::ObjectPropertyAssertion(r, _, _) => is_role_in_el(*r),
        Axiom::SameIndividual(_) | Axiom::DifferentIndividuals(_) => true,
        // The rest are explicitly outside EL.
        Axiom::DisjointObjectProperties(_)
        | Axiom::InverseObjectProperties(_, _)
        | Axiom::FunctionalObjectProperty(_)
        | Axiom::InverseFunctionalObjectProperty(_)
        | Axiom::IrreflexiveObjectProperty(_)
        | Axiom::SymmetricObjectProperty(_)
        | Axiom::AsymmetricObjectProperty(_)
        | Axiom::NegativeObjectPropertyAssertion(_, _, _)
        | Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::DataPropertyDomain(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(..)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(..)
        | Axiom::DisjointDataProperties(..)
        | Axiom::DatatypeDefinition(..)
        | Axiom::HasKey(..)
        | Axiom::DlSafeRule(..) => false,
    }
}

/// `true` iff every axiom in `ontology` is in EL.
pub fn is_in_el(ontology: &Ontology) -> bool {
    ontology.axioms().all(|(_, a)| is_axiom_in_el(a))
}

/// Split an ontology into its EL-eligible subset and the non-EL
/// residue. The EL subset is returned as a fresh `Ontology` that
/// shares the original's interner content (cloned, not aliased), so
/// concept / role / individual IDs remain stable across the split.
/// The residue is a `Vec<Axiom>` for downstream inspection or
/// fallback handling.
///
/// Used by [`crate::services::ReasonerSession::classify_relaxed_el`]
/// to mirror ELK's behaviour on real-world OBO ontologies: a few
/// non-EL axioms (disjunction inside an existential, inverse
/// properties, etc.) shouldn't poison the entire classification —
/// the relaxed mode reports the EL-derivable subsumptions and logs
/// the ignored residue for the caller to inspect.
pub fn partition_into_el(ontology: &Ontology) -> (Ontology, Vec<Axiom>) {
    let mut el_subset = Ontology::with_interner(ontology.interner().clone());
    let mut residue: Vec<Axiom> = Vec::new();
    for (_aid, axiom) in ontology.axioms() {
        if is_axiom_in_el(axiom) {
            el_subset.add_axiom(axiom.clone());
        } else {
            residue.push(axiom.clone());
        }
    }
    (el_subset, residue)
}

// ---------------------------------------------------------------- RL

/// `true` iff `axiom` is in OWL 2 RL syntax.
///
/// OWL 2 RL splits class expressions into "subClass" and
/// "superClass" forms — a SubClassOf axiom must have a subClass-form
/// LHS and a superClass-form RHS. The forms are dual-restricted:
/// subClass allows ∃R.C with subClass C, but disallows ∀R.C; the
/// superClass form is the reverse. For brevity we approximate:
/// recognise only axioms whose LHS / RHS are both in the
/// intersection (the "core" RL fragment). Full RL needs the
/// position-aware predicate; that's a follow-up.
pub fn is_axiom_in_rl(axiom: &Axiom) -> bool {
    match axiom {
        Axiom::SubClassOf(lhs, rhs) => is_concept_in_rl_sub(lhs) && is_concept_in_rl_sup(rhs),
        Axiom::EquivalentClasses(parts) => parts.iter().all(is_concept_in_rl_eq),
        Axiom::DisjointClasses(parts) => parts.iter().all(is_concept_in_rl_sub),
        // RL allows the full role hierarchy.
        Axiom::SubObjectPropertyOf(_, _)
        | Axiom::EquivalentObjectProperties(_)
        | Axiom::DisjointObjectProperties(_)
        | Axiom::InverseObjectProperties(_, _)
        | Axiom::TransitiveObjectProperty(_)
        | Axiom::FunctionalObjectProperty(_)
        | Axiom::InverseFunctionalObjectProperty(_)
        | Axiom::IrreflexiveObjectProperty(_)
        | Axiom::SymmetricObjectProperty(_)
        | Axiom::AsymmetricObjectProperty(_) => true,
        Axiom::ReflexiveObjectProperty(_) => false,
        Axiom::ObjectPropertyDomain(_, c) => is_concept_in_rl_sup(c),
        Axiom::ObjectPropertyRange(_, c) => is_concept_in_rl_sup(c),
        Axiom::ClassAssertion(c, _) => is_concept_in_rl_sub(c),
        Axiom::ObjectPropertyAssertion(_, _, _)
        | Axiom::NegativeObjectPropertyAssertion(_, _, _)
        | Axiom::SameIndividual(_)
        | Axiom::DifferentIndividuals(_)
        | Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::DataPropertyDomain(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(..)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(..)
        | Axiom::DisjointDataProperties(..) => true,

        Axiom::HasKey(c, _, _) => is_concept_in_rl_sub(c),
        Axiom::DatatypeDefinition(..) | Axiom::DlSafeRule(..) => false,
    }
}

fn is_concept_in_rl_sub(c: &Concept) -> bool {
    match c {
        Concept::Top => false,
        Concept::Bottom | Concept::Named(_) | Concept::Nominal(_) => true,
        Concept::And(parts) => parts.iter().all(is_concept_in_rl_sub),
        Concept::Or(parts) => parts.iter().all(is_concept_in_rl_sub),
        // W3C OWL 2 RL `subObjectSomeValuesFrom` permits both `subClassExpression`
        // and `owl:Thing` (`cls-svf1` / `cls-svf2`).
        Concept::Exists(_, inner) => {
            matches!(inner.as_ref(), Concept::Top) || is_concept_in_rl_sub(inner)
        }
        // Other constructors not allowed in RL subClass position.
        _ => false,
    }
}

fn is_concept_in_rl_sup(c: &Concept) -> bool {
    match c {
        Concept::Top | Concept::Bottom | Concept::Named(_) | Concept::Nominal(_) => true,
        Concept::And(parts) => parts.iter().all(is_concept_in_rl_sup),
        Concept::Not(inner) => is_concept_in_rl_sub(inner),
        Concept::Forall(_, inner) => is_concept_in_rl_sup(inner),
        Concept::AtMost(0 | 1, _, inner) => {
            matches!(inner.as_ref(), Concept::Top) || is_concept_in_rl_sub(inner)
        }
        // ObjectHasValue: `∃R.{a}` — a singleton-nominal inner is
        // the W3C-compliant superClass shape. Bare `∃R.C` with a
        // *non-nominal* inner is NOT in OWL 2 RL superClass
        // position and stays rejected.
        Concept::Exists(_, inner) => matches!(inner.as_ref(), Concept::Nominal(_)),
        _ => false,
    }
}

fn is_concept_in_rl_eq(c: &Concept) -> bool {
    is_concept_in_rl_sub(c) && is_concept_in_rl_sup(c)
}

/// `true` iff every axiom in `ontology` is in OWL 2 RL syntax.
pub fn is_in_rl(ontology: &Ontology) -> bool {
    ontology.axioms().all(|(_, a)| is_axiom_in_rl(a))
}

// ---------------------------------------------------------------- QL

/// `true` iff `axiom` is in OWL 2 QL syntax.
///
/// QL allows: atomic concepts, nominals, conjunction (only on RHS
/// of subClass position), inverse roles, simple role hierarchies
/// (no chains, no transitivity). Disjointness and assertions are
/// allowed.
pub fn is_axiom_in_ql(axiom: &Axiom) -> bool {
    match axiom {
        Axiom::SubClassOf(lhs, rhs) => is_concept_in_ql_sub(lhs) && is_concept_in_ql_sup(rhs),
        Axiom::EquivalentClasses(parts) => parts.iter().all(is_concept_in_ql_eq),
        Axiom::DisjointClasses(parts) => parts.iter().all(is_concept_in_ql_sub),
        Axiom::SubObjectPropertyOf(lhs, _) => match lhs {
            SubRoleExpression::Role(_) => true,
            SubRoleExpression::Chain(_) => false,
        },
        Axiom::EquivalentObjectProperties(_)
        | Axiom::DisjointObjectProperties(_)
        | Axiom::InverseObjectProperties(_, _)
        | Axiom::SymmetricObjectProperty(_)
        | Axiom::AsymmetricObjectProperty(_)
        | Axiom::IrreflexiveObjectProperty(_)
        | Axiom::ReflexiveObjectProperty(_) => true,
        Axiom::TransitiveObjectProperty(_)
        | Axiom::FunctionalObjectProperty(_)
        | Axiom::InverseFunctionalObjectProperty(_) => false,
        Axiom::ObjectPropertyDomain(_, c) | Axiom::ObjectPropertyRange(_, c) => {
            is_concept_in_ql_sup(c)
        }
        Axiom::ClassAssertion(c, _) => is_concept_in_ql_sub(c),
        Axiom::ObjectPropertyAssertion(_, _, _)
        | Axiom::NegativeObjectPropertyAssertion(_, _, _) => true,
        Axiom::SameIndividual(_) => false,
        Axiom::DifferentIndividuals(_) => true,

        Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::DataPropertyDomain(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(..)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(..)
        | Axiom::DisjointDataProperties(..)
        | Axiom::DatatypeDefinition(..)
        | Axiom::HasKey(..)
        | Axiom::DlSafeRule(..) => false,
    }
}

fn is_concept_in_ql_sub(c: &Concept) -> bool {
    match c {
        Concept::Top | Concept::Named(_) | Concept::Nominal(_) => true,

        Concept::Bottom
        | Concept::Not(_)
        | Concept::And(_)
        | Concept::Or(_)
        | Concept::Exists(..)
        | Concept::Forall(..)
        | Concept::AtLeast(..)
        | Concept::AtMost(..)
        | Concept::HasSelf(..)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

fn is_concept_in_ql_sup(c: &Concept) -> bool {
    match c {
        Concept::Top | Concept::Named(_) | Concept::Nominal(_) => true,
        Concept::Not(inner) => is_concept_in_ql_sub(inner),
        Concept::Exists(_, inner) => matches!(inner.as_ref(), Concept::Top),
        Concept::And(parts) => parts.iter().all(is_concept_in_ql_sup),

        Concept::Bottom
        | Concept::Or(_)
        | Concept::Forall(..)
        | Concept::AtLeast(..)
        | Concept::AtMost(..)
        | Concept::HasSelf(..)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

fn is_concept_in_ql_eq(c: &Concept) -> bool {
    is_concept_in_ql_sub(c) && is_concept_in_ql_sup(c)
}

/// `true` iff every axiom in `ontology` is in OWL 2 QL syntax.
pub fn is_in_ql(ontology: &Ontology) -> bool {
    ontology.axioms().all(|(_, a)| is_axiom_in_ql(a))
}

// ---------------------------------------------------------------- public

/// Compute every OWL 2 profile flag that holds for `ontology`.
pub fn detect_profiles(ontology: &Ontology) -> Profiles {
    Profiles {
        el: is_in_el(ontology),
        rl: is_in_rl(ontology),
        ql: is_in_ql(ontology),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::ConceptName;

    fn cn(o: &mut Ontology, name: &str) -> ConceptName {
        o.interner_mut().intern_concept(name)
    }

    #[test]
    fn empty_ontology_is_in_every_profile() {
        let o = Ontology::new();
        assert!(is_in_el(&o));
        assert!(is_in_rl(&o));
        assert!(is_in_ql(&o));
    }

    #[test]
    fn simple_subclass_chain_is_el() {
        // A ⊑ B, B ⊑ C, A ⊑ ∃R.C — pure EL.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(c)),
        ));
        assert!(is_in_el(&o));
    }

    #[test]
    fn disjunction_breaks_el() {
        // A ⊑ B ⊔ C — disjunctions aren't in EL.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        assert!(!is_in_el(&o));
    }

    #[test]
    fn negation_breaks_el() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::not(Concept::named(b)),
        ));
        assert!(!is_in_el(&o));
    }

    #[test]
    fn forall_breaks_el() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(Role::Atomic(r), Concept::named(b)),
        ));
        assert!(!is_in_el(&o));
    }

    #[test]
    fn inverse_role_breaks_el() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("R");
        // ∃R⁻.B in the RHS is not in EL.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Inverse(r), Concept::named(b)),
        ));
        assert!(!is_in_el(&o));
    }

    #[test]
    fn role_chain_is_in_el() {
        let mut o = Ontology::new();
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let s = o.interner_mut().intern_role("S");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
            Role::Atomic(s),
        ));
        assert!(is_in_el(&o));
    }

    #[test]
    fn functional_role_breaks_el() {
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r)));
        assert!(!is_in_el(&o));
    }

    #[test]
    fn detect_profiles_returns_each_flag() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let profs = detect_profiles(&o);
        // A ⊑ B is the universal common-denominator axiom — in
        // every profile.
        assert!(profs.el);
        assert!(profs.rl);
        assert!(profs.ql);
        assert!(profs.any());
    }

    #[test]
    fn existentials_toy_constructor_is_in_el() {
        // EquivalentClasses(HasFriend, Person ⊓ ∃hasFriend.Person) — EL.
        let mut o = Ontology::new();
        let person = cn(&mut o, "Person");
        let has_friend = cn(&mut o, "HasFriend");
        let r = o.interner_mut().intern_role("hasFriend");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(has_friend),
            Concept::and([
                Concept::named(person),
                Concept::exists(Role::Atomic(r), Concept::named(person)),
            ]),
        ]));
        assert!(is_in_el(&o));
    }

    #[test]
    fn profile_detector_rejects_datatype_definition_from_rl() {
        use sroiq_syntax::datatype::{DataRange, Datatype};
        let mut o = Ontology::new();
        // DatatypeDefinition(Integer ≡ Complement(String))
        o.add_axiom(Axiom::DatatypeDefinition(
            Datatype::Integer,
            DataRange::Complement(Box::new(DataRange::Datatype(Datatype::String))),
        ));
        assert!(!is_in_rl(&o));
    }
}
