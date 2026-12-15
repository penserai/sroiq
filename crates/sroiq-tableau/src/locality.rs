//! Locality-based module extraction (PLAN §3 Phase 6).
//!
//! Following Cuenca Grau, Horrocks, Kazakov, Sattler 2008 (*Modular
//! Reuse of Ontologies: Theory and Practice*). The classification
//! and instance-checking workhorses each ask the reasoner the same
//! question against a different signature; if we can find a small
//! `M ⊆ O` such that `M ⊨ ψ ⇔ O ⊨ ψ` for every entailment `ψ` whose
//! signature is contained in the seed, the per-query reasoner cost
//! drops from `O(|O|)` to `O(|M|)`. For SNOMED-shaped ontologies the
//! module is typically a few hundred axioms vs. hundreds of
//! thousands.
//!
//! # ⊥-locality
//!
//! An axiom `α` is **⊥-local with respect to `Σ`** iff under the
//! syntactic substitution that maps every concept and role name not
//! in `Σ` to `⊥`, `α` becomes a tautology. Locality is **purely
//! syntactic** — no reasoner round-trip needed — so the locality
//! check is cheap.
//!
//! Two recursive predicates encode the substitution outcome:
//! - [`is_locally_bot`] — `C` is provably empty under the substitution.
//! - [`is_locally_top`] — `C` is provably the universe under the
//!   substitution.
//!
//! Axiom-level locality reduces to these on the constituent concepts.
//! See the module's `cases::*` tests for one example per concept
//! constructor.
//!
//! # Module extraction
//!
//! Starting from a seed signature `Σ`, the module is the smallest
//! subset `M ⊆ O` such that `O \ M` is ⊥-local w.r.t.
//! `Σ ∪ Sig(M)`. Computed by a fixed point: in each pass, scan the
//! axioms not yet in `M` and pull in any non-local axiom (extending
//! the working signature with its symbols). Iterate until no axiom
//! is added.
//!
//! # Determinism
//!
//! Iteration is in [`AxiomId`] order so the returned module is
//! byte-identical across runs for a fixed input.

use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, DataPropertyName, FxSet, IndividualName, Ontology, Role,
    RoleName, SubRoleExpression,
};
use std::collections::BTreeSet;

// ---------------------------------------------------------------- Signature

/// The set of named symbols a query is interested in. Module
/// extraction starts from this seed and grows it with the symbols of
/// every non-local axiom pulled into the module.
///
/// Storing concept / role / individual sets separately keeps the
/// locality check `O(1)` per "is this name in Σ?" lookup, and lets
/// callers seed any combination (e.g. just concepts for `classify`,
/// or concepts + an individual for `is_instance_of`).
#[derive(Clone, Debug, Default)]
pub struct Signature {
    pub concepts: FxSet<ConceptName>,
    pub roles: FxSet<RoleName>,
    pub properties: FxSet<DataPropertyName>,
    pub individuals: FxSet<IndividualName>,
}

impl Signature {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_concept(mut self, c: ConceptName) -> Self {
        self.concepts.insert(c);
        self
    }

    pub fn add_concept(&mut self, c: ConceptName) {
        self.concepts.insert(c);
    }

    pub fn add_role(&mut self, r: RoleName) {
        self.roles.insert(r);
    }

    pub fn add_property(&mut self, p: DataPropertyName) {
        self.properties.insert(p);
    }

    pub fn add_individual(&mut self, i: IndividualName) {
        self.individuals.insert(i);
    }

    pub fn has_concept(&self, c: ConceptName) -> bool {
        self.concepts.contains(&c)
    }

    pub fn has_role(&self, r: Role) -> bool {
        match r {
            Role::Atomic(name) | Role::Inverse(name) => self.roles.contains(&name),
            // The universal role `U` denotes the cross-product of the
            // domain — never empty in any non-trivial interpretation,
            // so it's "in the signature" for locality purposes.
            Role::Top => true,
        }
    }

    pub fn has_property(&self, p: DataPropertyName) -> bool {
        self.properties.contains(&p)
    }

    pub fn has_individual(&self, i: IndividualName) -> bool {
        self.individuals.contains(&i)
    }

    /// Extend `self` with every concept / role / individual mentioned
    /// in `axiom`.
    pub fn extend_with_axiom(&mut self, axiom: &Axiom) {
        match axiom {
            Axiom::SubClassOf(lhs, rhs) => {
                self.extend_with_concept(lhs);
                self.extend_with_concept(rhs);
            }
            Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
                for c in parts {
                    self.extend_with_concept(c);
                }
            }
            Axiom::SubObjectPropertyOf(lhs, rhs) => {
                self.extend_with_sub_role(lhs);
                self.extend_with_role(*rhs);
            }
            Axiom::EquivalentObjectProperties(rs) | Axiom::DisjointObjectProperties(rs) => {
                for r in rs {
                    self.extend_with_role(*r);
                }
            }
            Axiom::InverseObjectProperties(a, b) => {
                self.extend_with_role(*a);
                self.extend_with_role(*b);
            }
            Axiom::ObjectPropertyDomain(r, c) | Axiom::ObjectPropertyRange(r, c) => {
                self.extend_with_role(*r);
                self.extend_with_concept(c);
            }
            Axiom::FunctionalObjectProperty(r)
            | Axiom::InverseFunctionalObjectProperty(r)
            | Axiom::ReflexiveObjectProperty(r)
            | Axiom::IrreflexiveObjectProperty(r)
            | Axiom::SymmetricObjectProperty(r)
            | Axiom::AsymmetricObjectProperty(r)
            | Axiom::TransitiveObjectProperty(r) => {
                self.extend_with_role(*r);
            }
            Axiom::ClassAssertion(c, ind) => {
                self.extend_with_concept(c);
                self.individuals.insert(*ind);
            }
            Axiom::ObjectPropertyAssertion(r, a, b)
            | Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
                self.extend_with_role(*r);
                self.individuals.insert(*a);
                self.individuals.insert(*b);
            }
            Axiom::SameIndividual(parts) | Axiom::DifferentIndividuals(parts) => {
                for i in parts {
                    self.individuals.insert(*i);
                }
            }

            // --- Datatypes (Phase 10 integration) -------------------------
            Axiom::DataPropertyAssertion(p, a, _)
            | Axiom::NegativeDataPropertyAssertion(p, a, _) => {
                self.properties.insert(*p);
                self.individuals.insert(*a);
            }
            Axiom::DataPropertyDomain(p, c) => {
                self.properties.insert(*p);
                self.extend_with_concept(c);
            }
            Axiom::DataPropertyRange(p, _) | Axiom::FunctionalDataProperty(p) => {
                self.properties.insert(*p);
            }
            Axiom::SubDataPropertyOf(sub, sup) => {
                self.properties.insert(*sub);
                self.properties.insert(*sup);
            }
            Axiom::EquivalentDataProperties(ps) | Axiom::DisjointDataProperties(ps) => {
                for p in ps {
                    self.properties.insert(*p);
                }
            }
            Axiom::DatatypeDefinition(..) => {
                // Datatype names are not part of the SROIQ signature in this
                // implementation (they are global/built-in).
            }
            Axiom::HasKey(class, roles, dprops) => {
                self.extend_with_concept(class);
                for r in roles {
                    self.extend_with_role(*r);
                }
                for p in dprops {
                    self.properties.insert(*p);
                }
            }
            Axiom::DlSafeRule(rule) => {
                for atom in rule.body.iter().chain(&rule.head) {
                    match atom {
                        sroiq_syntax::Atom::Concept { c, x, .. } => {
                            self.concepts.insert(*c);
                            if let sroiq_syntax::Term::Ind(individual) = x {
                                self.individuals.insert(*individual);
                            }
                        }
                        sroiq_syntax::Atom::Role { r, x, y } => {
                            self.extend_with_role(*r);
                            for term in [x, y] {
                                if let sroiq_syntax::Term::Ind(individual) = term {
                                    self.individuals.insert(*individual);
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    fn extend_with_concept(&mut self, c: &Concept) {
        match c {
            Concept::Top | Concept::Bottom => {}
            Concept::Named(n) => {
                self.concepts.insert(*n);
            }
            Concept::Nominal(o) => {
                self.individuals.insert(*o);
            }
            Concept::Not(inner) => self.extend_with_concept(inner),
            Concept::And(parts) | Concept::Or(parts) => {
                for p in parts {
                    self.extend_with_concept(p);
                }
            }
            Concept::Exists(r, inner) | Concept::Forall(r, inner) => {
                self.extend_with_role(*r);
                self.extend_with_concept(inner);
            }
            Concept::AtLeast(_, r, inner) | Concept::AtMost(_, r, inner) => {
                self.extend_with_role(*r);
                self.extend_with_concept(inner);
            }
            Concept::HasSelf(r) => self.extend_with_role(*r),

            // Retained restrictions pull their data properties into the module
            // signature, so ranges, domains, inclusions, and other restrictions
            // on the same properties participate in the extraction fixed point.
            Concept::DataSomeValuesFrom(property, _)
            | Concept::DataAllValuesFrom(property, _)
            | Concept::DataHasValue(property, _)
            | Concept::DataMinCardinality(_, property, _)
            | Concept::DataMaxCardinality(_, property, _) => {
                self.properties.insert(*property);
            }
        }
    }

    fn extend_with_role(&mut self, r: Role) {
        if let Some(name) = r.name() {
            self.roles.insert(name);
        }
    }

    fn extend_with_sub_role(&mut self, s: &SubRoleExpression) {
        match s {
            SubRoleExpression::Role(r) => self.extend_with_role(*r),
            SubRoleExpression::Chain(rs) => {
                for r in rs {
                    self.extend_with_role(*r);
                }
            }
        }
    }
}

// ---------------------------------------------------------------- ⊥-locality

/// `true` iff `c` is provably equivalent to ⊥ under the substitution
/// "every concept / role name not in `sig` → ⊥". Recursive over the
/// concept algebra; pure syntactic — no reasoner needed.
///
/// See Cuenca Grau et al. 2008, Definition 3 (syntactic ⊥-locality).
pub fn is_locally_bot(c: &Concept, sig: &Signature) -> bool {
    match c {
        Concept::Top => false,
        Concept::Bottom => true,
        // Concept name in Σ stays as itself (could be ⊥ or non-⊥);
        // not in Σ → mapped to ⊥.
        Concept::Named(n) => !sig.has_concept(*n),
        // Nominals always denote a non-empty extension (the singleton
        // {a}), so they're never ⊥-locally bot.
        Concept::Nominal(_) => false,
        Concept::Not(inner) => is_locally_top(inner, sig),
        // C ⊓ D is ⊥ if either side is ⊥.
        Concept::And(parts) => parts.iter().any(|p| is_locally_bot(p, sig)),
        // C ⊔ D is ⊥ iff every side is ⊥.
        Concept::Or(parts) => parts.iter().all(|p| is_locally_bot(p, sig)),
        // ∃R.C is ⊥ if R has empty extension or C is ⊥.
        Concept::Exists(r, inner) => !sig.has_role(*r) || is_locally_bot(inner, sig),
        // ∀R.C is never ⊥ on its own — even if the role is empty,
        // ∀ over empty domain is ⊤.
        Concept::Forall(_, _) => false,
        // ≥0 R.C is ⊤ (vacuously). ≥n R.C with n ≥ 1 is ⊥ if R is empty
        // OR if C is ⊥.
        Concept::AtLeast(0, _, _) => false,
        Concept::AtLeast(_, r, inner) => !sig.has_role(*r) || is_locally_bot(inner, sig),
        // ≤n R.C is ⊤ if R is empty or n is huge — never ⊥-locally bot.
        Concept::AtMost(_, _, _) => false,
        // ∃R.Self is ⊥ if R has empty extension.
        Concept::HasSelf(r) => !sig.has_role(*r),

        // --- Datatypes (Phase 10 integration) -----------------------------
        Concept::DataSomeValuesFrom(p, _)
        | Concept::DataHasValue(p, _)
        | Concept::DataMinCardinality(1.., p, _) => !sig.has_property(*p),

        Concept::DataMinCardinality(0, _, _) => false,
        Concept::DataAllValuesFrom(..) | Concept::DataMaxCardinality(..) => false,
    }
}

/// `true` iff `c` is provably equivalent to ⊤ under the substitution
/// "every concept / role name not in `sig` → ⊥".
pub fn is_locally_top(c: &Concept, sig: &Signature) -> bool {
    match c {
        Concept::Top => true,
        Concept::Bottom => false,
        // Even concept names in Σ aren't always ⊤ — they might be
        // empty.
        Concept::Named(_) => false,
        Concept::Nominal(_) => false,
        Concept::Not(inner) => is_locally_bot(inner, sig),
        // C ⊓ D is ⊤ iff both sides are ⊤.
        Concept::And(parts) => parts.iter().all(|p| is_locally_top(p, sig)),
        // C ⊔ D is ⊤ if either side is ⊤.
        Concept::Or(parts) => parts.iter().any(|p| is_locally_top(p, sig)),
        // ∃R.C is never ⊤ on its own.
        Concept::Exists(_, _) => false,
        // ∀R.C is ⊤ if R is empty (vacuous) or C is ⊤.
        Concept::Forall(r, inner) => !sig.has_role(*r) || is_locally_top(inner, sig),
        // ≥0 R.C is ⊤ trivially.
        Concept::AtLeast(0, _, _) => true,
        Concept::AtLeast(_, _, _) => false,
        // ≤n R.C is ⊤ if R is empty.
        Concept::AtMost(_, r, _) => !sig.has_role(*r),
        Concept::HasSelf(_) => false,

        // --- Datatypes (Phase 10 integration) -----------------------------
        Concept::DataAllValuesFrom(p, _) | Concept::DataMaxCardinality(_, p, _) => {
            !sig.has_property(*p)
        }

        Concept::DataSomeValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..) => false,
    }
}

// ---------------------------------------------------------------- axiom-level

/// `true` iff `axiom` is ⊥-local w.r.t. `sig`. The flagged axiom
/// adds nothing to entailments scoped to the signature, so it can be
/// excluded from a module without losing anything.
pub fn is_axiom_locally_bot(axiom: &Axiom, sig: &Signature) -> bool {
    match axiom {
        Axiom::SubClassOf(lhs, rhs) => is_locally_bot(lhs, sig) || is_locally_top(rhs, sig),
        Axiom::EquivalentClasses(parts) => {
            // Local iff every pairwise SubClassOf is local.
            for i in 0..parts.len() {
                for j in 0..parts.len() {
                    if i == j {
                        continue;
                    }
                    if !(is_locally_bot(&parts[i], sig) || is_locally_top(&parts[j], sig)) {
                        return false;
                    }
                }
            }
            true
        }
        Axiom::DisjointClasses(parts) => {
            // C₁ ⊓ ... ⊓ Cₙ ⊑ ⊥ for each pair (i, j). Local iff for
            // every pair the intersection is ⊥-locally bot.
            for i in 0..parts.len() {
                for j in (i + 1)..parts.len() {
                    let intersection_locally_bot =
                        is_locally_bot(&parts[i], sig) || is_locally_bot(&parts[j], sig);
                    if !intersection_locally_bot {
                        return false;
                    }
                }
            }
            true
        }
        // Role hierarchy: lhs ⊑ rhs is local if the lhs has empty
        // extension under the substitution. For atomic roles that
        // means lhs not in Σ; for chains, *some* role in the chain
        // not in Σ is enough to make the chain empty.
        Axiom::SubObjectPropertyOf(lhs, _) => match lhs {
            SubRoleExpression::Role(r) => !sig.has_role(*r),
            SubRoleExpression::Chain(rs) => rs.iter().any(|r| !sig.has_role(*r)),
        },
        Axiom::EquivalentObjectProperties(rs) | Axiom::DisjointObjectProperties(rs) => {
            // Local iff every role in the set is empty.
            rs.iter().all(|r| !sig.has_role(*r))
        }
        Axiom::InverseObjectProperties(a, b) => !sig.has_role(*a) && !sig.has_role(*b),
        Axiom::ObjectPropertyDomain(r, c) => !sig.has_role(*r) || is_locally_top(c, sig),
        Axiom::ObjectPropertyRange(r, c) => !sig.has_role(*r) || is_locally_top(c, sig),
        Axiom::FunctionalObjectProperty(r)
        | Axiom::InverseFunctionalObjectProperty(r)
        | Axiom::IrreflexiveObjectProperty(r)
        | Axiom::SymmetricObjectProperty(r)
        | Axiom::AsymmetricObjectProperty(r)
        | Axiom::TransitiveObjectProperty(r) => !sig.has_role(*r),
        // Replacing an out-of-signature role with the empty relation does not
        // make reflexivity tautological on OWL's non-empty domain.
        Axiom::ReflexiveObjectProperty(_) => false,
        // ABox: ClassAssertion is local if the class is ⊤-local
        // (vacuously true on every individual). PropertyAssertion is
        // local if the role is empty. Same- and Different- on a
        // single named individual are non-local because they
        // constrain the domain.
        Axiom::ClassAssertion(c, _) => is_locally_top(c, sig),
        // A positive assertion over an empty relation is false, rather than a
        // tautology.  Negative assertions do become tautological.
        Axiom::ObjectPropertyAssertion(..) => false,
        Axiom::NegativeObjectPropertyAssertion(r, _, _) => !sig.has_role(*r),
        // Individual names are not replaced by syntactic bottom locality, so
        // equality and inequality assertions do not become tautologies merely
        // because their names are outside the seed signature.
        Axiom::SameIndividual(_) | Axiom::DifferentIndividuals(_) => false,

        // --- Datatypes (Phase 10 integration) -------------------------
        Axiom::DataPropertyAssertion(..) => false,
        Axiom::NegativeDataPropertyAssertion(p, _, _) => !sig.has_property(*p),

        Axiom::DataPropertyDomain(p, c) => !sig.has_property(*p) || is_locally_top(c, sig),
        Axiom::DataPropertyRange(p, _) => !sig.has_property(*p),
        Axiom::FunctionalDataProperty(p) => !sig.has_property(*p),
        Axiom::SubDataPropertyOf(sub, _) => !sig.has_property(*sub),
        Axiom::EquivalentDataProperties(ps) | Axiom::DisjointDataProperties(ps) => {
            // Local iff every property in the set is empty.
            ps.iter().all(|p| !sig.has_property(*p))
        }
        // Named datatype symbols are not tracked in `Signature`; retaining
        // definitions is the conservative choice when a retained restriction
        // can refer to one.
        Axiom::DatatypeDefinition(..) => false,
        // A key is vacuous if its class is bottom-local or if at least one key
        // property is replaced by the empty relation.  Otherwise it can still
        // identify two instances and must remain in the module.  In
        // particular, a data-only key is not automatically local merely
        // because its object-property list is empty.
        Axiom::HasKey(class, roles, properties) => {
            is_locally_bot(class, sig)
                || roles.iter().any(|r| !sig.has_role(*r))
                || properties.iter().any(|p| !sig.has_property(*p))
        }
        // Rule locality needs rule-aware polarity analysis. Retain rules
        // conservatively until that analysis exists.
        Axiom::DlSafeRule(..) => false,
    }
}

// ---------------------------------------------------------------- extraction

/// The output of [`extract_module`]: the axiom IDs in the module
/// plus the module's signature (seed ∪ all axiom signatures).
#[derive(Clone, Debug)]
pub struct Module {
    pub axioms: BTreeSet<AxiomId>,
    pub signature: Signature,
}

impl Module {
    pub fn len(&self) -> usize {
        self.axioms.len()
    }

    pub fn is_empty(&self) -> bool {
        self.axioms.is_empty()
    }

    pub fn contains(&self, id: AxiomId) -> bool {
        self.axioms.contains(&id)
    }
}

/// Extract the ⊥-module of `seed` from `ontology`.
///
/// Fixed-point algorithm:
/// 1. Start with `M = ∅`, `Σ = seed`.
/// 2. For each axiom `α ∈ O \ M`, if `α` is **not** ⊥-local w.r.t.
///    `Σ`, add `α` to `M` and extend `Σ` with `Sig(α)`.
/// 3. Repeat until a full pass adds nothing.
///
/// The result is the smallest `M ⊆ O` such that `O \ M` is ⊥-local
/// w.r.t. `Σ ∪ Sig(M)`.
pub fn extract_module(ontology: &Ontology, seed: Signature) -> Module {
    extract_module_with_check(ontology, seed, || Ok::<_, std::convert::Infallible>(()))
        .expect("infallible module extraction")
}

/// Internal resource/cancellation checkpoints; no partial module is returned.
pub(crate) fn extract_module_with_check<E>(
    ontology: &Ontology,
    seed: Signature,
    mut check: impl FnMut() -> Result<(), E>,
) -> Result<Module, E> {
    let mut module_axioms: BTreeSet<AxiomId> = BTreeSet::new();
    let mut signature = seed;
    let mut changed = true;
    while changed {
        changed = false;
        for (id, axiom) in ontology.axioms() {
            check()?;
            if module_axioms.contains(&id) {
                continue;
            }
            if !is_axiom_locally_bot(axiom, &signature) {
                module_axioms.insert(id);
                signature.extend_with_axiom(axiom);
                changed = true;
            }
        }
    }
    check()?;
    Ok(Module {
        axioms: module_axioms,
        signature,
    })
}

/// Build a fresh [`Ontology`] holding exactly the axioms named by
/// `module`. The interner is cloned so concept / role / individual
/// ids remain stable across the source and the module.
pub fn ontology_for_module(original: &Ontology, module: &Module) -> Ontology {
    let interner = original.interner().clone();
    let mut subset = Ontology::with_interner(interner);
    for (id, axiom) in original.axioms() {
        if module.contains(id) {
            subset.add_axiom(axiom.clone());
        }
    }
    subset
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cn(o: &mut Ontology, name: &str) -> ConceptName {
        o.interner_mut().intern_concept(name)
    }
    fn rn(o: &mut Ontology, name: &str) -> RoleName {
        o.interner_mut().intern_role(name)
    }
    fn ind(o: &mut Ontology, name: &str) -> IndividualName {
        o.interner_mut().intern_individual(name)
    }

    fn sig_with_concept(c: ConceptName) -> Signature {
        Signature::new().with_concept(c)
    }

    // ---------------------------------------------------- locality cases

    #[test]
    fn bottom_is_locally_bot() {
        let sig = Signature::new();
        assert!(is_locally_bot(&Concept::Bottom, &sig));
        assert!(!is_locally_top(&Concept::Bottom, &sig));
    }

    #[test]
    fn top_is_locally_top() {
        let sig = Signature::new();
        assert!(is_locally_top(&Concept::Top, &sig));
        assert!(!is_locally_bot(&Concept::Top, &sig));
    }

    #[test]
    fn concept_name_outside_sigma_is_locally_bot() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let sig = Signature::new();
        assert!(is_locally_bot(&Concept::Named(a), &sig));
    }

    #[test]
    fn concept_name_in_sigma_is_neither() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let sig = sig_with_concept(a);
        assert!(!is_locally_bot(&Concept::Named(a), &sig));
        assert!(!is_locally_top(&Concept::Named(a), &sig));
    }

    #[test]
    fn nominal_is_neither() {
        let mut o = Ontology::new();
        let alice = ind(&mut o, "alice");
        let sig = Signature::new();
        assert!(!is_locally_bot(&Concept::Nominal(alice), &sig));
        assert!(!is_locally_top(&Concept::Nominal(alice), &sig));
    }

    #[test]
    fn negation_swaps_locality() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let sig = Signature::new();
        // ¬A where A ∉ Σ → A is bot, so ¬A is top.
        assert!(is_locally_top(
            &Concept::Not(Box::new(Concept::Named(a))),
            &sig
        ));
    }

    #[test]
    fn intersection_with_bot_conjunct_is_bot() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let sig = sig_with_concept(b);
        // A ⊓ B  with A ∉ Σ → A bot, intersection bot.
        let c = Concept::and([Concept::Named(a), Concept::Named(b)]);
        assert!(is_locally_bot(&c, &sig));
    }

    #[test]
    fn existential_with_role_outside_sigma_is_bot() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let r = rn(&mut o, "R");
        let sig = sig_with_concept(a);
        // ∃R.A with R ∉ Σ → role empty → ∃R.A bot.
        let c = Concept::exists(Role::Atomic(r), Concept::Named(a));
        assert!(is_locally_bot(&c, &sig));
    }

    #[test]
    fn forall_with_role_outside_sigma_is_top() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let r = rn(&mut o, "R");
        let sig = sig_with_concept(a);
        // ∀R.A with R ∉ Σ → ∀ over empty role → ⊤.
        let c = Concept::forall(Role::Atomic(r), Concept::Named(a));
        assert!(is_locally_top(&c, &sig));
    }

    #[test]
    fn at_least_zero_is_top() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let r = rn(&mut o, "R");
        let sig = Signature::new();
        let c = Concept::at_least(0, Role::Atomic(r), Concept::Named(a));
        assert!(is_locally_top(&c, &sig));
    }

    // ---------------------------------------------------- axiom-level

    #[test]
    fn subclass_with_bot_lhs_is_local() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let sig = sig_with_concept(b);
        // A ⊑ B with A ∉ Σ. A is bot under the substitution → axiom local.
        let ax = Axiom::SubClassOf(Concept::named(a), Concept::named(b));
        assert!(is_axiom_locally_bot(&ax, &sig));
    }

    #[test]
    fn subclass_with_neither_local_is_not_local() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let sig = Signature::new().with_concept(a).with_concept(b);
        let ax = Axiom::SubClassOf(Concept::named(a), Concept::named(b));
        assert!(!is_axiom_locally_bot(&ax, &sig));
    }

    // ---------------------------------------------------- module extraction

    #[test]
    fn empty_ontology_has_empty_module() {
        let o = Ontology::new();
        let module = extract_module(&o, Signature::new());
        assert!(module.is_empty());
    }

    #[test]
    fn unrelated_axioms_excluded_from_module() {
        // A ⊑ B, C ⊑ D — extracting the module of {A} should keep
        // only the first axiom.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b))); // 0
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d))); // 1
        let module = extract_module(&o, sig_with_concept(a));
        assert!(module.contains(AxiomId::from_raw(0)));
        assert!(!module.contains(AxiomId::from_raw(1)));
    }

    #[test]
    fn module_pulls_in_chain_via_signature_growth() {
        // A ⊑ B, B ⊑ C, C ⊑ D, D ⊑ E. Module of {A} should pull all
        // four axioms because each adds to the working signature.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let e = cn(&mut o, "E");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(d), Concept::named(e)));
        let module = extract_module(&o, sig_with_concept(a));
        assert_eq!(module.len(), 4);
        for i in 0..4 {
            assert!(module.contains(AxiomId::from_raw(i)));
        }
        assert!(module.signature.has_concept(e));
    }

    #[test]
    fn module_excludes_axioms_in_a_separate_subhierarchy() {
        // A ⊑ B; X ⊑ Y; Y ⊑ Z. Module of {A} = {A ⊑ B} only.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let x = cn(&mut o, "X");
        let y = cn(&mut o, "Y");
        let z = cn(&mut o, "Z");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(x), Concept::named(y)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(y), Concept::named(z)));
        let module = extract_module(&o, sig_with_concept(a));
        assert_eq!(module.len(), 1);
        assert!(module.contains(AxiomId::from_raw(0)));
    }

    #[test]
    fn module_skips_subclass_with_top_rhs() {
        // A ⊑ ⊤ is always-local; not in any module.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Top));
        let module = extract_module(&o, sig_with_concept(a));
        assert!(module.is_empty());
    }

    #[test]
    fn ontology_for_module_yields_subset_with_same_interner_ids() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b))); // 0
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c))); // 1
        let module = extract_module(&o, sig_with_concept(a));
        let sub = ontology_for_module(&o, &module);
        // ConceptNames stay stable across the subset.
        assert_eq!(sub.interner().resolve_concept(a), Some("A"));
        assert_eq!(sub.interner().resolve_concept(c), Some("C"));
        // Both axioms made it.
        assert_eq!(sub.len(), 2);
    }

    #[test]
    fn axiom_locally_bot_for_unmentioned_data_property() {
        let p = sroiq_syntax::name::DataPropertyName::from_raw(0);
        let a = ConceptName::from_raw(0);
        // Domain(p) ⊑ A is local if p ∉ Σ and A ∉ Σ.
        let axiom = Axiom::DataPropertyDomain(p, Concept::named(a));
        let sig = Signature::new();
        assert!(is_axiom_locally_bot(&axiom, &sig));
    }

    #[test]
    fn positive_assertions_do_not_become_local_when_properties_are_empty() {
        use sroiq_syntax::datatype::Literal;

        let role = Role::Atomic(RoleName::from_raw(0));
        let property = DataPropertyName::from_raw(0);
        let left = IndividualName::from_raw(0);
        let right = IndividualName::from_raw(1);
        let sig = Signature::new();

        assert!(!is_axiom_locally_bot(
            &Axiom::ObjectPropertyAssertion(role, left, right),
            &sig
        ));
        assert!(!is_axiom_locally_bot(
            &Axiom::DataPropertyAssertion(property, left, Literal::int_literal("1")),
            &sig
        ));
        assert!(is_axiom_locally_bot(
            &Axiom::NegativeObjectPropertyAssertion(role, left, right),
            &sig
        ));
        assert!(is_axiom_locally_bot(
            &Axiom::NegativeDataPropertyAssertion(property, left, Literal::int_literal("1")),
            &sig
        ));
    }

    #[test]
    fn individual_equality_and_reflexivity_are_retained_outside_the_seed() {
        let role = Role::Atomic(RoleName::from_raw(0));
        let left = IndividualName::from_raw(0);
        let right = IndividualName::from_raw(1);
        let sig = Signature::new();

        assert!(!is_axiom_locally_bot(
            &Axiom::SameIndividual(vec![left, right]),
            &sig
        ));
        assert!(!is_axiom_locally_bot(
            &Axiom::DifferentIndividuals(vec![left, right]),
            &sig
        ));
        assert!(!is_axiom_locally_bot(
            &Axiom::ReflexiveObjectProperty(role),
            &sig
        ));
    }

    #[test]
    fn sub_data_property_with_seeded_lhs_is_not_local() {
        let sub = DataPropertyName::from_raw(0);
        let sup = DataPropertyName::from_raw(1);
        let mut sig = Signature::new();
        sig.add_property(sub);
        sig.add_property(sup);

        assert!(!is_axiom_locally_bot(
            &Axiom::SubDataPropertyOf(sub, sup),
            &sig
        ));
    }

    #[test]
    fn data_only_key_is_retained_when_its_class_and_property_are_seeded() {
        let class = ConceptName::from_raw(0);
        let property = DataPropertyName::from_raw(0);
        let key = Axiom::HasKey(Concept::named(class), vec![], vec![property]);
        let mut sig = Signature::new().with_concept(class);
        sig.add_property(property);

        assert!(!is_axiom_locally_bot(&key, &sig));

        let class_only = Signature::new().with_concept(class);
        assert!(is_axiom_locally_bot(&key, &class_only));
        assert!(is_axiom_locally_bot(&key, &Signature::new()));
    }

    #[test]
    fn datatype_definitions_are_conservatively_retained() {
        use sroiq_syntax::datatype::{DataRange, Datatype};

        let definition = Axiom::DatatypeDefinition(
            Datatype::Custom("urn:test:custom".into()),
            DataRange::Datatype(Datatype::Integer),
        );
        assert!(!is_axiom_locally_bot(&definition, &Signature::new()));
    }

    #[test]
    fn positive_role_fact_pulls_in_its_domain_axiom_at_fixed_point() {
        let mut ontology = Ontology::new();
        let class = cn(&mut ontology, "Class");
        let role = rn(&mut ontology, "role");
        let left = ind(&mut ontology, "left");
        let right = ind(&mut ontology, "right");
        ontology.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(role),
            Concept::named(class),
        ));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(role),
            left,
            right,
        ));
        let mut seed = Signature::new().with_concept(class);
        seed.add_individual(left);

        let module = extract_module(&ontology, seed);
        assert_eq!(module.len(), 2);
    }

    #[test]
    fn positive_data_fact_pulls_in_domain_and_data_key_at_fixed_point() {
        use sroiq_syntax::datatype::Literal;

        let mut ontology = Ontology::new();
        let class = cn(&mut ontology, "Class");
        let property = ontology.interner_mut().intern_data_property("property");
        let individual = ind(&mut ontology, "individual");
        ontology.add_axiom(Axiom::DataPropertyDomain(property, Concept::named(class)));
        ontology.add_axiom(Axiom::HasKey(Concept::named(class), vec![], vec![property]));
        ontology.add_axiom(Axiom::DataPropertyAssertion(
            property,
            individual,
            Literal::int_literal("1"),
        ));
        let mut seed = Signature::new().with_concept(class);
        seed.add_individual(individual);

        let module = extract_module(&ontology, seed);
        assert_eq!(module.len(), 3);
    }
}
