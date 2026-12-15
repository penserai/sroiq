//! PDDL <-> SROIQ atom mapping for planner integration.
//!
//! Phase 16a chunks 1, 2, and 3:
//!
//! - **Chunk 1 — Mapping kernel.** Types and helpers that translate
//!   between SROIQ's interned ids and PDDL's surface syntax.
//! - **Chunk 2 — Materialisation.** [`materialise_planning_facts`] emits
//!   the deductive closure of an ontology's ABox as PDDL ground atoms,
//!   so a downstream PDDL planner can consume inferred facts as if they
//!   were asserted.
//! - **Chunk 3 — `:init` splicer.** [`splice_init_facts`] takes a PDDL
//!   problem source and a `Vec<PlannerFact>` and returns the same
//!   problem with the planner-fact list appended into the `:init`
//!   block. String-level (no PDDL AST), so this crate stays independent
//!   of any specific PDDL library while still producing
//!   planner-ingestible output. End-to-end pipeline (materialise →
//!   splice → plan) is exercised in `tests/end_to_end.rs`, which
//!   depends on `pddl_rs` only as a `[dev-dependencies]` bound.
//!
//! See `docs/design/sroiq-reasoner/PLAN.md`, "Phase 16 — Planner
//! Integration / Inferred-Fact Preconditions".
//!
//! # What this crate is for
//!
//! When the planner integration runs, the SROIQ reasoner's deductive
//! closure of named-individual facts has to be emitted as PDDL `:init`
//! atoms. PDDL talks about predicates (`(IsCheesy pizza0)`) and objects
//! (`pizza0`); SROIQ talks about [`ConceptName`] / [`RoleName`] /
//! [`IndividualName`] indices into an [`Interner`]. The
//! [`PddlSroiqMapping`] type owns that translation:
//!
//! - by default, every concept / role / individual maps to the local name
//!   of its IRI (the substring after the last `#` or `/`);
//! - callers can register per-IRI overrides for any specific name when
//!   the planning domain uses a different surface vocabulary than the
//!   ontology.
//!
//! # Example
//!
//! ```
//! use sroiq_planning::{PddlSroiqMapping, default_local_name};
//! use sroiq_syntax::Ontology;
//!
//! assert_eq!(default_local_name("http://example.org/ns#Margherita"), "Margherita");
//!
//! let mut ontology = Ontology::new();
//! let pizza = ontology.interner_mut().intern_concept("http://x/Pizza");
//!
//! let mut mapping = PddlSroiqMapping::new();
//! assert_eq!(mapping.concept_to_predicate(pizza, ontology.interner()), "Pizza");
//!
//! mapping.map_concept("http://x/Pizza", "is-pizza");
//! assert_eq!(mapping.concept_to_predicate(pizza, ontology.interner()), "is-pizza");
//! ```

#![warn(missing_debug_implementations)]

mod oracle;
mod pddl;

pub use oracle::{NegationMode, OracleError, OracleSession, PlannerDelta, PlannerLiteral};
pub use pddl::{PddlSpliceError, splice_init_facts};

use sroiq_syntax::{
    Axiom, Concept, ConceptName, FxMap, IndividualName, Interner, Ontology, Role, RoleName,
};
use sroiq_tableau::{ReasonerError, SatisfiabilityResult, is_instance_of, is_satisfiable};
use std::collections::BTreeSet;

/// Default local-name extractor for an IRI.
///
/// Returns the substring after the last `#` or `/` in the IRI, whichever
/// occurs further to the right. If neither delimiter is present, returns the
/// input unchanged. Returns the empty string if the IRI ends in a delimiter.
///
/// This is the fallback used by [`PddlSroiqMapping`] when no per-IRI
/// override has been registered. Exposed publicly so callers writing custom
/// mapping logic can reuse the exact same semantics.
///
/// # Examples
///
/// ```
/// use sroiq_planning::default_local_name;
///
/// assert_eq!(default_local_name("http://example.org/ns#Margherita"), "Margherita");
/// assert_eq!(default_local_name("http://example.org/ns/Margherita"), "Margherita");
/// assert_eq!(default_local_name("Margherita"), "Margherita");
/// ```
#[must_use]
pub fn default_local_name(iri: &str) -> &str {
    // Find the rightmost delimiter (`#` or `/`). Bytewise scan is safe since
    // both delimiters are ASCII; matching on UTF-8 boundaries is automatic
    // because ASCII bytes can only appear at character boundaries.
    let last_delim = iri.rfind(['#', '/']).map(|i| i + 1).unwrap_or(0);
    &iri[last_delim..]
}

/// A PDDL ground atom: predicate name plus zero or more object names.
///
/// Owned strings, since PDDL's surface syntax doesn't share allocation with
/// SROIQ's interned ids. Exposed here so chunk 2 (materialisation) and
/// chunk 3 (PDDL emission) can speak the same vocabulary; this chunk does
/// not yet construct any.
///
/// # Examples
///
/// ```
/// use sroiq_planning::PlannerFact;
///
/// let fact = PlannerFact {
///     predicate: "IsCheesy".to_string(),
///     args: vec!["pizza0".to_string()],
/// };
/// assert_eq!(fact.predicate, "IsCheesy");
/// assert_eq!(fact.args, vec!["pizza0".to_string()]);
/// ```
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct PlannerFact {
    /// PDDL predicate name (the head of the atom).
    pub predicate: String,
    /// PDDL object arguments, in positional order.
    pub args: Vec<String>,
}

/// Translation between SROIQ's interned ids and PDDL's surface names.
///
/// Default behaviour: identity on each IRI's local name (the substring
/// after the last `#` or `/`, per [`default_local_name`]). Callers can
/// register overrides for any individual concept, role, or individual
/// when the planning domain uses different surface names than the
/// ontology.
///
/// # Storage strategy
///
/// Overrides are keyed by **IRI string**, not by raw interner id. This
/// matters because id assignment depends on intern order: the same IRI
/// can receive different ids across runs that intern things in different
/// orders, but the IRI itself is stable. Registering an override before
/// the IRI is interned must still resolve correctly when the lookup
/// happens later, which is the contract this design satisfies.
///
/// # Bidirectional intent
///
/// Only the SROIQ → PDDL direction is exposed in this chunk. The reverse
/// direction (interpreting PDDL preconditions as DL queries) is reserved
/// for Phase 16b and intentionally not part of the public API yet.
///
/// # Examples
///
/// ```
/// use sroiq_planning::PddlSroiqMapping;
/// use sroiq_syntax::Ontology;
///
/// let mut ontology = Ontology::new();
/// let pizza = ontology.interner_mut().intern_concept("http://x/Pizza");
/// let has_topping = ontology.interner_mut().intern_role("http://x/hasTopping");
///
/// let mut mapping = PddlSroiqMapping::new();
/// mapping.map_role("http://x/hasTopping", "has-topping");
///
/// assert_eq!(mapping.concept_to_predicate(pizza, ontology.interner()), "Pizza");
/// assert_eq!(mapping.role_to_predicate(has_topping, ontology.interner()), "has-topping");
/// ```
#[derive(Clone, Debug, Default)]
pub struct PddlSroiqMapping {
    concept_overrides: FxMap<String, String>,
    role_overrides: FxMap<String, String>,
    individual_overrides: FxMap<String, String>,
}

impl PddlSroiqMapping {
    /// Build a fresh mapping with no overrides — every name will fall
    /// back to its IRI local name.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_planning::PddlSroiqMapping;
    /// let mapping = PddlSroiqMapping::new();
    /// // No overrides; behaviour is identity-on-local-name.
    /// drop(mapping);
    /// ```
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Override the PDDL predicate name used for the concept whose IRI is
    /// `concept_iri`. Returns `&mut Self` for builder-style chaining.
    ///
    /// The override is stored keyed on the IRI string, so it survives
    /// intern-order changes — registering the override before the
    /// concept is ever interned still works.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_planning::PddlSroiqMapping;
    /// let mut mapping = PddlSroiqMapping::new();
    /// mapping
    ///     .map_concept("http://x/Pizza", "is-pizza")
    ///     .map_concept("http://x/Topping", "is-topping");
    /// ```
    pub fn map_concept(
        &mut self,
        concept_iri: &str,
        pddl_predicate: impl Into<String>,
    ) -> &mut Self {
        self.concept_overrides
            .insert(concept_iri.to_string(), pddl_predicate.into());
        self
    }

    /// Override the PDDL predicate name used for the role whose IRI is
    /// `role_iri`. Returns `&mut Self` for builder-style chaining.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_planning::PddlSroiqMapping;
    /// let mut mapping = PddlSroiqMapping::new();
    /// mapping.map_role("http://x/hasTopping", "has-topping");
    /// ```
    pub fn map_role(&mut self, role_iri: &str, pddl_predicate: impl Into<String>) -> &mut Self {
        self.role_overrides
            .insert(role_iri.to_string(), pddl_predicate.into());
        self
    }

    /// Override the PDDL object name used for the named individual whose
    /// IRI is `individual_iri`. Returns `&mut Self` for builder-style
    /// chaining.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_planning::PddlSroiqMapping;
    /// let mut mapping = PddlSroiqMapping::new();
    /// mapping.map_individual("http://x/margherita0", "pizza0");
    /// ```
    pub fn map_individual(
        &mut self,
        individual_iri: &str,
        pddl_object: impl Into<String>,
    ) -> &mut Self {
        self.individual_overrides
            .insert(individual_iri.to_string(), pddl_object.into());
        self
    }

    /// Translate an interned [`ConceptName`] into its PDDL predicate name.
    ///
    /// Looks up the IRI through the [`Interner`], applies any registered
    /// override, and otherwise falls back to [`default_local_name`].
    ///
    /// # Panics
    ///
    /// Panics if `concept` was not produced by this `interner` — the same
    /// invariant that holds throughout the rest of the SROIQ pipeline. In
    /// the Phase 16a closure path, every name fed into the mapping comes
    /// from the same ontology that produced its interner, so the panic is
    /// unreachable in practice.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_planning::PddlSroiqMapping;
    /// use sroiq_syntax::Ontology;
    ///
    /// let mut ontology = Ontology::new();
    /// let pizza = ontology.interner_mut().intern_concept("http://x/Pizza");
    /// let mapping = PddlSroiqMapping::new();
    /// assert_eq!(mapping.concept_to_predicate(pizza, ontology.interner()), "Pizza");
    /// ```
    #[must_use]
    pub fn concept_to_predicate(&self, concept: ConceptName, interner: &Interner) -> String {
        let iri = interner
            .resolve_concept(concept)
            .expect("ConceptName not from this interner");
        Self::resolve(iri, &self.concept_overrides)
    }

    /// Translate an interned [`RoleName`] into its PDDL predicate name.
    ///
    /// See [`Self::concept_to_predicate`] for the resolution policy.
    ///
    /// # Panics
    ///
    /// Panics if `role` was not produced by this `interner`.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_planning::PddlSroiqMapping;
    /// use sroiq_syntax::Ontology;
    ///
    /// let mut ontology = Ontology::new();
    /// let role = ontology.interner_mut().intern_role("http://x/hasTopping");
    /// let mapping = PddlSroiqMapping::new();
    /// assert_eq!(mapping.role_to_predicate(role, ontology.interner()), "hasTopping");
    /// ```
    #[must_use]
    pub fn role_to_predicate(&self, role: RoleName, interner: &Interner) -> String {
        let iri = interner
            .resolve_role(role)
            .expect("RoleName not from this interner");
        Self::resolve(iri, &self.role_overrides)
    }

    /// Translate an interned [`IndividualName`] into its PDDL object name.
    ///
    /// See [`Self::concept_to_predicate`] for the resolution policy.
    ///
    /// # Panics
    ///
    /// Panics if `individual` was not produced by this `interner`.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_planning::PddlSroiqMapping;
    /// use sroiq_syntax::Ontology;
    ///
    /// let mut ontology = Ontology::new();
    /// let ind = ontology.interner_mut().intern_individual("http://x/margherita0");
    /// let mapping = PddlSroiqMapping::new();
    /// assert_eq!(mapping.individual_to_object(ind, ontology.interner()), "margherita0");
    /// ```
    #[must_use]
    pub fn individual_to_object(&self, individual: IndividualName, interner: &Interner) -> String {
        let iri = interner
            .resolve_individual(individual)
            .expect("IndividualName not from this interner");
        Self::resolve(iri, &self.individual_overrides)
    }

    /// Shared resolver: override → default-local-name fallback.
    fn resolve(iri: &str, overrides: &FxMap<String, String>) -> String {
        if let Some(name) = overrides.get(iri) {
            name.clone()
        } else {
            default_local_name(iri).to_string()
        }
    }
}

/// Materialise the deductive closure of `ontology`'s ABox as PDDL ground
/// atoms.
///
/// For every named individual `a` in `ontology`:
///
/// - For every named class `C` such that `O ⊨ C(a)`, emit
///   `PlannerFact { predicate: mapping.concept_to_predicate(C), args: [a] }`.
/// - For every named role `R` and every named individual `b` such that
///   `O ⊨ R(a, b)`, emit
///   `PlannerFact { predicate: mapping.role_to_predicate(R), args: [a, b] }`.
///
/// The output is deduplicated and sorted by `(predicate, args)`, so two
/// runs over the same ontology and mapping produce a byte-identical
/// `Vec<PlannerFact>`.
///
/// # Class memberships — the full closure
///
/// We deliberately use [`is_instance_of`] (per-individual entailment) rather
/// than [`sroiq_tableau::realize`] here. `realize` returns each individual's
/// **most-specific** named types, which is the wrong shape for planning: a
/// PDDL precondition `(IsPizza ?p)` should fire on a Margherita, not just on
/// individuals whose direct type is `Pizza`. We want every named class an
/// individual provably belongs to.
///
/// # Role atoms — asserted only (Phase 16a)
///
/// Phase 16a emits **only** the asserted role atoms (axioms of shape
/// [`Axiom::ObjectPropertyAssertion`]). DL-inferred role atoms — those
/// derivable from transitive closures, role chains, role inclusions,
/// inverse roles, or `SymmetricObjectProperty` — are **not** materialised
/// in this chunk. The reasoner has no service yet that returns inferred
/// role atoms, and adding one is out of scope for chunk 2; it is filed
/// as a TODO inside the function.
///
/// # Inconsistent ontologies
///
/// If `ontology` is inconsistent (e.g. `A ⊑ ⊥` together with `A(alice)`),
/// every concept assertion is vacuously entailed and emitting them as
/// PDDL facts would saturate the planner with garbage. We mirror the
/// canonical-fixture convention used by
/// [`sroiq_tableau::compute_reasoning_summary`]: an inconsistent input
/// yields an empty fact set rather than an error. Errors from the
/// reasoner (regularity violations, simple-role misuse, etc.) still
/// propagate through [`ReasonerError`].
///
/// # Performance
///
/// [`is_instance_of`] currently builds a fresh [`sroiq_tableau::AlchReasoner`]
/// per call (it clones the ontology and asserts a negative class
/// assertion). The naive cost of this function is therefore
/// O(individuals × concepts) reasoner runs, which is fine for small
/// fixtures and the conformance corpus but is **prohibitive at SNOMED
/// scale**. Phase 16b will replace this with a session-cached path
/// against [`sroiq_tableau::AlchReasoner`]'s compiled state. For now,
/// optimise for correctness, not throughput. We do consult [`is_satisfiable`]
/// once per concept up-front to short-circuit unsatisfiable concepts —
/// those would otherwise emit `(C a)` for every individual and pollute
/// the planner state with provably-empty memberships.
///
/// # Errors
///
/// Returns the [`ReasonerError`] propagated from the underlying reasoner
/// (typically an RBox regularity violation).
///
/// # Examples
///
/// ```
/// use sroiq_planning::{materialise_planning_facts, PddlSroiqMapping};
/// use sroiq_syntax::{Axiom, Concept, Ontology};
///
/// let mut o = Ontology::new();
/// let person = o.interner_mut().intern_concept("http://x/Person");
/// let alice = o.interner_mut().intern_individual("http://x/alice");
/// o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
///
/// let mapping = PddlSroiqMapping::new();
/// let facts = materialise_planning_facts(&o, &mapping).unwrap();
/// assert!(facts.iter().any(|f| f.predicate == "Person" && f.args == vec!["alice".to_string()]));
/// ```
pub fn materialise_planning_facts(
    ontology: &Ontology,
    mapping: &PddlSroiqMapping,
) -> Result<Vec<PlannerFact>, ReasonerError> {
    // Inconsistent ontologies: vacuously entail every assertion. Emit
    // nothing rather than poison the planner with universal membership.
    // Mirrors `compute_reasoning_summary`'s convention.
    if is_satisfiable(ontology, &Concept::Top)? == SatisfiabilityResult::Unsatisfiable {
        tracing::debug!(
            "materialise_planning_facts: ontology is inconsistent, returning empty fact set"
        );
        return Ok(Vec::new());
    }

    let interner = ontology.interner();
    let concept_count = u32::try_from(interner.concept_count())
        .expect("ontology has more than u32::MAX named concepts");
    let individual_count = u32::try_from(interner.individual_count())
        .expect("ontology has more than u32::MAX named individuals");

    tracing::debug!(
        concept_count,
        individual_count,
        "materialise_planning_facts: starting closure"
    );

    let public_concepts: Vec<_> = (0..concept_count)
        .map(ConceptName::from_raw)
        .filter(|&c| interner.is_public_concept(c))
        .collect();
    let named_individuals: Vec<_> = (0..individual_count)
        .map(IndividualName::from_raw)
        .filter(|&i| interner.is_named_individual(i))
        .collect();

    // Cheap short-circuit: skip pairs `(C, a)` where `C` is unsatisfiable.
    // Unsatisfiable concepts have no instances in any model; emitting
    // `(C a)` for every individual would just be noise. One sat query per
    // named concept up-front, instead of one per (concept, individual)
    // pair down below.
    let mut unsatisfiable: BTreeSet<ConceptName> = BTreeSet::new();
    for &c in &public_concepts {
        if is_satisfiable(ontology, &Concept::named(c))? == SatisfiabilityResult::Unsatisfiable {
            unsatisfiable.insert(c);
        }
    }

    // Use a BTreeSet to deduplicate while we accumulate; final sort is by
    // `(predicate, args)` and BTreeSet's natural order on
    // `(String, Vec<String>)` is lexicographic on `predicate` first, then
    // on `args` — exactly the ordering the spec requires.
    let mut facts: BTreeSet<(String, Vec<String>)> = BTreeSet::new();

    // ----- Class memberships (full closure via per-pair entailment).
    for &ind in &named_individuals {
        for &c in &public_concepts {
            if unsatisfiable.contains(&c) {
                continue;
            }
            if is_instance_of(ontology, ind, &Concept::named(c))? {
                let predicate = mapping.concept_to_predicate(c, interner);
                let object = mapping.individual_to_object(ind, interner);
                facts.insert((predicate, vec![object]));
            }
        }
    }

    // ----- Role atoms (asserted only — Phase 16a).
    //
    // TODO(phase16b): role-chain closure / inferred role atoms. The
    // reasoner has no service yet that enumerates entailed role atoms
    // (transitive closures, RIA-derived edges, inferred symmetric /
    // inverse pairs). Implementing one requires either a saturating
    // realisation pass over the WorkingAbox's role index or a per-pair
    // is_role_instance_of(o, R, a, b) primitive. Both are session-cached
    // work that belongs with the Phase 12 compiled-state refactor.
    for (_, axiom) in ontology.axioms() {
        let Axiom::ObjectPropertyAssertion(role, src, dst) = axiom else {
            continue;
        };
        // Phase 16a: only emit Atomic-role assertions. Inverse-role
        // assertions (`R⁻(a, b)` in surface syntax) and the universal
        // role have no direct PDDL predicate name in our mapping; they
        // would need an RBox-aware translation that lands in chunk 2's
        // follow-up.
        let Role::Atomic(role_name) = role else {
            continue;
        };
        if !interner.is_public_role(*role_name)
            || !interner.is_named_individual(*src)
            || !interner.is_named_individual(*dst)
        {
            continue;
        }
        let predicate = mapping.role_to_predicate(*role_name, interner);
        let src_obj = mapping.individual_to_object(*src, interner);
        let dst_obj = mapping.individual_to_object(*dst, interner);
        facts.insert((predicate, vec![src_obj, dst_obj]));
    }

    // BTreeSet → Vec preserves key order, which is exactly the
    // (predicate, args) lexicographic order the determinism contract
    // requires.
    let result: Vec<PlannerFact> = facts
        .into_iter()
        .map(|(predicate, args)| PlannerFact { predicate, args })
        .collect();

    tracing::debug!(
        fact_count = result.len(),
        "materialise_planning_facts: closure complete"
    );

    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::Ontology;

    // ---------- default_local_name ----------------------------------------

    #[test]
    fn default_local_name_strips_after_hash() {
        assert_eq!(
            default_local_name("http://example.org/ns#Margherita"),
            "Margherita"
        );
    }

    #[test]
    fn default_local_name_strips_after_slash() {
        assert_eq!(
            default_local_name("http://example.org/ns/Margherita"),
            "Margherita"
        );
    }

    #[test]
    fn default_local_name_passthrough_when_no_delimiter() {
        assert_eq!(default_local_name("Margherita"), "Margherita");
    }

    #[test]
    fn default_local_name_prefers_rightmost_delimiter() {
        // Both `/` and `#` present — the `#` is further right and wins.
        assert_eq!(default_local_name("http://example.org/ns#Pizza"), "Pizza");
        // Both delimiters present, `/` further right.
        assert_eq!(
            default_local_name("http://example.org/ns#middle/Tail"),
            "Tail"
        );
    }

    // ---------- concepts --------------------------------------------------

    #[test]
    fn mapping_defaults_to_local_name_for_concept() {
        let mut ontology = Ontology::new();
        let pizza = ontology.interner_mut().intern_concept("http://x/Pizza");
        let mapping = PddlSroiqMapping::new();
        assert_eq!(
            mapping.concept_to_predicate(pizza, ontology.interner()),
            "Pizza"
        );
    }

    #[test]
    fn mapping_override_takes_precedence_for_concept() {
        let mut ontology = Ontology::new();
        let pizza = ontology.interner_mut().intern_concept("http://x/Pizza");
        let mut mapping = PddlSroiqMapping::new();
        mapping.map_concept("http://x/Pizza", "is-pizza");
        assert_eq!(
            mapping.concept_to_predicate(pizza, ontology.interner()),
            "is-pizza"
        );
    }

    #[test]
    fn mapping_concept_override_by_iri_not_id() {
        // Register the override BEFORE the concept is interned. Then
        // intern an unrelated concept first to perturb id assignment.
        // The lookup must still resolve to the override because it's
        // keyed on the IRI string, not the raw id.
        let mut mapping = PddlSroiqMapping::new();
        mapping.map_concept("http://x/Pizza", "is-pizza");

        let mut ontology = Ontology::new();
        let _filler = ontology.interner_mut().intern_concept("http://x/Filler");
        let pizza = ontology.interner_mut().intern_concept("http://x/Pizza");
        // Sanity: the id ordering is what we expect — pizza is not id 0.
        assert_ne!(pizza.as_u32(), 0);

        assert_eq!(
            mapping.concept_to_predicate(pizza, ontology.interner()),
            "is-pizza"
        );
    }

    // ---------- roles -----------------------------------------------------

    #[test]
    fn mapping_defaults_to_local_name_for_role() {
        let mut ontology = Ontology::new();
        let has_topping = ontology.interner_mut().intern_role("http://x/hasTopping");
        let mapping = PddlSroiqMapping::new();
        assert_eq!(
            mapping.role_to_predicate(has_topping, ontology.interner()),
            "hasTopping"
        );
    }

    #[test]
    fn mapping_override_takes_precedence_for_role() {
        let mut ontology = Ontology::new();
        let has_topping = ontology.interner_mut().intern_role("http://x/hasTopping");
        let mut mapping = PddlSroiqMapping::new();
        mapping.map_role("http://x/hasTopping", "has-topping");
        assert_eq!(
            mapping.role_to_predicate(has_topping, ontology.interner()),
            "has-topping"
        );
    }

    #[test]
    fn mapping_role_override_by_iri_not_id() {
        let mut mapping = PddlSroiqMapping::new();
        mapping.map_role("http://x/hasTopping", "has-topping");

        let mut ontology = Ontology::new();
        let _filler = ontology.interner_mut().intern_role("http://x/filler");
        let has_topping = ontology.interner_mut().intern_role("http://x/hasTopping");
        assert_ne!(has_topping.as_u32(), 0);

        assert_eq!(
            mapping.role_to_predicate(has_topping, ontology.interner()),
            "has-topping"
        );
    }

    // ---------- individuals -----------------------------------------------

    #[test]
    fn mapping_defaults_to_local_name_for_individual() {
        let mut ontology = Ontology::new();
        let ind = ontology
            .interner_mut()
            .intern_individual("http://x/margherita0");
        let mapping = PddlSroiqMapping::new();
        assert_eq!(
            mapping.individual_to_object(ind, ontology.interner()),
            "margherita0"
        );
    }

    #[test]
    fn mapping_override_takes_precedence_for_individual() {
        let mut ontology = Ontology::new();
        let ind = ontology
            .interner_mut()
            .intern_individual("http://x/margherita0");
        let mut mapping = PddlSroiqMapping::new();
        mapping.map_individual("http://x/margherita0", "pizza0");
        assert_eq!(
            mapping.individual_to_object(ind, ontology.interner()),
            "pizza0"
        );
    }

    #[test]
    fn mapping_individual_override_by_iri_not_id() {
        let mut mapping = PddlSroiqMapping::new();
        mapping.map_individual("http://x/margherita0", "pizza0");

        let mut ontology = Ontology::new();
        let _filler = ontology.interner_mut().intern_individual("http://x/filler");
        let ind = ontology
            .interner_mut()
            .intern_individual("http://x/margherita0");
        assert_ne!(ind.as_u32(), 0);

        assert_eq!(
            mapping.individual_to_object(ind, ontology.interner()),
            "pizza0"
        );
    }

    // ---------- planner-fact construction smoke ---------------------------

    #[test]
    fn planner_fact_round_trips_through_clone_and_eq() {
        let f1 = PlannerFact {
            predicate: "IsCheesy".to_string(),
            args: vec!["pizza0".to_string()],
        };
        let f2 = f1.clone();
        assert_eq!(f1, f2);
    }

    // ---------- materialise_planning_facts --------------------------------

    /// Build a small subsumption-chain fixture with a named individual.
    ///
    /// `Margherita ⊑ NamedPizza ⊑ Pizza ⊑ Food` and
    /// `ClassAssertion(Margherita, margherita)`. Used by the
    /// "told subsumers" test to verify the materialiser walks the
    /// chain.
    fn build_chain_fixture() -> Ontology {
        let mut o = Ontology::new();
        let ns = "http://x#";
        let food = o.interner_mut().intern_concept(&format!("{ns}Food"));
        let pizza = o.interner_mut().intern_concept(&format!("{ns}Pizza"));
        let named = o.interner_mut().intern_concept(&format!("{ns}NamedPizza"));
        let margherita_cls = o.interner_mut().intern_concept(&format!("{ns}Margherita"));
        let margherita_ind = o
            .interner_mut()
            .intern_individual(&format!("{ns}margherita"));

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::named(food),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(named),
            Concept::named(pizza),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(margherita_cls),
            Concept::named(named),
        ));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::named(margherita_cls),
            margherita_ind,
        ));
        o
    }

    #[test]
    fn materialise_existentials_toy_includes_inferred_has_friend() {
        let ontology = sroiq_conformance::ontologies::existentials_toy::build();
        let mapping = PddlSroiqMapping::new();
        let facts = materialise_planning_facts(&ontology, &mapping).unwrap();

        // Asserted unary facts: Person(alice), Person(bob), Person(carol).
        for who in ["alice", "bob", "carol"] {
            assert!(
                facts
                    .iter()
                    .any(|f| f.predicate == "Person" && f.args == vec![who.to_string()]),
                "missing asserted (Person {who}); got {facts:#?}"
            );
        }

        // Inferred unary fact: HasFriend(alice). Alice has hasFriend bob,
        // and bob is a Person, so alice ∈ Person ⊓ ∃hasFriend.Person ≡
        // HasFriend.
        assert!(
            facts
                .iter()
                .any(|f| f.predicate == "HasFriend" && f.args == vec!["alice".to_string()]),
            "missing inferred (HasFriend alice); got {facts:#?}"
        );

        // Asserted role atom: hasFriend(alice, bob).
        assert!(
            facts.iter().any(|f| f.predicate == "hasFriend"
                && f.args == vec!["alice".to_string(), "bob".to_string()]),
            "missing asserted (hasFriend alice bob); got {facts:#?}"
        );

        // No spurious facts: every emitted unary predicate must be one of
        // the named concepts, and no two-argument fact uses a non-asserted
        // role. (Phase 16a: role atoms are asserted-only.)
        let role_facts: Vec<_> = facts.iter().filter(|f| f.args.len() == 2).collect();
        assert_eq!(
            role_facts.len(),
            1,
            "expected exactly one role fact in existentials-toy; got {role_facts:#?}"
        );

        // This fixture has no generated-looking public IRI or mapping.
        // Private structural predicates must not leak into its planner facts.
        for fact in &facts {
            assert!(
                !fact.predicate.starts_with("__sroiq:"),
                "synthetic concept leaked into PDDL: {fact:?}"
            );
        }
    }

    #[test]
    fn materialise_pizza_toy_includes_told_subsumers() {
        let ontology = build_chain_fixture();
        let mapping = PddlSroiqMapping::new();
        let facts = materialise_planning_facts(&ontology, &mapping).unwrap();

        // Asserted: Margherita(margherita).
        // Told-subsumer chain: NamedPizza, Pizza, Food.
        for cls in ["Margherita", "NamedPizza", "Pizza", "Food"] {
            assert!(
                facts
                    .iter()
                    .any(|f| f.predicate == cls && f.args == vec!["margherita".to_string()]),
                "missing ({cls} margherita); got {facts:#?}"
            );
        }
    }

    #[test]
    fn materialise_is_byte_identical_across_runs() {
        // Determinism gate per PLAN §1.3: same ontology + mapping must
        // produce a byte-identical Vec<PlannerFact> across runs.
        let ontology = sroiq_conformance::ontologies::existentials_toy::build();
        let mapping = PddlSroiqMapping::new();
        let baseline = materialise_planning_facts(&ontology, &mapping).unwrap();
        for run in 1..100 {
            let again = materialise_planning_facts(&ontology, &mapping).unwrap();
            assert_eq!(
                baseline, again,
                "non-deterministic output on run {run}: \nbaseline = {baseline:#?}\nthis run = {again:#?}"
            );
        }
    }

    #[test]
    fn materialise_respects_mapping_overrides() {
        let ontology = sroiq_conformance::ontologies::existentials_toy::build();
        let mut mapping = PddlSroiqMapping::new();
        // Override one concept and one role; assert both surface in the
        // emitted facts under the override name.
        mapping.map_concept("http://sroiq-corpus/existentials-toy#Person", "is-person");
        mapping.map_role(
            "http://sroiq-corpus/existentials-toy#hasFriend",
            "has-friend",
        );

        let facts = materialise_planning_facts(&ontology, &mapping).unwrap();

        // Override-taking concept: was Person, now is-person.
        assert!(
            facts
                .iter()
                .any(|f| f.predicate == "is-person" && f.args == vec!["alice".to_string()]),
            "override on Person did not propagate into materialise output: {facts:#?}"
        );
        assert!(
            !facts.iter().any(|f| f.predicate == "Person"),
            "default-name fact for Person leaked despite override: {facts:#?}"
        );

        // Override-taking role.
        assert!(
            facts.iter().any(|f| f.predicate == "has-friend"
                && f.args == vec!["alice".to_string(), "bob".to_string()]),
            "override on hasFriend did not propagate: {facts:#?}"
        );
        assert!(
            !facts.iter().any(|f| f.predicate == "hasFriend"),
            "default-name fact for hasFriend leaked despite override: {facts:#?}"
        );
    }

    #[test]
    fn materialise_handles_inconsistent_ontology() {
        // A ⊑ ⊥ together with A(alice) is inconsistent.
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("http://x#A");
        let alice = o.interner_mut().intern_individual("http://x#alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Bottom));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));

        let mapping = PddlSroiqMapping::new();
        let facts = materialise_planning_facts(&o, &mapping).unwrap();
        // Per the function's contract: inconsistent ⇒ empty fact set, not
        // an error and not "every individual ∈ every class".
        assert!(
            facts.is_empty(),
            "inconsistent ontology must yield empty fact set, got {facts:#?}"
        );
    }
}
