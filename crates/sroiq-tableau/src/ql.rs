//! OWL 2 QL fast-path classifier and realiser (PLAN §11 chunk 4).
//!
//! When [`crate::profile::is_in_ql`] holds and the ontology stays
//! within the polynomial fragment this module covers, classification
//! and realisation can skip the SROIQ tableau and run a deterministic
//! closure-style algorithm over the asserted axioms.
//!
//! # Coverage
//!
//! This is **not** a full OWL 2 QL conformance reasoner. The W3C
//! OWL 2 QL grammar admits a richer set of asymmetric existential
//! shapes than the polynomial-time closure algorithm here exploits;
//! and the canonical QL optimisation (PerfectRef-style query
//! rewriting over a SPARQL stack) is outside the scope of this
//! reasoner's classification + realisation services. Here we cover:
//!
//! | Rule       | Closure form                                                  |
//! |------------|---------------------------------------------------------------|
//! | `scm-sco`  | `(A ⊑ B) ∧ (B ⊑ C) → (A ⊑ C)` (transitivity of named ⊑)       |
//! | `scm-eqc`  | `EquivalentClasses(A, B, …)` ↦ pairwise `SubClassOf` chain     |
//! | `scm-spo`  | `(P ⊑ Q) ∧ (Q ⊑ R) → (P ⊑ R)` (subPropertyOf transitivity)    |
//! | `scm-eqp`  | `EquivalentObjectProperties` ↦ pairwise `SubObjectPropertyOf` |
//! | `scm-inv`  | `InverseObjectProperties(P, Q)` ↦ inverse-aware lookups       |
//! | `cax-sco`  | `(C ⊑ D) ∧ C(a) → D(a)`                                       |
//! | `prp-dom`  | `(R domain C) ∧ R(a, b) → C(a)`                               |
//! | `prp-rng`  | `(R range D) ∧ R(a, b) → D(b)`                                |
//! | `prp-spo1` | `(P ⊑ Q) ∧ P(a, b) → Q(a, b)`                                 |
//! | `prp-inv`  | `Inv(P, Q) ∧ P(a, b) → Q(b, a)` (and reverse)                 |
//! | `cax-disj` | `Disjoint(B, C) ∧ A ⊑ B ∧ A ⊑ C → A unsatisfiable`            |
//!
//! That's 11 rules — strictly fewer than RL's 13 (no transitivity
//! since QL bans `TransitiveObjectProperty`; no `cls-int1` /
//! `cls-int2` since QL bans conjunction in superclass position).
//!
//! Anything else (functional / inverse-functional / asymmetric
//! characteristics, transitivity, conjunction-in-superclass,
//! cardinality, universals, role chains) defaults to `false` and the
//! caller falls through to the SROIQ tableau.
//!
//! # Why partial QL is still useful
//!
//! QL is the natural home of "thin TBox + large ABox" data — the
//! shape we see in tenant fixture seeds (named-class hierarchies plus
//! property assertions, occasionally with domain / range / inverse).
//! For that shape this fast path is dramatically cheaper than the
//! tableau, while remaining sound and complete *for the rule subset
//! it implements*.
//!
//! # Determinism
//!
//! Every internal collection is keyed by [`BTreeSet`] / [`BTreeMap`]
//! so iteration is in raw-id order; rule application is in a fixed
//! sequence. Output is byte-identical across runs.

use crate::services::{ClassHierarchy, Realization};
use sroiq_syntax::{
    Axiom, Concept, ConceptName, FxMap, FxSet, IndividualName, Ontology, Role, RoleName,
    SubRoleExpression,
};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU64, Ordering};

// ---------------------------------------------------------------- counters

/// Process-wide counter incremented every time [`classify`] runs.
/// Phase 11 chunk 4 audit hook. Mirrors [`crate::el::el_classify_count`]
/// and [`crate::rl::rl_classify_count`].
static QL_CLASSIFY_COUNT: AtomicU64 = AtomicU64::new(0);

/// Process-wide counter incremented every time [`realize`] runs.
/// Phase 11 chunk 4 audit hook.
static QL_REALIZE_COUNT: AtomicU64 = AtomicU64::new(0);

/// Read the process-wide QL fast-path classification counter.
#[must_use]
pub fn ql_classify_count() -> u64 {
    QL_CLASSIFY_COUNT.load(Ordering::Relaxed)
}

/// Reset the QL classification counter to zero. Test-only helper —
/// production code should never observe a reset because the counter
/// is monotonic by design.
#[doc(hidden)]
pub fn reset_ql_classify_count() {
    QL_CLASSIFY_COUNT.store(0, Ordering::Relaxed);
}

/// Read the process-wide QL fast-path realisation counter.
#[must_use]
pub fn ql_realize_count() -> u64 {
    QL_REALIZE_COUNT.load(Ordering::Relaxed)
}

/// Reset the QL realisation counter to zero. Test-only helper —
/// production code should never observe a reset because the counter
/// is monotonic by design.
#[doc(hidden)]
pub fn reset_ql_realize_count() {
    QL_REALIZE_COUNT.store(0, Ordering::Relaxed);
}

// ---------------------------------------------------------------- support

/// `true` iff this fast path can handle `ontology` for classification.
///
/// Stricter than [`crate::profile::is_in_ql`] — the profile predicate
/// accepts the full QL grammar, including some asymmetric existential
/// shapes (`∃R.⊤` in superclass position) and disjointness over QL-
/// shape concepts. This chunk's closure algorithm shipped here covers
/// the polynomial fragment for atomic class / property hierarchies,
/// domain / range, inverseOf, and disjointness — i.e., the shape
/// that the typical OWL 2 QL fixture exercises.
///
/// Accepted axiom shapes:
///
/// - `SubClassOf(C, D)` where both `C` and `D` are named classes (or
///   `⊤`).
/// - `EquivalentClasses` of named classes.
/// - `DisjointClasses` of named classes — encoded as pairwise
///   `A ⊓ B ⊑ ⊥` clauses for unsat detection.
/// - `SubObjectPropertyOf(Role(p), q)` — atomic-on-atomic role
///   inclusion (no chains).
/// - `EquivalentObjectProperties` of atomic roles.
/// - `InverseObjectProperties` of two atomic roles.
/// - `ObjectPropertyDomain(R, C)` / `ObjectPropertyRange(R, C)` with
///   `C` a named class.
/// - `ClassAssertion(C, a)` with `C` a named class.
/// - `ObjectPropertyAssertion(R, a, b)` with `R` atomic.
///
/// Everything else (existentials with non-trivial fillers, universals,
/// cardinality, nominals, role chains, transitivity / functional /
/// inverse-functional / asymmetric / irreflexive / reflexive / symmetric
/// characteristics, negative property assertions, `SameIndividual` /
/// `DifferentIndividuals`) defaults to `false` and the caller falls
/// through to the SROIQ tableau.
///
/// Note: this is intentionally **more conservative** than
/// [`crate::profile::is_in_ql`]. A future chunk might lift the
/// `∃R.⊤`-in-superclass case into the closure (e.g., as a
/// "reverse-domain" rule) but the polynomial covering set is what
/// ships here.
#[must_use]
pub fn classify_supported(ontology: &Ontology) -> bool {
    crate::input_validation::validate_ontology_references(ontology).is_ok()
        && classify_supported_validated(ontology)
}

pub(crate) fn classify_supported_validated(ontology: &Ontology) -> bool {
    if crate::builtins::present(ontology) {
        return false;
    }
    if !crate::profile::is_in_ql(ontology) {
        return false;
    }
    ontology.axioms().all(|(_, ax)| is_axiom_supported(ax))
}

/// `true` iff [`realize`] can handle `ontology`. Same predicate as
/// [`classify_supported`] — the realiser reuses the classifier's
/// closure data.
#[inline]
#[must_use]
pub fn realize_supported(ontology: &Ontology) -> bool {
    crate::input_validation::validate_ontology_references(ontology).is_ok()
        && realize_supported_validated(ontology)
}

pub(crate) fn realize_supported_validated(ontology: &Ontology) -> bool {
    classify_supported_validated(ontology)
}

/// Per-axiom QL-fast-path support predicate.
///
/// Accepts the closure-relevant shapes (named classes, property
/// hierarchy, inverse, domain / range, class + property assertions,
/// disjoint classes) plus the QL-specific property characteristics
/// that the closure treats as no-ops:
///
/// - `SymmetricObjectProperty`, `AsymmetricObjectProperty`,
///   `IrreflexiveObjectProperty`, `ReflexiveObjectProperty` —
///   property-level constraints that QL admits but our polynomial
///   closure ignores (they would only matter for ABox
///   inconsistency / instance-retrieval beyond the basic
///   closure, which a future chunk could close).
/// - `DisjointObjectProperties` — analogue of `DisjointClasses`
///   for the role hierarchy, again ignored by the closure.
/// - `NegativeObjectPropertyAssertion` — ABox-level negative
///   facts; ignored by the closure (any inconsistency they
///   produce would surface via the SROIQ tableau, but the QL
///   sub-fragment we cover is limited to positive entailments).
/// - `DifferentIndividuals` — accepted as a no-op; QL admits it.
///
/// These are all shapes that the **RL** chunk-3 closure rejects
/// outright, so they are precisely what makes a fixture
/// "QL-only" relative to our fast-path order.
fn is_axiom_supported(axiom: &Axiom) -> bool {
    if !crate::profile::is_axiom_in_ql(axiom) {
        return false;
    }
    match axiom {
        // `⊤` on the LHS is QL-legal but NOT a tautology (`⊤ ⊑ B` makes
        // every individual a B); the closure has no ⊤ pseudo-node and
        // drops it, so it must route to a complete engine. `⊤` on the
        // RHS genuinely is a tautology and stays accepted.
        Axiom::SubClassOf(lhs, rhs) => {
            !matches!(lhs, Concept::Top) && is_named_or_top(lhs) && is_named_or_top(rhs)
        }
        Axiom::EquivalentClasses(parts) => {
            !parts.iter().any(|c| matches!(c, Concept::Top)) && parts.iter().all(is_named_or_top)
        }
        Axiom::DisjointClasses(parts) => parts.iter().all(|c| matches!(c, Concept::Named(_))),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(Role::Atomic(_)), Role::Atomic(_)) => {
            true
        }
        Axiom::SubObjectPropertyOf(_, _) => false,
        Axiom::EquivalentObjectProperties(rs) => {
            rs.len() >= 2 && rs.iter().all(|r| matches!(r, Role::Atomic(_)))
        }
        Axiom::InverseObjectProperties(Role::Atomic(_), Role::Atomic(_)) => true,
        Axiom::InverseObjectProperties(_, _) => false,
        Axiom::ObjectPropertyDomain(Role::Atomic(_), c)
        | Axiom::ObjectPropertyRange(Role::Atomic(_), c) => {
            matches!(c, Concept::Named(_))
        }
        Axiom::ObjectPropertyDomain(_, _) | Axiom::ObjectPropertyRange(_, _) => false,
        Axiom::ClassAssertion(c, _) => matches!(c, Concept::Named(_)),
        Axiom::ObjectPropertyAssertion(Role::Atomic(_) | Role::Inverse(_), _, _) => true,
        Axiom::ObjectPropertyAssertion(_, _, _) => false,
        // QL-admitted property characteristics the polynomial closure
        // does NOT implement. These were previously accepted as no-ops,
        // which is WRONG in both directions (evaluation §5.1):
        //
        // - `Asymmetric` / `Irreflexive` / `NegativeObjectPropertyAssertion`
        //   / `DisjointObjectProperties` can make the ontology
        //   inconsistent — ignoring them reports a consistent
        //   realization for an inconsistent input.
        // - `Symmetric` / `Reflexive` feed domain/range-derived types
        //   through symmetric/reflexive edges — ignoring them silently
        //   drops entailments from `realize`.
        //
        // Until the closure implements their rules, such ontologies
        // must route to a complete engine.
        Axiom::SymmetricObjectProperty(_)
        | Axiom::AsymmetricObjectProperty(_)
        | Axiom::IrreflexiveObjectProperty(_)
        | Axiom::ReflexiveObjectProperty(_)
        | Axiom::DisjointObjectProperties(_)
        | Axiom::NegativeObjectPropertyAssertion(_, _, _) => false,
        // QL admits DifferentIndividuals; with no equality reasoning in
        // the closure (no SameIndividual, no functionality), it cannot
        // trigger an inconsistency, so accepting it as a no-op is sound.
        Axiom::DifferentIndividuals(_) => true,
        // Outside QL profile entirely — already rejected at the
        // top of this function via `is_axiom_in_ql`. Defensive
        // arm.
        Axiom::TransitiveObjectProperty(_)
        | Axiom::FunctionalObjectProperty(_)
        | Axiom::InverseFunctionalObjectProperty(_)
        | Axiom::SameIndividual(_)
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

/// `true` iff `c` is a named class or `⊤`.
fn is_named_or_top(c: &Concept) -> bool {
    matches!(c, Concept::Named(_) | Concept::Top)
}

// ---------------------------------------------------------------- program

/// Closure-style QL fast-path program built from an OWL 2 QL ontology.
///
/// Holds the materialised facts (class memberships, role assertions),
/// the asserted axiom-derived rule data (subClassOf / subPropertyOf /
/// inverse / domain / range), and a saturation flag.
///
/// # Layout
///
/// - `class_membership: BTreeSet<(ConceptName, IndividualName)>` —
///   `(C, a)` ⇔ `a` is provably typed `C`.
/// - `role_assertions: BTreeMap<RoleName, BTreeSet<(IndividualName, IndividualName)>>` —
///   per-role `R(a, b)` set.
/// - `subclass: BTreeSet<(ConceptName, ConceptName)>` — derived
///   subClassOf hierarchy (transitively closed via `scm-sco`).
/// - `subprop: BTreeSet<(RoleName, RoleName)>` — derived
///   subPropertyOf hierarchy (transitively closed via `scm-spo`).
///
/// Plus the input rule data (`domain`, `range`, `inverse`,
/// `disjoint_pairs`).
///
/// # Example
///
/// ```
/// use sroiq_tableau::ql::QlProgram;
/// use sroiq_syntax::{Axiom, Concept, Ontology};
///
/// let mut o = Ontology::new();
/// let a = o.interner_mut().intern_concept("A");
/// let b = o.interner_mut().intern_concept("B");
/// let alice = o.interner_mut().intern_individual("alice");
/// o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
/// o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
///
/// let mut prog = QlProgram::from_ontology(&o).unwrap();
/// prog.saturate();
/// // After saturation, alice is provably typed both A and B.
/// assert!(prog.has_class_membership(b, alice));
/// ```
#[derive(Clone, Debug, Default)]
pub struct QlProgram {
    /// Public source concepts. Private normalization slots remain available to
    /// the closure but are projected out of every user-facing result.
    public_concept_slots: Vec<bool>,

    /// Named source individuals. Blank-node individuals participate in closure
    /// and clash detection but never escape through public realization output.
    named_individual_slots: Vec<bool>,

    // ---- derived facts ----
    /// `(C, a)` ⇔ `a ∈ C` (provably).
    class_membership: BTreeSet<(ConceptName, IndividualName)>,
    /// `(a, b)` ∈ `role_assertions[R]` ⇔ `R(a, b)` (provably).
    role_assertions: BTreeMap<RoleName, BTreeSet<(IndividualName, IndividualName)>>,
    /// Derived (transitively closed) subClassOf hierarchy. Reflexive
    /// pairs are not stored.
    subclass: BTreeSet<(ConceptName, ConceptName)>,
    /// Derived (transitively closed) subPropertyOf hierarchy.
    subprop: BTreeSet<(RoleName, RoleName)>,

    // ---- input rule data ----
    /// `(R, C)`: `R domain C`.
    domain: BTreeMap<RoleName, BTreeSet<ConceptName>>,
    /// `(R, D)`: `R range D`.
    range: BTreeMap<RoleName, BTreeSet<ConceptName>>,
    /// `(P, Q)`: `Inv(P, Q)` — every `P(a, b)` implies `Q(b, a)` and
    /// vice versa. Stored canonicalised so `(p, q)` with `p ≤ q`.
    inverse: BTreeSet<(RoleName, RoleName)>,
    /// Pairs `(A, B)` asserted disjoint (from `DisjointClasses`).
    /// If the same individual belongs to both `A` and `B`, the
    /// ontology is inconsistent.
    disjoint_pairs: BTreeSet<(ConceptName, ConceptName)>,
    /// Set after [`Self::saturate`]. `inconsistent` ⇔ saturation found
    /// a disjointness violation. Realisation honours this per the
    /// `compute_reasoning_summary` convention (return empty).
    inconsistent: bool,
}

impl QlProgram {
    /// Build a [`QlProgram`] from `ontology`.
    ///
    /// Malformed source references and ontologies outside the supported QL
    /// classification fragment return
    /// [`crate::reasoner::ReasonerError::InvalidArgument`].
    pub fn from_ontology(ontology: &Ontology) -> Result<Self, crate::reasoner::ReasonerError> {
        crate::input_validation::validate_ontology_references(ontology)?;
        if !classify_supported_validated(ontology) {
            return Err(crate::reasoner::ReasonerError::InvalidArgument(
                "ontology is outside the supported QL program fragment".to_owned(),
            ));
        }
        Ok(Self::from_ontology_validated(ontology))
    }

    pub(crate) fn from_ontology_validated(ontology: &Ontology) -> Self {
        let interner = ontology.interner();
        let public_concept_slots = (0..interner.concept_count())
            .map(|raw| interner.is_public_concept(ConceptName::from_raw(raw as u32)))
            .collect();
        let named_individual_slots = (0..interner.individual_count())
            .map(|raw| interner.is_named_individual(IndividualName::from_raw(raw as u32)))
            .collect();
        let mut prog = Self {
            public_concept_slots,
            named_individual_slots,
            ..Self::default()
        };
        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::SubClassOf(lhs, rhs) => prog.absorb_subclass(lhs, rhs),
                Axiom::EquivalentClasses(parts) => {
                    if parts.len() < 2 {
                        continue;
                    }
                    // Pairwise SubClassOf: P₀ ⊑ P₁ ⊑ … ⊑ Pₙ ⊑ P₀.
                    for window in parts.windows(2) {
                        prog.absorb_subclass(&window[0], &window[1]);
                    }
                    if let (Some(first), Some(last)) = (parts.first(), parts.last()) {
                        prog.absorb_subclass(last, first);
                    }
                }
                Axiom::DisjointClasses(parts) => {
                    for i in 0..parts.len() {
                        for j in (i + 1)..parts.len() {
                            if let (Concept::Named(a), Concept::Named(b)) = (&parts[i], &parts[j]) {
                                let pair = if a <= b { (*a, *b) } else { (*b, *a) };
                                prog.disjoint_pairs.insert(pair);
                            }
                        }
                    }
                }
                Axiom::SubObjectPropertyOf(
                    SubRoleExpression::Role(Role::Atomic(p)),
                    Role::Atomic(q),
                ) if p != q => {
                    prog.subprop.insert((*p, *q));
                }
                Axiom::EquivalentObjectProperties(rs) => {
                    if rs.len() < 2 {
                        continue;
                    }
                    let names: Vec<RoleName> = rs
                        .iter()
                        .filter_map(|r| match r {
                            Role::Atomic(n) => Some(*n),
                            _ => None,
                        })
                        .collect();
                    if names.len() < 2 {
                        continue;
                    }
                    for i in 0..names.len() {
                        for j in 0..names.len() {
                            if i == j {
                                continue;
                            }
                            prog.subprop.insert((names[i], names[j]));
                        }
                    }
                }
                Axiom::InverseObjectProperties(Role::Atomic(p), Role::Atomic(q)) => {
                    let pair = if p <= q { (*p, *q) } else { (*q, *p) };
                    prog.inverse.insert(pair);
                }
                Axiom::ObjectPropertyDomain(Role::Atomic(r), Concept::Named(c)) => {
                    prog.domain.entry(*r).or_default().insert(*c);
                }
                Axiom::ObjectPropertyRange(Role::Atomic(r), Concept::Named(c)) => {
                    prog.range.entry(*r).or_default().insert(*c);
                }
                Axiom::ClassAssertion(Concept::Named(c), ind) => {
                    prog.class_membership.insert((*c, *ind));
                }
                Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b) => {
                    prog.role_assertions.entry(*r).or_default().insert((*a, *b));
                }
                Axiom::ObjectPropertyAssertion(Role::Inverse(r), a, b) => {
                    prog.role_assertions.entry(*r).or_default().insert((*b, *a));
                }
                _ => {
                    // Unsupported shapes — gated upstream by
                    // `classify_supported`. Defensive: do nothing.
                }
            }
        }
        prog
    }

    /// Absorb a `SubClassOf(lhs, rhs)` axiom, keeping only the
    /// named-on-named direct edge (the QL closure operates on atomic
    /// concepts only).
    fn absorb_subclass(&mut self, lhs: &Concept, rhs: &Concept) {
        // ⊤ on the RHS is a tautology. ⊤ on the LHS is NOT — the gate
        // (`is_axiom_supported`) rejects it before the closure runs;
        // the early return here is defensive.
        if matches!(lhs, Concept::Top) || matches!(rhs, Concept::Top) {
            return;
        }
        if let (Concept::Named(a), Concept::Named(b)) = (lhs, rhs)
            && a != b
        {
            self.subclass.insert((*a, *b));
        }
    }

    /// Run the QL closure to fixpoint. Idempotent — calling twice
    /// has no effect.
    pub fn saturate(&mut self) {
        self.saturate_with_cancel(None)
            .expect("infallible without a cancel token");
    }

    /// Phase 14 perf #2 follow-up: cancellation-aware QL fixpoint.
    /// Each outer rule-sweep iteration honours the token. QL is
    /// polynomial-time so an outer-loop check (rather than the 1024-
    /// iteration mask used in the SROIQ engine) gives sub-iteration
    /// cancellation latency without per-rule overhead.
    pub fn saturate_with_cancel(
        &mut self,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        loop {
            if let Some(token) = cancel
                && token.is_cancelled()
            {
                return Err(crate::cancel::Cancelled);
            }
            let initial = self.size();
            self.apply_scm_sco();
            self.apply_scm_spo();
            self.apply_cax_sco();
            self.apply_prp_dom();
            self.apply_prp_rng();
            self.apply_prp_spo1();
            self.apply_prp_inv();
            if self.size() == initial {
                break;
            }
        }
        // Detect inconsistency: any individual in two disjoint classes.
        let mut classes_of: BTreeMap<IndividualName, BTreeSet<ConceptName>> = BTreeMap::new();
        for &(c, a) in &self.class_membership {
            classes_of.entry(a).or_default().insert(c);
        }
        'outer: for classes in classes_of.values() {
            let names: Vec<ConceptName> = classes.iter().copied().collect();
            for i in 0..names.len() {
                for j in (i + 1)..names.len() {
                    let pair = if names[i] <= names[j] {
                        (names[i], names[j])
                    } else {
                        (names[j], names[i])
                    };
                    if self.disjoint_pairs.contains(&pair) {
                        self.inconsistent = true;
                        break 'outer;
                    }
                }
            }
        }
        Ok(())
    }

    /// Total fact count across all storage. Used to detect fixpoint:
    /// if `size()` doesn't grow across an iteration, no rule fired.
    fn size(&self) -> usize {
        let role_assertions: usize = self.role_assertions.values().map(BTreeSet::len).sum();
        self.class_membership.len() + role_assertions + self.subclass.len() + self.subprop.len()
    }

    /// `scm-sco`: the subClassOf hierarchy is transitive.
    /// `(A ⊑ B) ∧ (B ⊑ C) → (A ⊑ C)`.
    fn apply_scm_sco(&mut self) {
        let snapshot: Vec<(ConceptName, ConceptName)> = self.subclass.iter().copied().collect();
        let mut new_pairs: Vec<(ConceptName, ConceptName)> = Vec::new();
        for &(a, b) in &snapshot {
            for &(c, d) in &snapshot {
                if b == c && a != d {
                    new_pairs.push((a, d));
                }
            }
        }
        for pair in new_pairs {
            self.subclass.insert(pair);
        }
    }

    /// `scm-spo`: subPropertyOf is transitive.
    fn apply_scm_spo(&mut self) {
        let snapshot: Vec<(RoleName, RoleName)> = self.subprop.iter().copied().collect();
        let mut new_pairs: Vec<(RoleName, RoleName)> = Vec::new();
        for &(a, b) in &snapshot {
            for &(c, d) in &snapshot {
                if b == c && a != d {
                    new_pairs.push((a, d));
                }
            }
        }
        for pair in new_pairs {
            self.subprop.insert(pair);
        }
    }

    /// `cax-sco`: `(C ⊑ D) ∧ C(a) → D(a)`. Saturates against the
    /// (now-transitive) subClassOf hierarchy in one pass.
    fn apply_cax_sco(&mut self) {
        let memberships_snap: Vec<(ConceptName, IndividualName)> =
            self.class_membership.iter().copied().collect();
        let subclass_snap: Vec<(ConceptName, ConceptName)> =
            self.subclass.iter().copied().collect();
        let mut new_facts: Vec<(ConceptName, IndividualName)> = Vec::new();
        for &(c, a) in &memberships_snap {
            for &(sub, sup) in &subclass_snap {
                if sub == c {
                    new_facts.push((sup, a));
                }
            }
        }
        for fact in new_facts {
            self.class_membership.insert(fact);
        }
    }

    /// `prp-dom`: `(R domain C) ∧ R(a, b) → C(a)`.
    fn apply_prp_dom(&mut self) {
        let mut new_facts: Vec<(ConceptName, IndividualName)> = Vec::new();
        for (role, doms) in &self.domain {
            if let Some(pairs) = self.role_assertions.get(role) {
                for &(a, _) in pairs {
                    for &c in doms {
                        new_facts.push((c, a));
                    }
                }
            }
        }
        for fact in new_facts {
            self.class_membership.insert(fact);
        }
    }

    /// `prp-rng`: `(R range D) ∧ R(a, b) → D(b)`.
    fn apply_prp_rng(&mut self) {
        let mut new_facts: Vec<(ConceptName, IndividualName)> = Vec::new();
        for (role, rngs) in &self.range {
            if let Some(pairs) = self.role_assertions.get(role) {
                for &(_, b) in pairs {
                    for &d in rngs {
                        new_facts.push((d, b));
                    }
                }
            }
        }
        for fact in new_facts {
            self.class_membership.insert(fact);
        }
    }

    /// `prp-spo1`: `(P ⊑ Q) ∧ P(a, b) → Q(a, b)`.
    fn apply_prp_spo1(&mut self) {
        let subprop_snap: Vec<(RoleName, RoleName)> = self.subprop.iter().copied().collect();
        let role_snap: Vec<(RoleName, IndividualName, IndividualName)> = self
            .role_assertions
            .iter()
            .flat_map(|(r, pairs)| pairs.iter().map(move |&(a, b)| (*r, a, b)))
            .collect();
        let mut new_facts: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        for &(sub, sup) in &subprop_snap {
            for &(r, a, b) in &role_snap {
                if r == sub {
                    new_facts.push((sup, a, b));
                }
            }
        }
        for (r, a, b) in new_facts {
            self.role_assertions.entry(r).or_default().insert((a, b));
        }
    }

    /// `prp-inv`: `Inv(P, Q) ∧ P(a, b) → Q(b, a)` and the reverse.
    /// Inverse is symmetric: a single pair `(p, q)` triggers both
    /// `P → Q` and `Q → P` derivations.
    fn apply_prp_inv(&mut self) {
        let inv_snap: Vec<(RoleName, RoleName)> = self.inverse.iter().copied().collect();
        let mut new_facts: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        for (p, q) in inv_snap {
            if let Some(pairs) = self.role_assertions.get(&p) {
                for &(a, b) in pairs {
                    new_facts.push((q, b, a));
                }
            }
            if let Some(pairs) = self.role_assertions.get(&q) {
                for &(a, b) in pairs {
                    new_facts.push((p, b, a));
                }
            }
        }
        for (r, a, b) in new_facts {
            self.role_assertions.entry(r).or_default().insert((a, b));
        }
    }

    /// `true` iff the saturation derived `c(a)`.
    #[must_use]
    pub fn has_class_membership(&self, c: ConceptName, a: IndividualName) -> bool {
        self.class_membership.contains(&(c, a))
    }

    /// `true` iff the saturation derived `r(a, b)`.
    #[must_use]
    pub fn has_role_assertion(&self, r: RoleName, a: IndividualName, b: IndividualName) -> bool {
        self.role_assertions
            .get(&r)
            .is_some_and(|set| set.contains(&(a, b)))
    }

    /// `true` iff `P ⊑ Q` lies in the saturated property hierarchy.
    #[must_use]
    pub fn has_subprop(&self, p: RoleName, q: RoleName) -> bool {
        self.subprop.contains(&(p, q))
    }

    /// Build the [`ClassHierarchy`] view from the saturated program.
    /// `original_concept_count` bounds the caller's source interner;
    /// the retained public-slot mask additionally excludes private
    /// normalization concepts from the result.
    #[must_use]
    pub fn classify_now(&self, original_concept_count: usize) -> ClassHierarchy {
        let original_concepts = self.public_concepts_in_range(original_concept_count);
        if self.inconsistent {
            let all_unsat: BTreeSet<ConceptName> = original_concepts.iter().copied().collect();
            return build_hierarchy_from_supers(&FxMap::default(), &all_unsat, &original_concepts);
        }

        // Build a per-subject view of the closed `subclass` set,
        // filtered to public source concepts. `supers_of[c]`
        // holds every named `d` such that `c ⊑ d` (with `c ≠ d`).
        // Cost: `O(|self.subclass|)` — one pass.
        let internal_supers = self.subclass_by_subject();
        let supers_of = self.subclass_by_public_subject(original_concept_count);

        // Disjointness-driven unsatisfiability: A ⊑ X, A ⊑ Y, X ⊓ Y ⊑ ⊥
        // ⇒ A unsatisfiable. We walk each concept's reflexive supers
        // view (the closed superset plus `c` itself) and probe every
        // pair against the disjointness set.
        let mut unsatisfiable: BTreeSet<ConceptName> = BTreeSet::new();
        for &c in &original_concepts {
            let empty: FxSet<ConceptName> = FxSet::default();
            let mut sups: Vec<ConceptName> = internal_supers
                .get(&c)
                .unwrap_or(&empty)
                .iter()
                .copied()
                .collect();
            sups.push(c);
            sups.sort_unstable();
            sups.dedup();
            for i in 0..sups.len() {
                for j in (i + 1)..sups.len() {
                    let pair = if sups[i] <= sups[j] {
                        (sups[i], sups[j])
                    } else {
                        (sups[j], sups[i])
                    };
                    if self.disjoint_pairs.contains(&pair) {
                        unsatisfiable.insert(c);
                    }
                }
            }
        }

        build_hierarchy_from_supers(&supers_of, &unsatisfiable, &original_concepts)
    }

    fn public_concepts_in_range(&self, original_concept_count: usize) -> Vec<ConceptName> {
        self.public_concept_slots
            .iter()
            .take(original_concept_count)
            .enumerate()
            .filter(|(_, public)| **public)
            .map(|(raw, _)| ConceptName::from_raw(raw as u32))
            .collect()
    }

    #[inline]
    fn is_public_concept_in_range(
        &self,
        concept: ConceptName,
        original_concept_count: usize,
    ) -> bool {
        let raw = concept.as_u32() as usize;
        raw < original_concept_count && self.public_concept_slots.get(raw).copied().unwrap_or(false)
    }

    /// Build a per-subject view of the closed [`subclass`](Self::subclass)
    /// pair set. `supers_of[c]` is the set of named concepts `d` such
    /// that `c ⊑ d` (transitively) and both `c`, `d` are public source
    /// concepts in range. Reflexive pairs (`c ⊑ c`) are
    /// excluded from the entries themselves; callers that need the
    /// reflexive view add `c` back explicitly.
    ///
    /// Cost: `O(|subclass|)` — single linear pass over the saturated
    /// pair set, no quadratic walk.
    fn subclass_by_subject(&self) -> FxMap<ConceptName, FxSet<ConceptName>> {
        let mut supers_of: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
        for &(sub, sup) in &self.subclass {
            if sub != sup {
                supers_of.entry(sub).or_default().insert(sup);
            }
        }
        supers_of
    }

    fn subclass_by_public_subject(
        &self,
        original_concept_count: usize,
    ) -> FxMap<ConceptName, FxSet<ConceptName>> {
        let mut supers_of: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
        for &(sub, sup) in &self.subclass {
            if !self.is_public_concept_in_range(sub, original_concept_count)
                || !self.is_public_concept_in_range(sup, original_concept_count)
            {
                continue;
            }
            if sub == sup {
                continue;
            }
            supers_of.entry(sub).or_default().insert(sup);
        }
        supers_of
    }

    /// Build the [`Realization`] view from the saturated program.
    /// `original_concept_count` bounds the source interner; the public-slot
    /// mask filters private normalization concepts before specificity testing.
    ///
    /// The most-specific filter answers "is `d ⊑ c` strictly more
    /// specific than `c`?" with a single membership lookup against
    /// the per-subject closed superset map (already maintained by the
    /// saturator's `subclass` set). No global pair-set materialisation
    /// or transitive-closure pass needed — the saturator's data is
    /// already closed.
    #[must_use]
    pub fn realize_now(
        &self,
        _hierarchy: &ClassHierarchy,
        original_concept_count: usize,
    ) -> Realization {
        if self.inconsistent {
            // Inconsistent ontology: empty realisation per the
            // `compute_reasoning_summary` convention.
            return Realization::default();
        }
        let supers_of = self.subclass_by_public_subject(original_concept_count);
        let strictly_subsumes = |d: ConceptName, c: ConceptName| -> bool {
            if d == c {
                return false;
            }
            let d_sub_c = supers_of.get(&d).is_some_and(|set| set.contains(&c));
            let c_sub_d = supers_of.get(&c).is_some_and(|set| set.contains(&d));
            d_sub_c && !c_sub_d
        };
        let mut classes_of: BTreeMap<IndividualName, BTreeSet<ConceptName>> = BTreeMap::new();
        for &(c, a) in &self.class_membership {
            if self.is_public_concept_in_range(c, original_concept_count)
                && self
                    .named_individual_slots
                    .get(a.as_u32() as usize)
                    .copied()
                    .unwrap_or(false)
            {
                classes_of.entry(a).or_default().insert(c);
            }
        }
        let mut assertions: BTreeSet<(ConceptName, IndividualName)> = BTreeSet::new();
        for (ind, ind_types) in &classes_of {
            for &c in ind_types {
                let mut more_specific_exists = false;
                for &d in ind_types {
                    if strictly_subsumes(d, c) {
                        more_specific_exists = true;
                        break;
                    }
                }
                if !more_specific_exists {
                    assertions.insert((c, *ind));
                }
            }
        }
        Realization { assertions }
    }
}

// ---------------------------------------------------------------- public

/// Run the OWL 2 QL fast-path classifier. Returns a [`ClassHierarchy`]
/// in the same shape as [`crate::services::classify`].
///
/// # Preconditions
///
/// Malformed source references and ontologies outside the supported QL
/// fragment return [`crate::reasoner::ReasonerError::InvalidArgument`].
pub fn classify(ontology: &Ontology) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    classify_with_cancel(ontology, None)
}

/// Cancellation-aware variant of [`classify`].
pub fn classify_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    if cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled) {
        return Err(crate::reasoner::ReasonerError::Cancelled);
    }
    crate::input_validation::validate_ontology_references(ontology)?;
    if !classify_supported_validated(ontology) {
        return Err(crate::reasoner::ReasonerError::InvalidArgument(
            "ontology is outside the supported QL classification fragment".to_owned(),
        ));
    }
    classify_validated_with_cancel(ontology, cancel)
        .map_err(|_| crate::reasoner::ReasonerError::Cancelled)
}

pub(crate) fn classify_validated(ontology: &Ontology) -> ClassHierarchy {
    classify_validated_with_cancel(ontology, None).expect("uncancellable validated QL input")
}

pub(crate) fn classify_validated_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<ClassHierarchy, crate::cancel::Cancelled> {
    QL_CLASSIFY_COUNT.fetch_add(1, Ordering::Relaxed);
    let mut prog = QlProgram::from_ontology_validated(ontology);
    prog.saturate_with_cancel(cancel)?;
    Ok(prog.classify_now(ontology.interner().concept_count()))
}

/// Run the OWL 2 QL fast-path realiser. Returns a [`Realization`] in
/// the same shape as [`crate::services::realize`].
///
/// # Preconditions
///
/// Malformed source references and ontologies outside the supported QL
/// realization fragment return
/// [`crate::reasoner::ReasonerError::InvalidArgument`].
///
/// # Soundness on inconsistency
///
/// If the saturation derives a disjointness violation, the
/// realisation returns an empty assertion set — mirroring
/// [`crate::services::compute_reasoning_summary`]'s convention for
/// inconsistent ontologies.
pub fn realize(ontology: &Ontology) -> Result<Realization, crate::reasoner::ReasonerError> {
    realize_with_cancel(ontology, None)
}

/// Cancellation-aware variant of [`realize`].
pub fn realize_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Realization, crate::reasoner::ReasonerError> {
    if cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled) {
        return Err(crate::reasoner::ReasonerError::Cancelled);
    }
    crate::input_validation::validate_ontology_references(ontology)?;
    if !realize_supported_validated(ontology) {
        return Err(crate::reasoner::ReasonerError::InvalidArgument(
            "ontology is outside the supported QL realization fragment".to_owned(),
        ));
    }
    realize_validated_with_cancel(ontology, cancel)
        .map_err(|_| crate::reasoner::ReasonerError::Cancelled)
}

pub(crate) fn realize_validated_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Realization, crate::cancel::Cancelled> {
    QL_REALIZE_COUNT.fetch_add(1, Ordering::Relaxed);
    let hierarchy = classify_validated_with_cancel(ontology, cancel)?;
    let mut prog = QlProgram::from_ontology_validated(ontology);
    prog.saturate_with_cancel(cancel)?;
    let original_concept_count = ontology.interner().concept_count();
    Ok(prog.realize_now(&hierarchy, original_concept_count))
}

/// Derive a [`ClassHierarchy`] (equivalence classes + transitive
/// reduction) directly from a per-concept closed-superset map.
///
/// # Why this exists
///
/// The naive transitive reduction over a flat closed pair set is
/// `O(N³)`: for each of the `~N²` pairs `(c, d)` you walk every
/// concept `e` testing whether it sits between them. Large
/// thin-TBox ontologies that route through QL exhibit the same
/// SNOMED-style cliff this avoids.
///
/// This helper avoids the global pair set entirely. For each concept
/// `c`, `supers_of[c]` lists exactly `c`'s supertypes (transitively
/// closed). A concept `d ∈ supers_of[c]` is a **direct** supertype
/// of `c` iff there is no other `e ∈ supers_of[c]` with
/// `d ∈ supers_of[e]`. Cost: `O(|supers_of[c]|² · 1)` per concept.
///
/// # Equivalence and unsatisfiability
///
/// - `c ~ d` iff `d ∈ supers_of[c]` AND `c ∈ supers_of[d]`. Local
///   check.
/// - Concepts in `unsatisfiable` emit no direct edges and are
///   excluded from equivalence-class enumeration.
///
/// # Determinism
///
/// `original_concepts` is iterated in raw-id order; equivalence-class
/// membership and the resulting [`BTreeSet`] of direct edges are
/// byte-identical across runs.
fn build_hierarchy_from_supers(
    supers_of: &FxMap<ConceptName, FxSet<ConceptName>>,
    unsatisfiable: &BTreeSet<ConceptName>,
    original_concepts: &[ConceptName],
) -> ClassHierarchy {
    let satisfiable: Vec<ConceptName> = original_concepts
        .iter()
        .copied()
        .filter(|c| !unsatisfiable.contains(c))
        .collect();
    let equivalent = |a: ConceptName, b: ConceptName| -> bool {
        if a == b {
            return true;
        }
        let a_sees_b = supers_of.get(&a).is_some_and(|set| set.contains(&b));
        let b_sees_a = supers_of.get(&b).is_some_and(|set| set.contains(&a));
        a_sees_b && b_sees_a
    };
    let mut visited: BTreeSet<ConceptName> = BTreeSet::new();
    let mut equivalence_classes: Vec<Vec<ConceptName>> = Vec::new();
    for &c in &satisfiable {
        if visited.contains(&c) {
            continue;
        }
        let mut class: Vec<ConceptName> = vec![c];
        if let Some(c_sup) = supers_of.get(&c) {
            for &d in c_sup {
                if d == c {
                    continue;
                }
                if unsatisfiable.contains(&d) {
                    continue;
                }
                if supers_of.get(&d).is_some_and(|d_sup| d_sup.contains(&c)) {
                    class.push(d);
                }
            }
        }
        for member in &class {
            visited.insert(*member);
        }
        if class.len() > 1 {
            class.sort_unstable();
            equivalence_classes.push(class);
        }
    }

    let mut direct: BTreeSet<(ConceptName, ConceptName)> = BTreeSet::new();
    for &sub in &satisfiable {
        let Some(sub_sup) = supers_of.get(&sub) else {
            continue;
        };
        for &sup in sub_sup {
            if unsatisfiable.contains(&sup) {
                continue;
            }
            if equivalent(sub, sup) {
                continue;
            }
            let mut has_intermediate = false;
            for &e in sub_sup {
                if unsatisfiable.contains(&e) {
                    continue;
                }
                if equivalent(e, sub) || equivalent(e, sup) {
                    continue;
                }
                if supers_of.get(&e).is_some_and(|e_sup| e_sup.contains(&sup)) {
                    has_intermediate = true;
                    break;
                }
            }
            if !has_intermediate {
                direct.insert((sub, sup));
            }
        }
    }

    ClassHierarchy {
        concepts: original_concepts.to_vec(),
        direct_subsumptions: direct,
        unsatisfiable: unsatisfiable.clone(),
        equivalence_classes,
    }
}

// ---------------------------------------------------------------- tests

#[cfg(test)]
mod tests {
    use super::*;
    fn classify(ontology: &Ontology) -> ClassHierarchy {
        super::classify(ontology).expect("valid QL test ontology")
    }
    fn realize(ontology: &Ontology) -> Realization {
        super::realize(ontology).expect("valid QL test ontology")
    }
    use sroiq_syntax::Axiom;

    fn cn(o: &mut Ontology, name: &str) -> ConceptName {
        o.interner_mut().intern_concept(name)
    }

    #[test]
    fn ql_classify_simple_hierarchy() {
        // A ⊑ B, B ⊑ C, C ⊑ D. Asserted hierarchy is already a chain;
        // the closure adds (A, C), (A, D), (B, D); transitive
        // reduction prunes those back to {(A, B), (B, C), (C, D)}.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));
        assert!(classify_supported(&o));

        let h = classify(&o);
        let direct: BTreeSet<(ConceptName, ConceptName)> =
            h.direct_subsumptions.iter().copied().collect();
        let expected: BTreeSet<(ConceptName, ConceptName)> =
            [(a, b), (b, c), (c, d)].into_iter().collect();
        assert_eq!(
            direct, expected,
            "transitive reduction must yield exactly the chain edges: {direct:?}"
        );
        assert!(h.unsatisfiable.is_empty());
        assert!(h.equivalence_classes.is_empty());
    }

    #[test]
    fn ql_classify_inverseof() {
        // P inverseOf Q, R(alice, bob). The inverse rule fires twice
        // — once on each direction — and the saturated subprop
        // hierarchy stays empty because P and Q are not subsumed by
        // each other.
        //
        // Asserted: P, Q atomic; Inv(P, Q); P(alice, bob).
        // Derived (via prp-inv): Q(bob, alice).
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_role("P");
        let q = o.interner_mut().intern_role("Q");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(p),
            Role::Atomic(q),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(p), alice, bob));
        assert!(classify_supported(&o));

        let mut prog = QlProgram::from_ontology(&o).expect("valid QL test ontology");
        prog.saturate();
        assert!(
            prog.has_role_assertion(q, bob, alice),
            "prp-inv must derive Q(bob, alice): {:?}",
            prog.role_assertions
        );
        // Add the dual: assert Q(carol, dave); inverse should also
        // derive P(dave, carol).
        let carol = o.interner_mut().intern_individual("carol");
        let dave = o.interner_mut().intern_individual("dave");
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(q), carol, dave));
        let mut prog2 = QlProgram::from_ontology(&o).expect("valid QL test ontology");
        prog2.saturate();
        assert!(
            prog2.has_role_assertion(p, dave, carol),
            "prp-inv reverse direction must derive P(dave, carol): {:?}",
            prog2.role_assertions
        );
    }

    #[test]
    fn ql_classify_disjoint_unsatisfiable() {
        // A ⊑ B, A ⊑ C, Disjoint(B, C) ⇒ A unsatisfiable.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(b),
            Concept::named(c),
        ]));
        assert!(classify_supported(&o));

        let h = classify(&o);
        assert!(
            h.unsatisfiable.contains(&a),
            "A must be in the unsatisfiable set: {:?}",
            h.unsatisfiable
        );
    }

    #[test]
    fn ql_realize_with_subclass_and_property_domain() {
        // A(alice), A ⊑ B, R domain C, R(alice, bob). After saturation:
        //   class_membership: A(alice), B(alice) [via cax-sco],
        //                     C(alice) [via prp-dom].
        // Realisation (most-specific): A is the most-specific named
        // type for alice on the A → B chain (B is a super of A);
        // C is incomparable to {A, B} so it's also kept.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let r = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(r),
            Concept::named(c),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
        assert!(classify_supported(&o));

        // Saturation-level checks.
        let mut prog = QlProgram::from_ontology(&o).expect("valid QL test ontology");
        prog.saturate();
        assert!(
            prog.has_class_membership(a, alice),
            "A(alice) must be in saturation: {:?}",
            prog.class_membership
        );
        assert!(
            prog.has_class_membership(b, alice),
            "cax-sco must derive B(alice): {:?}",
            prog.class_membership
        );
        assert!(
            prog.has_class_membership(c, alice),
            "prp-dom must derive C(alice): {:?}",
            prog.class_membership
        );

        // Realisation-level check (most-specific filter).
        let r_out = realize(&o);
        // alice's types are {A, B, C}. A ⊑ B (so B is dropped),
        // C is incomparable to {A, B} (so it's kept), A is most
        // specific on its chain (kept). Expected: {(A, alice),
        // (C, alice)}.
        assert!(
            r_out.assertions.contains(&(a, alice)),
            "A must remain after most-specific filter: {:?}",
            r_out.assertions
        );
        assert!(
            r_out.assertions.contains(&(c, alice)),
            "C (incomparable to A) must remain: {:?}",
            r_out.assertions
        );
        assert!(
            !r_out.assertions.contains(&(b, alice)),
            "B (super of A) must be dropped: {:?}",
            r_out.assertions
        );
    }

    /// `classify` bumps `QL_CLASSIFY_COUNT` exactly once per call.
    ///
    /// `#[ignore]`-tagged because the counter is process-wide; under
    /// the parallel test runner other tests' classify() calls bump
    /// the same atomic and break the strict `== 1` assertion.
    /// Run with `--test-threads=1 --ignored` for the gate.
    ///
    /// To land *uniquely* in the QL fast path under the
    /// EL → RL → QL → SROIQ ordering, the fixture must lie
    /// outside EL **and** outside RL's chunk-3 closure. The QL
    /// admits but RL chunk-3 rejects axioms like
    /// `IrreflexiveObjectProperty`, `AsymmetricObjectProperty`,
    /// `DisjointObjectProperties`, `NegativeObjectPropertyAssertion`,
    /// `DifferentIndividuals`. Here we use `DifferentIndividuals`
    /// because it's the simplest QL-only ABox shape.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn ql_classify_count_increments() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("ql_only_rel");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Inverse(r),
            alice,
            bob,
        ));
        assert!(classify_supported(&o));
        assert!(
            !crate::el::classify_supported(&o),
            "fixture must lie outside the EL fast path"
        );
        assert!(
            !crate::rl::classify_supported(&o),
            "fixture must lie outside the RL chunk-3 closure"
        );

        reset_ql_classify_count();
        let _ = classify(&o);
        assert_eq!(ql_classify_count(), 1);
    }

    /// `realize` bumps `QL_REALIZE_COUNT` exactly once per call (and
    /// `QL_CLASSIFY_COUNT` once via the most-specific filter).
    /// Same `#[ignore]` rationale as the classify counter test.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn ql_realize_count_increments() {
        // Same QL-only shape — `DifferentIndividuals` lifts us out
        // of RL's chunk-3 closure. Add a ClassAssertion so `realize`
        // has work to do.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("ql_only_rel");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Inverse(r),
            alice,
            bob,
        ));
        assert!(realize_supported(&o));
        assert!(
            !crate::el::realize_supported(&o),
            "fixture must lie outside the EL fast path"
        );
        assert!(
            !crate::rl::realize_supported(&o),
            "fixture must lie outside the RL chunk-3 closure"
        );

        reset_ql_realize_count();
        reset_ql_classify_count();
        let _ = realize(&o);
        assert_eq!(ql_realize_count(), 1, "ql::realize must bump once");
        assert_eq!(
            ql_classify_count(),
            1,
            "ql::realize calls ql::classify once for most-specific filter"
        );
    }

    /// `services::realize` over a QL-only ontology routes through the
    /// QL fast path — bumping `ql_realize_count` once *and*
    /// `ql_classify_count` once (the realiser also runs `classify`
    /// for the most-specific filter), and NEITHER the EL nor the RL
    /// counters increment.
    ///
    /// `#[ignore]`-tagged for the same reason as the EL / RL counter
    /// gates: the counters are process-wide, so the strict equality
    /// assertion is only meaningful under
    /// `--test-threads=1 --ignored`.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn ql_realize_routing_through_services() {
        use crate::el::{
            el_classify_count, el_realize_count, reset_el_classify_count, reset_el_realize_count,
        };
        use crate::rl::{
            reset_rl_classify_count, reset_rl_realize_count, rl_classify_count, rl_realize_count,
        };
        use crate::services as svc;

        // Build a QL-only fixture: SubClassOf + ClassAssertion +
        // inverse ObjectPropertyAssertion (rejected by EL and RL's atomic-role
        // assertion fast path, accepted natively by QL).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("ql_only_rel");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Inverse(r),
            alice,
            bob,
        ));
        assert!(
            !crate::el::realize_supported(&o),
            "fixture must lie outside the EL fast path"
        );
        assert!(
            !crate::rl::realize_supported(&o),
            "fixture must lie outside the RL fast path"
        );
        assert!(
            realize_supported(&o),
            "fixture must lie inside the QL fast path"
        );

        reset_el_classify_count();
        reset_el_realize_count();
        reset_rl_classify_count();
        reset_rl_realize_count();
        reset_ql_classify_count();
        reset_ql_realize_count();

        let _ = svc::realize(&o).unwrap();

        assert_eq!(
            ql_realize_count(),
            1,
            "services::realize must run ql::realize exactly once on QL-only input"
        );
        assert_eq!(
            ql_classify_count(),
            1,
            "ql::realize calls ql::classify once for the most-specific filter"
        );
        assert_eq!(
            el_realize_count(),
            0,
            "EL fast path must not have fired (input outside EL)"
        );
        assert_eq!(
            el_classify_count(),
            0,
            "EL fast path must not have fired (input outside EL)"
        );
        assert_eq!(
            rl_realize_count(),
            0,
            "RL fast path must not have fired (input outside RL closure)"
        );
        assert_eq!(
            rl_classify_count(),
            0,
            "RL fast path must not have fired (input outside RL closure)"
        );
    }

    #[test]
    fn ql_unsupported_falls_through_to_sroiq() {
        // ∀R.X is not in OWL 2 QL syntax at all (universals are
        // banned from the QL grammar). classify_supported must
        // return false; services::classify still produces a
        // hierarchy via the SROIQ tableau.
        use crate::services as svc;
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let _b = cn(&mut o, "B");
        let x = cn(&mut o, "X");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(Role::Atomic(r), Concept::named(x)),
        ));
        assert!(
            !classify_supported(&o),
            "∀R.X RHS must not satisfy classify_supported (universals banned in QL)"
        );
        // Falls through to SROIQ — no panic, returns a valid hierarchy.
        let h = svc::classify(&o).unwrap();
        assert!(h.concepts.contains(&a));
    }

    #[test]
    fn ql_classify_byte_identical_across_runs() {
        // Determinism harness specific to the QL fast path: re-running
        // classify over the same fixture 100 times yields identical
        // hierarchy bytes. Catches HashMap insertion-order bugs in
        // any newly-added rule.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let p = o.interner_mut().intern_role("P");
        let q = o.interner_mut().intern_role("Q");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(p),
            Role::Atomic(q),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(p), alice, bob));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        assert!(classify_supported(&o));

        let baseline = classify(&o);
        for i in 1..100 {
            let again = classify(&o);
            assert_eq!(
                again.direct_subsumptions, baseline.direct_subsumptions,
                "iteration {i} diverged on direct_subsumptions"
            );
            assert_eq!(
                again.unsatisfiable, baseline.unsatisfiable,
                "iteration {i} diverged on unsatisfiable"
            );
            assert_eq!(
                again.equivalence_classes, baseline.equivalence_classes,
                "iteration {i} diverged on equivalence_classes"
            );
        }
    }

    #[test]
    fn ql_classify_subproperty_chain() {
        // P ⊑ Q, Q ⊑ R, P(a, b) ⇒ R(a, b) (via scm-spo + prp-spo1).
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_role("P");
        let q = o.interner_mut().intern_role("Q");
        let r = o.interner_mut().intern_role("R");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(p)),
            Role::Atomic(q),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(q)),
            Role::Atomic(r),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(p), a, b));
        assert!(classify_supported(&o));

        let mut prog = QlProgram::from_ontology(&o).expect("valid QL test ontology");
        prog.saturate();
        assert!(
            prog.has_role_assertion(r, a, b),
            "scm-spo + prp-spo1 must derive R(a, b): {:?}",
            prog.role_assertions
        );
        assert!(
            prog.has_subprop(p, r),
            "scm-spo must derive P ⊑ R: {:?}",
            prog.subprop
        );
    }

    #[test]
    fn ql_inconsistent_inputs_realize_empty() {
        // DisjointClasses(A, B), A(alice), B(alice) ⇒ inconsistent.
        // Realisation must be empty per
        // `compute_reasoning_summary`'s convention.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), alice));
        assert!(realize_supported(&o));

        let r = realize(&o);
        assert!(
            r.assertions.is_empty(),
            "inconsistent ontology realises empty: {:?}",
            r.assertions
        );
    }

    #[test]
    fn ql_classify_equivalent_classes_round_trip() {
        // A ≡ B forces (A ⊑ B) and (B ⊑ A); the equivalence-class
        // grouping in `classify_now` must collapse {A, B}.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        assert!(classify_supported(&o));

        let h = classify(&o);
        assert_eq!(
            h.equivalence_classes.len(),
            1,
            "{{A, B}} must form one equivalence class: {:?}",
            h.equivalence_classes
        );
        let class = &h.equivalence_classes[0];
        assert!(class.contains(&a) && class.contains(&b));
    }

    // ---------------------------------------- Phase 11 perf #1 hardening
    //
    // The S-map-walk transitive reduction must produce the same
    // direct-edge set as the naive O(N³) reduction on every shape
    // the old algorithm covered. The 4-concept linear chain case is
    // already covered by `ql_classify_simple_hierarchy`; these tests
    // pin the diamond, the explicit-shortcut prune, the realise
    // most-specific filter, and the 1000-concept stress gate.

    #[test]
    fn ql_classify_diamond_keeps_all_four_edges() {
        // A ⊑ B, A ⊑ C, B ⊑ D, C ⊑ D. (A, D) is filtered as
        // transitive (B and C are intermediates).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(d)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));

        let h = classify(&o);
        let edges = &h.direct_subsumptions;
        assert!(edges.contains(&(a, b)));
        assert!(edges.contains(&(a, c)));
        assert!(edges.contains(&(b, d)));
        assert!(edges.contains(&(c, d)));
        assert!(!edges.contains(&(a, d)), "(A, D) is transitive: {edges:?}");
        assert_eq!(edges.len(), 4);
    }

    #[test]
    fn ql_classify_chain_with_explicit_shortcut_is_pruned() {
        // A ⊑ B, B ⊑ C, A ⊑ C. The asserted (A, C) is transitive.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));

        let h = classify(&o);
        let edges = &h.direct_subsumptions;
        assert!(edges.contains(&(a, b)));
        assert!(edges.contains(&(b, c)));
        assert!(
            !edges.contains(&(a, c)),
            "asserted (A, C) must be pruned: {edges:?}"
        );
        assert_eq!(edges.len(), 2);
    }

    #[test]
    fn ql_realize_chain_filters_to_most_specific_via_supers_map() {
        // A ⊑ B ⊑ C, A(alice). Most-specific filter ⇒ {(A, alice)}.
        // QL needs at least one QL-only feature to escape the EL fast
        // path; an InverseObjectProperties axiom on a fresh role
        // does it without touching the named-class hierarchy.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let alice = o.interner_mut().intern_individual("alice");
        let r = o.interner_mut().intern_role("R");
        let s = o.interner_mut().intern_role("S");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r),
            Role::Atomic(s),
        ));
        assert!(realize_supported(&o));
        assert!(
            !crate::el::realize_supported(&o),
            "fixture must lie outside EL"
        );

        let r_out = realize(&o);
        assert!(r_out.assertions.contains(&(a, alice)));
        assert!(!r_out.assertions.contains(&(b, alice)));
        assert!(!r_out.assertions.contains(&(c, alice)));
        assert_eq!(r_out.assertions.len(), 1);
    }

    /// Stress test: a 1000-concept linear hierarchy's
    /// **post-saturation reduction** must complete in well under a
    /// second with the per-subject closed-superset map walk. The
    /// `apply_scm_sco` saturation step is a separate (still
    /// `O(N³)`) bottleneck — Phase 11 perf #1 only fixes the
    /// post-saturation transitive reduction, so we time
    /// [`QlProgram::classify_now`] in isolation, not the full
    /// `classify` call. `#[ignore]`-tagged; run under
    /// `--test-threads=1 --ignored`.
    #[test]
    #[ignore = "stress test — run under --test-threads=1 --ignored"]
    fn ql_classify_thousand_concept_linear_chain_post_saturation_completes_fast() {
        let n: u32 = 1000;
        let mut o = Ontology::new();
        let names: Vec<ConceptName> = (0..n).map(|i| cn(&mut o, &format!("C{i}"))).collect();
        for w in names.windows(2) {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(w[0]),
                Concept::named(w[1]),
            ));
        }
        // Saturate (out of scope for the perf #1 fix; the saturation's
        // own `apply_scm_sco` is still `O(N³)` and dominates the
        // wall-clock total).
        let mut prog = QlProgram::from_ontology(&o).expect("valid QL test ontology");
        prog.saturate();
        let original_concept_count = o.interner().concept_count();

        let start = std::time::Instant::now();
        let h = prog.classify_now(original_concept_count);
        let elapsed = start.elapsed();

        eprintln!("QL 1000-concept post-saturation classify_now wall-clock: {elapsed:?}");
        assert_eq!(
            h.direct_subsumptions.len(),
            (n as usize) - 1,
            "expected exactly {} direct edges in linear chain",
            n - 1
        );
        assert!(
            elapsed.as_secs_f64() < 1.0,
            "1000-concept QL post-saturation classify_now must finish in <1s; took {elapsed:?}"
        );
    }

    #[test]
    fn classify_with_cancel_returns_cancelled_on_pre_tripped_token() {
        use crate::cancel::CancellationToken;
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));

        let token = CancellationToken::new();
        token.cancel();
        let outcome = classify_with_cancel(&o, Some(&token));
        assert!(outcome.is_err(), "pre-tripped token must abort QL classify");
    }
}
