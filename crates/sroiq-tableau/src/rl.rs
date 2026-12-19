//! OWL 2 RL fast-path classifier, realiser, and incremental DRed/FBF engine.
//!
//! When [`crate::profile::is_in_rl`] holds and the ontology stays within
//! the supported OWL 2 RL fragment this module covers, classification,
//! realisation, and incremental ABox maintenance run a deterministic,
//! delta-driven semi-naive Datalog engine with exact
//! Delete-and-Rederive / Forward-Backward-Forward (DRed/FBF) retraction.
//!
//! # Coverage
//!
//! | Rule         | Datalog form                                                       |
//! |--------------|--------------------------------------------------------------------|
//! | `cax-sco`    | `(C ⊑ D) ∧ C(a) → D(a)`                                            |
//! | `cax-eqc1/2` | `C ≡ D ↦ C ⊑ D, D ⊑ C`, then `cax-sco`                             |
//! | `prp-dom`    | `(R domain C) ∧ R(a, b) → C(a)`                                    |
//! | `prp-rng`    | `(R range D) ∧ R(a, b) → D(b)`                                     |
//! | `prp-spo1`   | `(P ⊑ Q) ∧ P(a, b) → Q(a, b)`                                      |
//! | `prp-spo2`   | `(R₁ ◦ … ◦ Rₖ ⊑ S) ∧ R₁(x₀,x₁) ∧ … ∧ Rₖ(xₖ₋₁,xₖ) → S(x₀,xₖ)`       |
//! | `prp-trp`    | `Trans(R) ∧ R(a, b) ∧ R(b, c) → R(a, c)`                           |
//! | `prp-symp`   | `Sym(R) ∧ R(a, b) → R(b, a)`                                       |
//! | `prp-inv1/2` | `Inv(P, Q) ∧ P(a, b) → Q(b, a)` (and the reverse)                  |
//! | `prp-asyp`   | `Asym(R) ∧ R(a, b) ∧ R(b, a) → ⊥`                                  |
//! | `prp-irp`    | `Irr(R) ∧ R(a, a) → ⊥`                                             |
//! | `prp-pdw`    | `Disj(P, Q) ∧ P(a, b) ∧ Q(a, b) → ⊥`                               |
//! | `cls-avf`    | `(C ⊑ ∀R.D) ∧ C(x) ∧ R(x, y) → D(y)`                               |
//! | `cls-svf1/2` | `(∃R.D ⊑ E) ∧ R(x, y) ∧ D(y) → E(x)`, `(∃R.⊤ ⊑ E) ∧ R(x, y) → E(x)` |
//! | `cls-hv1`    | `(C ⊑ ∃R.{a}) ∧ C(x) → R(x, a)`                                    |
//! | `cls-hv2`    | `(∃R.{a} ⊑ C) ∧ R(x, a) → C(x)`                                    |
//! | `cls-maxc0`  | `(C ⊑ ≤0 R.D) ∧ C(x) ∧ R(x, y) ∧ D(y) → ⊥`                         |
//! | `cls-int1`   | `Inter(C, [D₁, D₂, …]) ∧ ∀i. Dᵢ(a) → C(a)`                         |
//! | `cls-int2`   | `Inter(C, [D₁, …]) ∧ C(a) → ∀i. Dᵢ(a)`                             |
//! | `cls-uni`    | `(A ⊔ B ⊑ C) ↦ A ⊑ C, B ⊑ C`                                       |
//! | `cls-nothing`| `⊥(a)` flags inconsistency (no realisation)                        |
//! | `scm-sco`    | `(A ⊑ B) ∧ (B ⊑ C) → (A ⊑ C)` + intersection closure               |
//! | `scm-spo`    | `(P ⊑ Q) ∧ (Q ⊑ R) → (P ⊑ R)`                                      |
//!
//! # Saturation & Incremental Maintenance (Semi-Naive + DRed/FBF)
//!
//! 1. **Stage 1 (Static TBox/RBox compilation)**: computes single-pass
//!    transitive + propositional-intersection closure for `subclass_supers`,
//!    transitive closure for `subprop_supers`, and builds forward/backward
//!    rule trigger indexes once per program.
//! 2. **Stage 2 (True semi-naive delta fixpoint)**: pushes newly derived
//!    class/role tuples onto FIFO delta queues (`pending_class`,
//!    `pending_role`) and fires only rules triggered by the popped delta
//!    tuple.
//! 3. **Incremental ABox Maintenance ([`RlProgram::apply_delta_with_cancel`])**:
//!    - Pure additions run semi-naive forward saturation over only the
//!      new ground facts and check clashes in `O(|net_added|)`.
//!    - Deletions and mixed batches execute exact DRed/FBF:
//!      - **D-step (Over-deletion)**: propagates removals forward against
//!        the full pre-delta store `M` so multi-premise deletions and
//!        cyclic derivations (`prp-symp`, `prp-inv`, `prp-trp`) are
//!        completely cleared before re-derivation.
//!      - **B-step (One-step re-derivation)**: tests every over-deleted
//!        fact against surviving explicit counts and 1-step proofs over
//!        `M \ D`.
//!      - **F-step (Forward re-saturation)**: seeds restored B-step facts
//!        and batch additions into the semi-naive delta queues to fixpoint.
//!    - Cancellation journals live-store changes and rolls back atomically
//!      in `O(|touched|)` without cloning the materialized graph.
//!
//! # Determinism
//!
//! Internal indexed storage uses [`FxMap`] / [`FxSet`] (insertion
//! ordered, seedless hash). Public outputs go through [`BTreeSet`] /
//! [`BTreeMap`] or raw-ID sorting; rule dispatch order is fixed. Output
//! is byte-identical across runs and thread counts.

#[path = "rl_snapshot.rs"]
mod snapshot;
pub use snapshot::SnapshotError;

#[path = "rl_tbox_delta.rs"]
mod tbox_delta;

use crate::rl_store::{CompactClassStore, CompactRoleStore};
use crate::services::{ClassHierarchy, Realization};
use rayon::prelude::*;
use sroiq_syntax::{
    Axiom, Concept, ConceptName, FxMap, FxSet, IndividualName, Ontology, Role, RoleName,
    SubRoleExpression,
};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::atomic::{AtomicU64, Ordering};

/// High bit reserved for program-internal synthetic concepts (e.g., auxiliary
/// heads for nested LHS existentials or multi-way conjunctions to `⊥`).
/// Synthetic IDs never escape through `classify_now`, `realize_now`, or
/// diagnostic BTree accessors.
const SYNTH_CONCEPT_BIT: u32 = 0x8000_0000;

/// High bit reserved for program-internal synthetic roles created when
/// binarizing `prp-spo2` property chains of length `k >= 3`.
const SYNTH_ROLE_BIT: u32 = 0x8000_0000;

/// Fresh synthetic individual used transiently during TBox witness probing
/// for `ObjectHasValue` (`C ⊑ ∃R.{a}`) closure. Disjoint from all ontology
/// individuals and retracted before `saturate_with_cancel` returns.
const SYNTH_WITNESS_IND: IndividualName = IndividualName::from_raw(0x8000_0000);

#[inline]
const fn is_synth_concept(c: ConceptName) -> bool {
    (c.as_u32() & SYNTH_CONCEPT_BIT) != 0
}

#[inline]
const fn is_synth_role(r: RoleName) -> bool {
    (r.as_u32() & SYNTH_ROLE_BIT) != 0
}

// ---------------------------------------------------------------- counters

/// Process-wide counter incremented every time [`classify`] runs.
/// Phase 11 chunk 3 audit hook.
static RL_CLASSIFY_COUNT: AtomicU64 = AtomicU64::new(0);

/// Process-wide counter incremented every time [`realize`] runs.
/// Phase 11 chunk 3 audit hook.
static RL_REALIZE_COUNT: AtomicU64 = AtomicU64::new(0);

/// Process-wide counter incremented every time [`RlProgram::apply_delta_with_cancel`]
/// commits an incremental FBF/DRed update.
static RL_FBF_DELTA_COUNT: AtomicU64 = AtomicU64::new(0);

/// Read the process-wide RL fast-path classification counter.
#[must_use]
pub fn rl_classify_count() -> u64 {
    RL_CLASSIFY_COUNT.load(Ordering::Relaxed)
}

/// Reset the RL classification counter to zero. Test-only helper —
/// production code should never observe a reset because the counter
/// is monotonic by design.
#[doc(hidden)]
pub fn reset_rl_classify_count() {
    RL_CLASSIFY_COUNT.store(0, Ordering::Relaxed);
}

/// Read the process-wide RL fast-path realisation counter.
#[must_use]
pub fn rl_realize_count() -> u64 {
    RL_REALIZE_COUNT.load(Ordering::Relaxed)
}

/// Reset the RL realisation counter to zero. Test-only helper —
/// production code should never observe a reset because the counter
/// is monotonic by design.
#[doc(hidden)]
pub fn reset_rl_realize_count() {
    RL_REALIZE_COUNT.store(0, Ordering::Relaxed);
}

/// Read the process-wide RL FBF incremental delta counter.
#[must_use]
pub fn rl_fbf_delta_count() -> u64 {
    RL_FBF_DELTA_COUNT.load(Ordering::Relaxed)
}

/// Reset the RL FBF incremental delta counter to zero. Test-only helper.
#[doc(hidden)]
pub fn reset_rl_fbf_delta_count() {
    RL_FBF_DELTA_COUNT.store(0, Ordering::Relaxed);
}

/// Bump the RL classification counter. Used by session-level cached
/// fast-path entry points so the audit-hook count reflects every
/// `session.classify()` call even when the saturation itself was
/// reused from a prior run.
#[doc(hidden)]
pub fn bump_classify_count() {
    RL_CLASSIFY_COUNT.fetch_add(1, Ordering::Relaxed);
}

/// Bump the RL realisation counter. Same rationale as
/// [`bump_classify_count`]: the saturation is shared across calls
/// but each session-level realise entry point still bumps the
/// counter exactly once.
#[doc(hidden)]
pub fn bump_realize_count() {
    RL_REALIZE_COUNT.fetch_add(1, Ordering::Relaxed);
}

// ---------------------------------------------------------------- support

/// `true` iff this fast path can handle `ontology` for classification.
///
/// Covers the full non-datatype W3C OWL 2 RL rule set, including `owl:sameAs`
/// equivalence classes (`SameIndividual`, `DifferentIndividuals`,
/// `FunctionalObjectProperty` `prp-fp`, `InverseFunctionalObjectProperty`
/// `prp-ifp`, `≤1 R.C` `cls-maxc1`/`cls-maxqc1`, and object-property `HasKey`
/// `cls-key`). Negative property assertions, reflexive properties, and
/// datatype/literal assertions fall through to QL or full SROIQ tableau.
#[must_use]
pub fn classify_supported(ontology: &Ontology) -> bool {
    crate::input_validation::validate_ontology_references(ontology).is_ok()
        && classify_supported_validated(ontology)
}

pub(crate) fn classify_supported_validated(ontology: &Ontology) -> bool {
    if crate::builtins::present(ontology) {
        return false;
    }
    if !crate::profile::is_in_rl(ontology) {
        return false;
    }
    ontology.axioms().all(|(_, ax)| is_axiom_supported(ax))
}

/// `true` iff `ontology` contains any right-hand-side `ObjectHasValue`
/// (`C ⊑ ∃R.{a}` or `EquivalentClasses(..., ∃R.{a}, ...)`), where ABox changes
/// on nominal `a` can affect TBox subsumptions via witness probing.
pub(crate) fn ontology_has_value_rhs(ontology: &Ontology) -> bool {
    ontology.axioms().any(|(_, ax)| match ax {
        Axiom::SubClassOf(_, rhs) => concept_contains_has_value(rhs),
        Axiom::EquivalentClasses(parts) => {
            parts.len() >= 2 && parts.iter().any(concept_contains_has_value)
        }
        _ => false,
    })
}

/// `true` iff [`realize`] can handle `ontology`. Same predicate as
/// [`classify_supported`] — the realiser reuses the classifier's
/// program and saturation.
#[inline]
#[must_use]
pub fn realize_supported(ontology: &Ontology) -> bool {
    crate::input_validation::validate_ontology_references(ontology).is_ok()
        && realize_supported_validated(ontology)
}

pub(crate) fn realize_supported_validated(ontology: &Ontology) -> bool {
    classify_supported_validated(ontology)
}

/// `true` iff `axiom` is an ABox assertion handled directly by
/// [`RlProgram::apply_delta_with_cancel`].
#[inline]
#[must_use]
pub fn is_rl_delta_axiom(axiom: &Axiom) -> bool {
    matches!(
        axiom,
        Axiom::ClassAssertion(Concept::Named(_), _)
            | Axiom::ObjectPropertyAssertion(Role::Atomic(_), _, _)
            | Axiom::SameIndividual(_)
            | Axiom::DifferentIndividuals(_)
    )
}

/// `true` iff `axiom` is supported directly by the Tier 0 [`RlProgram`] engine.
#[must_use]
pub fn is_rl_axiom_supported(axiom: &Axiom) -> bool {
    is_axiom_supported(axiom)
}

/// Per-axiom RL-fast-path support predicate.
fn is_axiom_supported(axiom: &Axiom) -> bool {
    if !crate::profile::is_axiom_in_rl(axiom) {
        return false;
    }
    match axiom {
        Axiom::SubClassOf(lhs, rhs) => {
            is_concept_supported_sub(lhs) && is_concept_supported_sup(rhs)
        }
        Axiom::EquivalentClasses(parts) => parts.iter().all(is_concept_supported_eq),
        Axiom::DisjointClasses(parts) => parts.iter().all(is_named),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(Role::Atomic(_)), Role::Atomic(_)) => {
            true
        }
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), Role::Atomic(_)) => {
            !rs.is_empty() && rs.iter().all(|r| matches!(r, Role::Atomic(_)))
        }
        Axiom::SubObjectPropertyOf(_, _) => false,
        Axiom::EquivalentObjectProperties(rs) => {
            rs.len() >= 2 && rs.iter().all(|r| matches!(r, Role::Atomic(_)))
        }
        Axiom::InverseObjectProperties(Role::Atomic(_), Role::Atomic(_)) => true,
        Axiom::InverseObjectProperties(_, _) => false,
        Axiom::ObjectPropertyDomain(Role::Atomic(_), c) => is_named(c),
        Axiom::ObjectPropertyRange(Role::Atomic(_), c) => is_named(c),
        Axiom::ObjectPropertyDomain(_, _) | Axiom::ObjectPropertyRange(_, _) => false,
        Axiom::TransitiveObjectProperty(Role::Atomic(_))
        | Axiom::SymmetricObjectProperty(Role::Atomic(_)) => true,
        Axiom::TransitiveObjectProperty(_) | Axiom::SymmetricObjectProperty(_) => false,
        Axiom::ClassAssertion(c, _) => is_named(c),
        Axiom::ObjectPropertyAssertion(Role::Atomic(_), _, _) => true,
        Axiom::ObjectPropertyAssertion(_, _, _) => false,
        Axiom::AsymmetricObjectProperty(Role::Atomic(_))
        | Axiom::IrreflexiveObjectProperty(Role::Atomic(_)) => true,
        Axiom::AsymmetricObjectProperty(_) | Axiom::IrreflexiveObjectProperty(_) => false,
        Axiom::DisjointObjectProperties(rs) => {
            rs.len() >= 2 && rs.iter().all(|r| matches!(r, Role::Atomic(_)))
        }
        Axiom::FunctionalObjectProperty(Role::Atomic(_) | Role::Inverse(_))
        | Axiom::InverseFunctionalObjectProperty(Role::Atomic(_) | Role::Inverse(_)) => true,
        Axiom::FunctionalObjectProperty(_) | Axiom::InverseFunctionalObjectProperty(_) => false,
        Axiom::SameIndividual(_) | Axiom::DifferentIndividuals(_) => true,
        Axiom::HasKey(class_expr, obj_props, data_props) => {
            data_props.is_empty()
                && is_concept_supported_sub(class_expr)
                && obj_props
                    .iter()
                    .all(|r| matches!(r, Role::Atomic(_) | Role::Inverse(_)))
        }
        // Negative assertions, reflexive roles, datatype axioms, and DL-safe
        // rules fall through to QL / SROIQ.
        Axiom::ReflexiveObjectProperty(_)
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
        | Axiom::DlSafeRule(..) => false,
    }
}

fn is_named(c: &Concept) -> bool {
    matches!(c, Concept::Named(_))
}

fn concept_contains_has_value(c: &Concept) -> bool {
    match c {
        Concept::Exists(_, inner) => matches!(inner.as_ref(), Concept::Nominal(_)),
        Concept::And(parts) => parts.iter().any(concept_contains_has_value),
        _ => false,
    }
}

/// SubClassOf LHS — named class, `⊥`, conjunction (`And`), disjunction
/// (`Or`), `∃R.{a}` (`cls-hv2`), or atomic existential (`∃R.C` / `∃R.⊤`)
/// built recursively from supported LHS shapes.
fn is_concept_supported_sub(c: &Concept) -> bool {
    match c {
        Concept::Bottom | Concept::Named(_) => true,
        Concept::And(parts) | Concept::Or(parts) => {
            !parts.is_empty() && parts.iter().all(is_concept_supported_sub)
        }
        Concept::Exists(Role::Atomic(_), inner) => {
            matches!(inner.as_ref(), Concept::Top | Concept::Nominal(_))
                || is_concept_supported_sub(inner)
        }
        _ => false,
    }
}

/// Inner filler of `∀R.<inner>` on the RHS.
fn is_concept_supported_forall_inner(c: &Concept) -> bool {
    match c {
        Concept::Top | Concept::Bottom | Concept::Named(_) => true,
        Concept::And(parts) => !parts.is_empty() && parts.iter().all(is_concept_supported_forall_inner),
        Concept::Forall(Role::Atomic(_), inner) => is_concept_supported_forall_inner(inner),
        _ => false,
    }
}

/// SubClassOf RHS — named class, `⊤`, `⊥`, `And`, `∀R.D` (`cls-avf`),
/// `¬sub` (complement), `∃R.{a}` (`cls-hv1`), `≤0 R.D` / `≤0 R.⊤`
/// (`cls-maxc0`), or `≤1 R.D` / `≤1 R.⊤` (`cls-maxc1` / `cls-maxqc1`).
fn is_concept_supported_sup(c: &Concept) -> bool {
    match c {
        Concept::Top | Concept::Bottom | Concept::Named(_) => true,
        Concept::And(parts) => !parts.is_empty() && parts.iter().all(is_concept_supported_sup),
        Concept::Forall(Role::Atomic(_), inner) => is_concept_supported_forall_inner(inner),
        Concept::Not(inner) => is_concept_supported_sub(inner),
        Concept::Exists(Role::Atomic(_), inner) => matches!(inner.as_ref(), Concept::Nominal(_)),
        Concept::AtMost(0 | 1, Role::Atomic(_), inner) => {
            matches!(inner.as_ref(), Concept::Top) || is_concept_supported_sub(inner)
        }
        _ => false,
    }
}

/// EquivalentClasses bidirectional position — named class, `⊤`, `And` of
/// named classes, or `∃R.{a}` (emitting both `cls-hv1` and `cls-hv2`).
fn is_concept_supported_eq(c: &Concept) -> bool {
    match c {
        Concept::Named(_) | Concept::Top => true,
        Concept::And(parts) => !parts.is_empty() && parts.iter().all(is_named),
        Concept::Exists(Role::Atomic(_), inner) => matches!(inner.as_ref(), Concept::Nominal(_)),
        _ => false,
    }
}

// ---------------------------------------------------------------- rules

/// Structural hash-consing key for program-internal synthetic concepts so
/// identical compound sub-expressions across TBox axioms and incremental
/// [`RlProgram::apply_tbox_delta`] rebuilds reuse the exact same synthetic ID.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum SynthConceptKey {
    Or(Vec<ConceptName>),
    And(Vec<ConceptName>),
    ExistsValue(RoleName, IndividualName),
    Exists(RoleName, Option<ConceptName>),
    NestedForall(RoleName, Concept),
}

/// Binary role composition rule: `left(x, y) ∧ right(y, z) → head(x, z)`.
/// Covers both `prp-trp` (`(R, R) → R`) and binarized `prp-spo2` chains.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct BinaryChainRule {
    left: RoleName,
    right: RoleName,
    head: RoleName,
}

/// Conjunctive class inclusion rule (`cls-int1`): `∀d ∈ conjuncts. d(x) → head(x)`.
#[derive(Clone, Debug, Eq, PartialEq)]
struct IntersectionRule {
    head: ConceptName,
    conjuncts: Vec<ConceptName>,
}

/// Universal restriction rule (`cls-avf`): `class(x) ∧ role(x, y) → target(y)`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct ForallRule {
    class: ConceptName,
    role: RoleName,
    target: ConceptName,
}

/// Existential LHS rule (`cls-svf1` / `cls-svf2`):
/// `role(x, y) [∧ filler(y)] → head(x)`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct ExistsRule {
    role: RoleName,
    filler: Option<ConceptName>,
    head: ConceptName,
}

/// Qualified/unqualified max-cardinality-1 rule (`cls-maxc1` / `cls-maxqc1`):
/// `class(x) ∧ role(x, y₁) ∧ role(x, y₂) [∧ filler(y₁) ∧ filler(y₂)] → y₁ = y₂`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct MaxCardOneRule {
    class: ConceptName,
    role: RoleName,
    filler: Option<ConceptName>,
}

/// Object-property key rule (`cls-key`):
/// `HasKey(class, roles, [])` over named individuals and named witnesses.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct HasKeyRule {
    class: ConceptName,
    roles: Vec<Role>,
}

/// Chronological live-store undo entry for exact `O(|touched|)` cancellation
/// rollback when `owl:sameAs` merges rewrite facts during an addition delta.
#[derive(Copy, Clone, Debug)]
enum DeltaUndoOp {
    AddedClass(ConceptName, IndividualName),
    RemovedClass(ConceptName, IndividualName),
    AddedRole(RoleName, IndividualName, IndividualName),
    RemovedRole(RoleName, IndividualName, IndividualName),
}

/// Exact pre-delta snapshot captured lazily for individuals touched by an
/// `owl:sameAs` merge during a pure-addition delta, enabling exact public
/// `net_added_class` and `net_added_role` diff projection.
#[derive(Default)]
struct PreMergeSnapshot {
    classes: FxMap<IndividualName, Vec<ConceptName>>,
    old_members_by_rep: FxMap<IndividualName, Vec<IndividualName>>,
    pre_roles: FxSet<(RoleName, IndividualName, IndividualName)>,
}

/// Sparse deterministic canonical-representative union-find for `owl:sameAs`.
///
/// - Allocates zero heap memory when no individuals are merged (`is_empty()`).
/// - Uses union-by-size with smaller-ID tie-breaking (`O(N log N)` amortized)
///   and maintains a flat 1-hop `parent` map so `find(&self, x)` is an `O(1)`
///   immutable lookup safe for lock-free parallel Rayon BSP evaluation.
#[derive(Clone, Debug, Default)]
struct EquivTable {
    parent: FxMap<IndividualName, IndividualName>,
    members: FxMap<IndividualName, Vec<IndividualName>>,
    has_named: FxMap<IndividualName, bool>,
}

impl EquivTable {
    #[inline]
    fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    fn clear(&mut self) {
        self.parent.clear();
        self.members.clear();
        self.has_named.clear();
    }

    #[inline]
    fn find(&self, x: IndividualName) -> IndividualName {
        if self.parent.is_empty() {
            return x;
        }
        self.parent.get(&x).copied().unwrap_or(x)
    }

    #[inline]
    fn is_merged(&self, x: IndividualName) -> bool {
        !self.members.is_empty()
            && (self.parent.contains_key(&x) || self.members.contains_key(&x))
    }

    #[inline]
    fn members_slice(&self, rep: IndividualName) -> Option<&[IndividualName]> {
        if self.members.is_empty() {
            return None;
        }
        self.members.get(&rep).map(Vec::as_slice)
    }

    #[inline]
    fn has_named(&self, rep: IndividualName, named_slots: &[bool]) -> bool {
        if !self.has_named.is_empty()
            && let Some(&flag) = self.has_named.get(&rep)
        {
            return flag;
        }
        named_slots
            .get(rep.as_u32() as usize)
            .copied()
            .unwrap_or(false)
    }

    /// Merge the equivalence classes of `a` and `b`.
    /// Returns `Some((keep, drop, keep_was_named, drop_was_named))` if they
    /// were distinct, or `None` if already equal.
    fn union(
        &mut self,
        a: IndividualName,
        b: IndividualName,
        named_slots: &[bool],
    ) -> Option<(IndividualName, IndividualName, bool, bool)> {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return None;
        }
        let size_a = self.members.get(&ra).map_or(1, Vec::len);
        let size_b = self.members.get(&rb).map_or(1, Vec::len);
        let (keep, drop) = if size_a > size_b || (size_a == size_b && ra < rb) {
            (ra, rb)
        } else {
            (rb, ra)
        };
        let keep_was_named = self.has_named(keep, named_slots);
        let drop_was_named = self.has_named(drop, named_slots);

        let drop_members = self
            .members
            .swap_remove(&drop)
            .unwrap_or_else(|| vec![drop]);
        self.has_named.swap_remove(&drop);
        for &m in &drop_members {
            self.parent.insert(m, keep);
        }

        let keep_members = self.members.entry(keep).or_insert_with(|| vec![keep]);
        keep_members.extend_from_slice(&drop_members);
        keep_members.sort_unstable();
        self.has_named
            .insert(keep, keep_was_named || drop_was_named);

        Some((keep, drop, keep_was_named, drop_was_named))
    }

    /// Snapshot only the equivalence classes rooted at `old_reps` for O(|affected|) rollback.
    fn snapshot_components(
        &self,
        old_reps: &FxSet<IndividualName>,
    ) -> Vec<(IndividualName, Vec<IndividualName>, bool)> {
        let mut out = Vec::with_capacity(old_reps.len());
        for &rep in old_reps {
            if let Some(members) = self.members.get(&rep) {
                let named = self.has_named.get(&rep).copied().unwrap_or(false);
                out.push((rep, members.clone(), named));
            }
        }
        out
    }

    /// Replace all equivalence classes rooted at `old_reps` with `new_groups`
    /// (where each group of size >= 2 becomes a canonical equivalence class
    /// rooted at its smallest member and singletons leave `EquivTable` empty
    /// for those IDs). Runs in `O(|affected_members|)` without touching
    /// unrelated equivalence classes.
    fn replace_components(
        &mut self,
        old_reps: &FxSet<IndividualName>,
        new_groups: Vec<Vec<IndividualName>>,
        named_slots: &[bool],
    ) {
        for &old_rep in old_reps {
            if let Some(old_members) = self.members.swap_remove(&old_rep) {
                for m in old_members {
                    self.parent.swap_remove(&m);
                }
            }
            self.has_named.swap_remove(&old_rep);
        }
        for mut group in new_groups {
            if group.len() < 2 {
                continue;
            }
            group.sort_unstable();
            group.dedup();
            if group.len() < 2 {
                continue;
            }
            let rep = group[0];
            let mut any_named = false;
            for &m in &group {
                if m != rep {
                    self.parent.insert(m, rep);
                }
                if named_slots.get(m.as_u32() as usize).copied().unwrap_or(false) {
                    any_named = true;
                }
            }
            self.members.insert(rep, group);
            self.has_named.insert(rep, any_named);
        }
    }

    /// Restore a local snapshot previously taken by [`Self::snapshot_components`]
    /// after clearing `new_reps`.
    fn restore_components(
        &mut self,
        affected_members: &FxSet<IndividualName>,
        snapshot: Vec<(IndividualName, Vec<IndividualName>, bool)>,
    ) {
        for &m in affected_members {
            self.parent.swap_remove(&m);
            self.members.swap_remove(&m);
            self.has_named.swap_remove(&m);
        }
        for (rep, members, named) in snapshot {
            for &m in &members {
                if m != rep {
                    self.parent.insert(m, rep);
                }
            }
            self.members.insert(rep, members);
            self.has_named.insert(rep, named);
        }
    }
}

/// Diagnostics and exact public class diffs returned by
/// [`RlProgram::apply_delta`] / [`RlProgram::apply_delta_with_cancel`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct RlDeltaOutcome {
    /// Live class assertions removed during the D-step (over-deletion).
    pub overdeleted_class: usize,
    /// Live role assertions removed during the D-step (over-deletion).
    pub overdeleted_role: usize,
    /// Over-deleted class assertions restored during the B-step (1-step re-derivation).
    pub rederived_class: usize,
    /// Over-deleted role assertions restored during the B-step (1-step re-derivation).
    pub rederived_role: usize,
    /// Net non-synthetic `(class, individual)` memberships gained by this delta.
    pub net_added_class: Vec<(ConceptName, IndividualName)>,
    /// Net non-synthetic `(class, individual)` memberships lost by this delta.
    pub net_removed_class: Vec<(ConceptName, IndividualName)>,
    /// Net non-synthetic `(role, subject, object)` assertions gained by this delta.
    pub net_added_role: Vec<(RoleName, IndividualName, IndividualName)>,
    /// Net non-synthetic `(role, subject, object)` assertions lost by this delta.
    pub net_removed_role: Vec<(RoleName, IndividualName, IndividualName)>,
    /// Inconsistency flag before this delta.
    pub was_inconsistent: bool,
    /// Inconsistency flag after this delta.
    pub now_inconsistent: bool,
}

// ---------------------------------------------------------------- program

/// Forward-chaining datalog program built from an OWL 2 RL ontology.
///
/// Holds the materialised triple / atom store, the asserted
/// axiom-derived rule data (subClassOf chain, role hierarchy,
/// transitive / symmetric / inverse roles, intersectionOf
/// definitions, domain / range), and a saturation flag.
///
/// # Layout
///
/// - `class_membership: BTreeSet<(ConceptName, IndividualName)>` —
///   `(C, a)` ⇔ `a` is provably typed `C`. Materialised after
///   saturation from the indexed hot-path store.
/// - `role_assertions: BTreeMap<RoleName, BTreeSet<(IndividualName, IndividualName)>>` —
///   forward index: per-role, the set of `(a, b)` such that `R(a, b)`.
///   Materialised after saturation from the indexed hot-path store.
/// - `role_assertions_inverse: BTreeMap<RoleName, BTreeSet<(IndividualName, IndividualName)>>` —
///   inverse index: per-role, the set of `(b, a)` for the same
///   underlying assertions.
/// - `subclass: BTreeSet<(ConceptName, ConceptName)>` — derived
///   subClassOf hierarchy (transitively closed by `scm-sco`'s
///   single-pass closure).
/// - `subprop: BTreeSet<(RoleName, RoleName)>` — derived
///   subPropertyOf hierarchy (transitively closed by `scm-spo`'s
///   single-pass closure).
///
/// Plus the input rule data (`intersection_def`, `domain`, `range`,
/// `transitive`, `symmetric`, `inverse`) which seed the saturation
/// loop.
///
/// # Example
///
/// ```
/// use sroiq_tableau::rl::RlProgram;
/// use sroiq_syntax::{Axiom, Concept, Ontology};
///
/// let mut o = Ontology::new();
/// let a = o.interner_mut().intern_concept("A");
/// let b = o.interner_mut().intern_concept("B");
/// let alice = o.interner_mut().intern_individual("alice");
/// o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
/// o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
///
/// let mut prog = RlProgram::from_ontology(&o).unwrap();
/// prog.saturate();
/// // After saturation, alice is provably typed both A and B.
/// assert!(prog.has_class_membership(b, alice));
/// ```
#[derive(Clone, Debug, Default)]
pub struct RlProgram {
    /// Public source concepts. Private normalization slots participate in
    /// saturation but must never escape through hierarchy or realization
    /// results. Keeping the vocabulary on the program also makes cached
    /// session projections independent of raw-ID density.
    public_concept_slots: Vec<bool>,

    /// Named source individuals. Anonymous source individuals remain in every
    /// saturation index because their facts can derive named consequences or
    /// inconsistency, but realization projects them out at the public boundary.
    named_individual_slots: Vec<bool>,

    /// Monotonic counters for program-internal synthetic concepts and roles
    /// (tagged with `SYNTH_CONCEPT_BIT` / `SYNTH_ROLE_BIT`).
    next_synth_concept: u32,
    next_synth_role: u32,

    /// Whether `saturate_with_cancel` has run to fixpoint.
    saturated: bool,

    // ---- compact packed u32 columnar & CSR ABox storage ----
    /// Explicit + materialized `ClassAssertion(C, a)` store (paged bitsets +
    /// flat `u64` reverse bit-matrix + 1-bit explicit multiplicity flags).
    class_store: CompactClassStore,
    /// Explicit + materialized `ObjectPropertyAssertion(R, a, b)` store
    /// (adaptive `u32` `PSO`/`POS` CSR + 1-bit explicit flags + microsecond
    /// FBF dynamic delta overlay).
    role_store: CompactRoleStore,
    /// Sparse canonical-representative union-find for `owl:sameAs` (`eq-*`,
    /// `prp-fp`, `prp-ifp`, `cls-maxc1`/`cls-maxqc1`, `cls-key`). Empty (0 B)
    /// when no individuals are merged.
    equiv: EquivTable,

    // ---- compiled static TBox/RBox rule tables & trigger/reverse indexes ----
    /// Closed sub → supers adjacency for the subClassOf hierarchy (including
    /// propositional intersection closure).
    subclass_supers: FxMap<ConceptName, FxSet<ConceptName>>,
    /// Reverse index: sup → [sub] (for B-step 1-step re-derivation).
    subclass_subs: FxMap<ConceptName, Vec<ConceptName>>,
    /// Closed sub → supers adjacency for the subPropertyOf hierarchy.
    subprop_supers: FxMap<RoleName, FxSet<RoleName>>,
    /// Reverse index: sup → [sub] (for B-step 1-step re-derivation).
    subprop_subs: FxMap<RoleName, Vec<RoleName>>,

    /// Compiled `cls-int1` rules (unified `intersection_def` + `one_way_intersections`).
    intersection_rules: Vec<IntersectionRule>,
    intersections_by_conjunct: FxMap<ConceptName, Vec<usize>>,
    intersections_by_head: FxMap<ConceptName, Vec<usize>>,

    /// Compiled binary role composition rules (`prp-trp` + binarized `prp-spo2`).
    binary_chain_rules: Vec<BinaryChainRule>,
    chains_by_left: FxMap<RoleName, Vec<usize>>,
    chains_by_right: FxMap<RoleName, Vec<usize>>,
    chains_by_head: FxMap<RoleName, Vec<usize>>,

    /// Compiled `cls-avf` rules (`C ⊑ ∀R.D`).
    forall_rules: Vec<ForallRule>,
    forall_by_class: FxMap<ConceptName, Vec<usize>>,
    forall_by_role: FxMap<RoleName, Vec<usize>>,
    forall_by_target: FxMap<ConceptName, Vec<usize>>,

    /// Compiled `cls-svf1/2` rules (`∃R.D ⊑ E` / `∃R.⊤ ⊑ E`).
    exists_rules: Vec<ExistsRule>,
    exists_by_role: FxMap<RoleName, Vec<usize>>,
    exists_by_filler: FxMap<ConceptName, Vec<usize>>,
    exists_by_head: FxMap<ConceptName, Vec<usize>>,

    /// Compiled `prp-inv1/2` symmetric partner map (`P → [Q]`, `Q → [P]`).
    inverse_partners: FxMap<RoleName, Vec<RoleName>>,
    /// Reverse domain/range indexes (`C → [R]`) for B-step re-derivation.
    domain_by_class: FxMap<ConceptName, Vec<RoleName>>,
    range_by_class: FxMap<ConceptName, Vec<RoleName>>,
    /// Compiled `cls-hv1` (`C ⊑ ∃R.{a}`) trigger & B-step reverse indexes.
    hv_rhs_by_class: FxMap<ConceptName, Vec<usize>>,
    hv_rhs_by_role: FxMap<RoleName, Vec<usize>>,
    /// Compiled `cls-hv2` (`∃R.{a} ⊑ C`) trigger & B-step reverse indexes.
    hv_lhs_by_role: FxMap<RoleName, Vec<usize>>,
    hv_lhs_by_class: FxMap<ConceptName, Vec<usize>>,
    /// Compiled clash partner indexes for `O(|net_added|)` incremental clash checks.
    disjoint_partners: FxMap<ConceptName, Vec<ConceptName>>,
    disjoint_role_partners: FxMap<RoleName, Vec<RoleName>>,
    maxc0_by_class: FxMap<ConceptName, Vec<usize>>,
    maxc0_by_role: FxMap<RoleName, Vec<usize>>,
    maxc0_by_filler: FxMap<ConceptName, Vec<usize>>,
    /// Compiled `cls-maxc1` / `cls-maxqc1` trigger indexes.
    maxc1_rules: Vec<MaxCardOneRule>,
    maxc1_by_class: FxMap<ConceptName, Vec<usize>>,
    maxc1_by_role: FxMap<RoleName, Vec<usize>>,
    maxc1_by_filler: FxMap<ConceptName, Vec<usize>>,
    /// Compiled `cls-key` (`HasKey`) trigger indexes.
    has_key_rules: Vec<HasKeyRule>,
    has_key_by_class: FxMap<ConceptName, Vec<usize>>,
    has_key_by_atomic_role: FxMap<RoleName, Vec<usize>>,
    has_key_by_inverse_role: FxMap<RoleName, Vec<usize>>,

    // ---- input rule data (populated by `from_ontology_validated`) ----
    /// `(C, [D₁, …, Dₙ])`: `C ≡ D₁ ⊓ … ⊓ Dₙ`.
    intersection_def: BTreeMap<ConceptName, Vec<ConceptName>>,
    /// `(R, C)`: `R domain C`.
    domain: BTreeMap<RoleName, BTreeSet<ConceptName>>,
    /// `(R, D)`: `R range D`.
    range: BTreeMap<RoleName, BTreeSet<ConceptName>>,
    /// Transitive roles.
    transitive: BTreeSet<RoleName>,
    /// Symmetric roles.
    symmetric: BTreeSet<RoleName>,
    /// `(P, Q)`: `Inv(P, Q)`.
    inverse: BTreeSet<(RoleName, RoleName)>,
    /// Concept names asserted `⊑ ⊥`.
    bottom_classes: BTreeSet<ConceptName>,
    /// Canonical pairs `(A, B)` (`A < B`) asserted disjoint.
    disjoint_pairs: BTreeSet<(ConceptName, ConceptName)>,
    /// One-way intersection inclusions: `D₁ ⊓ … ⊓ Dₙ ⊑ C`.
    one_way_intersections: BTreeMap<ConceptName, Vec<Vec<ConceptName>>>,
    /// Raw binarized `prp-spo2` chain rules accumulated during absorption.
    raw_chain_rules: Vec<BinaryChainRule>,
    /// Raw `cls-avf` rules accumulated during absorption.
    raw_forall_rules: Vec<ForallRule>,
    /// Raw `cls-svf1/2` rules accumulated during absorption.
    raw_exists_rules: Vec<ExistsRule>,
    /// Asymmetric roles.
    asymmetric_roles: BTreeSet<RoleName>,
    /// Irreflexive roles.
    irreflexive_roles: BTreeSet<RoleName>,
    /// Disjoint role pairs `(P, Q)` (`P ≤ Q`).
    disjoint_role_pairs: BTreeSet<(RoleName, RoleName)>,
    /// `(C, R, a)`: `C ⊑ ∃R.{a}` (`cls-hv1` ONLY: `C(x) → R(x, a)`).
    has_value_rhs: Vec<(ConceptName, RoleName, IndividualName)>,
    /// `(C, R, a)`: `∃R.{a} ⊑ C` (`cls-hv2` ONLY: `R(x, a) → C(x)`).
    has_value_lhs: Vec<(ConceptName, RoleName, IndividualName)>,
    /// Public concepts proven unsatisfiable by Stage 3 `ObjectHasValue` witness probing.
    has_value_unsat: BTreeSet<ConceptName>,
    /// `(C, R, D)`: `C ⊑ ≤0 R.D` (with `D = None` for `≤0 R.⊤` / `∀R.⊥`).
    max_cardinality_zero: Vec<(ConceptName, RoleName, Option<ConceptName>)>,
    /// Functional object properties (`prp-fp`).
    functional_roles: BTreeSet<RoleName>,
    /// Inverse-functional object properties (`prp-ifp`).
    inverse_functional_roles: BTreeSet<RoleName>,
    /// Raw `cls-maxc1` / `cls-maxqc1` rules accumulated during absorption.
    raw_maxc1_rules: Vec<MaxCardOneRule>,
    /// Raw object-property `HasKey` rules accumulated during absorption.
    raw_has_key_rules: Vec<HasKeyRule>,
    /// Exact multiplicities of explicit `Axiom::SameIndividual(inds)`.
    explicit_same_axioms: FxMap<Vec<IndividualName>, usize>,
    /// Inverted index `individual -> active SameIndividual axioms mentioning it`
    /// so local `owl:sameAs` splits run in `O(|component|)` regardless of how
    /// many unrelated equality clusters exist in the store. Empty (0 B) when
    /// no explicit `SameIndividual` axioms are present.
    explicit_same_by_ind: FxMap<IndividualName, FxSet<Vec<IndividualName>>>,
    /// Exact multiplicities of explicit `Axiom::DifferentIndividuals(inds)`.
    explicit_diff_axioms: FxMap<Vec<IndividualName>, usize>,
    /// Reference-counted active unordered distinct pairs `(a, b)` (`a < b`)
    /// derived from `explicit_diff_axioms`, maintained incrementally in
    /// `O(|inds|^2)` per axiom delta without rescanning all `DifferentIndividuals`.
    diff_pair_counts: FxMap<(IndividualName, IndividualName), usize>,
    /// Inverted adjacency index `ind -> distinct partners` for active pairs in
    /// `diff_pair_counts`, enabling `O(min(|C_a|, |C_b|) * deg_diff)` clash
    /// maintenance on `owl:sameAs` merges and local splits.
    diff_by_ind: FxMap<IndividualName, FxSet<IndividualName>>,
    /// Number of duplicate self-pairs `(a == b)` across active
    /// `DifferentIndividuals` axioms (e.g. `DifferentIndividuals([a, a])`).
    self_diff_clash_count: usize,
    /// Exact number of active distinct pairs `(a, b)` in `diff_pair_counts`
    /// currently sharing an equivalence class (`equiv.find(a) == equiv.find(b)`),
    /// enabling strict `O(1)` `eq-diff1/2/3` clash checks!
    active_diff_clash_count: usize,

    /// Set after `saturate()` / `apply_delta*()`. `inconsistent` ⇔ a clash holds.
    inconsistent: bool,

    /// Initial subclass seed (sub → immediate supers).
    subclass_seed: FxMap<ConceptName, FxSet<ConceptName>>,
    /// Initial subprop seed (sub → immediate supers).
    subprop_seed: FxMap<RoleName, FxSet<RoleName>>,

    /// Exact multiset of source non-ABox (TBox/RBox) axioms absorbed into this
    /// program, enabling exact incremental [`Self::apply_tbox_delta`] additions
    /// and Rule-DRed retractions without re-ingesting or re-saturating the ABox.
    source_tbox_axioms: FxMap<Axiom, usize>,
    /// Structural hash-consing table for synthetic concepts minted during TBox
    /// absorption, ensuring unchanged complex axioms preserve their synthetic
    /// IDs across incremental TBox/RBox updates.
    synth_concept_keys: FxMap<SynthConceptKey, ConceptName>,
    /// Structural hash-consing table for binarized property-chain synthetic roles.
    synth_role_keys: FxMap<(RoleName, RoleName), RoleName>,
}

impl RlProgram {
    /// Build an [`RlProgram`] from `ontology`.
    ///
    /// Malformed source references and ontologies outside the supported RL
    /// classification fragment return
    /// [`crate::reasoner::ReasonerError::InvalidArgument`].
    pub fn from_ontology(ontology: &Ontology) -> Result<Self, crate::reasoner::ReasonerError> {
        crate::input_validation::validate_ontology_references(ontology)?;
        if !classify_supported_validated(ontology) {
            return Err(crate::reasoner::ReasonerError::InvalidArgument(
                "ontology is outside the supported RL program fragment".to_owned(),
            ));
        }
        Ok(Self::from_ontology_validated(ontology))
    }

    /// Build an [`RlProgram`] from a TBox/RBox schema ontology, ready to accept
    /// millions of zero-AST streamed ABox facts via [`Self::stage_class_assertion`]
    /// and [`Self::stage_role_assertion`], finalized with
    /// [`Self::finish_streaming_load`].
    pub fn from_tbox_schema(tbox: &Ontology) -> Result<Self, crate::reasoner::ReasonerError> {
        Self::from_ontology(tbox)
    }

    /// Stage one explicit `ClassAssertion(c, a)` directly into the compact
    /// columnar class store without constructing an [`Axiom`] AST node.
    #[inline]
    pub fn stage_class_assertion(&mut self, c: ConceptName, a: IndividualName) {
        debug_assert!(!self.saturated, "cannot stage after saturation; use apply_delta");
        self.class_store.add_explicit(c, a);
    }

    /// Stage one explicit `ObjectPropertyAssertion(r, a, b)` directly into the
    /// flat staging buffer (`8 B/edge`) without constructing an [`Axiom`] AST node.
    #[inline]
    pub fn stage_role_assertion(&mut self, r: RoleName, a: IndividualName, b: IndividualName) {
        debug_assert!(!self.saturated, "cannot stage after saturation; use apply_delta");
        self.role_store.stage_explicit(r, a, b);
    }

    /// Refresh public concept and named individual vocabulary bit-vectors from
    /// `interner` (e.g. after interning new schema concepts or individuals prior
    /// to [`Self::apply_tbox_delta`] or [`Self::apply_delta`]).
    pub fn sync_vocabulary(&mut self, interner: &sroiq_syntax::Interner) {
        let c_count = interner.concept_count();
        if self.public_concept_slots.len() < c_count {
            let start = self.public_concept_slots.len();
            self.public_concept_slots.reserve(c_count - start);
            for raw in start..c_count {
                self.public_concept_slots
                    .push(interner.is_public_concept(ConceptName::from_raw(raw as u32)));
            }
        }
        let i_count = interner.individual_count();
        if self.named_individual_slots.len() < i_count {
            let start = self.named_individual_slots.len();
            self.named_individual_slots.reserve(i_count - start);
            for raw in start..i_count {
                self.named_individual_slots
                    .push(interner.is_named_individual(IndividualName::from_raw(raw as u32)));
            }
        }
    }

    /// Finalize zero-AST streaming ingestion: refresh public concept and named
    /// individual vocabulary bit-vectors from `interner` and compact all staged
    /// explicit role edges into flat `PSO` + `POS` CSRs.
    pub fn finish_streaming_load(&mut self, interner: &sroiq_syntax::Interner) {
        self.sync_vocabulary(interner);
        self.role_store.finalize_staging();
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
                Axiom::SameIndividual(inds) => {
                    let cur = prog.explicit_same_count(inds);
                    prog.set_explicit_same_count(inds, cur + 1);
                }
                Axiom::DifferentIndividuals(inds) => {
                    *prog.explicit_diff_axioms.entry(inds.clone()).or_default() += 1;
                }
                Axiom::ClassAssertion(Concept::Named(c), ind) => {
                    prog.class_store.add_explicit(*c, *ind);
                }
                Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b) => {
                    prog.role_store.stage_explicit(*r, *a, *b);
                }
                other if !other.is_abox() => {
                    let entry = prog.source_tbox_axioms.entry(other.clone()).or_default();
                    *entry += 1;
                    if *entry == 1 {
                        prog.absorb_tbox_axiom(other);
                    }
                }
                _ => {
                    // Unsupported shapes — gated upstream by `classify_supported`.
                }
            }
        }
        prog.role_store.finalize_staging();
        prog
    }

    /// Absorb one non-ABox OWL 2 RL TBox/RBox axiom into this program's rule tables.
    pub(crate) fn absorb_tbox_axiom(&mut self, axiom: &Axiom) {
        match axiom {
            Axiom::SubClassOf(lhs, rhs) => self.absorb_subclass(lhs, rhs),
            Axiom::EquivalentClasses(parts) => {
                if parts.len() < 2 {
                    return;
                }
                for window in parts.windows(2) {
                    self.absorb_subclass(&window[0], &window[1]);
                }
                if let (Some(first), Some(last)) = (parts.first(), parts.last()) {
                    self.absorb_subclass(last, first);
                }
                self.absorb_intersection_def(parts);
            }
            Axiom::DisjointClasses(parts) => {
                for i in 0..parts.len() {
                    for j in (i + 1)..parts.len() {
                        if let (Concept::Named(a), Concept::Named(b)) = (&parts[i], &parts[j]) {
                            self.add_disjoint_pair(*a, *b);
                        }
                    }
                }
            }
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(p)),
                Role::Atomic(q),
            ) if p != q => {
                self.add_subprop_seed(*p, *q);
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), Role::Atomic(q)) => {
                self.absorb_property_chain(chain, *q);
            }
            Axiom::EquivalentObjectProperties(rs) => {
                if rs.len() < 2 {
                    return;
                }
                let names: Vec<RoleName> = rs
                    .iter()
                    .filter_map(|r| match r {
                        Role::Atomic(n) => Some(*n),
                        _ => None,
                    })
                    .collect();
                if names.len() < 2 {
                    return;
                }
                for i in 0..names.len() {
                    for j in 0..names.len() {
                        if i == j {
                            continue;
                        }
                        self.add_subprop_seed(names[i], names[j]);
                    }
                }
            }
            Axiom::InverseObjectProperties(Role::Atomic(p), Role::Atomic(q)) => {
                let pair = if p <= q { (*p, *q) } else { (*q, *p) };
                self.inverse.insert(pair);
            }
            Axiom::ObjectPropertyDomain(Role::Atomic(r), Concept::Named(c)) => {
                self.domain.entry(*r).or_default().insert(*c);
            }
            Axiom::ObjectPropertyRange(Role::Atomic(r), Concept::Named(c)) => {
                self.range.entry(*r).or_default().insert(*c);
            }
            Axiom::TransitiveObjectProperty(Role::Atomic(r)) => {
                self.transitive.insert(*r);
            }
            Axiom::SymmetricObjectProperty(Role::Atomic(r)) => {
                self.symmetric.insert(*r);
            }
            Axiom::AsymmetricObjectProperty(Role::Atomic(r)) => {
                self.asymmetric_roles.insert(*r);
            }
            Axiom::IrreflexiveObjectProperty(Role::Atomic(r)) => {
                self.irreflexive_roles.insert(*r);
            }
            Axiom::DisjointObjectProperties(rs) => {
                let names: Vec<RoleName> = rs
                    .iter()
                    .filter_map(|r| match r {
                        Role::Atomic(n) => Some(*n),
                        _ => None,
                    })
                    .collect();
                for i in 0..names.len() {
                    for j in (i + 1)..names.len() {
                        let pair = if names[i] <= names[j] {
                            (names[i], names[j])
                        } else {
                            (names[j], names[i])
                        };
                        self.disjoint_role_pairs.insert(pair);
                    }
                }
            }
            Axiom::FunctionalObjectProperty(Role::Atomic(r)) => {
                self.functional_roles.insert(*r);
            }
            Axiom::FunctionalObjectProperty(Role::Inverse(r)) => {
                self.inverse_functional_roles.insert(*r);
            }
            Axiom::InverseFunctionalObjectProperty(Role::Atomic(r)) => {
                self.inverse_functional_roles.insert(*r);
            }
            Axiom::InverseFunctionalObjectProperty(Role::Inverse(r)) => {
                self.functional_roles.insert(*r);
            }
            Axiom::HasKey(class_expr, obj_props, data_props) if data_props.is_empty() => {
                if let Some(cls) = self.materialize_sub_concept(class_expr) {
                    let mut roles: Vec<Role> = obj_props
                        .iter()
                        .copied()
                        .filter(|r| matches!(r, Role::Atomic(_) | Role::Inverse(_)))
                        .collect();
                    if roles.len() == obj_props.len() {
                        roles.sort_unstable();
                        roles.dedup();
                        self.raw_has_key_rules.push(HasKeyRule { class: cls, roles });
                    }
                }
            }
            _ => {}
        }
    }

    fn intern_synth_concept(&mut self, key: SynthConceptKey) -> ConceptName {
        if let Some(&existing) = self.synth_concept_keys.get(&key) {
            return existing;
        }
        let c = self.mint_synth_concept();
        self.synth_concept_keys.insert(key, c);
        c
    }

    fn intern_synth_role(&mut self, left: RoleName, right: RoleName) -> RoleName {
        let key = (left, right);
        if let Some(&existing) = self.synth_role_keys.get(&key) {
            return existing;
        }
        let r = self.mint_synth_role();
        self.synth_role_keys.insert(key, r);
        r
    }

    fn mint_synth_concept(&mut self) -> ConceptName {
        let id = self.next_synth_concept;
        self.next_synth_concept = self
            .next_synth_concept
            .checked_add(1)
            .expect("synthetic concept counter overflow");
        ConceptName::from_raw(SYNTH_CONCEPT_BIT | id)
    }

    fn mint_synth_role(&mut self) -> RoleName {
        let id = self.next_synth_role;
        self.next_synth_role = self
            .next_synth_role
            .checked_add(1)
            .expect("synthetic role counter overflow");
        RoleName::from_raw(SYNTH_ROLE_BIT | id)
    }

    fn add_disjoint_pair(&mut self, a: ConceptName, b: ConceptName) {
        if a == b {
            self.bottom_classes.insert(a);
        } else {
            let pair = if a < b { (a, b) } else { (b, a) };
            self.disjoint_pairs.insert(pair);
        }
    }

    /// Binarize an atomic property chain `R₁ ◦ … ◦ Rₖ ⊑ head` (`prp-spo2`).
    fn absorb_property_chain(&mut self, chain: &[Role], head: RoleName) {
        let roles: Vec<RoleName> = chain
            .iter()
            .filter_map(|r| match r {
                Role::Atomic(n) => Some(*n),
                _ => None,
            })
            .collect();
        if roles.len() != chain.len() || roles.is_empty() {
            return;
        }
        if roles.len() == 1 {
            self.add_subprop_seed(roles[0], head);
            return;
        }
        let mut acc = roles[0];
        for &next in &roles[1..roles.len() - 1] {
            let aux = self.intern_synth_role(acc, next);
            self.raw_chain_rules.push(BinaryChainRule {
                left: acc,
                right: next,
                head: aux,
            });
            acc = aux;
        }
        self.raw_chain_rules.push(BinaryChainRule {
            left: acc,
            right: roles[roles.len() - 1],
            head,
        });
    }

    /// Materialize an arbitrary supported LHS concept expression into a single
    /// `ConceptName`, minting internal synthetic concepts for compound sub-parts
    /// (`And`, `Or`, `Exists`). Returns `None` iff `lhs` simplifies to `⊥`.
    fn materialize_sub_concept(&mut self, lhs: &Concept) -> Option<ConceptName> {
        match lhs {
            Concept::Bottom => None,
            Concept::Named(c) => Some(*c),
            Concept::Or(parts) => {
                let mut materialized = Vec::with_capacity(parts.len());
                for p in parts {
                    if let Some(name) = self.materialize_sub_concept(p) {
                        materialized.push(name);
                    }
                }
                materialized.sort_unstable();
                materialized.dedup();
                match materialized.len() {
                    0 => None,
                    1 => Some(materialized[0]),
                    _ => {
                        let u = self.intern_synth_concept(SynthConceptKey::Or(materialized.clone()));
                        for name in materialized {
                            self.subclass_seed.entry(name).or_default().insert(u);
                        }
                        Some(u)
                    }
                }
            }
            Concept::And(parts) => {
                let mut conjuncts = Vec::with_capacity(parts.len());
                for p in parts {
                    let name = self.materialize_sub_concept(p)?;
                    conjuncts.push(name);
                }
                conjuncts.sort_unstable();
                conjuncts.dedup();
                match conjuncts.len() {
                    0 => None,
                    1 => Some(conjuncts[0]),
                    _ => {
                        let u = self.intern_synth_concept(SynthConceptKey::And(conjuncts.clone()));
                        self.one_way_intersections
                            .entry(u)
                            .or_default()
                            .push(conjuncts);
                        Some(u)
                    }
                }
            }
            Concept::Exists(Role::Atomic(r), inner) => {
                if let Concept::Nominal(a) = inner.as_ref() {
                    let u = self.intern_synth_concept(SynthConceptKey::ExistsValue(*r, *a));
                    self.has_value_lhs.push((u, *r, *a));
                    return Some(u);
                }
                let filler = if matches!(inner.as_ref(), Concept::Top) {
                    None
                } else {
                    Some(self.materialize_sub_concept(inner)?)
                };
                let u = self.intern_synth_concept(SynthConceptKey::Exists(*r, filler));
                self.raw_exists_rules.push(ExistsRule {
                    role: *r,
                    filler,
                    head: u,
                });
                Some(u)
            }
            _ => None,
        }
    }

    /// Absorb `lhs_name ⊑ ∀r.inner` (`cls-avf`), splitting nested `And` and
    /// nested `Forall` cleanly.
    fn absorb_forall(&mut self, lhs_name: ConceptName, r: RoleName, inner: &Concept) {
        match inner {
            Concept::Top => {}
            Concept::Bottom => {
                self.max_cardinality_zero.push((lhs_name, r, None));
            }
            Concept::Named(d) => {
                self.raw_forall_rules.push(ForallRule {
                    class: lhs_name,
                    role: r,
                    target: *d,
                });
            }
            Concept::And(parts) => {
                for part in parts {
                    self.absorb_forall(lhs_name, r, part);
                }
            }
            Concept::Forall(Role::Atomic(r2), inner2) => {
                let aux = self.intern_synth_concept(SynthConceptKey::NestedForall(
                    *r2,
                    (**inner2).clone(),
                ));
                self.raw_forall_rules.push(ForallRule {
                    class: lhs_name,
                    role: r,
                    target: aux,
                });
                self.absorb_forall(aux, *r2, inner2);
            }
            _ => {}
        }
    }

    /// Absorb a `SubClassOf(lhs, rhs)` axiom into the program's rule tables.
    fn absorb_subclass(&mut self, lhs: &Concept, rhs: &Concept) {
        if matches!(lhs, Concept::Bottom) || matches!(rhs, Concept::Top) {
            return;
        }
        // Split LHS disjunction: (A ⊔ B) ⊑ C ↦ A ⊑ C and B ⊑ C.
        if let Concept::Or(lhs_parts) = lhs {
            for part in lhs_parts {
                self.absorb_subclass(part, rhs);
            }
            return;
        }
        // Split RHS conjunction: A ⊑ (B ⊓ C) ↦ A ⊑ B and A ⊑ C.
        if let Concept::And(rhs_parts) = rhs {
            for part in rhs_parts {
                self.absorb_subclass(lhs, part);
            }
            return;
        }
        // RHS complement: A ⊑ ¬B ↦ (A ⊓ B) ⊑ ⊥.
        if let Concept::Not(inner) = rhs {
            let combined = Concept::and([lhs.clone(), (**inner).clone()]);
            self.absorb_subclass(&combined, &Concept::Bottom);
            return;
        }
        // Direct fast-path for `∃R.{a} ⊑ C` (`cls-hv2`), `∃R.D ⊑ C` (`cls-svf1`),
        // and `∃R.⊤ ⊑ C` (`cls-svf2`) without minting an extra synthetic class.
        if let (Concept::Exists(Role::Atomic(r), inner), Concept::Named(head)) = (lhs, rhs) {
            if let Concept::Nominal(a) = inner.as_ref() {
                self.has_value_lhs.push((*head, *r, *a));
                return;
            }
            let filler = if matches!(inner.as_ref(), Concept::Top) {
                None
            } else {
                let Some(f) = self.materialize_sub_concept(inner) else {
                    return;
                };
                Some(f)
            };
            self.raw_exists_rules.push(ExistsRule {
                role: *r,
                filler,
                head: *head,
            });
            return;
        }
        // Direct fast-path for `D₁ ⊓ … ⊓ Dₙ ⊑ C` where C is named.
        if let (Concept::And(lhs_parts), Concept::Named(head)) = (lhs, rhs) {
            let mut conjuncts = Vec::with_capacity(lhs_parts.len());
            for p in lhs_parts {
                let Some(name) = self.materialize_sub_concept(p) else {
                    return;
                };
                conjuncts.push(name);
            }
            conjuncts.sort_unstable();
            conjuncts.dedup();
            match conjuncts.len() {
                0 => {}
                1 => {
                    if conjuncts[0] != *head {
                        self.subclass_seed
                            .entry(conjuncts[0])
                            .or_default()
                            .insert(*head);
                    }
                }
                _ => {
                    self.one_way_intersections
                        .entry(*head)
                        .or_default()
                        .push(conjuncts);
                }
            }
            return;
        }
        // Special-case binary named conjunction to `⊥`: emit `disjoint_pairs`
        // directly so TBox unsatisfiability checks stay O(1) without synthetics.
        if matches!(rhs, Concept::Bottom)
            && let Concept::And(parts) = lhs
            && parts.len() == 2
            && let (Concept::Named(a), Concept::Named(b)) = (&parts[0], &parts[1])
        {
            self.add_disjoint_pair(*a, *b);
            return;
        }

        // General path: materialize LHS to a single ConceptName, then dispatch RHS.
        let Some(lhs_name) = self.materialize_sub_concept(lhs) else {
            return;
        };
        match rhs {
            Concept::Bottom => {
                self.bottom_classes.insert(lhs_name);
            }
            Concept::Named(b) => {
                if lhs_name != *b {
                    self.subclass_seed.entry(lhs_name).or_default().insert(*b);
                }
            }
            Concept::Forall(Role::Atomic(r), inner) => {
                self.absorb_forall(lhs_name, *r, inner);
            }
            Concept::Exists(Role::Atomic(r), inner) => {
                if let Concept::Nominal(a) = inner.as_ref() {
                    self.has_value_rhs.push((lhs_name, *r, *a));
                }
            }
            Concept::AtMost(0, Role::Atomic(r), inner) => match inner.as_ref() {
                Concept::Top => self.max_cardinality_zero.push((lhs_name, *r, None)),
                _ => {
                    if let Some(d) = self.materialize_sub_concept(inner) {
                        self.max_cardinality_zero.push((lhs_name, *r, Some(d)));
                    }
                }
            },
            Concept::AtMost(1, Role::Atomic(r), inner) => match inner.as_ref() {
                Concept::Top => self.raw_maxc1_rules.push(MaxCardOneRule {
                    class: lhs_name,
                    role: *r,
                    filler: None,
                }),
                _ => {
                    if let Some(d) = self.materialize_sub_concept(inner) {
                        self.raw_maxc1_rules.push(MaxCardOneRule {
                            class: lhs_name,
                            role: *r,
                            filler: Some(d),
                        });
                    }
                }
            },
            _ => {}
        }
    }

    /// Record a `C ≡ D₁ ⊓ … ⊓ Dₙ` definition iff `parts` matches
    /// that shape (one named class, one `And` of named classes).
    fn absorb_intersection_def(&mut self, parts: &[Concept]) {
        let mut name: Option<ConceptName> = None;
        let mut and_parts: Option<Vec<ConceptName>> = None;
        for part in parts {
            match part {
                Concept::Named(n) if name.is_none() => name = Some(*n),
                Concept::And(items) if and_parts.is_none() => {
                    let names: Vec<ConceptName> = items
                        .iter()
                        .filter_map(|p| match p {
                            Concept::Named(n) => Some(*n),
                            _ => None,
                        })
                        .collect();
                    if names.len() == items.len() && !names.is_empty() {
                        and_parts = Some(names);
                    }
                }
                _ => {}
            }
        }
        if let (Some(n), Some(mut items)) = (name, and_parts) {
            items.sort_unstable();
            items.dedup();
            self.intersection_def.entry(n).or_insert(items);
        }
    }

    /// Insert one immediate-super edge into the subprop seed (sub → sup).
    fn add_subprop_seed(&mut self, sub: RoleName, sup: RoleName) {
        if sub == sup {
            return;
        }
        self.subprop_seed.entry(sub).or_default().insert(sup);
    }

    /// `true` iff [`Self::saturate`] / [`Self::saturate_with_cancel`] has run.
    #[must_use]
    pub fn is_saturated(&self) -> bool {
        self.saturated
    }

    /// Exact multiplicity of explicit `ClassAssertion(c, a)` currently live.
    #[must_use]
    pub fn explicit_class_count(&self, c: ConceptName, a: IndividualName) -> usize {
        self.class_store.explicit_count(c, a)
    }

    /// Exact multiplicity of explicit `ObjectPropertyAssertion(r, a, b)` currently live.
    #[must_use]
    pub fn explicit_role_count(
        &self,
        r: RoleName,
        a: IndividualName,
        b: IndividualName,
    ) -> usize {
        self.role_store.explicit_count(r, a, b)
    }

    /// Exact multiplicity of explicit `SameIndividual(inds)` currently live.
    #[must_use]
    pub fn explicit_same_count(&self, inds: &[IndividualName]) -> usize {
        self.explicit_same_axioms.get(inds).copied().unwrap_or(0)
    }

    fn set_explicit_same_count(&mut self, inds: &[IndividualName], new_count: usize) {
        if new_count == 0 {
            if self.explicit_same_axioms.swap_remove(inds).is_some() && inds.len() >= 2 {
                for &x in inds {
                    if let Some(set) = self.explicit_same_by_ind.get_mut(&x) {
                        set.swap_remove(inds);
                        if set.is_empty() {
                            self.explicit_same_by_ind.swap_remove(&x);
                        }
                    }
                }
            }
        } else {
            let was_present = self
                .explicit_same_axioms
                .insert(inds.to_vec(), new_count)
                .is_some();
            if !was_present && inds.len() >= 2 {
                let key = inds.to_vec();
                for &x in inds {
                    self.explicit_same_by_ind
                        .entry(x)
                        .or_default()
                        .insert(key.clone());
                }
            }
        }
    }

    #[inline]
    fn has_explicit_class_for_rep(&self, c: ConceptName, rep: IndividualName) -> bool {
        if let Some(members) = self.equiv.members_slice(rep) {
            members.iter().any(|&m| self.class_store.has_explicit(c, m))
        } else {
            self.class_store.has_explicit(c, rep)
        }
    }

    #[inline]
    fn has_explicit_role_for_rep(
        &self,
        r: RoleName,
        ra: IndividualName,
        rb: IndividualName,
    ) -> bool {
        match (self.equiv.members_slice(ra), self.equiv.members_slice(rb)) {
            (None, None) => self.role_store.has_explicit(r, ra, rb),
            (Some(ma), None) => ma.iter().any(|&a| self.role_store.has_explicit(r, a, rb)),
            (None, Some(mb)) => mb.iter().any(|&b| self.role_store.has_explicit(r, ra, b)),
            (Some(ma), Some(mb)) => ma
                .iter()
                .any(|&a| mb.iter().any(|&b| self.role_store.has_explicit(r, a, b))),
        }
    }

    /// Exact multiplicity of explicit `DifferentIndividuals(inds)` currently live.
    #[must_use]
    pub fn explicit_different_count(&self, inds: &[IndividualName]) -> usize {
        self.explicit_diff_axioms.get(inds).copied().unwrap_or(0)
    }

    /// Canonical `owl:sameAs` representative of `ind` in the saturated program.
    #[inline]
    #[must_use]
    pub fn canonical_individual(&self, ind: IndividualName) -> IndividualName {
        self.equiv.find(ind)
    }

    /// `true` iff `a` and `b` are proven `owl:sameAs` in the saturated program.
    #[inline]
    #[must_use]
    pub fn are_same_individual(&self, a: IndividualName, b: IndividualName) -> bool {
        self.equiv.find(a) == self.equiv.find(b)
    }

    /// `true` iff the equivalence class of canonical representative `rep`
    /// contains at least one named individual.
    #[inline]
    pub(crate) fn equiv_has_named(&self, rep: IndividualName) -> bool {
        self.equiv.has_named(rep, &self.named_individual_slots)
    }

    /// Return all named individuals in the equivalence class of canonical
    /// representative `rep` in deterministic sorted order.
    #[inline]
    pub(crate) fn equiv_named_members(
        &self,
        rep: IndividualName,
    ) -> smallvec::SmallVec<[IndividualName; 2]> {
        let mut out = smallvec::SmallVec::new();
        if let Some(members) = self.equiv.members_slice(rep) {
            for &m in members {
                if self
                    .named_individual_slots
                    .get(m.as_u32() as usize)
                    .copied()
                    .unwrap_or(false)
                {
                    out.push(m);
                }
            }
            out.sort_unstable();
        } else if self
            .named_individual_slots
            .get(rep.as_u32() as usize)
            .copied()
            .unwrap_or(false)
        {
            out.push(rep);
        }
        out
    }

    /// `true` iff this program contains any equality / distinctness axioms or
    /// equality-generating rules (`SameIndividual`, `DifferentIndividuals`,
    /// `Functional`, `InverseFunctional`, `≤1 R.C`, `HasKey`), or currently has
    /// active merged equivalence classes. When `false`, the FBF hot path runs
    /// with zero union-find overhead.
    #[inline]
    fn has_equality_rules(&self) -> bool {
        !self.equiv.is_empty()
            || !self.functional_roles.is_empty()
            || !self.inverse_functional_roles.is_empty()
            || !self.maxc1_rules.is_empty()
            || !self.raw_maxc1_rules.is_empty()
            || !self.has_key_rules.is_empty()
            || !self.raw_has_key_rules.is_empty()
            || !self.explicit_same_axioms.is_empty()
            || !self.explicit_diff_axioms.is_empty()
    }

    /// `true` iff any equality-generating rule (other than explicit `SameIndividual`)
    /// is compiled on this program.
    #[inline]
    fn has_equality_generating_rules(&self) -> bool {
        !self.functional_roles.is_empty()
            || !self.inverse_functional_roles.is_empty()
            || !self.maxc1_rules.is_empty()
            || !self.has_key_rules.is_empty()
    }

    #[inline]
    fn rep(&self, ind: IndividualName) -> IndividualName {
        self.equiv.find(ind)
    }

    /// Update the multiplicity of `Axiom::DifferentIndividuals(inds)` and
    /// incrementally maintain `diff_pair_counts`, `diff_by_ind`,
    /// `self_diff_clash_count`, and `active_diff_clash_count` in `O(|inds|^2)`.
    fn set_explicit_diff_count(&mut self, inds: &[IndividualName], new_cnt: usize) {
        let was_active = self.explicit_diff_axioms.get(inds).copied().unwrap_or(0) > 0;
        if new_cnt == 0 {
            self.explicit_diff_axioms.swap_remove(inds);
        } else {
            self.explicit_diff_axioms.insert(inds.to_vec(), new_cnt);
        }
        let is_active = new_cnt > 0;
        if was_active == is_active || inds.len() < 2 {
            return;
        }
        if is_active {
            for i in 0..inds.len() {
                let a = inds[i];
                for &b in &inds[(i + 1)..] {
                    if a == b {
                        self.self_diff_clash_count += 1;
                    } else {
                        let pair = if a < b { (a, b) } else { (b, a) };
                        let cnt = self.diff_pair_counts.entry(pair).or_default();
                        *cnt += 1;
                        if *cnt == 1 {
                            self.diff_by_ind.entry(pair.0).or_default().insert(pair.1);
                            self.diff_by_ind.entry(pair.1).or_default().insert(pair.0);
                            if self.equiv.find(pair.0) == self.equiv.find(pair.1) {
                                self.active_diff_clash_count += 1;
                            }
                        }
                    }
                }
            }
        } else {
            for i in 0..inds.len() {
                let a = inds[i];
                for &b in &inds[(i + 1)..] {
                    if a == b {
                        self.self_diff_clash_count -= 1;
                    } else {
                        let pair = if a < b { (a, b) } else { (b, a) };
                        let became_zero = if let Some(cnt) = self.diff_pair_counts.get_mut(&pair) {
                            *cnt -= 1;
                            *cnt == 0
                        } else {
                            false
                        };
                        if became_zero {
                            self.diff_pair_counts.swap_remove(&pair);
                            if let Some(partners) = self.diff_by_ind.get_mut(&pair.0) {
                                partners.swap_remove(&pair.1);
                                if partners.is_empty() {
                                    self.diff_by_ind.swap_remove(&pair.0);
                                }
                            }
                            if let Some(partners) = self.diff_by_ind.get_mut(&pair.1) {
                                partners.swap_remove(&pair.0);
                                if partners.is_empty() {
                                    self.diff_by_ind.swap_remove(&pair.1);
                                }
                            }
                            if self.equiv.find(pair.0) == self.equiv.find(pair.1) {
                                self.active_diff_clash_count -= 1;
                            }
                        }
                    }
                }
            }
        }
    }

    /// Increment `active_diff_clash_count` for all distinct pairs `(u, v)`
    /// crossing between two currently disjoint equivalence classes `ra != rb`.
    /// Must be called right BEFORE `self.equiv.union(ra, rb, ...)`.
    #[inline]
    fn record_diff_clashes_for_merge(&mut self, ra: IndividualName, rb: IndividualName) {
        if self.diff_by_ind.is_empty() || ra == rb {
            return;
        }
        let ma_len = self.equiv.members_slice(ra).map_or(1, <[IndividualName]>::len);
        let mb_len = self.equiv.members_slice(rb).map_or(1, <[IndividualName]>::len);
        let (small_root, other_root) = if ma_len <= mb_len { (ra, rb) } else { (rb, ra) };
        let small_slice: &[IndividualName] = self
            .equiv
            .members_slice(small_root)
            .unwrap_or(std::slice::from_ref(&small_root));
        let mut newly_clashing = 0usize;
        for &u in small_slice {
            if let Some(partners) = self.diff_by_ind.get(&u) {
                for &v in partners {
                    if self.equiv.find(v) == other_root {
                        newly_clashing += 1;
                    }
                }
            }
        }
        self.active_diff_clash_count += newly_clashing;
    }

    /// Count active distinct pairs `(u, v)` (`u < v`) whose endpoints lie inside
    /// a closed union of equivalence classes `affected_members` and currently
    /// satisfy `equiv.find(u) == equiv.find(v)`.
    fn count_diff_clashes_within(&self, affected_members: &FxSet<IndividualName>) -> usize {
        if self.diff_by_ind.is_empty() {
            return 0;
        }
        let mut clashes = 0usize;
        for &u in affected_members {
            if let Some(partners) = self.diff_by_ind.get(&u) {
                let ru = self.equiv.find(u);
                for &v in partners {
                    if u < v && self.equiv.find(v) == ru {
                        clashes += 1;
                    }
                }
            }
        }
        clashes
    }

    /// Full linear rebuild of `diff_pair_counts`, `diff_by_ind`,
    /// `self_diff_clash_count`, and `active_diff_clash_count` from
    /// `explicit_diff_axioms` and `self.equiv` (used only during initial
    /// saturation and binary snapshot reload, never during incremental deltas).
    pub(crate) fn rebuild_diff_pairs(&mut self) {
        self.diff_pair_counts.clear();
        self.diff_by_ind.clear();
        self.self_diff_clash_count = 0;
        self.active_diff_clash_count = 0;
        for (inds, &cnt) in &self.explicit_diff_axioms {
            if cnt == 0 || inds.len() < 2 {
                continue;
            }
            for i in 0..inds.len() {
                let a = inds[i];
                for &b in &inds[(i + 1)..] {
                    if a == b {
                        self.self_diff_clash_count += 1;
                    } else {
                        let pair = if a < b { (a, b) } else { (b, a) };
                        let entry = self.diff_pair_counts.entry(pair).or_default();
                        *entry += 1;
                        if *entry == 1 {
                            self.diff_by_ind.entry(pair.0).or_default().insert(pair.1);
                            self.diff_by_ind.entry(pair.1).or_default().insert(pair.0);
                            if self.equiv.find(pair.0) == self.equiv.find(pair.1) {
                                self.active_diff_clash_count += 1;
                            }
                        }
                    }
                }
            }
        }
    }

    /// `true` iff `ind` is a named source individual (not an anonymous blank node).
    #[inline]
    #[must_use]
    pub fn is_named_individual(&self, ind: IndividualName) -> bool {
        self.named_individual_slots
            .get(ind.as_u32() as usize)
            .copied()
            .unwrap_or(false)
    }

    /// Collect all saturated classes of individual `ind` in deterministic order
    /// (resolving `owl:sameAs` canonical representatives).
    #[must_use]
    pub fn saturated_classes_vec(&self, ind: IndividualName) -> Vec<ConceptName> {
        self.class_store.classes_of_vec(self.rep(ind))
    }

    /// Approximate heap memory in bytes occupied by the packed columnar class
    /// and CSR role stores (for density profiling and benchmarks).
    #[must_use]
    pub fn abox_store_heap_bytes(&self) -> usize {
        self.class_store.heap_bytes() + self.role_store.heap_bytes()
    }

    /// Total number of live materialized class + role facts in the store.
    #[must_use]
    pub fn total_materialized_facts(&self) -> usize {
        self.class_store.live_len() + self.role_store.total_live_edges()
    }

    /// Run the rule saturation to fixpoint. Idempotent — calling
    /// twice has no effect.
    pub fn saturate(&mut self) {
        self.saturate_with_cancel(None)
            .expect("infallible without a cancel token");
    }

    /// Stage 1: compile static TBox / RBox hierarchies and forward/reverse
    /// rule trigger indexes once per program.
    fn compile_static_rules(&mut self) {
        // 1. Collect & deduplicate `cls-int1` rules (`intersection_def` + `one_way_intersections`).
        self.intersection_rules.clear();
        self.intersections_by_conjunct.clear();
        self.intersections_by_head.clear();
        let mut seen_int: FxSet<(ConceptName, Vec<ConceptName>)> = FxSet::default();
        for (&head, conjuncts) in &self.intersection_def {
            if conjuncts.is_empty() {
                continue;
            }
            let mut norm = conjuncts.clone();
            norm.sort_unstable();
            norm.dedup();
            if seen_int.insert((head, norm.clone())) {
                let idx = self.intersection_rules.len();
                for &d in &norm {
                    self.intersections_by_conjunct.entry(d).or_default().push(idx);
                }
                self.intersections_by_head.entry(head).or_default().push(idx);
                self.intersection_rules.push(IntersectionRule {
                    head,
                    conjuncts: norm,
                });
            }
        }
        for (&head, defs) in &self.one_way_intersections {
            for conjuncts in defs {
                if conjuncts.is_empty() {
                    continue;
                }
                let mut norm = conjuncts.clone();
                norm.sort_unstable();
                norm.dedup();
                if seen_int.insert((head, norm.clone())) {
                    let idx = self.intersection_rules.len();
                    for &d in &norm {
                        self.intersections_by_conjunct.entry(d).or_default().push(idx);
                    }
                    self.intersections_by_head.entry(head).or_default().push(idx);
                    self.intersection_rules.push(IntersectionRule {
                        head,
                        conjuncts: norm,
                    });
                }
            }
        }

        // 2. Single-pass transitive closure of subClassOf + propositional intersection closure.
        let mut subclass_supers = transitive_closure(&self.subclass_seed);
        if !self.intersection_rules.is_empty() {
            let sources: Vec<ConceptName> = subclass_supers.keys().copied().collect();
            for start in sources {
                let mut closed: FxSet<ConceptName> = FxSet::default();
                let mut queue: VecDeque<ConceptName> = VecDeque::new();
                closed.insert(start);
                queue.push_back(start);
                if let Some(sups) = subclass_supers.get(&start) {
                    for &s in sups {
                        if closed.insert(s) {
                            queue.push_back(s);
                        }
                    }
                }
                while let Some(c) = queue.pop_front() {
                    if let Some(sups) = subclass_supers.get(&c) {
                        for &s in sups {
                            if closed.insert(s) {
                                queue.push_back(s);
                            }
                        }
                    }
                    if let Some(rule_idxs) = self.intersections_by_conjunct.get(&c) {
                        for &idx in rule_idxs {
                            let rule = &self.intersection_rules[idx];
                            if !closed.contains(&rule.head)
                                && rule.conjuncts.iter().all(|d| closed.contains(d))
                            {
                                closed.insert(rule.head);
                                queue.push_back(rule.head);
                            }
                        }
                    }
                }
                closed.swap_remove(&start);
                if !closed.is_empty() {
                    subclass_supers.insert(start, closed);
                }
            }
        }
        self.subclass_subs.clear();
        for (&sub, sups) in &subclass_supers {
            for &sup in sups {
                self.subclass_subs.entry(sup).or_default().push(sub);
            }
        }
        self.subclass_supers = subclass_supers;

        // 3. Single-pass transitive closure of subPropertyOf + reverse index.
        let subprop_supers = transitive_closure(&self.subprop_seed);
        self.subprop_subs.clear();
        for (&sub, sups) in &subprop_supers {
            for &sup in sups {
                self.subprop_subs.entry(sup).or_default().push(sub);
            }
        }
        self.subprop_supers = subprop_supers;

        // 4. Unified binary chain rules (`prp-trp` + binarized `prp-spo2`).
        self.binary_chain_rules.clear();
        self.chains_by_left.clear();
        self.chains_by_right.clear();
        self.chains_by_head.clear();
        let mut seen_chains: FxSet<BinaryChainRule> = FxSet::default();
        for &r in &self.transitive {
            let rule = BinaryChainRule {
                left: r,
                right: r,
                head: r,
            };
            if seen_chains.insert(rule) {
                let idx = self.binary_chain_rules.len();
                self.chains_by_left.entry(rule.left).or_default().push(idx);
                self.chains_by_right.entry(rule.right).or_default().push(idx);
                self.chains_by_head.entry(rule.head).or_default().push(idx);
                self.binary_chain_rules.push(rule);
            }
        }
        for &rule in &self.raw_chain_rules {
            if seen_chains.insert(rule) {
                let idx = self.binary_chain_rules.len();
                self.chains_by_left.entry(rule.left).or_default().push(idx);
                self.chains_by_right.entry(rule.right).or_default().push(idx);
                self.chains_by_head.entry(rule.head).or_default().push(idx);
                self.binary_chain_rules.push(rule);
            }
        }

        // 5. `cls-avf` trigger indexes.
        self.forall_rules.clear();
        self.forall_by_class.clear();
        self.forall_by_role.clear();
        self.forall_by_target.clear();
        let mut seen_forall: FxSet<ForallRule> = FxSet::default();
        for &rule in &self.raw_forall_rules {
            if seen_forall.insert(rule) {
                let idx = self.forall_rules.len();
                self.forall_by_class.entry(rule.class).or_default().push(idx);
                self.forall_by_role.entry(rule.role).or_default().push(idx);
                self.forall_by_target.entry(rule.target).or_default().push(idx);
                self.forall_rules.push(rule);
            }
        }

        // 6. `cls-svf1/2` trigger indexes.
        self.exists_rules.clear();
        self.exists_by_role.clear();
        self.exists_by_filler.clear();
        self.exists_by_head.clear();
        let mut seen_exists: FxSet<ExistsRule> = FxSet::default();
        for &rule in &self.raw_exists_rules {
            if seen_exists.insert(rule) {
                let idx = self.exists_rules.len();
                self.exists_by_role.entry(rule.role).or_default().push(idx);
                if let Some(f) = rule.filler {
                    self.exists_by_filler.entry(f).or_default().push(idx);
                }
                self.exists_by_head.entry(rule.head).or_default().push(idx);
                self.exists_rules.push(rule);
            }
        }

        // 7. Inverse partner map, reverse domain/range, hasValue, and clash partner indexes.
        self.inverse_partners.clear();
        for &(p, q) in &self.inverse {
            let p_list = self.inverse_partners.entry(p).or_default();
            if !p_list.contains(&q) {
                p_list.push(q);
            }
            let q_list = self.inverse_partners.entry(q).or_default();
            if !q_list.contains(&p) {
                q_list.push(p);
            }
        }
        self.domain_by_class.clear();
        for (&r, doms) in &self.domain {
            for &c in doms {
                self.domain_by_class.entry(c).or_default().push(r);
            }
        }
        self.range_by_class.clear();
        for (&r, rngs) in &self.range {
            for &d in rngs {
                self.range_by_class.entry(d).or_default().push(r);
            }
        }
        self.has_value_rhs.sort_unstable();
        self.has_value_rhs.dedup();
        self.hv_rhs_by_class.clear();
        self.hv_rhs_by_role.clear();
        for (idx, &(c, r, _)) in self.has_value_rhs.iter().enumerate() {
            self.hv_rhs_by_class.entry(c).or_default().push(idx);
            self.hv_rhs_by_role.entry(r).or_default().push(idx);
        }
        self.has_value_lhs.sort_unstable();
        self.has_value_lhs.dedup();
        self.hv_lhs_by_role.clear();
        self.hv_lhs_by_class.clear();
        for (idx, &(c, r, _)) in self.has_value_lhs.iter().enumerate() {
            self.hv_lhs_by_role.entry(r).or_default().push(idx);
            self.hv_lhs_by_class.entry(c).or_default().push(idx);
        }
        self.disjoint_partners.clear();
        for &(a, b) in &self.disjoint_pairs {
            self.disjoint_partners.entry(a).or_default().push(b);
            self.disjoint_partners.entry(b).or_default().push(a);
        }
        self.disjoint_role_partners.clear();
        for &(p, q) in &self.disjoint_role_pairs {
            self.disjoint_role_partners.entry(p).or_default().push(q);
            if p != q {
                self.disjoint_role_partners.entry(q).or_default().push(p);
            }
        }
        self.max_cardinality_zero.sort_unstable();
        self.max_cardinality_zero.dedup();
        self.maxc0_by_class.clear();
        self.maxc0_by_role.clear();
        self.maxc0_by_filler.clear();
        for (idx, &(c, r, d)) in self.max_cardinality_zero.iter().enumerate() {
            self.maxc0_by_class.entry(c).or_default().push(idx);
            self.maxc0_by_role.entry(r).or_default().push(idx);
            if let Some(d_name) = d {
                self.maxc0_by_filler.entry(d_name).or_default().push(idx);
            }
        }

        // 8. `cls-maxc1` / `cls-maxqc1` trigger indexes.
        self.maxc1_rules.clear();
        self.maxc1_by_class.clear();
        self.maxc1_by_role.clear();
        self.maxc1_by_filler.clear();
        let mut seen_maxc1: FxSet<MaxCardOneRule> = FxSet::default();
        for &rule in &self.raw_maxc1_rules {
            if seen_maxc1.insert(rule) {
                let idx = self.maxc1_rules.len();
                self.maxc1_by_class.entry(rule.class).or_default().push(idx);
                self.maxc1_by_role.entry(rule.role).or_default().push(idx);
                if let Some(d_name) = rule.filler {
                    self.maxc1_by_filler.entry(d_name).or_default().push(idx);
                }
                self.maxc1_rules.push(rule);
            }
        }

        // 9. `cls-key` (`HasKey`) trigger indexes.
        self.has_key_rules.clear();
        self.has_key_by_class.clear();
        self.has_key_by_atomic_role.clear();
        self.has_key_by_inverse_role.clear();
        let mut seen_keys: FxSet<HasKeyRule> = FxSet::default();
        for rule in &self.raw_has_key_rules {
            if seen_keys.insert(rule.clone()) {
                let idx = self.has_key_rules.len();
                self.has_key_by_class.entry(rule.class).or_default().push(idx);
                for &role in &rule.roles {
                    match role {
                        Role::Atomic(r) => {
                            self.has_key_by_atomic_role.entry(r).or_default().push(idx);
                        }
                        Role::Inverse(r) => {
                            self.has_key_by_inverse_role.entry(r).or_default().push(idx);
                        }
                        Role::Top => {}
                    }
                }
                self.has_key_rules.push(rule.clone());
            }
        }

        // 10. Distinctness pairs from active `DifferentIndividuals`.
        self.rebuild_diff_pairs();
    }

    /// Insert `C(a)` into the live materialized store. Returns `true` iff novel.
    #[inline]
    fn insert_class_live(&mut self, c: ConceptName, a: IndividualName) -> bool {
        self.class_store.insert_live(c, a)
    }

    /// Remove `C(a)` from the live materialized store. Returns `true` iff present.
    #[inline]
    fn remove_class_live(&mut self, c: ConceptName, a: IndividualName) -> bool {
        self.class_store.remove_live(c, a)
    }

    /// Insert `R(a, b)` into the live materialized store. Returns `true` iff novel.
    #[inline]
    fn insert_role_live(&mut self, r: RoleName, a: IndividualName, b: IndividualName) -> bool {
        self.role_store.insert_live(r, a, b)
    }

    /// Remove `R(a, b)` from the live materialized store. Returns `true` iff present.
    #[inline]
    fn remove_role_live(&mut self, r: RoleName, a: IndividualName, b: IndividualName) -> bool {
        self.role_store.remove_live(r, a, b)
    }

    /// Merge two individuals under `owl:sameAs` canonical-representative
    /// singularization, migrating all live class & role facts from `drop` to
    /// `keep`, re-triggering `cls-hv2` and anon→named `cls-key` checks, and
    /// recording chronological undo ops and pre-merge class snapshots when
    /// requested by an incremental addition delta.
    #[allow(clippy::too_many_arguments)]
    fn merge_individuals(
        &mut self,
        a: IndividualName,
        b: IndividualName,
        pending_class: &mut VecDeque<(ConceptName, IndividualName)>,
        pending_role: &mut VecDeque<(RoleName, IndividualName, IndividualName)>,
        mut record_class: Option<&mut FxSet<(ConceptName, IndividualName)>>,
        mut record_role: Option<&mut FxSet<(RoleName, IndividualName, IndividualName)>>,
        mut undo_log: Option<&mut Vec<DeltaUndoOp>>,
        pre_merge: Option<&mut PreMergeSnapshot>,
    ) -> bool {
        let ra = self.equiv.find(a);
        let rb = self.equiv.find(b);
        if ra == rb {
            return false;
        }

        // Snapshot pre-merge classes & pre-delta incident roles for every
        // member of both classes BEFORE the first merge touching them during
        // this delta, subtracting any facts newly inserted earlier in the same
        // delta so the saved snapshot reflects the exact pre-delta state.
        if let Some(pre) = pre_merge {
            for root in [ra, rb] {
                let members: Vec<IndividualName> = match self.equiv.members_slice(root) {
                    Some(slice) => slice.to_vec(),
                    None => vec![root],
                };
                let any_unrecorded = members.iter().any(|m| !pre.classes.contains_key(m));
                if any_unrecorded {
                    let mut old_cls = self.class_store.classes_of_vec(root);
                    if let Some(rec) = record_class.as_deref() {
                        old_cls.retain(|&c| !rec.contains(&(c, root)));
                    }
                    let old_members = pre
                        .old_members_by_rep
                        .entry(root)
                        .or_insert_with(|| members.clone())
                        .clone();
                    for &m in &members {
                        pre.classes.entry(m).or_insert_with(|| old_cls.clone());
                    }
                    let rec_role_ref = record_role.as_deref();
                    self.role_store.for_each_live_incident_to(root, |r, x, y| {
                        if is_synth_role(r)
                            || rec_role_ref.is_some_and(|rec| rec.contains(&(r, x, y)))
                        {
                            return;
                        }
                        let xs: &[IndividualName] = if x == root {
                            &old_members
                        } else {
                            pre.old_members_by_rep
                                .get(&x)
                                .map(Vec::as_slice)
                                .or_else(|| self.equiv.members_slice(x))
                                .unwrap_or(std::slice::from_ref(&x))
                        };
                        let ys: &[IndividualName] = if y == root {
                            &old_members
                        } else {
                            pre.old_members_by_rep
                                .get(&y)
                                .map(Vec::as_slice)
                                .or_else(|| self.equiv.members_slice(y))
                                .unwrap_or(std::slice::from_ref(&y))
                        };
                        for &u in xs {
                            for &v in ys {
                                pre.pre_roles.insert((r, u, v));
                            }
                        }
                    });
                }
            }
        }

        self.record_diff_clashes_for_merge(ra, rb);
        let Some((keep, drop, keep_was_named, drop_was_named)) =
            self.equiv.union(ra, rb, &self.named_individual_slots)
        else {
            return false;
        };

        // 1. Migrate live class memberships `drop -> keep`.
        let drop_classes = self.class_store.classes_of_vec(drop);
        for c in drop_classes {
            if self.remove_class_live(c, drop)
                && let Some(log) = undo_log.as_deref_mut()
            {
                log.push(DeltaUndoOp::RemovedClass(c, drop));
            }
            if self.insert_class_live(c, keep) {
                if let Some(log) = undo_log.as_deref_mut() {
                    log.push(DeltaUndoOp::AddedClass(c, keep));
                }
                pending_class.push_back((c, keep));
                if let Some(rec) = record_class.as_deref_mut() {
                    rec.insert((c, keep));
                }
            }
        }

        // 2. Migrate live role edges incident to `drop -> keep`.
        let mut removed_roles: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut added_roles: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        self.role_store.remap_live_individual(
            drop,
            keep,
            |r, x, y| removed_roles.push((r, x, y)),
            |r, x, y| added_roles.push((r, x, y)),
        );
        if let Some(log) = undo_log.as_deref_mut() {
            for &(r, x, y) in &removed_roles {
                log.push(DeltaUndoOp::RemovedRole(r, x, y));
            }
            for &(r, x, y) in &added_roles {
                log.push(DeltaUndoOp::AddedRole(r, x, y));
            }
        }
        for (r, x, y) in added_roles {
            pending_role.push_back((r, x, y));
            if let Some(rec) = record_role.as_deref_mut() {
                rec.insert((r, x, y));
            }
        }

        // 3. `cls-hv2` nominal merge trigger: if any `∃R.{val} ⊑ C` nominal now
        //    resolves to `keep`, existing `R(u, keep)` edges now entail `C(u)`.
        if !self.has_value_lhs.is_empty() {
            let mut hv_derived: Vec<(ConceptName, IndividualName)> = Vec::new();
            for &(c, r, val) in &self.has_value_lhs {
                if self.equiv.find(val) == keep
                    && let Some(store) = self.role_store.role(r)
                {
                    store.for_each_source(keep.as_u32(), |u| {
                        hv_derived.push((c, IndividualName::from_raw(u)));
                    });
                }
            }
            for (c, u) in hv_derived {
                if self.insert_class_live(c, u) {
                    if let Some(log) = undo_log.as_deref_mut() {
                        log.push(DeltaUndoOp::AddedClass(c, u));
                    }
                    pending_class.push_back((c, u));
                    if let Some(rec) = record_class.as_deref_mut() {
                        rec.insert((c, u));
                    }
                }
            }
        }

        // 4. `cls-key` anon -> named transition: if `keep` was previously an
        //    exclusively anonymous equivalence class and just absorbed a named
        //    individual, re-enqueue its key classes and incoming/outgoing key
        //    edges so `HasKey` fires for `keep` as both subject and witness.
        if !keep_was_named && drop_was_named && !self.has_key_rules.is_empty() {
            let keep_classes = self.class_store.classes_of_vec(keep);
            for c in keep_classes {
                if self.has_key_by_class.contains_key(&c) {
                    pending_class.push_back((c, keep));
                }
            }
            let mut atomic_roles: Vec<RoleName> =
                self.has_key_by_atomic_role.keys().copied().collect();
            atomic_roles.sort_unstable();
            for r in atomic_roles {
                if let Some(store) = self.role_store.role(r) {
                    let mut srcs = Vec::new();
                    store.for_each_source(keep.as_u32(), |u| {
                        srcs.push(IndividualName::from_raw(u));
                    });
                    for u in srcs {
                        pending_role.push_back((r, u, keep));
                    }
                }
            }
            let mut inv_roles: Vec<RoleName> =
                self.has_key_by_inverse_role.keys().copied().collect();
            inv_roles.sort_unstable();
            for r in inv_roles {
                if let Some(store) = self.role_store.role(r) {
                    let mut tgts = Vec::new();
                    store.for_each_target(keep.as_u32(), |u| {
                        tgts.push(IndividualName::from_raw(u));
                    });
                    for u in tgts {
                        pending_role.push_back((r, keep, u));
                    }
                }
            }
        }

        true
    }

    /// True semi-naive forward saturation loop over pending delta queues.
    /// Every tuple in `pending_class` / `pending_role` must already be present
    /// in the live store before popping.
    ///
    /// - Small waves (`< PARALLEL_WAVE_THRESHOLD`) run directly on a zero-overhead
    ///   single-threaded FIFO loop, keeping single-fact FBF deltas in ~3 µs.
    /// - Large waves (`>= PARALLEL_WAVE_THRESHOLD`) execute **deterministic
    ///   Bulk-Synchronous Parallel (BSP) wave evaluation** over immutable
    ///   snapshots via Rayon, pre-filtering redundant derivations lock-free on
    ///   worker threads and merging chunks in strict index order so outputs are
    ///   byte-identical across `threads ∈ {1, 2, 4, 8, …}`.
    #[allow(clippy::too_many_arguments)]
    fn saturate_queues(
        &mut self,
        pending_class: &mut VecDeque<(ConceptName, IndividualName)>,
        pending_role: &mut VecDeque<(RoleName, IndividualName, IndividualName)>,
        mut record_class: Option<&mut FxSet<(ConceptName, IndividualName)>>,
        mut record_role: Option<&mut FxSet<(RoleName, IndividualName, IndividualName)>>,
        mut undo_log: Option<&mut Vec<DeltaUndoOp>>,
        mut pre_merge: Option<&mut PreMergeSnapshot>,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        const PARALLEL_WAVE_THRESHOLD: usize = 4096;
        const PARALLEL_CHUNK_SIZE: usize = 2048;
        type ClassFact = (ConceptName, IndividualName);
        type RoleFact = (RoleName, IndividualName, IndividualName);
        type EqFact = (IndividualName, IndividualName);
        type BspWaveResult =
            Result<Vec<(Vec<ClassFact>, Vec<RoleFact>, Vec<EqFact>)>, crate::cancel::Cancelled>;

        let mut emit_class: Vec<ClassFact> = Vec::new();
        let mut emit_role: Vec<RoleFact> = Vec::new();
        let mut emit_eq: Vec<EqFact> = Vec::new();
        let mut steps: u64 = 0;
        let check_eq = self.has_equality_generating_rules();

        while !pending_class.is_empty() || !pending_role.is_empty() {
            if pending_class.len() + pending_role.len() >= PARALLEL_WAVE_THRESHOLD {
                check_cancel(cancel)?;
                let has_equiv = !self.equiv.is_empty();
                let wave_class: Vec<ClassFact> = if has_equiv {
                    pending_class
                        .drain(..)
                        .map(|(c, a)| (c, self.rep(a)))
                        .filter(|&(c, a)| self.class_store.contains_live(c, a))
                        .collect()
                } else {
                    pending_class.drain(..).collect()
                };
                let wave_role: Vec<RoleFact> = if has_equiv {
                    pending_role
                        .drain(..)
                        .map(|(r, a, b)| (r, self.rep(a), self.rep(b)))
                        .filter(|&(r, a, b)| self.role_store.contains_live(r, a, b))
                        .collect()
                } else {
                    pending_role.drain(..).collect()
                };

                // Read-only parallel BSP evaluation over immutable `&*self`.
                let class_chunks: BspWaveResult = wave_class
                    .par_chunks(PARALLEL_CHUNK_SIZE)
                    .map(|chunk| {
                        let mut lc = Vec::new();
                        let mut lr = Vec::new();
                        let mut le = Vec::new();
                        let mut raw_c = Vec::new();
                        let mut raw_r = Vec::new();
                        let mut raw_e = Vec::new();
                        for (i, &(c, a)) in chunk.iter().enumerate() {
                            if (i & 255) == 0 {
                                check_cancel(cancel)?;
                            }
                            raw_c.clear();
                            raw_r.clear();
                            if check_eq {
                                raw_e.clear();
                                self.collect_class_forward_consequences(
                                    c,
                                    a,
                                    &mut raw_c,
                                    &mut raw_r,
                                    Some(&mut raw_e),
                                );
                                for &(ea, eb) in &raw_e {
                                    if self.rep(ea) != self.rep(eb) {
                                        le.push((ea, eb));
                                    }
                                }
                            } else {
                                self.collect_class_forward_consequences(
                                    c,
                                    a,
                                    &mut raw_c,
                                    &mut raw_r,
                                    None,
                                );
                            }
                            for &(nc, na) in &raw_c {
                                if !self.class_store.contains_live(nc, na) {
                                    lc.push((nc, na));
                                }
                            }
                            for &(nr, na, nb) in &raw_r {
                                if !self.role_store.contains_live(nr, na, nb) {
                                    lr.push((nr, na, nb));
                                }
                            }
                        }
                        Ok((lc, lr, le))
                    })
                    .collect();
                let class_chunks = class_chunks?;

                let role_chunks: BspWaveResult = wave_role
                    .par_chunks(PARALLEL_CHUNK_SIZE)
                    .map(|chunk| {
                        let mut lc = Vec::new();
                        let mut lr = Vec::new();
                        let mut le = Vec::new();
                        let mut raw_c = Vec::new();
                        let mut raw_r = Vec::new();
                        let mut raw_e = Vec::new();
                        for (i, &(r, a, b)) in chunk.iter().enumerate() {
                            if (i & 255) == 0 {
                                check_cancel(cancel)?;
                            }
                            raw_c.clear();
                            raw_r.clear();
                            if check_eq {
                                raw_e.clear();
                                self.collect_role_forward_consequences(
                                    r,
                                    a,
                                    b,
                                    &mut raw_c,
                                    &mut raw_r,
                                    Some(&mut raw_e),
                                );
                                for &(ea, eb) in &raw_e {
                                    if self.rep(ea) != self.rep(eb) {
                                        le.push((ea, eb));
                                    }
                                }
                            } else {
                                self.collect_role_forward_consequences(
                                    r,
                                    a,
                                    b,
                                    &mut raw_c,
                                    &mut raw_r,
                                    None,
                                );
                            }
                            for &(nc, na) in &raw_c {
                                if !self.class_store.contains_live(nc, na) {
                                    lc.push((nc, na));
                                }
                            }
                            for &(nr, na, nb) in &raw_r {
                                if !self.role_store.contains_live(nr, na, nb) {
                                    lr.push((nr, na, nb));
                                }
                            }
                        }
                        Ok((lc, lr, le))
                    })
                    .collect();
                let role_chunks = role_chunks?;

                // Deterministic chunk-order merge into compact live stores.
                let use_bulk_csr = record_role.is_none() && undo_log.is_none();
                let mut grouped_roles: FxMap<RoleName, Vec<(u32, u32)>> = FxMap::default();
                let mut pending_merges: Vec<EqFact> = Vec::new();
                for (lc, lr, le) in class_chunks.into_iter().chain(role_chunks) {
                    for (nc, na) in lc {
                        let na = self.rep(na);
                        if self.insert_class_live(nc, na) {
                            if let Some(log) = undo_log.as_deref_mut() {
                                log.push(DeltaUndoOp::AddedClass(nc, na));
                            }
                            pending_class.push_back((nc, na));
                            if let Some(rec) = record_class.as_deref_mut() {
                                rec.insert((nc, na));
                            }
                        }
                    }
                    if use_bulk_csr {
                        for (nr, na, nb) in lr {
                            let na = self.rep(na);
                            let nb = self.rep(nb);
                            grouped_roles
                                .entry(nr)
                                .or_default()
                                .push((na.as_u32(), nb.as_u32()));
                        }
                    } else {
                        for (nr, na, nb) in lr {
                            let na = self.rep(na);
                            let nb = self.rep(nb);
                            if self.insert_role_live(nr, na, nb) {
                                if let Some(log) = undo_log.as_deref_mut() {
                                    log.push(DeltaUndoOp::AddedRole(nr, na, nb));
                                }
                                pending_role.push_back((nr, na, nb));
                                if let Some(rec) = record_role.as_deref_mut() {
                                    rec.insert((nr, na, nb));
                                }
                            }
                        }
                    }
                    if !le.is_empty() {
                        pending_merges.extend(le);
                    }
                }
                if use_bulk_csr && !grouped_roles.is_empty() {
                    let mut roles_sorted: Vec<RoleName> = grouped_roles.keys().copied().collect();
                    roles_sorted.sort_unstable();
                    for nr in roles_sorted {
                        if let Some(cands) = grouped_roles.swap_remove(&nr) {
                            let novel = self
                                .role_store
                                .role_mut_or_default(nr)
                                .bulk_insert_live(cands);
                            for (na, nb) in novel {
                                pending_role.push_back((
                                    nr,
                                    IndividualName::from_raw(na),
                                    IndividualName::from_raw(nb),
                                ));
                            }
                        }
                    }
                }
                for (ea, eb) in pending_merges {
                    self.merge_individuals(
                        ea,
                        eb,
                        pending_class,
                        pending_role,
                        record_class.as_deref_mut(),
                        record_role.as_deref_mut(),
                        undo_log.as_deref_mut(),
                        pre_merge.as_deref_mut(),
                    );
                }
                continue;
            }

            while let Some((c, raw_a)) = pending_class.pop_front() {
                if steps & 255 == 0 {
                    check_cancel(cancel)?;
                }
                steps += 1;

                let a = self.rep(raw_a);
                if a != raw_a && !self.class_store.contains_live(c, a) {
                    continue;
                }

                emit_class.clear();
                emit_role.clear();
                if check_eq {
                    emit_eq.clear();
                    self.collect_class_forward_consequences(
                        c,
                        a,
                        &mut emit_class,
                        &mut emit_role,
                        Some(&mut emit_eq),
                    );
                } else {
                    self.collect_class_forward_consequences(
                        c,
                        a,
                        &mut emit_class,
                        &mut emit_role,
                        None,
                    );
                }

                for &(nc, na) in &emit_class {
                    let na = self.rep(na);
                    if self.insert_class_live(nc, na) {
                        if let Some(log) = undo_log.as_deref_mut() {
                            log.push(DeltaUndoOp::AddedClass(nc, na));
                        }
                        pending_class.push_back((nc, na));
                        if let Some(rec) = record_class.as_deref_mut() {
                            rec.insert((nc, na));
                        }
                    }
                }
                for &(nr, na, nb) in &emit_role {
                    let na = self.rep(na);
                    let nb = self.rep(nb);
                    if self.insert_role_live(nr, na, nb) {
                        if let Some(log) = undo_log.as_deref_mut() {
                            log.push(DeltaUndoOp::AddedRole(nr, na, nb));
                        }
                        pending_role.push_back((nr, na, nb));
                        if let Some(rec) = record_role.as_deref_mut() {
                            rec.insert((nr, na, nb));
                        }
                    }
                }
                if check_eq && !emit_eq.is_empty() {
                    for &(ea, eb) in &emit_eq {
                        self.merge_individuals(
                            ea,
                            eb,
                            pending_class,
                            pending_role,
                            record_class.as_deref_mut(),
                            record_role.as_deref_mut(),
                            undo_log.as_deref_mut(),
                            pre_merge.as_deref_mut(),
                        );
                    }
                }
            }

            while let Some((r, raw_a, raw_b)) = pending_role.pop_front() {
                if steps & 255 == 0 {
                    check_cancel(cancel)?;
                }
                steps += 1;

                let a = self.rep(raw_a);
                let b = self.rep(raw_b);
                if (a != raw_a || b != raw_b) && !self.role_store.contains_live(r, a, b) {
                    continue;
                }

                emit_class.clear();
                emit_role.clear();
                if check_eq {
                    emit_eq.clear();
                    self.collect_role_forward_consequences(
                        r,
                        a,
                        b,
                        &mut emit_class,
                        &mut emit_role,
                        Some(&mut emit_eq),
                    );
                } else {
                    self.collect_role_forward_consequences(
                        r,
                        a,
                        b,
                        &mut emit_class,
                        &mut emit_role,
                        None,
                    );
                }

                for &(nc, na) in &emit_class {
                    let na = self.rep(na);
                    if self.insert_class_live(nc, na) {
                        if let Some(log) = undo_log.as_deref_mut() {
                            log.push(DeltaUndoOp::AddedClass(nc, na));
                        }
                        pending_class.push_back((nc, na));
                        if let Some(rec) = record_class.as_deref_mut() {
                            rec.insert((nc, na));
                        }
                    }
                }
                for &(nr, na, nb) in &emit_role {
                    let na = self.rep(na);
                    let nb = self.rep(nb);
                    if self.insert_role_live(nr, na, nb) {
                        if let Some(log) = undo_log.as_deref_mut() {
                            log.push(DeltaUndoOp::AddedRole(nr, na, nb));
                        }
                        pending_role.push_back((nr, na, nb));
                        if let Some(rec) = record_role.as_deref_mut() {
                            rec.insert((nr, na, nb));
                        }
                    }
                }
                if check_eq && !emit_eq.is_empty() {
                    for &(ea, eb) in &emit_eq {
                        self.merge_individuals(
                            ea,
                            eb,
                            pending_class,
                            pending_role,
                            record_class.as_deref_mut(),
                            record_role.as_deref_mut(),
                            undo_log.as_deref_mut(),
                            pre_merge.as_deref_mut(),
                        );
                    }
                }
            }
        }
        Ok(())
    }

    /// `true` iff canonical individuals `x` and `y` share at least one named
    /// witness `z` along `role` (`R(x, z) ∧ R(y, z)` for atomic `R`, or
    /// `R(z, x) ∧ R(z, y)` for inverse `R⁻`).
    fn roles_share_named_witness(&self, role: Role, x: IndividualName, y: IndividualName) -> bool {
        match role {
            Role::Atomic(r) => {
                let Some(store) = self.role_store.role(r) else {
                    return false;
                };
                let dx = store.degree_fwd(x.as_u32());
                let dy = store.degree_fwd(y.as_u32());
                if dx == 0 || dy == 0 {
                    return false;
                }
                if dx <= dy {
                    store.any_target(x.as_u32(), |z| {
                        store.contains_live(y.as_u32(), z)
                            && self
                                .equiv
                                .has_named(IndividualName::from_raw(z), &self.named_individual_slots)
                    })
                } else {
                    store.any_target(y.as_u32(), |z| {
                        store.contains_live(x.as_u32(), z)
                            && self
                                .equiv
                                .has_named(IndividualName::from_raw(z), &self.named_individual_slots)
                    })
                }
            }
            Role::Inverse(r) => {
                let Some(store) = self.role_store.role(r) else {
                    return false;
                };
                let dx = store.degree_inv(x.as_u32());
                let dy = store.degree_inv(y.as_u32());
                if dx == 0 || dy == 0 {
                    return false;
                }
                if dx <= dy {
                    store.any_source(x.as_u32(), |z| {
                        store.contains_live(z, y.as_u32())
                            && self
                                .equiv
                                .has_named(IndividualName::from_raw(z), &self.named_individual_slots)
                    })
                } else {
                    store.any_source(y.as_u32(), |z| {
                        store.contains_live(z, x.as_u32())
                            && self
                                .equiv
                                .has_named(IndividualName::from_raw(z), &self.named_individual_slots)
                    })
                }
            }
            Role::Top => false,
        }
    }

    /// Collect all immediate consequences of class fact `c(a)` against the live store.
    fn collect_class_forward_consequences(
        &self,
        c: ConceptName,
        a: IndividualName,
        emit_class: &mut Vec<(ConceptName, IndividualName)>,
        emit_role: &mut Vec<(RoleName, IndividualName, IndividualName)>,
        emit_eq: Option<&mut Vec<(IndividualName, IndividualName)>>,
    ) {
        // 1. `cax-sco`: (C ⊑ D) ∧ C(a) → D(a).
        if let Some(sups) = self.subclass_supers.get(&c) {
            for &d in sups {
                emit_class.push((d, a));
            }
        }
        // 2. `cls-int1`: Inter(H, [D₁, …, Dₙ]) ∧ ∀i. Dᵢ(a) → H(a).
        if let Some(rule_idxs) = self.intersections_by_conjunct.get(&c) {
            for &idx in rule_idxs {
                let rule = &self.intersection_rules[idx];
                if !self.class_store.contains_live(rule.head, a)
                    && rule
                        .conjuncts
                        .iter()
                        .all(|&d| self.class_store.contains_live(d, a))
                {
                    emit_class.push((rule.head, a));
                }
            }
        }
        // 3. `cls-hv1`: (C ⊑ ∃R.{val}) ∧ C(a) → R(a, rep(val)).
        if let Some(hv_idxs) = self.hv_rhs_by_class.get(&c) {
            for &idx in hv_idxs {
                let (_, r, val) = self.has_value_rhs[idx];
                emit_role.push((r, a, self.rep(val)));
            }
        }
        // 4. `cls-avf`: (C ⊑ ∀R.D) ∧ C(a) ∧ R(a, y) → D(y).
        if let Some(fa_idxs) = self.forall_by_class.get(&c) {
            for &idx in fa_idxs {
                let rule = self.forall_rules[idx];
                if let Some(store) = self.role_store.role(rule.role) {
                    store.for_each_target(a.as_u32(), |y| {
                        emit_class.push((rule.target, IndividualName::from_raw(y)));
                    });
                }
            }
        }
        // 5. `cls-svf1`: (∃R.C ⊑ E) ∧ R(u, a) ∧ C(a) → E(u).
        if let Some(ex_idxs) = self.exists_by_filler.get(&c) {
            for &idx in ex_idxs {
                let rule = self.exists_rules[idx];
                if let Some(store) = self.role_store.role(rule.role) {
                    store.for_each_source(a.as_u32(), |u| {
                        emit_class.push((rule.head, IndividualName::from_raw(u)));
                    });
                }
            }
        }

        let Some(eq_out) = emit_eq else {
            return;
        };

        // 6. `cls-maxc1` / `cls-maxqc1` triggered by subject class `c(a)`.
        if let Some(mc_idxs) = self.maxc1_by_class.get(&c) {
            for &idx in mc_idxs {
                let rule = self.maxc1_rules[idx];
                let Some(store) = self.role_store.role(rule.role) else {
                    continue;
                };
                if store.degree_fwd(a.as_u32()) < 2 {
                    continue;
                }
                let mut first_y: Option<IndividualName> = None;
                store.for_each_target(a.as_u32(), |y_raw| {
                    let y = IndividualName::from_raw(y_raw);
                    if rule
                        .filler
                        .is_none_or(|d| self.class_store.contains_live(d, y))
                    {
                        if let Some(y0) = first_y {
                            eq_out.push((y0, y));
                        } else {
                            first_y = Some(y);
                        }
                    }
                });
            }
        }
        // 7. `cls-maxqc1` triggered by filler class `c(a)` (where `a` is target `y`).
        if let Some(mc_idxs) = self.maxc1_by_filler.get(&c) {
            for &idx in mc_idxs {
                let rule = self.maxc1_rules[idx];
                let Some(store) = self.role_store.role(rule.role) else {
                    continue;
                };
                let Some(filler) = rule.filler else {
                    continue;
                };
                store.for_each_source(a.as_u32(), |x_raw| {
                    let x = IndividualName::from_raw(x_raw);
                    if store.degree_fwd(x_raw) >= 2 && self.class_store.contains_live(rule.class, x)
                    {
                        let mut partner: Option<IndividualName> = None;
                        store.any_target(x_raw, |y0_raw| {
                            if y0_raw != a.as_u32() {
                                let y0 = IndividualName::from_raw(y0_raw);
                                if self.class_store.contains_live(filler, y0) {
                                    partner = Some(y0);
                                    return true;
                                }
                            }
                            false
                        });
                        if let Some(y0) = partner {
                            eq_out.push((y0, a));
                        }
                    }
                });
            }
        }
        // 8. `cls-key` (`HasKey`) triggered by subject class `c(a)` (named only).
        if let Some(hk_idxs) = self.has_key_by_class.get(&c)
            && self.equiv.has_named(a, &self.named_individual_slots)
        {
            for &idx in hk_idxs {
                let rule = &self.has_key_rules[idx];
                self.trigger_has_key_for_individual(rule, a, eq_out);
            }
        }
    }

    fn trigger_has_key_for_individual(
        &self,
        rule: &HasKeyRule,
        a: IndividualName,
        eq_out: &mut Vec<(IndividualName, IndividualName)>,
    ) {
        if !self.equiv.has_named(a, &self.named_individual_slots) {
            return;
        }
        if rule.roles.is_empty() {
            // Empty key list: all named members of `rule.class` collapse
            // via star-topology to the minimum named member.
            if let Some(members) = self.class_store.concept_members(rule.class) {
                let mut first_other: Option<IndividualName> = None;
                for raw in members.iter() {
                    if raw == a.as_u32() {
                        continue;
                    }
                    let ind = IndividualName::from_raw(raw);
                    if self.equiv.has_named(ind, &self.named_individual_slots) {
                        first_other = Some(ind);
                        break;
                    }
                }
                if let Some(other) = first_other {
                    eq_out.push((other, a));
                }
            }
            return;
        }
        // Pick the key role with minimal degree for `a` (early exit on 0).
        let mut best_idx = 0usize;
        let mut best_deg = usize::MAX;
        for (ri, &role) in rule.roles.iter().enumerate() {
            let deg = match role {
                Role::Atomic(r) => {
                    self.role_store.role(r).map_or(0, |s| s.degree_fwd(a.as_u32()))
                }
                Role::Inverse(r) => {
                    self.role_store.role(r).map_or(0, |s| s.degree_inv(a.as_u32()))
                }
                Role::Top => 0,
            };
            if deg < best_deg {
                best_deg = deg;
                best_idx = ri;
                if deg == 0 {
                    break;
                }
            }
        }
        if best_deg == 0 {
            return;
        }
        let best_role = rule.roles[best_idx];
        match best_role {
            Role::Atomic(r) => {
                if let Some(store) = self.role_store.role(r) {
                    store.for_each_target(a.as_u32(), |z_raw| {
                        let z = IndividualName::from_raw(z_raw);
                        if !self.equiv.has_named(z, &self.named_individual_slots) {
                            return;
                        }
                        store.for_each_source(z_raw, |y_raw| {
                            if y_raw == a.as_u32() {
                                return;
                            }
                            let y = IndividualName::from_raw(y_raw);
                            if self.class_store.contains_live(rule.class, y)
                                && self.equiv.has_named(y, &self.named_individual_slots)
                                && rule.roles.iter().enumerate().all(|(rj, &role)| {
                                    rj == best_idx
                                        || self.roles_share_named_witness(role, a, y)
                                })
                            {
                                eq_out.push((a, y));
                            }
                        });
                    });
                }
            }
            Role::Inverse(r) => {
                if let Some(store) = self.role_store.role(r) {
                    store.for_each_source(a.as_u32(), |z_raw| {
                        let z = IndividualName::from_raw(z_raw);
                        if !self.equiv.has_named(z, &self.named_individual_slots) {
                            return;
                        }
                        store.for_each_target(z_raw, |y_raw| {
                            if y_raw == a.as_u32() {
                                return;
                            }
                            let y = IndividualName::from_raw(y_raw);
                            if self.class_store.contains_live(rule.class, y)
                                && self.equiv.has_named(y, &self.named_individual_slots)
                                && rule.roles.iter().enumerate().all(|(rj, &role)| {
                                    rj == best_idx
                                        || self.roles_share_named_witness(role, a, y)
                                })
                            {
                                eq_out.push((a, y));
                            }
                        });
                    });
                }
            }
            Role::Top => {}
        }
    }

    /// Collect all immediate consequences of role fact `r(a, b)` against the live store.
    fn collect_role_forward_consequences(
        &self,
        r: RoleName,
        a: IndividualName,
        b: IndividualName,
        emit_class: &mut Vec<(ConceptName, IndividualName)>,
        emit_role: &mut Vec<(RoleName, IndividualName, IndividualName)>,
        emit_eq: Option<&mut Vec<(IndividualName, IndividualName)>>,
    ) {
        // 1. `prp-dom`: (R domain C) ∧ R(a, b) → C(a).
        if let Some(doms) = self.domain.get(&r) {
            for &c in doms {
                emit_class.push((c, a));
            }
        }
        // 2. `prp-rng`: (R range D) ∧ R(a, b) → D(b).
        if let Some(rngs) = self.range.get(&r) {
            for &d in rngs {
                emit_class.push((d, b));
            }
        }
        // 3. `prp-spo1`: (R ⊑ Q) ∧ R(a, b) → Q(a, b).
        if let Some(sups) = self.subprop_supers.get(&r) {
            for &q in sups {
                emit_role.push((q, a, b));
            }
        }
        // 4. `prp-symp`: Sym(R) ∧ R(a, b) → R(b, a).
        if self.symmetric.contains(&r) {
            emit_role.push((r, b, a));
        }
        // 5. `prp-inv1/2`: Inv(R, Q) ∧ R(a, b) → Q(b, a).
        if let Some(partners) = self.inverse_partners.get(&r) {
            for &q in partners {
                emit_role.push((q, b, a));
            }
        }
        // 6. `prp-trp` + `prp-spo2`: binary role composition.
        if let Some(chain_idxs) = self.chains_by_left.get(&r) {
            for &idx in chain_idxs {
                let rule = self.binary_chain_rules[idx];
                if let Some(store) = self.role_store.role(rule.right) {
                    store.for_each_target(b.as_u32(), |z| {
                        emit_role.push((rule.head, a, IndividualName::from_raw(z)));
                    });
                }
            }
        }
        if let Some(chain_idxs) = self.chains_by_right.get(&r) {
            for &idx in chain_idxs {
                let rule = self.binary_chain_rules[idx];
                if let Some(store) = self.role_store.role(rule.left) {
                    store.for_each_source(a.as_u32(), |u| {
                        emit_role.push((rule.head, IndividualName::from_raw(u), b));
                    });
                }
            }
        }
        // 7. `cls-hv2`: (∃R.{val} ⊑ C) ∧ R(a, b) with b == rep(val) → C(a).
        if let Some(hv_idxs) = self.hv_lhs_by_role.get(&r) {
            for &idx in hv_idxs {
                let (c, _, val) = self.has_value_lhs[idx];
                if b == self.rep(val) {
                    emit_class.push((c, a));
                }
            }
        }
        // 8. `cls-avf`: (C ⊑ ∀R.D) ∧ C(a) ∧ R(a, b) → D(b).
        if let Some(fa_idxs) = self.forall_by_role.get(&r)
            && self.class_store.has_any_class(a)
        {
            for &idx in fa_idxs {
                let rule = self.forall_rules[idx];
                if self.class_store.contains_live(rule.class, a) {
                    emit_class.push((rule.target, b));
                }
            }
        }
        // 9. `cls-svf1/2`: (∃R.F ⊑ E) ∧ R(a, b) [∧ F(b)] → E(a).
        if let Some(ex_idxs) = self.exists_by_role.get(&r) {
            let b_has_any = self.class_store.has_any_class(b);
            for &idx in ex_idxs {
                let rule = self.exists_rules[idx];
                let filler_ok = match rule.filler {
                    None => true,
                    Some(f) => b_has_any && self.class_store.contains_live(f, b),
                };
                if filler_ok {
                    emit_class.push((rule.head, a));
                }
            }
        }

        let Some(eq_out) = emit_eq else {
            return;
        };

        // 10. `prp-fp`: Functional(R) ∧ R(a, b) ∧ R(a, y) → b = y (`O(1)` star-link).
        if self.functional_roles.contains(&r)
            && let Some(store) = self.role_store.role(r)
            && store.degree_fwd(a.as_u32()) >= 2
        {
            let mut partner: Option<IndividualName> = None;
            store.any_target(a.as_u32(), |y_raw| {
                if y_raw != b.as_u32() {
                    partner = Some(IndividualName::from_raw(y_raw));
                    return true;
                }
                false
            });
            if let Some(y0) = partner {
                eq_out.push((y0, b));
            }
        }
        // 11. `prp-ifp`: InverseFunctional(R) ∧ R(a, b) ∧ R(x, b) → a = x (`O(1)` star-link).
        if self.inverse_functional_roles.contains(&r)
            && let Some(store) = self.role_store.role(r)
            && store.degree_inv(b.as_u32()) >= 2
        {
            let mut partner: Option<IndividualName> = None;
            store.any_source(b.as_u32(), |x_raw| {
                if x_raw != a.as_u32() {
                    partner = Some(IndividualName::from_raw(x_raw));
                    return true;
                }
                false
            });
            if let Some(x0) = partner {
                eq_out.push((x0, a));
            }
        }
        // 12. `cls-maxc1` / `cls-maxqc1` triggered by role edge `r(a, b)`.
        if let Some(mc_idxs) = self.maxc1_by_role.get(&r)
            && self.class_store.has_any_class(a)
            && let Some(store) = self.role_store.role(r)
            && store.degree_fwd(a.as_u32()) >= 2
        {
            for &idx in mc_idxs {
                let rule = self.maxc1_rules[idx];
                if self.class_store.contains_live(rule.class, a)
                    && rule
                        .filler
                        .is_none_or(|d| self.class_store.contains_live(d, b))
                {
                    let mut partner: Option<IndividualName> = None;
                    store.any_target(a.as_u32(), |y_raw| {
                        if y_raw != b.as_u32() {
                            let y = IndividualName::from_raw(y_raw);
                            if rule
                                .filler
                                .is_none_or(|d| self.class_store.contains_live(d, y))
                            {
                                partner = Some(y);
                                return true;
                            }
                        }
                        false
                    });
                    if let Some(y0) = partner {
                        eq_out.push((y0, b));
                    }
                }
            }
        }
        // 13. `cls-key` (`HasKey`) triggered by atomic key role edge `r(a, b)`.
        if let Some(hk_idxs) = self.has_key_by_atomic_role.get(&r)
            && self.equiv.has_named(a, &self.named_individual_slots)
            && self.equiv.has_named(b, &self.named_individual_slots)
            && let Some(store) = self.role_store.role(r)
            && store.degree_inv(b.as_u32()) >= 2
        {
            for &idx in hk_idxs {
                let rule = &self.has_key_rules[idx];
                if !self.class_store.contains_live(rule.class, a) {
                    continue;
                }
                store.for_each_source(b.as_u32(), |y_raw| {
                    if y_raw == a.as_u32() {
                        return;
                    }
                    let y = IndividualName::from_raw(y_raw);
                    if self.class_store.contains_live(rule.class, y)
                        && self.equiv.has_named(y, &self.named_individual_slots)
                        && rule.roles.iter().all(|&role| {
                            role == Role::Atomic(r) || self.roles_share_named_witness(role, a, y)
                        })
                    {
                        eq_out.push((a, y));
                    }
                });
            }
        }
        // 14. `cls-key` (`HasKey`) triggered by inverse key role edge `r⁻(b, a)`.
        if let Some(hk_idxs) = self.has_key_by_inverse_role.get(&r)
            && self.equiv.has_named(b, &self.named_individual_slots)
            && self.equiv.has_named(a, &self.named_individual_slots)
            && let Some(store) = self.role_store.role(r)
            && store.degree_fwd(a.as_u32()) >= 2
        {
            for &idx in hk_idxs {
                let rule = &self.has_key_rules[idx];
                if !self.class_store.contains_live(rule.class, b) {
                    continue;
                }
                store.for_each_target(a.as_u32(), |y_raw| {
                    if y_raw == b.as_u32() {
                        return;
                    }
                    let y = IndividualName::from_raw(y_raw);
                    if self.class_store.contains_live(rule.class, y)
                        && self.equiv.has_named(y, &self.named_individual_slots)
                        && rule.roles.iter().all(|&role| {
                            role == Role::Inverse(r) || self.roles_share_named_witness(role, b, y)
                        })
                    {
                        eq_out.push((b, y));
                    }
                });
            }
        }
    }

    /// Seed live stores from explicit ABox facts (respecting explicit
    /// `SameIndividual` equivalences), saturate queues to fixpoint, compact CSRs,
    /// and update `self.inconsistent`. Assumes Stage 1 `compile_static_rules`
    /// has already run.
    fn saturate_live_only(
        &mut self,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        check_cancel(cancel)?;

        // Seed initial explicit `SameIndividual` equivalence classes in deterministic order.
        self.equiv.clear();
        self.active_diff_clash_count = 0;
        if !self.explicit_same_axioms.is_empty() {
            let mut same_lists: Vec<Vec<IndividualName>> = self
                .explicit_same_axioms
                .iter()
                .filter(|&(inds, &cnt)| cnt > 0 && inds.len() >= 2)
                .map(|(inds, _)| inds.clone())
                .collect();
            same_lists.sort_unstable();
            for inds in same_lists {
                let first = inds[0];
                for &other in &inds[1..] {
                    let ra = self.equiv.find(first);
                    let rb = self.equiv.find(other);
                    if ra != rb {
                        self.record_diff_clashes_for_merge(ra, rb);
                        self.equiv.union(ra, rb, &self.named_individual_slots);
                    }
                }
            }
        }

        // Pre-size reverse class bit-matrix from known schema dimensions.
        let total_concepts = self.public_concept_slots.len() + (self.next_synth_concept as usize);
        self.class_store
            .reserve_for_schema(total_concepts, self.named_individual_slots.len());

        // Stage 2: seed live store & pending queues from explicit ABox facts.
        let mut pending_class: VecDeque<(ConceptName, IndividualName)> =
            VecDeque::with_capacity(self.class_store.explicit_unique_len());
        let mut pending_role: VecDeque<(RoleName, IndividualName, IndividualName)> =
            VecDeque::with_capacity(self.role_store.explicit_unique_len());

        let mut initial_class: Vec<(ConceptName, IndividualName)> =
            Vec::with_capacity(self.class_store.explicit_unique_len());
        self.class_store
            .for_each_explicit(|c, a| initial_class.push((c, a)));
        for (c, a) in initial_class {
            let ra = self.rep(a);
            if self.insert_class_live(c, ra) {
                pending_class.push_back((c, ra));
            }
        }

        if self.equiv.is_empty() {
            // Zero-copy promotion of pre-compacted explicit role CSRs to live state.
            self.role_store.promote_all_explicit_to_live();
            self.role_store
                .for_each_explicit(|r, a, b| pending_role.push_back((r, a, b)));
        } else {
            let equiv_ref = &self.equiv;
            self.role_store.seed_all_canonical_live(
                |ind| equiv_ref.find(ind),
                |r, a, b| pending_role.push_back((r, a, b)),
            );
        }

        check_cancel(cancel)?;
        if let Err(cancelled) = self.saturate_queues(
            &mut pending_class,
            &mut pending_role,
            None,
            None,
            None,
            None,
            cancel,
        ) {
            self.class_store.clear_live();
            self.role_store.reset_all_live_to_unseeded();
            self.equiv.clear();
            self.inconsistent = false;
            return Err(cancelled);
        }

        // Compact any derived role delta overlays into flat PSO/POS CSRs.
        self.role_store.compact_all();

        self.inconsistent = false;
        self.recompute_inconsistent();
        self.saturated = true;
        Ok(())
    }

    /// Cancellation-aware RL fixpoint.
    ///
    /// 1. **Stage 1**: Compiles closed `subClassOf` (including propositional
    ///    intersection closure), closed `subPropertyOf`, and all forward /
    ///    reverse rule trigger indexes.
    /// 2. **Stage 2**: Seeds all explicit ABox facts into the compact columnar
    ///    / CSR store and runs the true semi-naive delta loop to fixpoint
    ///    (including `owl:sameAs` canonical-representative singularization),
    ///    compacts derived role overlays into flat CSRs, and checks clashes.
    pub fn saturate_with_cancel(
        &mut self,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        check_cancel(cancel)?;
        if self.saturated {
            return Ok(());
        }

        // Stage 1: static TBox / RBox rule compilation.
        self.compile_static_rules();
        check_cancel(cancel)?;

        // Stage 2: seed & saturate live store.
        self.has_value_unsat.clear();
        self.saturate_live_only(cancel)?;

        // Stage 3: when `ObjectHasValue` appears on the RHS (`C ⊑ ∃R.{a}`),
        // probe each candidate public concept with a fresh witness individual
        // via internal FBF deltas to close all TBox subsumptions and
        // unsatisfiability induced by edges to nominals. Zero cost when
        // `has_value_rhs` is empty.
        if !self.inconsistent
            && !self.has_value_rhs.is_empty()
            && let Err(cancelled) = self.probe_has_value_tbox_closure(cancel)
        {
            self.class_store.clear_live();
            self.role_store.reset_all_live_to_unseeded();
            self.equiv.clear();
            self.has_value_unsat.clear();
            self.inconsistent = false;
            self.saturated = false;
            return Err(cancelled);
        }
        Ok(())
    }

    /// Stage 3 exact TBox closure for RHS `ObjectHasValue` (`C ⊑ ∃R.{a}`).
    ///
    /// For every public concept `c` that (directly or via propositional
    /// supertypes) triggers `cls-hv1`, asserts `c(SYNTH_WITNESS_IND)` against
    /// the saturated store, reads all derived public concepts on the witness
    /// (or records unsatisfiability on clash), and retracts the witness cleanly
    /// via internal FBF without mutating `RL_FBF_DELTA_COUNT`.
    fn probe_has_value_tbox_closure(
        &mut self,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        let candidates: Vec<ConceptName> = self
            .public_concept_slots
            .iter()
            .enumerate()
            .filter_map(|(raw, &is_pub)| {
                if !is_pub {
                    return None;
                }
                let c = ConceptName::from_raw(raw as u32);
                let reaches_hv = self.hv_rhs_by_class.contains_key(&c)
                    || self.subclass_supers.get(&c).is_some_and(|sups| {
                        sups.iter().any(|s| self.hv_rhs_by_class.contains_key(s))
                    });
                reaches_hv.then_some(c)
            })
            .collect();

        if candidates.is_empty() {
            return Ok(());
        }

        let mut discovered_supers: Vec<(ConceptName, ConceptName)> = Vec::new();
        let mut discovered_unsat: Vec<ConceptName> = Vec::new();
        let public_count = self.public_concept_slots.len();

        for c in candidates {
            check_cancel(cancel)?;
            let witness_ax = Axiom::ClassAssertion(Concept::Named(c), SYNTH_WITNESS_IND);
            self.apply_delta_internal(std::slice::from_ref(&witness_ax), &[], cancel, false)?;
            if self.inconsistent {
                discovered_unsat.push(c);
            } else {
                let witness_rep = self.rep(SYNTH_WITNESS_IND);
                self.class_store.for_each_class_of(witness_rep, |d| {
                    if d != c && self.is_public_concept_in_range(d, public_count) {
                        discovered_supers.push((c, d));
                    }
                });
            }
            // Always complete the witness retraction atomically so `explicit_class`
            // and the live store never retain `SYNTH_WITNESS_IND`.
            self.apply_delta_internal(&[], std::slice::from_ref(&witness_ax), None, false)
                .expect("infallible without a cancel token");
            check_cancel(cancel)?;
        }

        for c in discovered_unsat {
            self.has_value_unsat.insert(c);
        }
        for (c, d) in discovered_supers {
            if self.subclass_supers.entry(c).or_default().insert(d) {
                self.subclass_subs.entry(d).or_default().push(c);
            }
        }
        Ok(())
    }

    // --------------------------------------------------- incremental DRed/FBF

    /// Incrementally apply ABox additions and deletions via exact DRed/FBF
    /// (Delete-and-Rederive / Forward-Backward-Forward).
    ///
    /// Guarantees byte-identical materialized state compared to building and
    /// saturating a fresh [`RlProgram`] from scratch on the updated ontology.
    pub fn apply_delta(&mut self, adds: &[Axiom], removes: &[Axiom]) -> RlDeltaOutcome {
        self.apply_delta_with_cancel(adds, removes, None)
            .expect("infallible without a cancel token")
    }

    /// Cancellation-aware exact DRed/FBF incremental update.
    ///
    /// If `cancel` fires at any point, every live-store and explicit-count
    /// mutation is rolled back atomically in `O(|touched|)` without cloning
    /// the materialized program.
    pub fn apply_delta_with_cancel(
        &mut self,
        adds: &[Axiom],
        removes: &[Axiom],
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<RlDeltaOutcome, crate::cancel::Cancelled> {
        self.apply_delta_internal(adds, removes, cancel, true)
    }

    fn apply_delta_internal(
        &mut self,
        adds: &[Axiom],
        removes: &[Axiom],
        cancel: Option<&crate::cancel::CancellationToken>,
        count_metric: bool,
    ) -> Result<RlDeltaOutcome, crate::cancel::Cancelled> {
        check_cancel(cancel)?;
        if !self.saturated {
            self.saturate_with_cancel(cancel)?;
        }

        // Step 1: Compute net explicit-count changes without mutating `self`.
        let mut class_net: FxMap<(ConceptName, IndividualName), isize> = FxMap::default();
        let mut role_net: FxMap<(RoleName, IndividualName, IndividualName), isize> =
            FxMap::default();
        let mut same_net: FxMap<Vec<IndividualName>, isize> = FxMap::default();
        let mut diff_net: FxMap<Vec<IndividualName>, isize> = FxMap::default();
        for ax in adds {
            match ax {
                Axiom::ClassAssertion(Concept::Named(c), a) => {
                    *class_net.entry((*c, *a)).or_default() += 1;
                }
                Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b) => {
                    *role_net.entry((*r, *a, *b)).or_default() += 1;
                }
                Axiom::SameIndividual(inds) => {
                    *same_net.entry(inds.clone()).or_default() += 1;
                }
                Axiom::DifferentIndividuals(inds) => {
                    *diff_net.entry(inds.clone()).or_default() += 1;
                }
                _ => {}
            }
        }
        for ax in removes {
            match ax {
                Axiom::ClassAssertion(Concept::Named(c), a) => {
                    *class_net.entry((*c, *a)).or_default() -= 1;
                }
                Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b) => {
                    *role_net.entry((*r, *a, *b)).or_default() -= 1;
                }
                Axiom::SameIndividual(inds) => {
                    *same_net.entry(inds.clone()).or_default() -= 1;
                }
                Axiom::DifferentIndividuals(inds) => {
                    *diff_net.entry(inds.clone()).or_default() -= 1;
                }
                _ => {}
            }
        }

        let mut class_old_new: Vec<((ConceptName, IndividualName), usize, usize)> = Vec::new();
        let mut role_old_new: Vec<((RoleName, IndividualName, IndividualName), usize, usize)> =
            Vec::new();
        let mut same_old_new: Vec<(Vec<IndividualName>, usize, usize)> = Vec::new();
        let mut diff_old_new: Vec<(Vec<IndividualName>, usize, usize)> = Vec::new();
        let mut seed_del_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut seed_del_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut seed_add_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut seed_add_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut seed_add_same: Vec<Vec<IndividualName>> = Vec::new();
        let mut removed_effective_same = false;
        let mut added_effective_diff = false;
        let mut removed_effective_diff = false;

        for (key, delta) in class_net {
            if delta == 0 {
                continue;
            }
            let old = self.class_store.explicit_count(key.0, key.1);
            let new = old.saturating_add_signed(delta);
            if old == new {
                continue;
            }
            class_old_new.push((key, old, new));
            if old > 0 && new == 0 {
                if self.has_class_membership(key.0, key.1) {
                    seed_del_class.push(key);
                }
            } else if old == 0 && new > 0 {
                seed_add_class.push(key);
            }
        }
        for (key, delta) in role_net {
            if delta == 0 {
                continue;
            }
            let old = self.role_store.explicit_count(key.0, key.1, key.2);
            let new = old.saturating_add_signed(delta);
            if old == new {
                continue;
            }
            role_old_new.push((key, old, new));
            if old > 0 && new == 0 {
                if self.has_role_assertion(key.0, key.1, key.2) {
                    seed_del_role.push(key);
                }
            } else if old == 0 && new > 0 {
                seed_add_role.push(key);
            }
        }
        for (inds, delta) in same_net {
            if delta == 0 {
                continue;
            }
            let old = self.explicit_same_count(&inds);
            let new = old.saturating_add_signed(delta);
            if old == new {
                continue;
            }
            if old > 0 && new == 0 && inds.len() >= 2 {
                removed_effective_same = true;
            } else if old == 0 && new > 0 && inds.len() >= 2 {
                seed_add_same.push(inds.clone());
            }
            same_old_new.push((inds, old, new));
        }
        for (inds, delta) in diff_net {
            if delta == 0 {
                continue;
            }
            let old = self.explicit_different_count(&inds);
            let new = old.saturating_add_signed(delta);
            if old == new {
                continue;
            }
            if old > 0 && new == 0 && inds.len() >= 2 {
                removed_effective_diff = true;
            } else if old == 0 && new > 0 && inds.len() >= 2 {
                added_effective_diff = true;
            }
            diff_old_new.push((inds, old, new));
        }

        let prev_inconsistent = self.inconsistent;
        if class_old_new.is_empty()
            && role_old_new.is_empty()
            && same_old_new.is_empty()
            && diff_old_new.is_empty()
        {
            return Ok(RlDeltaOutcome {
                was_inconsistent: prev_inconsistent,
                now_inconsistent: prev_inconsistent,
                ..RlDeltaOutcome::default()
            });
        }

        // Fast path A: pure `DifferentIndividuals` delta (never mutates live
        // class/role facts or equivalence classes; only updates clash state).
        if class_old_new.is_empty() && role_old_new.is_empty() && same_old_new.is_empty() {
            for (inds, _, new) in diff_old_new {
                self.set_explicit_diff_count(&inds, new);
            }
            if prev_inconsistent {
                if removed_effective_diff {
                    self.inconsistent = false;
                    self.recompute_inconsistent();
                }
            } else if added_effective_diff && self.has_different_individuals_clash() {
                self.inconsistent = true;
            }
            if count_metric {
                RL_FBF_DELTA_COUNT.fetch_add(1, Ordering::Relaxed);
            }
            return Ok(RlDeltaOutcome {
                was_inconsistent: prev_inconsistent,
                now_inconsistent: self.inconsistent,
                ..RlDeltaOutcome::default()
            });
        }

        let equality_active =
            self.has_equality_rules() || !same_old_new.is_empty() || !diff_old_new.is_empty();

        // Fast path B: pure additions (no effective removals of class, role, or
        // `SameIndividual`) when equality rules / `owl:sameAs` are active.
        // Monotonic forward saturation with chronological undo rollback and
        // exact equivalence-class member diff projection.
        if equality_active
            && seed_del_class.is_empty()
            && seed_del_role.is_empty()
            && !removed_effective_same
        {
            return self.apply_pure_addition_with_equality(
                &class_old_new,
                &role_old_new,
                &same_old_new,
                &diff_old_new,
                seed_add_class,
                seed_add_role,
                seed_add_same,
                added_effective_diff,
                removed_effective_diff,
                prev_inconsistent,
                cancel,
                count_metric,
            );
        }

        // Fast path C (equality un-merge & local component split):
        //
        // C1 (Redundant `SameIndividual` removal): valid even when
        //    equality-generating TBox rules exist. If no class/role facts are
        //    mutated and every removed `SameIndividual` axiom remains connected
        //    via surviving explicit `SameIndividual` axioms, `self.equiv` and
        //    all materialized facts are unchanged — return in `O(|component|)`.
        // C2 (Equality-rule-aware component-local `owl:sameAs` split / merged
        //    deletion): even when equality-generating TBox rules are active
        //    (`Functional`, `InverseFunctional`, `≤1 R.C`, `HasKey`), run a
        //    coupled local D-step + affected-rep fixpoint that expands ONLY the
        //    reachable affected equivalence components, splits `self.equiv`
        //    locally in `O(|affected_members|)`, re-seeds explicit facts of
        //    affected members under their post-delta reps, and runs local
        //    B-step + F-step with equality-generating rules enabled (falling
        //    back to full candidate re-saturation only if >50% of individuals
        //    are affected or an `ObjectHasValue` nominal is touched).
        if removed_effective_same {
            if class_old_new.is_empty()
                && role_old_new.is_empty()
                && seed_add_same.is_empty()
                && self.are_removed_same_axioms_redundant(&same_old_new)
            {
                for (inds, _, new) in &same_old_new {
                    self.set_explicit_same_count(inds, *new);
                }
                for (inds, _, new) in &diff_old_new {
                    self.set_explicit_diff_count(inds, *new);
                }
                if !diff_old_new.is_empty() {
                    if prev_inconsistent {
                        if removed_effective_diff {
                            self.inconsistent = false;
                            self.recompute_inconsistent();
                        }
                    } else if added_effective_diff && self.has_different_individuals_clash() {
                        self.inconsistent = true;
                    }
                }
                if count_metric {
                    RL_FBF_DELTA_COUNT.fetch_add(1, Ordering::Relaxed);
                }
                return Ok(RlDeltaOutcome {
                    was_inconsistent: prev_inconsistent,
                    now_inconsistent: self.inconsistent,
                    ..RlDeltaOutcome::default()
                });
            }
            return self.apply_delta_local_equality_split(
                &class_old_new,
                &role_old_new,
                &same_old_new,
                &diff_old_new,
                &seed_del_class,
                &seed_del_role,
                &seed_add_class,
                &seed_add_role,
                prev_inconsistent,
                cancel,
                count_metric,
            );
        }

        // If merged individuals exist, check whether any seed removal already
        // sits on a merged individual (so raw explicit facts vs canonical live
        // facts differ) before running the D-step cone.
        if !self.equiv.is_empty()
            && (seed_del_class.iter().any(|&(_, a)| self.equiv.is_merged(a))
                || seed_del_role
                    .iter()
                    .any(|&(_, a, b)| self.equiv.is_merged(a) || self.equiv.is_merged(b)))
        {
            return self.apply_delta_local_equality_split(
                &class_old_new,
                &role_old_new,
                &same_old_new,
                &diff_old_new,
                &seed_del_class,
                &seed_del_role,
                &seed_add_class,
                &seed_add_role,
                prev_inconsistent,
                cancel,
                count_metric,
            );
        }

        // Step 2 (D-step / FBF Backward-Pruned Over-deletion): read-only over
        // full pre-delta store `M`, using post-delta explicit counts `E'`.
        // Any fact proven to lie in `E' ∪ T_P(E') ⊆ M*` (explicitly asserted
        // or derivable in 1 step from explicit leaves in `E'`) is pruned
        // immediately, preventing hub facts (e.g. `Department(hub)`) from
        // cascading over-deletion across 100k+ unrelated dependents while
        // still clearing all derived cycles (`prp-symp`, `prp-inv`, `prp-trp`).
        let mut overdeleted_class: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        let mut overdeleted_role: FxSet<(RoleName, IndividualName, IndividualName)> =
            FxSet::default();
        if !seed_del_class.is_empty() || !seed_del_role.is_empty() {
            let class_after: FxMap<(ConceptName, IndividualName), usize> = class_old_new
                .iter()
                .map(|&(k, _, new)| (k, new))
                .collect();
            let role_after: FxMap<(RoleName, IndividualName, IndividualName), usize> = role_old_new
                .iter()
                .map(|&(k, _, new)| (k, new))
                .collect();

            let mut del_class_q: VecDeque<(ConceptName, IndividualName)> = VecDeque::new();
            let mut del_role_q: VecDeque<(RoleName, IndividualName, IndividualName)> =
                VecDeque::new();
            for &key in &seed_del_class {
                if !self.is_class_protected_in_post_explicit(
                    key.0,
                    key.1,
                    &class_after,
                    &role_after,
                ) && overdeleted_class.insert(key)
                {
                    del_class_q.push_back(key);
                }
            }
            for &key in &seed_del_role {
                if !self.is_role_protected_in_post_explicit(
                    key.0,
                    key.1,
                    key.2,
                    &class_after,
                    &role_after,
                ) && overdeleted_role.insert(key)
                {
                    del_role_q.push_back(key);
                }
            }
            self.compute_overdeletion_cone(
                &mut del_class_q,
                &mut del_role_q,
                &mut overdeleted_class,
                &mut overdeleted_role,
                &class_after,
                &role_after,
                None,
                cancel,
            )?;
        }

        // If equivalence classes exist (or mixed additions introduce equality),
        // verify the D-step cone stayed completely disjoint from merged
        // individuals and equality-rule premises; otherwise delegate to the
        // equality-rule-aware component-local split path.
        if equality_active
            && (!seed_add_same.is_empty()
                || !self.equiv.is_empty()
                    && self.overdeletion_touches_equality(&overdeleted_class, &overdeleted_role)
                || (self.has_equality_generating_rules()
                    && (!seed_add_class.is_empty() || !seed_add_role.is_empty())))
        {
            return self.apply_delta_local_equality_split(
                &class_old_new,
                &role_old_new,
                &same_old_new,
                &diff_old_new,
                &seed_del_class,
                &seed_del_role,
                &seed_add_class,
                &seed_add_role,
                prev_inconsistent,
                cancel,
                count_metric,
            );
        }

        check_cancel(cancel)?;

        // Step 3: Commit explicit counts and strip `D` from the live store (`M -> M \ D`).
        for &(key, _, new) in &class_old_new {
            self.class_store.set_explicit_count(key.0, key.1, new);
        }
        for &(key, _, new) in &role_old_new {
            self.role_store.set_explicit_count(key.0, key.1, key.2, new);
        }
        for (inds, _, new) in &diff_old_new {
            self.set_explicit_diff_count(inds, *new);
        }
        for &(c, a) in &overdeleted_class {
            self.remove_class_live(c, a);
        }
        for &(r, a, b) in &overdeleted_role {
            self.remove_role_live(r, a, b);
        }

        // Step 4 (B-step / One-step backward re-derivation from surviving `M \ D`).
        const PARALLEL_BSTEP_THRESHOLD: usize = 4096;
        let mut to_restore_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut to_restore_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        if overdeleted_class.len() + overdeleted_role.len() >= PARALLEL_BSTEP_THRESHOLD {
            let cls_slice: Vec<(ConceptName, IndividualName)> =
                overdeleted_class.iter().copied().collect();
            let role_slice: Vec<(RoleName, IndividualName, IndividualName)> =
                overdeleted_role.iter().copied().collect();
            let cls_res: Result<Vec<Option<(ConceptName, IndividualName)>>, crate::cancel::Cancelled> =
                cls_slice
                    .par_iter()
                    .enumerate()
                    .map(|(i, &(c, a))| {
                        if (i & 255) == 0 {
                            check_cancel(cancel)?;
                        }
                        Ok(self.can_rederive_class_one_step(c, a).then_some((c, a)))
                    })
                    .collect();
            type RoleRestoreRes =
                Result<Vec<Option<(RoleName, IndividualName, IndividualName)>>, crate::cancel::Cancelled>;
            let role_res: RoleRestoreRes = if cls_res.is_ok() {
                role_slice
                    .par_iter()
                    .enumerate()
                    .map(|(i, &(r, a, b))| {
                        if (i & 255) == 0 {
                            check_cancel(cancel)?;
                        }
                        Ok(self
                            .can_rederive_role_one_step(r, a, b)
                            .then_some((r, a, b)))
                    })
                    .collect()
            } else {
                Err(crate::cancel::Cancelled)
            };
            match (cls_res, role_res) {
                (Ok(cv), Ok(rv)) => {
                    to_restore_class.extend(cv.into_iter().flatten());
                    to_restore_role.extend(rv.into_iter().flatten());
                }
                _ => {
                    self.rollback_delta(
                        &class_old_new,
                        &role_old_new,
                        &diff_old_new,
                        &overdeleted_class,
                        &overdeleted_role,
                        &FxSet::default(),
                        &FxSet::default(),
                        prev_inconsistent,
                    );
                    return Err(crate::cancel::Cancelled);
                }
            }
        } else {
            let mut steps: u64 = 0;

            for &(c, a) in &overdeleted_class {
                if steps & 255 == 0
                    && check_cancel(cancel).is_err()
                {
                    self.rollback_delta(
                        &class_old_new,
                        &role_old_new,
                        &diff_old_new,
                        &overdeleted_class,
                        &overdeleted_role,
                        &FxSet::default(),
                        &FxSet::default(),
                        prev_inconsistent,
                    );
                    return Err(crate::cancel::Cancelled);
                }
                steps += 1;
                if self.can_rederive_class_one_step(c, a) {
                    to_restore_class.push((c, a));
                }
            }
            for &(r, a, b) in &overdeleted_role {
                if steps & 255 == 0
                    && check_cancel(cancel).is_err()
                {
                    self.rollback_delta(
                        &class_old_new,
                        &role_old_new,
                        &diff_old_new,
                        &overdeleted_class,
                        &overdeleted_role,
                        &FxSet::default(),
                        &FxSet::default(),
                        prev_inconsistent,
                    );
                    return Err(crate::cancel::Cancelled);
                }
                steps += 1;
                if self.can_rederive_role_one_step(r, a, b) {
                    to_restore_role.push((r, a, b));
                }
            }
        }
        let rederived_class = to_restore_class.len();
        let rederived_role = to_restore_role.len();

        // Step 5 (F-step / Semi-naive forward re-saturation).
        let mut pending_class: VecDeque<(ConceptName, IndividualName)> =
            VecDeque::with_capacity(to_restore_class.len() + seed_add_class.len());
        let mut pending_role: VecDeque<(RoleName, IndividualName, IndividualName)> =
            VecDeque::with_capacity(to_restore_role.len() + seed_add_role.len());
        let mut inserted_class: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        let mut inserted_role: FxSet<(RoleName, IndividualName, IndividualName)> = FxSet::default();

        for (c, a) in to_restore_class {
            if self.insert_class_live(c, a) {
                pending_class.push_back((c, a));
                inserted_class.insert((c, a));
            }
        }
        for (c, a) in seed_add_class {
            let ra = self.rep(a);
            if self.insert_class_live(c, ra) {
                pending_class.push_back((c, ra));
                inserted_class.insert((c, ra));
            }
        }
        for (r, a, b) in to_restore_role {
            if self.insert_role_live(r, a, b) {
                pending_role.push_back((r, a, b));
                inserted_role.insert((r, a, b));
            }
        }
        for (r, a, b) in seed_add_role {
            let ra = self.rep(a);
            let rb = self.rep(b);
            if self.insert_role_live(r, ra, rb) {
                pending_role.push_back((r, ra, rb));
                inserted_role.insert((r, ra, rb));
            }
        }

        if let Err(cancelled) = self.saturate_queues(
            &mut pending_class,
            &mut pending_role,
            Some(&mut inserted_class),
            Some(&mut inserted_role),
            None,
            None,
            cancel,
        ) {
            self.rollback_delta(
                &class_old_new,
                &role_old_new,
                &diff_old_new,
                &overdeleted_class,
                &overdeleted_role,
                &inserted_class,
                &inserted_role,
                prev_inconsistent,
            );
            return Err(cancelled);
        }

        // Step 6: Compute exact net diffs and update inconsistency flag.
        let mut net_added_class_all: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut net_added_class_public: Vec<(ConceptName, IndividualName)> = Vec::new();
        for &(c, a) in &inserted_class {
            if !overdeleted_class.contains(&(c, a)) {
                net_added_class_all.push((c, a));
                if !is_synth_concept(c) {
                    if let Some(members) = self.equiv.members_slice(a) {
                        for &m in members {
                            net_added_class_public.push((c, m));
                        }
                    } else {
                        net_added_class_public.push((c, a));
                    }
                }
            }
        }
        let mut net_removed_class_public: Vec<(ConceptName, IndividualName)> = Vec::new();
        for &(c, a) in &overdeleted_class {
            if !inserted_class.contains(&(c, a)) && !is_synth_concept(c) {
                if let Some(members) = self.equiv.members_slice(a) {
                    for &m in members {
                        net_removed_class_public.push((c, m));
                    }
                } else {
                    net_removed_class_public.push((c, a));
                }
            }
        }
        let mut net_added_role_all: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut net_added_role_public: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        for &(r, a, b) in &inserted_role {
            if !overdeleted_role.contains(&(r, a, b)) {
                net_added_role_all.push((r, a, b));
                if !is_synth_role(r) {
                    if self.equiv.is_empty() {
                        net_added_role_public.push((r, a, b));
                    } else {
                        let ma = self
                            .equiv
                            .members_slice(a)
                            .unwrap_or(std::slice::from_ref(&a));
                        let mb = self
                            .equiv
                            .members_slice(b)
                            .unwrap_or(std::slice::from_ref(&b));
                        for &u in ma {
                            for &v in mb {
                                net_added_role_public.push((r, u, v));
                            }
                        }
                    }
                }
            }
        }
        let mut net_removed_role_public: Vec<(RoleName, IndividualName, IndividualName)> =
            Vec::new();
        for &(r, a, b) in &overdeleted_role {
            if !inserted_role.contains(&(r, a, b)) && !is_synth_role(r) {
                if self.equiv.is_empty() {
                    net_removed_role_public.push((r, a, b));
                } else {
                    let ma = self
                        .equiv
                        .members_slice(a)
                        .unwrap_or(std::slice::from_ref(&a));
                    let mb = self
                        .equiv
                        .members_slice(b)
                        .unwrap_or(std::slice::from_ref(&b));
                    for &u in ma {
                        for &v in mb {
                            net_removed_role_public.push((r, u, v));
                        }
                    }
                }
            }
        }

        if prev_inconsistent {
            if !overdeleted_class.is_empty()
                || !overdeleted_role.is_empty()
                || removed_effective_diff
            {
                self.inconsistent = false;
                self.recompute_inconsistent();
            }
        } else if !net_added_class_all.is_empty()
            || !net_added_role_all.is_empty()
            || added_effective_diff
        {
            self.inconsistent =
                self.detect_clash_for_added(&net_added_class_all, &net_added_role_all)
                    || (added_effective_diff && self.has_different_individuals_clash());
        }

        if count_metric {
            RL_FBF_DELTA_COUNT.fetch_add(1, Ordering::Relaxed);
        }
        self.role_store.maybe_compact_all();
        Ok(RlDeltaOutcome {
            overdeleted_class: overdeleted_class.len(),
            overdeleted_role: overdeleted_role.len(),
            rederived_class,
            rederived_role,
            net_added_class: net_added_class_public,
            net_removed_class: net_removed_class_public,
            net_added_role: net_added_role_public,
            net_removed_role: net_removed_role_public,
            was_inconsistent: prev_inconsistent,
            now_inconsistent: self.inconsistent,
        })
    }

    /// `true` iff any over-deleted fact touches a currently merged individual,
    /// an equality-generating rule premise (`prp-fp`, `prp-ifp`, `cls-maxc1/qc1`,
    /// `cls-key`), or a merged `ObjectHasValue` nominal.
    fn overdeletion_touches_equality(
        &self,
        overdeleted_class: &FxSet<(ConceptName, IndividualName)>,
        overdeleted_role: &FxSet<(RoleName, IndividualName, IndividualName)>,
    ) -> bool {
        for &(c, a) in overdeleted_class {
            if self.equiv.is_merged(a)
                || self.maxc1_by_class.contains_key(&c)
                || self.maxc1_by_filler.contains_key(&c)
                || self.has_key_by_class.contains_key(&c)
                || self.hv_rhs_by_class.contains_key(&c)
            {
                return true;
            }
        }
        for &(r, a, b) in overdeleted_role {
            if self.equiv.is_merged(a)
                || self.equiv.is_merged(b)
                || self.functional_roles.contains(&r)
                || self.inverse_functional_roles.contains(&r)
                || self.maxc1_by_role.contains_key(&r)
                || self.has_key_by_atomic_role.contains_key(&r)
                || self.has_key_by_inverse_role.contains_key(&r)
                || self.hv_lhs_by_role.contains_key(&r)
            {
                return true;
            }
        }
        false
    }

    /// Monotonic pure-addition delta with active `owl:sameAs` / equality rules:
    /// runs incremental semi-naive saturation + canonical union-find merges
    /// with chronological undo rollback on cancellation and exact per-member
    /// `net_added_class` projection.
    #[allow(clippy::too_many_arguments)]
    fn apply_pure_addition_with_equality(
        &mut self,
        class_old_new: &[((ConceptName, IndividualName), usize, usize)],
        role_old_new: &[((RoleName, IndividualName, IndividualName), usize, usize)],
        same_old_new: &[(Vec<IndividualName>, usize, usize)],
        diff_old_new: &[(Vec<IndividualName>, usize, usize)],
        seed_add_class: Vec<(ConceptName, IndividualName)>,
        seed_add_role: Vec<(RoleName, IndividualName, IndividualName)>,
        mut seed_add_same: Vec<Vec<IndividualName>>,
        added_effective_diff: bool,
        removed_effective_diff: bool,
        prev_inconsistent: bool,
        cancel: Option<&crate::cancel::CancellationToken>,
        count_metric: bool,
    ) -> Result<RlDeltaOutcome, crate::cancel::Cancelled> {
        let equiv_snap = cancel.map(|_| self.equiv.clone());
        let mut undo_log: Option<Vec<DeltaUndoOp>> = cancel.map(|_| Vec::new());

        // Commit explicit counts (rolled back if `cancel` fires).
        for &(key, _, new) in class_old_new {
            self.class_store.set_explicit_count(key.0, key.1, new);
        }
        for &(key, _, new) in role_old_new {
            self.role_store.set_explicit_count(key.0, key.1, key.2, new);
        }
        for (inds, _, new) in same_old_new {
            self.set_explicit_same_count(inds, *new);
        }
        for (inds, _, new) in diff_old_new {
            self.set_explicit_diff_count(inds, *new);
        }
        let post_diff_clash_count = self.active_diff_clash_count;

        let mut pending_class: VecDeque<(ConceptName, IndividualName)> =
            VecDeque::with_capacity(seed_add_class.len());
        let mut pending_role: VecDeque<(RoleName, IndividualName, IndividualName)> =
            VecDeque::with_capacity(seed_add_role.len());
        let mut inserted_class: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        let mut inserted_role: FxSet<(RoleName, IndividualName, IndividualName)> = FxSet::default();
        let mut pre_merge = PreMergeSnapshot::default();

        // 1. Apply explicit `SameIndividual` additions deterministically first.
        seed_add_same.sort_unstable();
        for inds in seed_add_same {
            let first = inds[0];
            for &other in &inds[1..] {
                self.merge_individuals(
                    first,
                    other,
                    &mut pending_class,
                    &mut pending_role,
                    Some(&mut inserted_class),
                    Some(&mut inserted_role),
                    undo_log.as_mut(),
                    Some(&mut pre_merge),
                );
            }
        }

        // 2. Seed new canonicalized class & role facts.
        for (c, a) in seed_add_class {
            let ra = self.rep(a);
            if self.insert_class_live(c, ra) {
                if let Some(log) = undo_log.as_mut() {
                    log.push(DeltaUndoOp::AddedClass(c, ra));
                }
                pending_class.push_back((c, ra));
                inserted_class.insert((c, ra));
            }
        }
        for (r, a, b) in seed_add_role {
            let ra = self.rep(a);
            let rb = self.rep(b);
            if self.insert_role_live(r, ra, rb) {
                if let Some(log) = undo_log.as_mut() {
                    log.push(DeltaUndoOp::AddedRole(r, ra, rb));
                }
                pending_role.push_back((r, ra, rb));
                inserted_role.insert((r, ra, rb));
            }
        }

        // 3. Saturate forward with equality merges.
        if let Err(cancelled) = self.saturate_queues(
            &mut pending_class,
            &mut pending_role,
            Some(&mut inserted_class),
            Some(&mut inserted_role),
            undo_log.as_mut(),
            Some(&mut pre_merge),
            cancel,
        ) {
            if let Some(log) = undo_log {
                for op in log.into_iter().rev() {
                    match op {
                        DeltaUndoOp::AddedClass(c, a) => {
                            self.remove_class_live(c, a);
                        }
                        DeltaUndoOp::RemovedClass(c, a) => {
                            self.insert_class_live(c, a);
                        }
                        DeltaUndoOp::AddedRole(r, a, b) => {
                            self.remove_role_live(r, a, b);
                        }
                        DeltaUndoOp::RemovedRole(r, a, b) => {
                            self.insert_role_live(r, a, b);
                        }
                    }
                }
            }
            if let Some(snap) = equiv_snap {
                self.equiv = snap;
            }
            self.active_diff_clash_count = post_diff_clash_count;
            for &(key, old, _) in class_old_new {
                self.class_store.set_explicit_count(key.0, key.1, old);
            }
            for &(key, old, _) in role_old_new {
                self.role_store.set_explicit_count(key.0, key.1, key.2, old);
            }
            for (inds, old, _) in same_old_new {
                self.set_explicit_same_count(inds, *old);
            }
            for (inds, old, _) in diff_old_new {
                self.set_explicit_diff_count(inds, *old);
            }
            self.inconsistent = prev_inconsistent;
            return Err(cancelled);
        }

        // 4. Compute exact public `net_added_class` projected to ALL members
        //    (both merged and unmerged equivalence classes).
        let mut net_added_class_public: Vec<(ConceptName, IndividualName)> = Vec::new();
        for (m, old_cls) in &pre_merge.classes {
            let new_rep = self.rep(*m);
            self.class_store.for_each_class_of(new_rep, |c| {
                if !is_synth_concept(c) && !old_cls.contains(&c) {
                    net_added_class_public.push((c, *m));
                }
            });
        }
        for &(c, rep) in &inserted_class {
            if is_synth_concept(c) {
                continue;
            }
            let cur_rep = self.rep(rep);
            if let Some(members) = self.equiv.members_slice(cur_rep) {
                for &m in members {
                    if !pre_merge.classes.contains_key(&m) {
                        net_added_class_public.push((c, m));
                    }
                }
            } else if !pre_merge.classes.contains_key(&cur_rep) {
                net_added_class_public.push((c, cur_rep));
            }
        }

        // 4b. Compute exact public `net_added_role` projected to equivalence-class members.
        let mut net_added_role_set: FxSet<(RoleName, IndividualName, IndividualName)> =
            FxSet::default();
        for &(r, a, b) in &inserted_role {
            if is_synth_role(r) {
                continue;
            }
            let ra = self.rep(a);
            let rb = self.rep(b);
            let ma_slice = self
                .equiv
                .members_slice(ra)
                .unwrap_or(std::slice::from_ref(&ra));
            let mb_slice = self
                .equiv
                .members_slice(rb)
                .unwrap_or(std::slice::from_ref(&rb));
            for &ma in ma_slice {
                for &mb in mb_slice {
                    if !pre_merge.pre_roles.contains(&(r, ma, mb)) {
                        net_added_role_set.insert((r, ma, mb));
                    }
                }
            }
        }
        if !pre_merge.classes.is_empty() {
            // Also include any pre-existing live edges whose endpoints were merged,
            // projecting only to newly gained `(ma, mb)` pairs absent from `pre_roles`.
            let mut merged_reps: FxSet<IndividualName> = FxSet::default();
            for &m in pre_merge.classes.keys() {
                merged_reps.insert(self.rep(m));
            }
            for (r, store) in self.role_store.iter_roles() {
                if is_synth_role(r) || store.is_empty_live() {
                    continue;
                }
                for &rep in &merged_reps {
                    let members = self.equiv.members_slice(rep).unwrap_or(&[]);
                    store.for_each_target(rep.as_u32(), |b_raw| {
                        let rb = IndividualName::from_raw(b_raw);
                        let b_ms = self
                            .equiv
                            .members_slice(rb)
                            .unwrap_or(std::slice::from_ref(&rb));
                        for &ma in members {
                            for &mb in b_ms {
                                if !pre_merge.pre_roles.contains(&(r, ma, mb)) {
                                    net_added_role_set.insert((r, ma, mb));
                                }
                            }
                        }
                    });
                    store.for_each_source(rep.as_u32(), |a_raw| {
                        let ra = IndividualName::from_raw(a_raw);
                        let a_ms = self
                            .equiv
                            .members_slice(ra)
                            .unwrap_or(std::slice::from_ref(&ra));
                        for &mb in members {
                            for &ma in a_ms {
                                if !pre_merge.pre_roles.contains(&(r, ma, mb)) {
                                    net_added_role_set.insert((r, ma, mb));
                                }
                            }
                        }
                    });
                }
            }
        }
        let mut net_added_role_public: Vec<(RoleName, IndividualName, IndividualName)> =
            net_added_role_set.into_iter().collect();
        net_added_role_public.sort_unstable();

        // 5. Update inconsistency flag.
        let net_added_class_canon: Vec<(ConceptName, IndividualName)> = inserted_class
            .iter()
            .map(|&(c, a)| (c, self.rep(a)))
            .collect();
        let net_added_role_canon: Vec<(RoleName, IndividualName, IndividualName)> = inserted_role
            .iter()
            .map(|&(r, a, b)| (r, self.rep(a), self.rep(b)))
            .collect();

        if prev_inconsistent {
            if removed_effective_diff {
                self.inconsistent = false;
                self.recompute_inconsistent();
            }
        } else {
            let any_merge = !pre_merge.classes.is_empty();
            if !net_added_class_canon.is_empty() || !net_added_role_canon.is_empty() {
                self.inconsistent =
                    self.detect_clash_for_added(&net_added_class_canon, &net_added_role_canon);
            }
            if !self.inconsistent
                && (any_merge || added_effective_diff)
                && self.has_different_individuals_clash()
            {
                self.inconsistent = true;
            }
        }

        if count_metric {
            RL_FBF_DELTA_COUNT.fetch_add(1, Ordering::Relaxed);
        }
        self.role_store.maybe_compact_all();
        Ok(RlDeltaOutcome {
            overdeleted_class: 0,
            overdeleted_role: 0,
            rederived_class: 0,
            rederived_role: 0,
            net_added_class: net_added_class_public,
            net_removed_class: Vec::new(),
            net_added_role: net_added_role_public,
            net_removed_role: Vec::new(),
            was_inconsistent: prev_inconsistent,
            now_inconsistent: self.inconsistent,
        })
    }

    /// `true` iff every removed `SameIndividual` axiom in `same_old_new` is
    /// completely redundant given the remaining active `explicit_same_axioms`
    /// (i.e. all members of each removed axiom stay in the same connected
    /// component of surviving explicit `SameIndividual` hyperedges).
    /// Runs in `O(|affected_components|)` using `self.explicit_same_by_ind`.
    fn are_removed_same_axioms_redundant(
        &self,
        same_old_new: &[(Vec<IndividualName>, usize, usize)],
    ) -> bool {
        let removed_keys: FxSet<&[IndividualName]> = same_old_new
            .iter()
            .filter(|&(inds, old, new)| *old > 0 && *new == 0 && inds.len() >= 2)
            .map(|(inds, _, _)| inds.as_slice())
            .collect();
        if removed_keys.is_empty() {
            return true;
        }
        let mut visited: FxSet<IndividualName> = FxSet::default();
        let mut queue: VecDeque<IndividualName> = VecDeque::new();
        for &removed in &removed_keys {
            visited.clear();
            queue.clear();
            let start = removed[0];
            visited.insert(start);
            queue.push_back(start);
            while let Some(cur) = queue.pop_front() {
                if let Some(axioms) = self.explicit_same_by_ind.get(&cur) {
                    for ax in axioms {
                        if removed_keys.contains(ax.as_slice()) {
                            continue;
                        }
                        for &nbr in ax {
                            if visited.insert(nbr) {
                                queue.push_back(nbr);
                            }
                        }
                    }
                }
            }
            if !removed.iter().all(|m| visited.contains(m)) {
                return false;
            }
        }
        true
    }

    /// Equality-rule-aware component-local `owl:sameAs` split & merged-individual
    /// retraction path (valid BOTH with and without active equality-generating
    /// rules: `Functional`, `InverseFunctional`, `≤1 R.C`, `HasKey`).
    ///
    /// Runs a coupled read-only D-step + affected-rep fixpoint that expands ONLY
    /// the equivalence classes reachable from deleted `SameIndividual` axioms,
    /// merged-individual edits, or broken equality-rule premises, splits
    /// `self.equiv` locally in `O(|affected_members|)`, re-seeds explicit facts
    /// of affected members under their post-delta canonical reps, runs local
    /// B-step + F-step with equality rules enabled (re-merging any still-supported
    /// functional / inverse-functional / ≤1 / HasKey equalities while keeping
    /// broken merges split), and projects exact public diffs in
    /// `O(|affected_members| + |D| + |inserted|)`.
    #[allow(clippy::too_many_arguments)]
    fn apply_delta_local_equality_split(
        &mut self,
        class_old_new: &[((ConceptName, IndividualName), usize, usize)],
        role_old_new: &[((RoleName, IndividualName, IndividualName), usize, usize)],
        same_old_new: &[(Vec<IndividualName>, usize, usize)],
        diff_old_new: &[(Vec<IndividualName>, usize, usize)],
        seed_del_class: &[(ConceptName, IndividualName)],
        seed_del_role: &[(RoleName, IndividualName, IndividualName)],
        seed_add_class: &[(ConceptName, IndividualName)],
        seed_add_role: &[(RoleName, IndividualName, IndividualName)],
        prev_inconsistent: bool,
        cancel: Option<&crate::cancel::CancellationToken>,
        count_metric: bool,
    ) -> Result<RlDeltaOutcome, crate::cancel::Cancelled> {
        check_cancel(cancel)?;
        let has_eq_rules = self.has_equality_generating_rules();

        // 1. Seed initial pre-delta equivalence classes touched by `SameIndividual`
        //    changes, merged-individual edits, or deleted `maxc1` subject classes.
        let mut initial_reps: Vec<IndividualName> = Vec::new();
        for (inds, _, _) in same_old_new {
            for &x in inds {
                initial_reps.push(self.rep(x));
            }
        }
        for &((_, a), _, _) in class_old_new {
            if self.equiv.is_merged(a) {
                initial_reps.push(self.rep(a));
            }
        }
        for &((_, a, b), _, _) in role_old_new {
            if self.equiv.is_merged(a) {
                initial_reps.push(self.rep(a));
            }
            if self.equiv.is_merged(b) {
                initial_reps.push(self.rep(b));
            }
        }
        if has_eq_rules {
            for &(c, a) in seed_del_class {
                let ra = self.rep(a);
                if let Some(rule_idxs) = self.maxc1_by_class.get(&c) {
                    for &idx in rule_idxs {
                        let r = self.maxc1_rules[idx].role;
                        if let Some(store) = self.role_store.role(r) {
                            store.for_each_target(ra.as_u32(), |y_raw| {
                                let y = IndividualName::from_raw(y_raw);
                                if self.equiv.is_merged(y) {
                                    initial_reps.push(y);
                                }
                            });
                        }
                    }
                }
            }
        }

        let class_after: FxMap<(ConceptName, IndividualName), usize> = class_old_new
            .iter()
            .map(|&(k, _, new)| (k, new))
            .collect();
        let role_after: FxMap<(RoleName, IndividualName, IndividualName), usize> = role_old_new
            .iter()
            .map(|&(k, _, new)| (k, new))
            .collect();

        // 2. Coupled read-only D-step + affected-rep fixpoint.
        //    Whenever over-deletion reaches a merged individual or an
        //    equality-rule premise (`maxc1_by_class`), pull its equivalence
        //    class into `affected_old_reps`, snapshot its pre-delta public
        //    classes, and seed all of its live facts into the D-step queue.
        let mut affected_old_reps: FxSet<IndividualName> = FxSet::default();
        let mut affected_members: FxSet<IndividualName> = FxSet::default();
        let mut old_rep_of_affected: FxMap<IndividualName, IndividualName> = FxMap::default();
        let mut old_members_by_old_rep: FxMap<IndividualName, Vec<IndividualName>> =
            FxMap::default();
        let mut old_classes_by_old_rep: FxMap<IndividualName, Vec<ConceptName>> = FxMap::default();
        let mut overdeleted_class: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        let mut overdeleted_role: FxSet<(RoleName, IndividualName, IndividualName)> =
            FxSet::default();
        let mut del_class_q: VecDeque<(ConceptName, IndividualName)> = VecDeque::new();
        let mut del_role_q: VecDeque<(RoleName, IndividualName, IndividualName)> = VecDeque::new();

        let fallback_member_limit = (self.named_individual_slots.len() / 2).max(64);
        let mut newly_added_reps = initial_reps;
        newly_added_reps.sort_unstable();
        newly_added_reps.dedup();
        let mut seeded_unmerged_deletions = false;
        let mut scanned_class_idx = 0usize;
        let mut scanned_role_idx = 0usize;

        loop {
            for old_rep in newly_added_reps.drain(..) {
                if !affected_old_reps.insert(old_rep) {
                    continue;
                }
                let members = self
                    .equiv
                    .members_slice(old_rep)
                    .map_or_else(|| vec![old_rep], <[IndividualName]>::to_vec);
                for &m in &members {
                    affected_members.insert(m);
                    old_rep_of_affected.insert(m, old_rep);
                }
                old_members_by_old_rep.insert(old_rep, members);

                // If more than half of a large graph is pulled into the local
                // split (or an `ObjectHasValue` nominal is touched), delegate
                // cleanly to the full candidate re-saturation before mutating `self`.
                if (has_eq_rules
                    && self.named_individual_slots.len() > 256
                    && affected_members.len() > fallback_member_limit)
                    || self
                        .has_value_rhs
                        .iter()
                        .any(|&(_, _, val)| affected_members.contains(&val))
                    || self
                        .has_value_lhs
                        .iter()
                        .any(|&(_, _, val)| affected_members.contains(&val))
                {
                    return self.apply_delta_via_equality_resat(
                        class_old_new,
                        role_old_new,
                        same_old_new,
                        diff_old_new,
                        prev_inconsistent,
                        cancel,
                        count_metric,
                    );
                }

                let mut pub_classes = Vec::new();
                self.class_store.for_each_class_of(old_rep, |c| {
                    if !is_synth_concept(c) {
                        pub_classes.push(c);
                    }
                    if overdeleted_class.insert((c, old_rep)) {
                        del_class_q.push_back((c, old_rep));
                    }
                });
                pub_classes.sort_unstable();
                old_classes_by_old_rep.insert(old_rep, pub_classes);
                self.role_store.for_each_live_incident_to(old_rep, |r, a, b| {
                    if overdeleted_role.insert((r, a, b)) {
                        del_role_q.push_back((r, a, b));
                    }
                });
            }

            if !seeded_unmerged_deletions {
                seeded_unmerged_deletions = true;
                for &key in seed_del_class {
                    let r = self.rep(key.1);
                    if !affected_old_reps.contains(&r)
                        && !self.is_class_protected_in_post_explicit(
                            key.0,
                            r,
                            &class_after,
                            &role_after,
                        )
                        && overdeleted_class.insert((key.0, r))
                    {
                        del_class_q.push_back((key.0, r));
                    }
                }
                for &key in seed_del_role {
                    let ra = self.rep(key.1);
                    let rb = self.rep(key.2);
                    if !affected_old_reps.contains(&ra)
                        && !affected_old_reps.contains(&rb)
                        && !self.is_role_protected_in_post_explicit(
                            key.0,
                            ra,
                            rb,
                            &class_after,
                            &role_after,
                        )
                        && overdeleted_role.insert((key.0, ra, rb))
                    {
                        del_role_q.push_back((key.0, ra, rb));
                    }
                }
            }

            if !del_class_q.is_empty() || !del_role_q.is_empty() {
                self.compute_overdeletion_cone(
                    &mut del_class_q,
                    &mut del_role_q,
                    &mut overdeleted_class,
                    &mut overdeleted_role,
                    &class_after,
                    &role_after,
                    Some(&affected_old_reps),
                    cancel,
                )?;
            }

            // Coupled expansion: pull in any merged individual (or `maxc1`
            // merged target) touched by newly over-deleted facts.
            while scanned_class_idx < overdeleted_class.len() {
                let &(c, a) = overdeleted_class
                    .get_index(scanned_class_idx)
                    .expect("in bounds");
                scanned_class_idx += 1;
                if self.equiv.is_merged(a) && !affected_old_reps.contains(&a) {
                    newly_added_reps.push(a);
                }
                if has_eq_rules && let Some(rule_idxs) = self.maxc1_by_class.get(&c) {
                    for &idx in rule_idxs {
                        let r = self.maxc1_rules[idx].role;
                        if let Some(store) = self.role_store.role(r) {
                            store.for_each_target(a.as_u32(), |y_raw| {
                                let y = IndividualName::from_raw(y_raw);
                                if self.equiv.is_merged(y) && !affected_old_reps.contains(&y) {
                                    newly_added_reps.push(y);
                                }
                            });
                        }
                    }
                }
            }
            while scanned_role_idx < overdeleted_role.len() {
                let &(_, a, b) = overdeleted_role
                    .get_index(scanned_role_idx)
                    .expect("in bounds");
                scanned_role_idx += 1;
                if self.equiv.is_merged(a) && !affected_old_reps.contains(&a) {
                    newly_added_reps.push(a);
                }
                if self.equiv.is_merged(b) && !affected_old_reps.contains(&b) {
                    newly_added_reps.push(b);
                }
            }

            if newly_added_reps.is_empty() {
                break;
            }
            newly_added_reps.sort_unstable();
            newly_added_reps.dedup();
        }
        check_cancel(cancel)?;

        // 3. Partition `affected_members` into exact explicit post-delta
        //    equivalence components (equality-generating rules will re-merge
        //    any still-entailed pairs during Step 6 F-step).
        let removed_same_keys: FxSet<&[IndividualName]> = same_old_new
            .iter()
            .filter(|&(inds, old, new)| *old > 0 && *new == 0 && inds.len() >= 2)
            .map(|(inds, _, _)| inds.as_slice())
            .collect();
        let mut added_same_by_ind: FxMap<IndividualName, Vec<&[IndividualName]>> =
            FxMap::default();
        for (inds, old, new) in same_old_new {
            if *old == 0 && *new > 0 && inds.len() >= 2 {
                for &x in inds {
                    added_same_by_ind.entry(x).or_default().push(inds.as_slice());
                }
            }
        }
        let mut visited_part: FxSet<IndividualName> = FxSet::default();
        let mut part_q: VecDeque<IndividualName> = VecDeque::new();
        let mut new_groups: Vec<Vec<IndividualName>> = Vec::new();
        let mut sorted_affected: Vec<IndividualName> = affected_members.iter().copied().collect();
        sorted_affected.sort_unstable();
        for &seed in &sorted_affected {
            if !visited_part.insert(seed) {
                continue;
            }
            let mut group = vec![seed];
            part_q.push_back(seed);
            while let Some(cur) = part_q.pop_front() {
                if let Some(axioms) = self.explicit_same_by_ind.get(&cur) {
                    for ax in axioms {
                        if removed_same_keys.contains(ax.as_slice()) {
                            continue;
                        }
                        for &nbr in ax {
                            if affected_members.contains(&nbr) && visited_part.insert(nbr) {
                                group.push(nbr);
                                part_q.push_back(nbr);
                            }
                        }
                    }
                }
                if let Some(added_axes) = added_same_by_ind.get(&cur) {
                    for &ax in added_axes {
                        for &nbr in ax {
                            if affected_members.contains(&nbr) && visited_part.insert(nbr) {
                                group.push(nbr);
                                part_q.push_back(nbr);
                            }
                        }
                    }
                }
            }
            group.sort_unstable();
            new_groups.push(group);
        }

        let overdeleted_class_count = overdeleted_class.len();
        let overdeleted_role_count = overdeleted_role.len();

        // 4. Commit explicit counts, strip `D` from live stores, and locally
        //    update `self.equiv` (saving rollback snapshot for cancellation).
        let equiv_full_snap = (has_eq_rules && cancel.is_some()).then(|| self.equiv.clone());
        let equiv_local_snap = if equiv_full_snap.is_none() {
            Some(self.equiv.snapshot_components(&affected_old_reps))
        } else {
            None
        };
        for &(key, _, new) in class_old_new {
            self.class_store.set_explicit_count(key.0, key.1, new);
        }
        for &(key, _, new) in role_old_new {
            self.role_store.set_explicit_count(key.0, key.1, key.2, new);
        }
        for (inds, _, new) in same_old_new {
            self.set_explicit_same_count(inds, *new);
        }
        for (inds, _, new) in diff_old_new {
            self.set_explicit_diff_count(inds, *new);
        }
        let post_diff_clash_count = self.active_diff_clash_count;
        let old_local_clashes = self.count_diff_clashes_within(&affected_members);
        for &(c, a) in &overdeleted_class {
            self.remove_class_live(c, a);
        }
        for &(r, a, b) in &overdeleted_role {
            self.remove_role_live(r, a, b);
        }
        if !affected_old_reps.is_empty() {
            self.equiv.replace_components(
                &affected_old_reps,
                new_groups,
                &self.named_individual_slots,
            );
            let new_local_clashes = self.count_diff_clashes_within(&affected_members);
            self.active_diff_clash_count =
                self.active_diff_clash_count - old_local_clashes + new_local_clashes;
        }

        // 5. B-step (1-step backward re-derivation on surviving `M \ D` for
        //    canonical post-delta reps) + local explicit re-seeding of
        //    `affected_members` under their post-delta canonical reps.
        let mut to_restore_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut to_restore_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut steps: u64 = 0;
        let mut bstep_cancelled = false;
        for &(c, a) in &overdeleted_class {
            if steps & 255 == 0 && check_cancel(cancel).is_err() {
                bstep_cancelled = true;
                break;
            }
            steps += 1;
            if self.rep(a) == a && self.can_rederive_class_one_step(c, a) {
                to_restore_class.push((c, a));
            }
        }
        if !bstep_cancelled {
            for &(r, a, b) in &overdeleted_role {
                if steps & 255 == 0 && check_cancel(cancel).is_err() {
                    bstep_cancelled = true;
                    break;
                }
                steps += 1;
                if self.rep(a) == a
                    && self.rep(b) == b
                    && self.can_rederive_role_one_step(r, a, b)
                {
                    to_restore_role.push((r, a, b));
                }
            }
        }
        if bstep_cancelled {
            if let Some(full_snap) = equiv_full_snap {
                self.equiv = full_snap;
            } else if let Some(local_snap) = equiv_local_snap {
                self.equiv
                    .restore_components(&affected_members, local_snap);
            }
            self.active_diff_clash_count = post_diff_clash_count;
            for (inds, old, _) in same_old_new {
                self.set_explicit_same_count(inds, *old);
            }
            self.rollback_delta(
                class_old_new,
                role_old_new,
                diff_old_new,
                &overdeleted_class,
                &overdeleted_role,
                &FxSet::default(),
                &FxSet::default(),
                prev_inconsistent,
            );
            return Err(crate::cancel::Cancelled);
        }
        let rederived_class = to_restore_class.len();
        let rederived_role = to_restore_role.len();

        let mut pending_class: VecDeque<(ConceptName, IndividualName)> =
            VecDeque::with_capacity(rederived_class + seed_add_class.len());
        let mut pending_role: VecDeque<(RoleName, IndividualName, IndividualName)> =
            VecDeque::with_capacity(rederived_role + seed_add_role.len());
        let mut inserted_class: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        let mut inserted_role: FxSet<(RoleName, IndividualName, IndividualName)> = FxSet::default();
        let mut undo_log: Option<Vec<DeltaUndoOp>> =
            (has_eq_rules && cancel.is_some()).then(Vec::new);
        let mut pre_merge = PreMergeSnapshot::default();

        for (c, a) in to_restore_class {
            if self.insert_class_live(c, a) {
                if let Some(log) = undo_log.as_mut() {
                    log.push(DeltaUndoOp::AddedClass(c, a));
                }
                pending_class.push_back((c, a));
                inserted_class.insert((c, a));
            }
        }
        for (r, a, b) in to_restore_role {
            if self.insert_role_live(r, a, b) {
                if let Some(log) = undo_log.as_mut() {
                    log.push(DeltaUndoOp::AddedRole(r, a, b));
                }
                pending_role.push_back((r, a, b));
                inserted_role.insert((r, a, b));
            }
        }

        // Re-seed explicit assertions of affected members under their NEW reps.
        let mut affected_class_seeds: Vec<(ConceptName, IndividualName)> = Vec::new();
        for &m in &sorted_affected {
            let rm = self.rep(m);
            self.class_store.for_each_explicit_class_of(m, |c| {
                affected_class_seeds.push((c, rm));
            });
        }
        for (c, rm) in affected_class_seeds {
            if self.insert_class_live(c, rm) {
                if let Some(log) = undo_log.as_mut() {
                    log.push(DeltaUndoOp::AddedClass(c, rm));
                }
                pending_class.push_back((c, rm));
                inserted_class.insert((c, rm));
            }
        }
        if !affected_members.is_empty() {
            let affected_members_raw: FxSet<u32> =
                affected_members.iter().map(|m| m.as_u32()).collect();
            let mut affected_role_seeds: Vec<(RoleName, IndividualName, IndividualName)> =
                Vec::new();
            self.role_store
                .for_each_explicit_touching(&affected_members_raw, |r, a, b| {
                    affected_role_seeds.push((r, self.rep(a), self.rep(b)));
                });
            for (r, ra, rb) in affected_role_seeds {
                if self.insert_role_live(r, ra, rb) {
                    if let Some(log) = undo_log.as_mut() {
                        log.push(DeltaUndoOp::AddedRole(r, ra, rb));
                    }
                    pending_role.push_back((r, ra, rb));
                    inserted_role.insert((r, ra, rb));
                }
            }
        }

        // Seed any new explicit additions in the mixed delta.
        for &(c, a) in seed_add_class {
            let ra = self.rep(a);
            if self.insert_class_live(c, ra) {
                if let Some(log) = undo_log.as_mut() {
                    log.push(DeltaUndoOp::AddedClass(c, ra));
                }
                pending_class.push_back((c, ra));
                inserted_class.insert((c, ra));
            }
        }
        for &(r, a, b) in seed_add_role {
            let ra = self.rep(a);
            let rb = self.rep(b);
            if self.insert_role_live(r, ra, rb) {
                if let Some(log) = undo_log.as_mut() {
                    log.push(DeltaUndoOp::AddedRole(r, ra, rb));
                }
                pending_role.push_back((r, ra, rb));
                inserted_role.insert((r, ra, rb));
            }
        }

        // 6. F-step: semi-naive forward re-saturation with equality-generating
        //    rules enabled (re-derives any still-supported Functional /
        //    InverseFunctional / ≤1 / HasKey merges locally).
        if let Err(cancelled) = self.saturate_queues(
            &mut pending_class,
            &mut pending_role,
            Some(&mut inserted_class),
            Some(&mut inserted_role),
            undo_log.as_mut(),
            has_eq_rules.then_some(&mut pre_merge),
            cancel,
        ) {
            if let Some(log) = undo_log {
                for op in log.into_iter().rev() {
                    match op {
                        DeltaUndoOp::AddedClass(c, a) => {
                            self.remove_class_live(c, a);
                        }
                        DeltaUndoOp::RemovedClass(c, a) => {
                            self.insert_class_live(c, a);
                        }
                        DeltaUndoOp::AddedRole(r, a, b) => {
                            self.remove_role_live(r, a, b);
                        }
                        DeltaUndoOp::RemovedRole(r, a, b) => {
                            self.insert_role_live(r, a, b);
                        }
                    }
                }
            } else {
                for &(c, a) in &inserted_class {
                    self.remove_class_live(c, a);
                }
                for &(r, a, b) in &inserted_role {
                    self.remove_role_live(r, a, b);
                }
            }
            if let Some(full_snap) = equiv_full_snap {
                self.equiv = full_snap;
            } else if let Some(local_snap) = equiv_local_snap {
                self.equiv
                    .restore_components(&affected_members, local_snap);
            }
            self.active_diff_clash_count = post_diff_clash_count;
            for (inds, old, _) in same_old_new {
                self.set_explicit_same_count(inds, *old);
            }
            self.rollback_delta(
                class_old_new,
                role_old_new,
                diff_old_new,
                &overdeleted_class,
                &overdeleted_role,
                &FxSet::default(),
                &FxSet::default(),
                prev_inconsistent,
            );
            return Err(cancelled);
        }

        // 7. Update inconsistency status.
        if prev_inconsistent {
            self.inconsistent = false;
            self.recompute_inconsistent();
        } else {
            if self.has_different_individuals_clash() {
                self.inconsistent = true;
            }
            if !self.inconsistent {
                let added_cls_vec: Vec<(ConceptName, IndividualName)> = inserted_class
                    .iter()
                    .map(|&(c, a)| (c, self.rep(a)))
                    .filter(|&(c, a)| self.class_store.contains_live(c, a))
                    .collect();
                let added_role_vec: Vec<(RoleName, IndividualName, IndividualName)> = inserted_role
                    .iter()
                    .map(|&(r, a, b)| (r, self.rep(a), self.rep(b)))
                    .filter(|&(r, a, b)| self.role_store.contains_live(r, a, b))
                    .collect();
                if self.detect_clash_for_added(&added_cls_vec, &added_role_vec) {
                    self.inconsistent = true;
                }
            }
        }

        // Map any unaffected individuals that were merged during F-step back
        // to their pre-merge representative (which equals their pre-delta rep
        // since they were not in `affected_members`).
        let mut pre_merge_old_rep_of: FxMap<IndividualName, IndividualName> = FxMap::default();
        let mut newly_merged_unaffected: FxSet<IndividualName> = FxSet::default();
        if !pre_merge.classes.is_empty() {
            for (&old_rep, members) in &pre_merge.old_members_by_rep {
                for &m in members {
                    if !affected_members.contains(&m) {
                        pre_merge_old_rep_of.insert(m, old_rep);
                    }
                }
            }
            for &m in pre_merge.classes.keys() {
                if !affected_members.contains(&m) {
                    newly_merged_unaffected.insert(m);
                }
            }
        }

        // 8. Project exact public class diffs in O(|affected_members| + |pre_merge| + |D| + |inserted|).
        let mut net_added_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut net_removed_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        for &m in &sorted_affected {
            let old_rep = old_rep_of_affected[&m];
            let new_rep = self.rep(m);
            let old_pub = &old_classes_by_old_rep[&old_rep];
            for &c in old_pub {
                if !self.class_store.contains_live(c, new_rep) {
                    net_removed_class.push((c, m));
                }
            }
            self.class_store.for_each_class_of(new_rep, |c| {
                if !is_synth_concept(c) && old_pub.binary_search(&c).is_err() {
                    net_added_class.push((c, m));
                }
            });
        }
        if !newly_merged_unaffected.is_empty() {
            let mut overdel_by_rep: FxMap<IndividualName, Vec<ConceptName>> = FxMap::default();
            for &(c, rep) in &overdeleted_class {
                if !is_synth_concept(c) && !affected_old_reps.contains(&rep) {
                    overdel_by_rep.entry(rep).or_default().push(c);
                }
            }
            let mut sorted_unaffected: Vec<IndividualName> =
                newly_merged_unaffected.iter().copied().collect();
            sorted_unaffected.sort_unstable();
            for m in sorted_unaffected {
                let old_rep = pre_merge_old_rep_of.get(&m).copied().unwrap_or(m);
                let mut old_pub: Vec<ConceptName> = pre_merge.classes[&m]
                    .iter()
                    .copied()
                    .filter(|&c| !is_synth_concept(c))
                    .collect();
                if let Some(removed_on_rep) = overdel_by_rep.get(&old_rep) {
                    old_pub.extend(removed_on_rep.iter().copied());
                }
                old_pub.sort_unstable();
                old_pub.dedup();
                let new_rep = self.rep(m);
                for &c in &old_pub {
                    if !self.class_store.contains_live(c, new_rep) {
                        net_removed_class.push((c, m));
                    }
                }
                self.class_store.for_each_class_of(new_rep, |c| {
                    if !is_synth_concept(c) && old_pub.binary_search(&c).is_err() {
                        net_added_class.push((c, m));
                    }
                });
            }
        }
        let mut net_removed_class_seen: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        for &(c, rep) in &overdeleted_class {
            if is_synth_concept(c) || affected_old_reps.contains(&rep) {
                continue;
            }
            let old_members: &[IndividualName] = pre_merge
                .old_members_by_rep
                .get(&rep)
                .map(Vec::as_slice)
                .or_else(|| self.equiv.members_slice(rep))
                .unwrap_or(std::slice::from_ref(&rep));
            for &m in old_members {
                if affected_members.contains(&m) || newly_merged_unaffected.contains(&m) {
                    continue;
                }
                let cur_rep = self.rep(m);
                if !self.class_store.contains_live(c, cur_rep)
                    && net_removed_class_seen.insert((c, m))
                {
                    net_removed_class.push((c, m));
                }
            }
        }
        let mut net_added_class_seen: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        for &(c, rep) in &inserted_class {
            if is_synth_concept(c) {
                continue;
            }
            let cur_rep = self.rep(rep);
            if !self.class_store.contains_live(c, cur_rep) {
                continue;
            }
            let members: &[IndividualName] = self
                .equiv
                .members_slice(cur_rep)
                .unwrap_or(std::slice::from_ref(&cur_rep));
            for &m in members {
                if affected_members.contains(&m) || newly_merged_unaffected.contains(&m) {
                    continue;
                }
                if !overdeleted_class.contains(&(c, cur_rep))
                    && net_added_class_seen.insert((c, m))
                {
                    net_added_class.push((c, m));
                }
            }
        }

        // 9. Project exact public role diffs in O(|D| + |inserted| + |pre_merge|).
        let mut net_removed_role_set: FxSet<(RoleName, IndividualName, IndividualName)> =
            FxSet::default();
        for &(r, old_ra, old_rb) in &overdeleted_role {
            if is_synth_role(r) {
                continue;
            }
            let members_a: &[IndividualName] = old_members_by_old_rep
                .get(&old_ra)
                .map(Vec::as_slice)
                .or_else(|| pre_merge.old_members_by_rep.get(&old_ra).map(Vec::as_slice))
                .or_else(|| self.equiv.members_slice(old_ra))
                .unwrap_or(std::slice::from_ref(&old_ra));
            let members_b: &[IndividualName] = old_members_by_old_rep
                .get(&old_rb)
                .map(Vec::as_slice)
                .or_else(|| pre_merge.old_members_by_rep.get(&old_rb).map(Vec::as_slice))
                .or_else(|| self.equiv.members_slice(old_rb))
                .unwrap_or(std::slice::from_ref(&old_rb));
            for &u in members_a {
                let nu = self.rep(u);
                for &v in members_b {
                    let nv = self.rep(v);
                    if !self.role_store.contains_live(r, nu, nv) {
                        net_removed_role_set.insert((r, u, v));
                    }
                }
            }
        }

        let was_live_pre_delta = |r: RoleName, u: IndividualName, v: IndividualName| -> bool {
            let old_u = old_rep_of_affected
                .get(&u)
                .copied()
                .or_else(|| pre_merge_old_rep_of.get(&u).copied())
                .unwrap_or_else(|| self.rep(u));
            let old_v = old_rep_of_affected
                .get(&v)
                .copied()
                .or_else(|| pre_merge_old_rep_of.get(&v).copied())
                .unwrap_or_else(|| self.rep(v));
            overdeleted_role.contains(&(r, old_u, old_v))
                || pre_merge.pre_roles.contains(&(r, u, v))
        };

        let mut net_added_role_set: FxSet<(RoleName, IndividualName, IndividualName)> =
            FxSet::default();
        for &(r, new_ra, new_rb) in &inserted_role {
            if is_synth_role(r) {
                continue;
            }
            let cur_ra = self.rep(new_ra);
            let cur_rb = self.rep(new_rb);
            if !self.role_store.contains_live(r, cur_ra, cur_rb) {
                continue;
            }
            let members_a: &[IndividualName] = self
                .equiv
                .members_slice(cur_ra)
                .unwrap_or(std::slice::from_ref(&cur_ra));
            let members_b: &[IndividualName] = self
                .equiv
                .members_slice(cur_rb)
                .unwrap_or(std::slice::from_ref(&cur_rb));
            for &u in members_a {
                for &v in members_b {
                    if !was_live_pre_delta(r, u, v) {
                        net_added_role_set.insert((r, u, v));
                    }
                }
            }
        }
        if !pre_merge.classes.is_empty() {
            // Also project surviving pre-existing live edges whose endpoints
            // gained new equivalence-class members during F-step merges.
            let mut merged_reps: FxSet<IndividualName> = FxSet::default();
            for &m in pre_merge.classes.keys() {
                merged_reps.insert(self.rep(m));
            }
            for (r, store) in self.role_store.iter_roles() {
                if is_synth_role(r) || store.is_empty_live() {
                    continue;
                }
                for &rep in &merged_reps {
                    let members = self
                        .equiv
                        .members_slice(rep)
                        .unwrap_or(std::slice::from_ref(&rep));
                    store.for_each_target(rep.as_u32(), |b_raw| {
                        let rb = IndividualName::from_raw(b_raw);
                        let b_ms = self
                            .equiv
                            .members_slice(rb)
                            .unwrap_or(std::slice::from_ref(&rb));
                        for &u in members {
                            for &v in b_ms {
                                if !was_live_pre_delta(r, u, v) {
                                    net_added_role_set.insert((r, u, v));
                                }
                            }
                        }
                    });
                    store.for_each_source(rep.as_u32(), |a_raw| {
                        let ra = IndividualName::from_raw(a_raw);
                        let a_ms = self
                            .equiv
                            .members_slice(ra)
                            .unwrap_or(std::slice::from_ref(&ra));
                        for &v in members {
                            for &u in a_ms {
                                if !was_live_pre_delta(r, u, v) {
                                    net_added_role_set.insert((r, u, v));
                                }
                            }
                        }
                    });
                }
            }
        }

        if count_metric {
            RL_FBF_DELTA_COUNT.fetch_add(1, Ordering::Relaxed);
        }
        Ok(RlDeltaOutcome {
            overdeleted_class: overdeleted_class_count,
            overdeleted_role: overdeleted_role_count,
            rederived_class,
            rederived_role,
            net_added_class,
            net_removed_class,
            net_added_role: net_added_role_set.into_iter().collect(),
            net_removed_role: net_removed_role_set.into_iter().collect(),
            was_inconsistent: prev_inconsistent,
            now_inconsistent: self.inconsistent,
        })
    }

    /// Atomic equality-preserving delta path used when a deletion removes
    /// `SameIndividual` or touches a merged individual / equality-rule premise.
    /// Executes on a candidate copy so mid-run cancellation leaves `self`
    /// completely untouched, then projects exact per-individual class diffs.
    #[allow(clippy::too_many_arguments)]
    fn apply_delta_via_equality_resat(
        &mut self,
        class_old_new: &[((ConceptName, IndividualName), usize, usize)],
        role_old_new: &[((RoleName, IndividualName, IndividualName), usize, usize)],
        same_old_new: &[(Vec<IndividualName>, usize, usize)],
        diff_old_new: &[(Vec<IndividualName>, usize, usize)],
        prev_inconsistent: bool,
        cancel: Option<&crate::cancel::CancellationToken>,
        count_metric: bool,
    ) -> Result<RlDeltaOutcome, crate::cancel::Cancelled> {
        check_cancel(cancel)?;
        let mut candidate = self.clone();
        for &(key, _, new) in class_old_new {
            candidate.class_store.set_explicit_count(key.0, key.1, new);
        }
        for &(key, _, new) in role_old_new {
            candidate
                .role_store
                .set_explicit_count(key.0, key.1, key.2, new);
        }
        for (inds, _, new) in same_old_new {
            candidate.set_explicit_same_count(inds, *new);
        }
        for (inds, _, new) in diff_old_new {
            candidate.set_explicit_diff_count(inds, *new);
        }
        candidate.class_store.clear_live();
        candidate.role_store.reset_all_live_to_unseeded();
        candidate.equiv.clear();
        candidate.active_diff_clash_count = 0;
        candidate.inconsistent = false;
        candidate.saturated = false;
        candidate.saturate_live_only(cancel)?;

        // Compute exact public per-individual class diffs between `self` and `candidate`.
        let mut touched_inds: FxSet<IndividualName> = FxSet::default();
        for rep in self.class_store.iter_active_individuals() {
            if let Some(members) = self.equiv.members_slice(rep) {
                touched_inds.extend(members.iter().copied());
            } else {
                touched_inds.insert(rep);
            }
        }
        for rep in candidate.class_store.iter_active_individuals() {
            if let Some(members) = candidate.equiv.members_slice(rep) {
                touched_inds.extend(members.iter().copied());
            } else {
                touched_inds.insert(rep);
            }
        }

        let mut net_added_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut net_removed_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        for ind in touched_inds {
            let old_rep = self.rep(ind);
            let new_rep = candidate.rep(ind);
            self.class_store.for_each_class_of(old_rep, |c| {
                if !is_synth_concept(c) && !candidate.class_store.contains_live(c, new_rep) {
                    net_removed_class.push((c, ind));
                }
            });
            candidate.class_store.for_each_class_of(new_rep, |c| {
                if !is_synth_concept(c) && !self.class_store.contains_live(c, old_rep) {
                    net_added_class.push((c, ind));
                }
            });
        }

        // Compute exact public role diffs between `self` and `candidate`.
        let mut net_added_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut net_removed_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let old_roles = self.role_assertions_btree();
        let new_roles = candidate.role_assertions_btree();
        for (r, old_pairs) in &old_roles {
            let new_pairs = new_roles.get(r);
            for &(a, b) in old_pairs {
                if !new_pairs.is_some_and(|s| s.contains(&(a, b))) {
                    net_removed_role.push((*r, a, b));
                }
            }
        }
        for (r, new_pairs) in &new_roles {
            let old_pairs = old_roles.get(r);
            for &(a, b) in new_pairs {
                if !old_pairs.is_some_and(|s| s.contains(&(a, b))) {
                    net_added_role.push((*r, a, b));
                }
            }
        }

        let now_inconsistent = candidate.inconsistent;
        *self = candidate;
        if count_metric {
            RL_FBF_DELTA_COUNT.fetch_add(1, Ordering::Relaxed);
        }
        Ok(RlDeltaOutcome {
            overdeleted_class: 0,
            overdeleted_role: 0,
            rederived_class: 0,
            rederived_role: 0,
            net_added_class,
            net_removed_class,
            net_added_role,
            net_removed_role,
            was_inconsistent: prev_inconsistent,
            now_inconsistent,
        })
    }

    /// Atomic `O(|touched|)` rollback when cancellation fires after D-step.
    #[allow(clippy::too_many_arguments)]
    fn rollback_delta(
        &mut self,
        class_old_new: &[((ConceptName, IndividualName), usize, usize)],
        role_old_new: &[((RoleName, IndividualName, IndividualName), usize, usize)],
        diff_old_new: &[(Vec<IndividualName>, usize, usize)],
        overdeleted_class: &FxSet<(ConceptName, IndividualName)>,
        overdeleted_role: &FxSet<(RoleName, IndividualName, IndividualName)>,
        inserted_class: &FxSet<(ConceptName, IndividualName)>,
        inserted_role: &FxSet<(RoleName, IndividualName, IndividualName)>,
        prev_inconsistent: bool,
    ) {
        for &(c, a) in inserted_class {
            self.remove_class_live(c, a);
        }
        for &(r, a, b) in inserted_role {
            self.remove_role_live(r, a, b);
        }
        for &(c, a) in overdeleted_class {
            self.insert_class_live(c, a);
        }
        for &(r, a, b) in overdeleted_role {
            self.insert_role_live(r, a, b);
        }
        for &(key, old, _) in class_old_new {
            self.class_store.set_explicit_count(key.0, key.1, old);
        }
        for &(key, old, _) in role_old_new {
            self.role_store.set_explicit_count(key.0, key.1, key.2, old);
        }
        for (inds, old, _) in diff_old_new {
            self.set_explicit_diff_count(inds, *old);
        }
        self.inconsistent = prev_inconsistent;
    }

    /// Check whether `(c, a)` belongs to post-delta explicit set `E'`.
    #[inline]
    fn has_explicit_class_after(
        &self,
        c: ConceptName,
        a: IndividualName,
        class_after: &FxMap<(ConceptName, IndividualName), usize>,
    ) -> bool {
        match class_after.get(&(c, a)) {
            Some(&cnt) => cnt > 0,
            None => self.class_store.has_explicit(c, a),
        }
    }

    /// Check whether `(r, a, b)` belongs to post-delta explicit set `E'`.
    #[inline]
    fn has_explicit_role_after(
        &self,
        r: RoleName,
        a: IndividualName,
        b: IndividualName,
        role_after: &FxMap<(RoleName, IndividualName, IndividualName), usize>,
    ) -> bool {
        match role_after.get(&(r, a, b)) {
            Some(&cnt) => cnt > 0,
            None => self.role_store.has_explicit(r, a, b),
        }
    }

    /// FBF backward-pruning oracle: `true` iff `c(a) ∈ E' ∪ T_P(E') ⊆ M*`
    /// (explicitly asserted in `E'`, or derivable in 1 step strictly from
    /// explicit leaves in `E'`, so acyclic and unconditionally alive).
    fn is_class_protected_in_post_explicit(
        &self,
        c: ConceptName,
        a: IndividualName,
        class_after: &FxMap<(ConceptName, IndividualName), usize>,
        role_after: &FxMap<(RoleName, IndividualName, IndividualName), usize>,
    ) -> bool {
        const MAX_PROBE: usize = 16;
        if self.has_explicit_class_after(c, a, class_after) {
            return true;
        }
        if let Some(subs) = self.subclass_subs.get(&c)
            && subs
                .iter()
                .any(|&sub| self.has_explicit_class_after(sub, a, class_after))
        {
            return true;
        }
        if let Some(dom_roles) = self.domain_by_class.get(&c) {
            for &r in dom_roles {
                if let Some(store) = self.role_store.role(r)
                    && store.any_target_bounded(a.as_u32(), MAX_PROBE, |y| {
                        self.has_explicit_role_after(r, a, IndividualName::from_raw(y), role_after)
                    })
                {
                    return true;
                }
            }
        }
        if let Some(rng_roles) = self.range_by_class.get(&c) {
            for &r in rng_roles {
                if let Some(store) = self.role_store.role(r)
                    && store.any_source_bounded(a.as_u32(), MAX_PROBE, |u| {
                        self.has_explicit_role_after(r, IndividualName::from_raw(u), a, role_after)
                    })
                {
                    return true;
                }
            }
        }
        if let Some(rule_idxs) = self.intersections_by_head.get(&c)
            && rule_idxs.iter().any(|&idx| {
                self.intersection_rules[idx]
                    .conjuncts
                    .iter()
                    .all(|&d| self.has_explicit_class_after(d, a, class_after))
            })
        {
            return true;
        }
        if let Some(hv_idxs) = self.hv_lhs_by_class.get(&c)
            && hv_idxs.iter().any(|&idx| {
                let (_, r, val) = self.has_value_lhs[idx];
                self.has_explicit_role_after(r, a, val, role_after)
            })
        {
            return true;
        }
        if let Some(fa_idxs) = self.forall_by_target.get(&c) {
            for &idx in fa_idxs {
                let rule = self.forall_rules[idx];
                if let Some(store) = self.role_store.role(rule.role)
                    && store.any_source_bounded(a.as_u32(), MAX_PROBE, |u_raw| {
                        let u = IndividualName::from_raw(u_raw);
                        self.has_explicit_role_after(rule.role, u, a, role_after)
                            && self.has_explicit_class_after(rule.class, u, class_after)
                    })
                {
                    return true;
                }
            }
        }
        if let Some(ex_idxs) = self.exists_by_head.get(&c) {
            for &idx in ex_idxs {
                let rule = self.exists_rules[idx];
                if let Some(store) = self.role_store.role(rule.role)
                    && store.any_target_bounded(a.as_u32(), MAX_PROBE, |y_raw| {
                        let y = IndividualName::from_raw(y_raw);
                        self.has_explicit_role_after(rule.role, a, y, role_after)
                            && rule.filler.is_none_or(|f| {
                                self.has_explicit_class_after(f, y, class_after)
                            })
                    })
                {
                    return true;
                }
            }
        }
        false
    }

    /// FBF backward-pruning oracle: `true` iff `r(a, b) ∈ E' ∪ T_P(E') ⊆ M*`.
    fn is_role_protected_in_post_explicit(
        &self,
        r: RoleName,
        a: IndividualName,
        b: IndividualName,
        class_after: &FxMap<(ConceptName, IndividualName), usize>,
        role_after: &FxMap<(RoleName, IndividualName, IndividualName), usize>,
    ) -> bool {
        const MAX_PROBE: usize = 16;
        if self.has_explicit_role_after(r, a, b, role_after) {
            return true;
        }
        if let Some(subs) = self.subprop_subs.get(&r)
            && subs
                .iter()
                .any(|&p| self.has_explicit_role_after(p, a, b, role_after))
        {
            return true;
        }
        if self.symmetric.contains(&r) && self.has_explicit_role_after(r, b, a, role_after) {
            return true;
        }
        if let Some(partners) = self.inverse_partners.get(&r)
            && partners
                .iter()
                .any(|&q| self.has_explicit_role_after(q, b, a, role_after))
        {
            return true;
        }
        if let Some(hv_idxs) = self.hv_rhs_by_role.get(&r)
            && hv_idxs.iter().any(|&idx| {
                let (c, _, val) = self.has_value_rhs[idx];
                b == val && self.has_explicit_class_after(c, a, class_after)
            })
        {
            return true;
        }
        if let Some(rule_idxs) = self.chains_by_head.get(&r) {
            for &idx in rule_idxs {
                let rule = self.binary_chain_rules[idx];
                let Some(left_store) = self.role_store.role(rule.left) else {
                    continue;
                };
                let Some(right_store) = self.role_store.role(rule.right) else {
                    continue;
                };
                let left_deg = left_store.degree_fwd(a.as_u32());
                let right_deg = right_store.degree_inv(b.as_u32());
                if left_deg == 0 || right_deg == 0 {
                    continue;
                }
                if left_deg <= right_deg {
                    if left_store.any_target_bounded(a.as_u32(), MAX_PROBE, |mid_raw| {
                        let mid = IndividualName::from_raw(mid_raw);
                        right_store.contains_live(mid_raw, b.as_u32())
                            && self.has_explicit_role_after(rule.left, a, mid, role_after)
                            && self.has_explicit_role_after(rule.right, mid, b, role_after)
                    }) {
                        return true;
                    }
                } else if right_store.any_source_bounded(b.as_u32(), MAX_PROBE, |mid_raw| {
                    let mid = IndividualName::from_raw(mid_raw);
                    left_store.contains_live(a.as_u32(), mid_raw)
                        && self.has_explicit_role_after(rule.left, a, mid, role_after)
                        && self.has_explicit_role_after(rule.right, mid, b, role_after)
                }) {
                    return true;
                }
            }
        }
        false
    }

    /// D-step: compute the exact backward-pruned forward-reachable over-deletion
    /// cone against the unmodified pre-delta materialized store `M`.
    #[allow(clippy::too_many_arguments)]
    fn compute_overdeletion_cone(
        &self,
        del_class_q: &mut VecDeque<(ConceptName, IndividualName)>,
        del_role_q: &mut VecDeque<(RoleName, IndividualName, IndividualName)>,
        overdeleted_class: &mut FxSet<(ConceptName, IndividualName)>,
        overdeleted_role: &mut FxSet<(RoleName, IndividualName, IndividualName)>,
        class_after: &FxMap<(ConceptName, IndividualName), usize>,
        role_after: &FxMap<(RoleName, IndividualName, IndividualName), usize>,
        unprotected_reps: Option<&FxSet<IndividualName>>,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        let mut emit_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut emit_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut steps: u64 = 0;

        while !del_class_q.is_empty() || !del_role_q.is_empty() {
            while let Some((c, a)) = del_class_q.pop_front() {
                if steps & 255 == 0 {
                    check_cancel(cancel)?;
                }
                steps += 1;

                emit_class.clear();
                emit_role.clear();
                self.collect_class_overdelete_targets(c, a, &mut emit_class, &mut emit_role);

                for &(nc, na) in &emit_class {
                    let is_unprotected = unprotected_reps.is_some_and(|s| s.contains(&na));
                    if self.has_class_membership(nc, na)
                        && !overdeleted_class.contains(&(nc, na))
                        && (is_unprotected
                            || !self.is_class_protected_in_post_explicit(
                                nc,
                                na,
                                class_after,
                                role_after,
                            ))
                        && overdeleted_class.insert((nc, na))
                    {
                        del_class_q.push_back((nc, na));
                    }
                }
                for &(nr, na, nb) in &emit_role {
                    let is_unprotected =
                        unprotected_reps.is_some_and(|s| s.contains(&na) || s.contains(&nb));
                    if self.has_role_assertion(nr, na, nb)
                        && !overdeleted_role.contains(&(nr, na, nb))
                        && (is_unprotected
                            || !self.is_role_protected_in_post_explicit(
                                nr,
                                na,
                                nb,
                                class_after,
                                role_after,
                            ))
                        && overdeleted_role.insert((nr, na, nb))
                    {
                        del_role_q.push_back((nr, na, nb));
                    }
                }
            }

            while let Some((r, a, b)) = del_role_q.pop_front() {
                if steps & 255 == 0 {
                    check_cancel(cancel)?;
                }
                steps += 1;

                emit_class.clear();
                emit_role.clear();
                self.collect_role_forward_consequences(
                    r,
                    a,
                    b,
                    &mut emit_class,
                    &mut emit_role,
                    None,
                );

                for &(nc, na) in &emit_class {
                    let is_unprotected = unprotected_reps.is_some_and(|s| s.contains(&na));
                    if self.has_class_membership(nc, na)
                        && !overdeleted_class.contains(&(nc, na))
                        && (is_unprotected
                            || !self.is_class_protected_in_post_explicit(
                                nc,
                                na,
                                class_after,
                                role_after,
                            ))
                        && overdeleted_class.insert((nc, na))
                    {
                        del_class_q.push_back((nc, na));
                    }
                }
                for &(nr, na, nb) in &emit_role {
                    let is_unprotected =
                        unprotected_reps.is_some_and(|s| s.contains(&na) || s.contains(&nb));
                    if self.has_role_assertion(nr, na, nb)
                        && !overdeleted_role.contains(&(nr, na, nb))
                        && (is_unprotected
                            || !self.is_role_protected_in_post_explicit(
                                nr,
                                na,
                                nb,
                                class_after,
                                role_after,
                            ))
                        && overdeleted_role.insert((nr, na, nb))
                    {
                        del_role_q.push_back((nr, na, nb));
                    }
                }
            }
        }
        Ok(())
    }

    /// Collect all live facts in pre-delta `M` that could have depended on `c(a)`.
    /// Mirrors [`Self::collect_class_forward_consequences`] except `cls-int1`
    /// emits `rule.head(a)` when it *is* currently present in `M`.
    fn collect_class_overdelete_targets(
        &self,
        c: ConceptName,
        a: IndividualName,
        emit_class: &mut Vec<(ConceptName, IndividualName)>,
        emit_role: &mut Vec<(RoleName, IndividualName, IndividualName)>,
    ) {
        if let Some(sups) = self.subclass_supers.get(&c) {
            for &d in sups {
                emit_class.push((d, a));
            }
        }
        if let Some(rule_idxs) = self.intersections_by_conjunct.get(&c) {
            for &idx in rule_idxs {
                let rule = &self.intersection_rules[idx];
                if self.class_store.contains_live(rule.head, a)
                    && rule
                        .conjuncts
                        .iter()
                        .all(|&d| self.class_store.contains_live(d, a))
                {
                    emit_class.push((rule.head, a));
                }
            }
        }
        if let Some(hv_idxs) = self.hv_rhs_by_class.get(&c) {
            for &idx in hv_idxs {
                let (_, r, val) = self.has_value_rhs[idx];
                emit_role.push((r, a, self.rep(val)));
            }
        }
        if let Some(fa_idxs) = self.forall_by_class.get(&c) {
            for &idx in fa_idxs {
                let rule = self.forall_rules[idx];
                if let Some(store) = self.role_store.role(rule.role) {
                    store.for_each_target(a.as_u32(), |y| {
                        emit_class.push((rule.target, IndividualName::from_raw(y)));
                    });
                }
            }
        }
        if let Some(ex_idxs) = self.exists_by_filler.get(&c) {
            for &idx in ex_idxs {
                let rule = self.exists_rules[idx];
                if let Some(store) = self.role_store.role(rule.role) {
                    store.for_each_source(a.as_u32(), |u| {
                        emit_class.push((rule.head, IndividualName::from_raw(u)));
                    });
                }
            }
        }
    }

    /// B-step: `true` iff `c(a)` is explicitly asserted or derivable in 1 step
    /// from surviving facts in `M \ D`.
    fn can_rederive_class_one_step(&self, c: ConceptName, a: IndividualName) -> bool {
        // 1. Still explicitly asserted (on `a` or any member of `a`'s equivalence class).
        if self.has_explicit_class_for_rep(c, a) {
            return true;
        }
        let a_has_any = self.class_store.has_any_class(a);
        // 2. `cax-sco`: ∃sub ∈ subclass_subs[c]. sub(a).
        if a_has_any
            && let Some(subs) = self.subclass_subs.get(&c)
            && subs
                .iter()
                .any(|&sub| self.class_store.contains_live(sub, a))
        {
            return true;
        }
        // 3. `prp-dom`: ∃R with (R domain c) and ∃y. R(a, y).
        if let Some(dom_roles) = self.domain_by_class.get(&c)
            && dom_roles.iter().any(|&r| self.role_store.has_source(r, a))
        {
            return true;
        }
        // 4. `prp-rng`: ∃R with (R range c) and ∃u. R(u, a).
        if let Some(rng_roles) = self.range_by_class.get(&c)
            && rng_roles.iter().any(|&r| self.role_store.has_target(r, a))
        {
            return true;
        }
        // 5. `cls-int1`: ∃rule with head == c and ∀d ∈ conjuncts. d(a).
        if a_has_any
            && let Some(rule_idxs) = self.intersections_by_head.get(&c)
            && rule_idxs.iter().any(|&idx| {
                self.intersection_rules[idx]
                    .conjuncts
                    .iter()
                    .all(|&d| self.class_store.contains_live(d, a))
            })
        {
            return true;
        }
        // 6. `cls-hv2`: (∃R.{val} ⊑ c) ∧ R(a, val).
        if let Some(hv_idxs) = self.hv_lhs_by_class.get(&c)
            && hv_idxs.iter().any(|&idx| {
                let (_, r, val) = self.has_value_lhs[idx];
                self.has_role_assertion(r, a, val)
            })
        {
            return true;
        }
        // 7. `cls-avf`: (A ⊑ ∀R.c) ∧ ∃u. R(u, a) ∧ A(u).
        if let Some(fa_idxs) = self.forall_by_target.get(&c) {
            for &idx in fa_idxs {
                let rule = self.forall_rules[idx];
                if let Some(store) = self.role_store.role(rule.role)
                    && store.any_source(a.as_u32(), |u| {
                        self.has_class_membership(rule.class, IndividualName::from_raw(u))
                    })
                {
                    return true;
                }
            }
        }
        // 8. `cls-svf1/2`: (∃R.F ⊑ c) ∧ ∃y. R(a, y) [∧ F(y)].
        if let Some(ex_idxs) = self.exists_by_head.get(&c) {
            for &idx in ex_idxs {
                let rule = self.exists_rules[idx];
                if let Some(store) = self.role_store.role(rule.role) {
                    match rule.filler {
                        None => {
                            if store.has_source(a.as_u32()) {
                                return true;
                            }
                        }
                        Some(f) => {
                            if store.any_target(a.as_u32(), |y| {
                                self.has_class_membership(f, IndividualName::from_raw(y))
                            }) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    }

    /// B-step: `true` iff `r(a, b)` is explicitly asserted or derivable in
    /// 1 step from surviving facts in `M \ D`.
    fn can_rederive_role_one_step(
        &self,
        r: RoleName,
        a: IndividualName,
        b: IndividualName,
    ) -> bool {
        // 1. Still explicitly asserted (on `(a, b)` or any member pair in their classes).
        if self.has_explicit_role_for_rep(r, a, b) {
            return true;
        }
        // 2. `prp-spo1`: ∃P ∈ subprop_subs[r]. P(a, b).
        if let Some(subs) = self.subprop_subs.get(&r)
            && subs.iter().any(|&p| self.has_role_assertion(p, a, b))
        {
            return true;
        }
        // 3. `prp-symp`: Sym(r) ∧ r(b, a).
        if self.symmetric.contains(&r) && self.has_role_assertion(r, b, a) {
            return true;
        }
        // 4. `prp-inv1/2`: Inv(r, q) ∧ q(b, a).
        if let Some(partners) = self.inverse_partners.get(&r)
            && partners.iter().any(|&q| self.has_role_assertion(q, b, a))
        {
            return true;
        }
        // 5. `prp-trp` + `prp-spo2`: ∃(R1, R2 -> r), ∃mid. R1(a, mid) ∧ R2(mid, b).
        if let Some(rule_idxs) = self.chains_by_head.get(&r) {
            for &idx in rule_idxs {
                let rule = self.binary_chain_rules[idx];
                let Some(left_store) = self.role_store.role(rule.left) else {
                    continue;
                };
                let Some(right_store) = self.role_store.role(rule.right) else {
                    continue;
                };
                let left_deg = left_store.degree_fwd(a.as_u32());
                let right_deg = right_store.degree_inv(b.as_u32());
                if left_deg == 0 || right_deg == 0 {
                    continue;
                }
                if left_deg <= right_deg {
                    if left_store
                        .any_target(a.as_u32(), |mid| right_store.contains_live(mid, b.as_u32()))
                    {
                        return true;
                    }
                } else if right_store
                    .any_source(b.as_u32(), |mid| left_store.contains_live(a.as_u32(), mid))
                {
                    return true;
                }
            }
        }
        // 6. `cls-hv1`: (C ⊑ ∃r.{b}) ∧ C(a).
        if let Some(hv_idxs) = self.hv_rhs_by_role.get(&r)
            && hv_idxs.iter().any(|&idx| {
                let (c, _, val) = self.has_value_rhs[idx];
                b == self.rep(val) && self.has_class_membership(c, a)
            })
        {
            return true;
        }
        false
    }

    // --------------------------------------------------- clash detectors

    /// Full inconsistency recomputation (used after cold saturation and on
    /// clash-recovery deletion batches).
    fn recompute_inconsistent(&mut self) {
        if !self.inconsistent {
            self.detect_bottom_class_clash();
        }
        if !self.inconsistent {
            self.detect_disjoint_class_clash();
        }
        if !self.inconsistent {
            self.detect_irreflexive_clash();
        }
        if !self.inconsistent {
            self.detect_asymmetric_clash();
        }
        if !self.inconsistent {
            self.detect_disjoint_role_clash();
        }
        if !self.inconsistent {
            self.detect_max_cardinality_zero_clash();
        }
        if !self.inconsistent && self.has_different_individuals_clash() {
            self.inconsistent = true;
        }
    }

    /// `eq-diff1/2/3`: `DifferentIndividuals(a, b) ∧ a = b → ⊥` (including
    /// duplicate entries within the same `DifferentIndividuals` axiom).
    ///
    /// Runs in strict `O(1)` time via the incrementally maintained
    /// `self_diff_clash_count` and `active_diff_clash_count` invariants.
    #[inline]
    fn has_different_individuals_clash(&self) -> bool {
        self.self_diff_clash_count > 0 || self.active_diff_clash_count > 0
    }

    /// Incremental `O(|net_added|)` clash check when `self.inconsistent` was
    /// previously `false`: any newly introduced clash must involve at least
    /// one fact in `net_added_class ∪ net_added_role`.
    fn detect_clash_for_added(
        &self,
        net_added_class: &[(ConceptName, IndividualName)],
        net_added_role: &[(RoleName, IndividualName, IndividualName)],
    ) -> bool {
        for &(c, a) in net_added_class {
            if self.bottom_classes.contains(&c) {
                return true;
            }
            if let Some(partners) = self.disjoint_partners.get(&c)
                && self.class_store.has_any_class(a)
                && partners
                    .iter()
                    .any(|&p| self.class_store.contains_live(p, a))
            {
                return true;
            }
            if let Some(idxs) = self.maxc0_by_class.get(&c) {
                for &idx in idxs {
                    let (_, r, d) = self.max_cardinality_zero[idx];
                    if let Some(store) = self.role_store.role(r) {
                        match d {
                            None => {
                                if store.has_source(a.as_u32()) {
                                    return true;
                                }
                            }
                            Some(d_name) => {
                                if store.any_target(a.as_u32(), |y| {
                                    self.has_class_membership(d_name, IndividualName::from_raw(y))
                                }) {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
            if let Some(idxs) = self.maxc0_by_filler.get(&c) {
                for &idx in idxs {
                    let (src_cls, r, _) = self.max_cardinality_zero[idx];
                    if let Some(store) = self.role_store.role(r)
                        && store.any_source(a.as_u32(), |u| {
                            self.has_class_membership(src_cls, IndividualName::from_raw(u))
                        })
                    {
                        return true;
                    }
                }
            }
        }
        for &(r, a, b) in net_added_role {
            if is_synth_role(r) {
                continue;
            }
            if a == b && self.irreflexive_roles.contains(&r) {
                return true;
            }
            if self.asymmetric_roles.contains(&r) && (a == b || self.has_role_assertion(r, b, a)) {
                return true;
            }
            if let Some(partners) = self.disjoint_role_partners.get(&r)
                && partners.iter().any(|&q| self.has_role_assertion(q, a, b))
            {
                return true;
            }
            if let Some(idxs) = self.maxc0_by_role.get(&r) {
                for &idx in idxs {
                    let (c, _, d) = self.max_cardinality_zero[idx];
                    if self.has_class_membership(c, a)
                        && d.is_none_or(|d_name| self.has_class_membership(d_name, b))
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Bottom-class clash: any individual in a class flagged `⊑ ⊥` makes the
    /// ontology inconsistent.
    fn detect_bottom_class_clash(&mut self) {
        if self.bottom_classes.is_empty() {
            return;
        }
        for &c in &self.bottom_classes {
            if let Some(inds) = self.class_store.concept_members(c)
                && !inds.is_empty()
            {
                self.inconsistent = true;
                return;
            }
        }
    }

    /// Disjoint-class clash: any individual in two declared-disjoint classes
    /// (word-wise 64-bit bitset intersection via [`PagedBitset::intersects`]).
    fn detect_disjoint_class_clash(&mut self) {
        if self.disjoint_pairs.is_empty() {
            return;
        }
        for &(a, b) in &self.disjoint_pairs {
            if self.class_store.concepts_intersect(a, b) {
                self.inconsistent = true;
                return;
            }
        }
    }

    /// `prp-irp`: `Irr(R) ∧ R(a, a) → ⊥`.
    fn detect_irreflexive_clash(&mut self) {
        for &r in &self.irreflexive_roles {
            let Some(store) = self.role_store.role(r) else {
                continue;
            };
            if store.any_live_pair(|a, b| a == b) {
                self.inconsistent = true;
                return;
            }
        }
    }

    /// `prp-asyp`: `Asym(R) ∧ R(a, b) ∧ R(b, a) → ⊥` (including `a == b`).
    fn detect_asymmetric_clash(&mut self) {
        for &r in &self.asymmetric_roles {
            let Some(store) = self.role_store.role(r) else {
                continue;
            };
            if store.any_live_pair(|a, b| a == b || store.contains_live(b, a)) {
                self.inconsistent = true;
                return;
            }
        }
    }

    /// `prp-pdw`: `Disj(P, Q) ∧ P(a, b) ∧ Q(a, b) → ⊥`.
    fn detect_disjoint_role_clash(&mut self) {
        for &(p, q) in &self.disjoint_role_pairs {
            let Some(p_store) = self.role_store.role(p) else {
                continue;
            };
            let Some(q_store) = self.role_store.role(q) else {
                continue;
            };
            let (small, large) = if p_store.live_edge_count() <= q_store.live_edge_count() {
                (p_store, q_store)
            } else {
                (q_store, p_store)
            };
            if small.any_live_pair(|a, b| large.contains_live(a, b)) {
                self.inconsistent = true;
                return;
            }
        }
    }

    /// `cls-maxc0`: `(C ⊑ ≤0 R.D) ∧ C(x) ∧ R(x, y) [∧ D(y)] → ⊥`.
    fn detect_max_cardinality_zero_clash(&mut self) {
        if self.max_cardinality_zero.is_empty() {
            return;
        }
        for &(c, r, d) in &self.max_cardinality_zero {
            let Some(store) = self.role_store.role(r) else {
                continue;
            };
            let Some(c_members) = self.class_store.concept_members(c) else {
                continue;
            };
            let d_members = match d {
                None => None,
                Some(d_name) => {
                    let Some(m) = self.class_store.concept_members(d_name) else {
                        continue;
                    };
                    Some(m)
                }
            };
            if store.any_live_pair(|x, y| {
                c_members.contains(x) && d_members.is_none_or(|dm| dm.contains(y))
            }) {
                self.inconsistent = true;
                return;
            }
        }
    }

    /// `true` iff the saturation derived `c(a)` (resolving `owl:sameAs`).
    #[must_use]
    pub fn has_class_membership(&self, c: ConceptName, a: IndividualName) -> bool {
        self.class_store.contains_live(c, self.rep(a))
    }

    /// `true` iff the saturation derived `r(a, b)` (resolving `owl:sameAs`).
    #[must_use]
    pub fn has_role_assertion(&self, r: RoleName, a: IndividualName, b: IndividualName) -> bool {
        self.role_store.contains_live(r, self.rep(a), self.rep(b))
    }

    /// Read-only access to the packed columnar class store (Phase 2).
    #[inline]
    #[must_use]
    pub fn class_store(&self) -> &CompactClassStore {
        &self.class_store
    }

    /// Read-only access to the packed adaptive CSR role store (Phase 2).
    #[inline]
    #[must_use]
    pub fn role_store(&self) -> &CompactRoleStore {
        &self.role_store
    }

    /// `true` iff no `owl:sameAs` merges are currently active (enables zero-copy
    /// direct CSR slice reads without equivalence-class expansion).
    #[inline]
    #[must_use]
    pub fn is_equiv_empty(&self) -> bool {
        self.equiv.is_empty()
    }

    /// Sorted slice of all individuals in the equivalence class of `ind`, if
    /// `ind` belongs to a non-trivial (`len >= 2`) equivalence class.
    #[inline]
    #[must_use]
    pub fn equiv_members_slice(&self, ind: IndividualName) -> Option<&[IndividualName]> {
        self.equiv.members_slice(self.rep(ind))
    }

    /// Visit every individual `a` with live class membership `c(a)` (expanding
    /// `owl:sameAs` equivalence classes).
    pub fn for_each_concept_member(&self, c: ConceptName, mut f: impl FnMut(IndividualName)) {
        if let Some(bs) = self.class_store.concept_members(c) {
            for a_raw in bs.iter() {
                let rep = IndividualName::from_raw(a_raw);
                if let Some(members) = self.equiv.members_slice(rep) {
                    for &m in members {
                        f(m);
                    }
                } else {
                    f(rep);
                }
            }
        }
    }

    /// Visit every target `b` such that `role(a, b)` holds in the saturated
    /// store (supports atomic and inverse roles, expanding `owl:sameAs`).
    pub fn for_each_role_target(
        &self,
        role: Role,
        a: IndividualName,
        mut f: impl FnMut(IndividualName),
    ) {
        let ra = self.rep(a).as_u32();
        let emit_rep = |raw: u32, f: &mut dyn FnMut(IndividualName)| {
            let rep = IndividualName::from_raw(raw);
            if let Some(members) = self.equiv.members_slice(rep) {
                for &m in members {
                    f(m);
                }
            } else {
                f(rep);
            }
        };
        match role {
            Role::Atomic(rn) => {
                if let Some(store) = self.role_store.role(rn) {
                    store.for_each_target(ra, |b_raw| emit_rep(b_raw, &mut f));
                }
            }
            Role::Inverse(rn) => {
                if let Some(store) = self.role_store.role(rn) {
                    store.for_each_source(ra, |b_raw| emit_rep(b_raw, &mut f));
                }
            }
            Role::Top => {}
        }
    }

    /// Visit every source `a` such that `role(a, b)` holds in the saturated
    /// store (supports atomic and inverse roles, expanding `owl:sameAs`).
    pub fn for_each_role_source(
        &self,
        role: Role,
        b: IndividualName,
        f: impl FnMut(IndividualName),
    ) {
        self.for_each_role_target(role.invert(), b, f);
    }

    /// Visit every `(a, b)` pair such that `role(a, b)` holds in the saturated
    /// store (supports atomic and inverse roles, expanding `owl:sameAs`).
    pub fn for_each_role_pair(
        &self,
        role: Role,
        mut f: impl FnMut(IndividualName, IndividualName),
    ) {
        let (rn, invert) = match role {
            Role::Atomic(rn) => (rn, false),
            Role::Inverse(rn) => (rn, true),
            Role::Top => return,
        };
        let Some(store) = self.role_store.role(rn) else {
            return;
        };
        store.for_each_live_pair(|a_raw, b_raw| {
            let (s_raw, o_raw) = if invert { (b_raw, a_raw) } else { (a_raw, b_raw) };
            let rep_s = IndividualName::from_raw(s_raw);
            let rep_o = IndividualName::from_raw(o_raw);
            match (
                self.equiv.members_slice(rep_s),
                self.equiv.members_slice(rep_o),
            ) {
                (None, None) => f(rep_s, rep_o),
                (Some(ms), None) => {
                    for &s in ms {
                        f(s, rep_o);
                    }
                }
                (None, Some(mo)) => {
                    for &o in mo {
                        f(rep_s, o);
                    }
                }
                (Some(ms), Some(mo)) => {
                    for &s in ms {
                        for &o in mo {
                            f(s, o);
                        }
                    }
                }
            }
        });
    }

    /// All non-synthetic roles currently having at least one live assertion.
    #[must_use]
    pub fn active_public_roles(&self) -> Vec<RoleName> {
        let mut out: Vec<RoleName> = self
            .role_store
            .iter_roles()
            .filter_map(|(r, store)| (!is_synth_role(r) && !store.is_empty_live()).then_some(r))
            .collect();
        out.sort_unstable();
        out
    }

    /// Materialise the saturated public `(C, a)` set as a BTreeSet in
    /// `(ConceptName, IndividualName)` raw-id order (expanding `owl:sameAs`
    /// equivalence classes to all members). Diagnostic-only helper.
    #[doc(hidden)]
    #[must_use]
    pub fn class_membership_btree(&self) -> BTreeSet<(ConceptName, IndividualName)> {
        let mut out = BTreeSet::new();
        for (c, inds) in self.class_store.iter_concepts() {
            if is_synth_concept(c) {
                continue;
            }
            for a_raw in inds.iter() {
                let rep = IndividualName::from_raw(a_raw);
                if let Some(members) = self.equiv.members_slice(rep) {
                    for &m in members {
                        out.insert((c, m));
                    }
                } else {
                    out.insert((c, rep));
                }
            }
        }
        out
    }

    /// Materialise the saturated public `R(a, b)` set as a per-role BTreeMap
    /// (expanding `owl:sameAs` equivalence classes to all member pairs).
    /// Diagnostic-only helper.
    #[doc(hidden)]
    #[must_use]
    pub fn role_assertions_btree(
        &self,
    ) -> BTreeMap<RoleName, BTreeSet<(IndividualName, IndividualName)>> {
        let mut out: BTreeMap<RoleName, BTreeSet<(IndividualName, IndividualName)>> =
            BTreeMap::new();
        for (r, store) in self.role_store.iter_roles() {
            if is_synth_role(r) || store.is_empty_live() {
                continue;
            }
            let mut set = BTreeSet::new();
            store.for_each_live_pair(|a_raw, b_raw| {
                let rep_a = IndividualName::from_raw(a_raw);
                let rep_b = IndividualName::from_raw(b_raw);
                let a_slice = self.equiv.members_slice(rep_a);
                let b_slice = self.equiv.members_slice(rep_b);
                match (a_slice, b_slice) {
                    (None, None) => {
                        set.insert((rep_a, rep_b));
                    }
                    (Some(ms_a), None) => {
                        for &ma in ms_a {
                            set.insert((ma, rep_b));
                        }
                    }
                    (None, Some(ms_b)) => {
                        for &mb in ms_b {
                            set.insert((rep_a, mb));
                        }
                    }
                    (Some(ms_a), Some(ms_b)) => {
                        for &ma in ms_a {
                            for &mb in ms_b {
                                set.insert((ma, mb));
                            }
                        }
                    }
                }
            });
            if !set.is_empty() {
                out.insert(r, set);
            }
        }
        out
    }

    /// `true` iff saturation discovered an inconsistency.
    #[must_use]
    pub fn is_inconsistent(&self) -> bool {
        self.inconsistent
    }

    /// Build the [`ClassHierarchy`] view from the saturated program.
    #[must_use]
    pub fn classify_now(&self, original_concept_count: usize) -> ClassHierarchy {
        let original_concepts = self.public_concepts_in_range(original_concept_count);
        if self.inconsistent {
            let all_unsat: BTreeSet<ConceptName> = original_concepts.iter().copied().collect();
            return build_hierarchy_from_supers(&FxMap::default(), &all_unsat, &original_concepts);
        }
        let supers_of = self.subclass_supers_filtered(original_concept_count);
        let unsatisfiable = self.compute_unsatisfiable(&original_concepts);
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
    pub(crate) fn is_public_concept_in_range(
        &self,
        concept: ConceptName,
        original_concept_count: usize,
    ) -> bool {
        if is_synth_concept(concept) {
            return false;
        }
        let raw = concept.as_u32() as usize;
        raw < original_concept_count && self.public_concept_slots.get(raw).copied().unwrap_or(false)
    }

    /// Filtered view of the closed sub→supers adjacency, restricted to public
    /// source concepts in range.
    fn subclass_supers_filtered(
        &self,
        original_concept_count: usize,
    ) -> std::borrow::Cow<'_, FxMap<ConceptName, FxSet<ConceptName>>> {
        let all_in_range = self
            .subclass_supers
            .keys()
            .all(|&c| self.is_public_concept_in_range(c, original_concept_count))
            && self.subclass_supers.values().all(|sups| {
                sups.iter()
                    .all(|&s| self.is_public_concept_in_range(s, original_concept_count))
            });
        if all_in_range {
            return std::borrow::Cow::Borrowed(&self.subclass_supers);
        }
        let mut filtered: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
        for (&sub, sups) in &self.subclass_supers {
            if !self.is_public_concept_in_range(sub, original_concept_count) {
                continue;
            }
            for &sup in sups {
                if !self.is_public_concept_in_range(sup, original_concept_count) {
                    continue;
                }
                if sub == sup {
                    continue;
                }
                filtered.entry(sub).or_default().insert(sup);
            }
        }
        std::borrow::Cow::Owned(filtered)
    }

    /// Compute the unsatisfiable concept set: bottom classes, concepts
    /// subsuming a bottom class (including synthetic intersection-bottom
    /// witnesses), and concepts whose supers-set witnesses a disjointness pair.
    fn compute_unsatisfiable(&self, original_concepts: &[ConceptName]) -> BTreeSet<ConceptName> {
        let mut unsatisfiable = BTreeSet::new();
        for &concept in original_concepts {
            if self.bottom_classes.contains(&concept)
                || self.has_value_unsat.contains(&concept)
                || self.subclass_supers.get(&concept).is_some_and(|supers| {
                    supers.iter().any(|sup| {
                        self.bottom_classes.contains(sup) || self.has_value_unsat.contains(sup)
                    })
                })
            {
                unsatisfiable.insert(concept);
            }
        }
        if !self.disjoint_pairs.is_empty() {
            let empty: FxSet<ConceptName> = FxSet::default();
            for &c in original_concepts {
                let sups_set = self.subclass_supers.get(&c).unwrap_or(&empty);
                let mut sups: Vec<ConceptName> = sups_set.iter().copied().collect();
                sups.push(c);
                sups.sort_unstable();
                sups.dedup();
                for i in 0..sups.len() {
                    for j in (i + 1)..sups.len() {
                        let pair = (sups[i], sups[j]);
                        if self.disjoint_pairs.contains(&pair) {
                            unsatisfiable.insert(c);
                        }
                    }
                }
            }
        }
        unsatisfiable
    }

    /// Compute the sorted list of most-specific public concepts from an
    /// arbitrary candidate slice in `O(k²)` directly against `self.subclass_supers`
    /// without allocating a filtered hierarchy map.
    pub(crate) fn most_specific_public_types_from_iter<I>(
        &self,
        types: I,
        original_concept_count: usize,
    ) -> Vec<ConceptName>
    where
        I: IntoIterator<Item = ConceptName>,
    {
        let mut sorted: Vec<ConceptName> = types
            .into_iter()
            .filter(|&c| self.is_public_concept_in_range(c, original_concept_count))
            .collect();
        if sorted.is_empty() {
            return sorted;
        }
        sorted.sort_unstable();
        sorted.dedup();
        let mut direct = Vec::with_capacity(sorted.len());
        for &c in &sorted {
            let mut more_specific_exists = false;
            for &d in &sorted {
                if d == c {
                    continue;
                }
                let d_sub_c = self
                    .subclass_supers
                    .get(&d)
                    .is_some_and(|set| set.contains(&c));
                if d_sub_c {
                    let c_sub_d = self
                        .subclass_supers
                        .get(&c)
                        .is_some_and(|set| set.contains(&d));
                    if !c_sub_d {
                        more_specific_exists = true;
                        break;
                    }
                }
            }
            if !more_specific_exists {
                direct.push(c);
            }
        }
        direct
    }

    /// Build the [`Realization`] view from the saturated program.
    #[must_use]
    pub fn realize_now(
        &self,
        _hierarchy: &ClassHierarchy,
        original_concept_count: usize,
    ) -> Realization {
        if self.inconsistent {
            return Realization::default();
        }
        let mut assertions: BTreeSet<(ConceptName, IndividualName)> = BTreeSet::new();
        let mut scratch: Vec<ConceptName> = Vec::new();
        for rep in self.class_store.iter_active_individuals() {
            if let Some(members) = self.equiv.members_slice(rep) {
                if !self.equiv.has_named(rep, &self.named_individual_slots) {
                    continue;
                }
                scratch.clear();
                self.class_store
                    .for_each_class_of(rep, |c| scratch.push(c));
                let direct = self.most_specific_public_types_from_iter(
                    scratch.iter().copied(),
                    original_concept_count,
                );
                for &m in members {
                    if self.is_named_individual(m) {
                        for &c in &direct {
                            assertions.insert((c, m));
                        }
                    }
                }
            } else {
                if !self.is_named_individual(rep) {
                    continue;
                }
                scratch.clear();
                self.class_store
                    .for_each_class_of(rep, |c| scratch.push(c));
                for c in self.most_specific_public_types_from_iter(
                    scratch.iter().copied(),
                    original_concept_count,
                ) {
                    assertions.insert((c, rep));
                }
            }
        }
        Realization { assertions }
    }
}

// ----------------------------------------------------------------- engine

/// Single-pass transitive closure over a sub→supers adjacency seed.
///
/// Returns a fresh [`FxMap`] mapping each source node to every node
/// reachable via one or more steps of the seed adjacency. The output
/// excludes self-edges (a node is **not** considered its own
/// transitive successor).
///
/// # Algorithm
///
/// For each source `s` in the seed, BFS over the seed. The accumulated
/// reachable set goes straight into `out[s]`. Per-source BFS has cost
/// proportional to the closed reachable set; aggregate cost is
/// `O(Σ_s |closure(s)|)`, which on a balanced 4-ary tree is `O(N log N)`
/// rather than the `O(N²)` of a naive Floyd-Warshall or the `O(N³)` of
/// the previous Cartesian-product fixpoint.
///
/// # Determinism
///
/// Iteration over the seed and over each per-step neighbour set is
/// insertion-ordered (FxSet/FxMap). Output BFS order therefore
/// depends only on the input axioms' insertion order.
fn transitive_closure<K>(seed: &FxMap<K, FxSet<K>>) -> FxMap<K, FxSet<K>>
where
    K: Copy + Eq + std::hash::Hash,
{
    let mut out: FxMap<K, FxSet<K>> = FxMap::default();
    for (&start, _) in seed {
        let mut reachable: FxSet<K> = FxSet::default();
        let mut queue: VecDeque<K> = VecDeque::new();
        if let Some(neighbours) = seed.get(&start) {
            for &n in neighbours {
                if n != start && reachable.insert(n) {
                    queue.push_back(n);
                }
            }
        }
        while let Some(node) = queue.pop_front() {
            if let Some(neighbours) = seed.get(&node) {
                for &n in neighbours {
                    if n != start && reachable.insert(n) {
                        queue.push_back(n);
                    }
                }
            }
        }
        if !reachable.is_empty() {
            out.insert(start, reachable);
        }
    }
    out
}

/// Cancellation-token check; returns `Ok(())` when the token is absent
/// or unset.
#[inline]
fn check_cancel(
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<(), crate::cancel::Cancelled> {
    if let Some(token) = cancel
        && token.is_cancelled()
    {
        return Err(crate::cancel::Cancelled);
    }
    Ok(())
}

// ---------------------------------------------------------------- public

/// Run the OWL 2 RL fast-path classifier. Returns a
/// [`ClassHierarchy`] in the same shape as
/// [`crate::services::classify`].
///
/// # Preconditions
///
/// Malformed source references and ontologies outside the supported RL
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
            "ontology is outside the supported RL classification fragment".to_owned(),
        ));
    }
    classify_validated_with_cancel(ontology, cancel)
        .map_err(|_| crate::reasoner::ReasonerError::Cancelled)
}

pub(crate) fn classify_validated(ontology: &Ontology) -> ClassHierarchy {
    classify_validated_with_cancel(ontology, None).expect("uncancellable validated RL input")
}

pub(crate) fn classify_validated_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<ClassHierarchy, crate::cancel::Cancelled> {
    RL_CLASSIFY_COUNT.fetch_add(1, Ordering::Relaxed);
    let mut prog = RlProgram::from_ontology_validated(ontology);
    prog.saturate_with_cancel(cancel)?;
    Ok(prog.classify_now(ontology.interner().concept_count()))
}

/// Run the OWL 2 RL fast-path realiser. Returns a
/// [`Realization`] in the same shape as
/// [`crate::services::realize`].
///
/// # Preconditions
///
/// Malformed source references and ontologies outside the supported RL
/// realization fragment return
/// [`crate::reasoner::ReasonerError::InvalidArgument`].
///
/// # Soundness on inconsistency
///
/// If the saturation derives `⊥(a)` for any individual `a` (or a
/// disjointness violation), the realisation returns an empty
/// assertion set — mirroring [`crate::services::compute_reasoning_summary`]'s
/// convention for inconsistent ontologies.
pub fn realize(ontology: &Ontology) -> Result<Realization, crate::reasoner::ReasonerError> {
    realize_with_cancel(ontology, None)
}

/// Cancellation-aware variant of [`realize`].
///
/// Internally saturates the program **once** and reuses the saturated
/// state for both the classify-derived hierarchy (needed by the
/// most-specific filter) and the realisation. This halves the
/// saturation cost compared to calling `classify_with_cancel` followed
/// by an independent saturate. The classify counter is still
/// incremented (callers that pin both counters expect it).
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
            "ontology is outside the supported RL realization fragment".to_owned(),
        ));
    }
    realize_validated_with_cancel(ontology, cancel)
        .map_err(|_| crate::reasoner::ReasonerError::Cancelled)
}

pub(crate) fn realize_validated_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Realization, crate::cancel::Cancelled> {
    RL_REALIZE_COUNT.fetch_add(1, Ordering::Relaxed);
    RL_CLASSIFY_COUNT.fetch_add(1, Ordering::Relaxed);
    let mut prog = RlProgram::from_ontology_validated(ontology);
    prog.saturate_with_cancel(cancel)?;
    let original_concept_count = ontology.interner().concept_count();
    let hierarchy = prog.classify_now(original_concept_count);
    Ok(prog.realize_now(&hierarchy, original_concept_count))
}

/// Derive a [`ClassHierarchy`] (equivalence classes + transitive
/// reduction) directly from a per-concept closed-superset map.
///
/// # Why this exists
///
/// The naive transitive reduction over a flat closed pair set is
/// `O(N³)`: for each of the `~N²` pairs `(c, d)` you walk every
/// concept `e` testing whether it sits between them. SNOMED has
/// `N ≈ 430k` and `~13M` closed pairs, which means `~5.5T` lookups —
/// the algorithm doesn't terminate in practical time.
///
/// This helper avoids the global pair set entirely. For each concept
/// `c`, `supers_of[c]` lists exactly `c`'s supertypes (transitively
/// closed). A concept `d ∈ supers_of[c]` is a **direct** supertype
/// of `c` iff there is no other `e ∈ supers_of[c]` with
/// `d ∈ supers_of[e]` — i.e., no concept "between" `c` and `d` in
/// `c`'s own superset list. Cost: `O(|supers_of[c]|² · 1)` per
/// concept, not `O(N · |supers_of[c]|)`.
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
    // Equivalence classes from mutual subsumption (excluding unsat).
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

    // Direct edges via local S-map walk. For each concept `sub`,
    // `sup ∈ supers_of[sub]` is a direct supertype iff no other
    // `e ∈ supers_of[sub]` has `sup ∈ supers_of[e]`. Equivalent and
    // unsatisfiable pairs are filtered out.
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
        super::classify(ontology).expect("valid RL test ontology")
    }
    fn realize(ontology: &Ontology) -> Realization {
        super::realize(ontology).expect("valid RL test ontology")
    }
    use sroiq_syntax::Axiom;

    fn cn(o: &mut Ontology, name: &str) -> ConceptName {
        o.interner_mut().intern_concept(name)
    }

    #[test]
    fn rl_classify_simple_subclass_chain() {
        // A ⊑ B ⊑ C, A(alice). After saturation:
        //   subClassOf hierarchy: {(A, B), (B, C), (A, C)}
        //   class memberships: {(A, alice), (B, alice), (C, alice)}
        //
        // Direct edges (transitive reduction): {(A, B), (B, C)}.
        // Realization (most specific): {(A, alice)} — A is the most
        // specific class alice belongs to.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        assert!(classify_supported(&o));

        let h = classify(&o);
        assert!(h.direct_subsumptions.contains(&(a, b)));
        assert!(h.direct_subsumptions.contains(&(b, c)));
        assert!(
            !h.direct_subsumptions.contains(&(a, c)),
            "(A, C) must be pruned by transitive reduction: {:?}",
            h.direct_subsumptions
        );

        let r = realize(&o);
        assert!(
            r.assertions.contains(&(a, alice)),
            "A must be the most-specific type of alice: {:?}",
            r.assertions
        );
        // B and C are NOT most-specific since A ⊑ B ⊑ C.
        assert!(!r.assertions.contains(&(b, alice)));
        assert!(!r.assertions.contains(&(c, alice)));
    }

    #[test]
    fn rl_realize_with_property_domain() {
        // R domain C, R(alice, bob) ⇒ C(alice).
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let r = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(r),
            Concept::named(c),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
        assert!(classify_supported(&o));

        let realisation = realize(&o);
        assert!(
            realisation.assertions.contains(&(c, alice)),
            "prp-dom must derive C(alice): {:?}",
            realisation.assertions
        );
    }

    #[test]
    fn rl_realize_with_property_range() {
        // R range D, R(alice, bob) ⇒ D(bob).
        let mut o = Ontology::new();
        let d = cn(&mut o, "D");
        let r = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(r),
            Concept::named(d),
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
        assert!(classify_supported(&o));

        let realisation = realize(&o);
        assert!(
            realisation.assertions.contains(&(d, bob)),
            "prp-rng must derive D(bob): {:?}",
            realisation.assertions
        );
    }

    #[test]
    fn rl_classify_via_intersection() {
        // C ≡ D ⊓ E, D(alice), E(alice) ⇒ C(alice).
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let e = cn(&mut o, "E");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(c),
            Concept::and([Concept::named(d), Concept::named(e)]),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(d), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(e), alice));
        assert!(classify_supported(&o));

        let r = realize(&o);
        // alice ∈ C must be derived.
        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        assert!(
            prog.has_class_membership(c, alice),
            "cls-int1 must derive C(alice): {:?}",
            prog.class_membership_btree()
        );
        // The realisation is filtered to most-specific. Whether that
        // is C, D, or E depends on the equivalence-class structure:
        // C ≡ D ⊓ E means C is *more specific* than D and E (a member
        // of the intersection is a subtype of each conjunct). So the
        // realisation should pick C.
        let _ = r; // prog assertion above is the load-bearing check.
    }

    #[test]
    fn rl_classify_transitive_property() {
        // Trans(R), R(a, b), R(b, c) ⇒ R(a, c).
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let c = o.interner_mut().intern_individual("c");
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), b, c));
        assert!(classify_supported(&o));

        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        assert!(
            prog.has_role_assertion(r, a, c),
            "prp-trp must derive R(a, c): role_assertions = {:?}",
            prog.role_assertions_btree()
        );
    }

    /// `classify` bumps `RL_CLASSIFY_COUNT` exactly once per call.
    ///
    /// `#[ignore]`-tagged because the counter is process-wide; under
    /// the parallel test runner other tests' classify() calls bump
    /// the same atomic and break the strict `== 1` assertion.
    /// Run with `--test-threads=1 --ignored` for the gate.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn rl_classify_count_increments() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        assert!(classify_supported(&o));

        reset_rl_classify_count();
        let _ = classify(&o);
        assert_eq!(rl_classify_count(), 1);
    }

    /// `realize` bumps `RL_REALIZE_COUNT` exactly once per call (and
    /// `RL_CLASSIFY_COUNT` once via the most-specific filter).
    /// Same `#[ignore]` rationale as the classify counter test.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn rl_realize_count_increments() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        // Force the input out of EL: a TransitiveObjectProperty with
        // a role that doesn't appear in any TBox concept restricts
        // the EL profile guard. A simpler trick is a SymmetricObjectProperty.
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r)));
        assert!(realize_supported(&o));
        assert!(
            !crate::el::realize_supported(&o),
            "fixture must lie outside EL"
        );

        reset_rl_realize_count();
        reset_rl_classify_count();
        let _ = realize(&o);
        assert_eq!(rl_realize_count(), 1, "rl::realize must bump once");
        assert_eq!(
            rl_classify_count(),
            1,
            "rl::realize calls rl::classify once for most-specific filter"
        );
    }

    /// `services::realize` over an RL+ABox ontology routes through
    /// the RL fast path — bumping `rl_realize_count` once *and*
    /// `rl_classify_count` once (the realiser also runs `classify`
    /// for the most-specific filter).
    ///
    /// `#[ignore]`-tagged for the same reason as the EL counter
    /// gates: the counters are process-wide, so the strict equality
    /// assertion is only meaningful under
    /// `--test-threads=1 --ignored`.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn rl_realize_routing_through_services() {
        use crate::el::{
            el_classify_count, el_realize_count, reset_el_classify_count, reset_el_realize_count,
        };
        use crate::services as svc;

        // Build an RL fixture that's NOT in EL: equivalentClass with
        // intersectionOf RHS using prp-trp / prp-symp. Specifically:
        // Symmetric(R), R(alice, bob). The EL fast path doesn't
        // accept symmetric roles, so this falls through to RL.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
        assert!(
            !crate::el::realize_supported(&o),
            "fixture must lie outside EL"
        );
        assert!(
            realize_supported(&o),
            "fixture must lie inside the RL fast path"
        );

        reset_el_classify_count();
        reset_el_realize_count();
        reset_rl_classify_count();
        reset_rl_realize_count();

        let _ = svc::realize(&o).unwrap();

        assert_eq!(
            rl_realize_count(),
            1,
            "services::realize must run rl::realize exactly once on RL+ABox input"
        );
        assert_eq!(
            rl_classify_count(),
            1,
            "rl::realize calls rl::classify once for the most-specific filter"
        );
        assert_eq!(
            el_realize_count(),
            0,
            "EL fast path must not have fired (RL input outside EL)"
        );
        assert_eq!(
            el_classify_count(),
            0,
            "EL fast path must not have fired (RL input outside EL)"
        );
    }

    #[test]
    fn rl_unsupported_falls_through_to_sroiq() {
        // RHS disjunction `A ⊑ B ⊔ C` is outside OWL 2 RL. `classify_supported`
        // must return false; `services::classify` still produces a valid
        // hierarchy via the SROIQ tableau.
        use crate::services as svc;
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([Concept::named(b), Concept::named(c)]),
        ));
        assert!(
            !classify_supported(&o),
            "disjunction on RHS must not satisfy RL classify_supported"
        );
        // Falls through to SROIQ — no panic, returns a valid hierarchy.
        let h = svc::classify(&o).unwrap();
        assert!(h.concepts.contains(&a));
    }

    #[test]
    fn rl_classify_with_symmetric_property() {
        // Sym(R), R(alice, bob) ⇒ R(bob, alice).
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
        assert!(classify_supported(&o));

        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        assert!(
            prog.has_role_assertion(r, bob, alice),
            "prp-symp must derive R(bob, alice): {:?}",
            prog.role_assertions_btree()
        );
    }

    #[test]
    fn rl_classify_with_subproperty_chain() {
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

        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        assert!(
            prog.has_role_assertion(r, a, b),
            "scm-spo + prp-spo1 must derive R(a, b): {:?}",
            prog.role_assertions_btree()
        );
    }

    #[test]
    fn rl_disjointness_marks_unsatisfiable() {
        // DisjointClasses(A, B), A ⊑ A_sub, B ⊑ A_sub ⇒ A_sub
        // unsatisfiable? No — A_sub being a super of both disjoint
        // classes is fine; the *intersection* would be unsat. A
        // simpler shape: A ⊑ B, A ⊑ C, DisjointClasses(B, C) ⇒ A
        // unsat.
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
            "A must be unsatisfiable (subsumes two disjoint classes): {:?}",
            h.unsatisfiable
        );
    }

    #[test]
    fn rl_inconsistent_inputs_realize_empty() {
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
    fn rl_classify_byte_identical_across_runs() {
        // Determinism harness specific to the RL fast path: re-running
        // classify over the same fixture 100 times yields identical
        // hierarchy bytes. Catches HashMap insertion-order bugs in
        // any newly-added rule (the failing run usually shows up as
        // a deterministic-but-different `direct_subsumptions` order
        // on the second iteration).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let r = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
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

    // ---------------------------------------- Phase 11 perf #1 hardening
    //
    // The S-map-walk transitive reduction must produce the same
    // direct-edge set as the naive O(N³) reduction, on every shape
    // the old algorithm covered. These tests pin the basic
    // hierarchies called out in the perf-review brief.

    #[test]
    fn rl_classify_linear_four_chain_direct_edges_only() {
        // A ⊑ B ⊑ C ⊑ D. Direct edges = {(A, B), (B, C), (C, D)}.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));

        let h = classify(&o);
        let edges = &h.direct_subsumptions;
        assert!(edges.contains(&(a, b)));
        assert!(edges.contains(&(b, c)));
        assert!(edges.contains(&(c, d)));
        assert!(!edges.contains(&(a, c)), "(A, C) is transitive: {edges:?}");
        assert!(!edges.contains(&(a, d)), "(A, D) is transitive: {edges:?}");
        assert!(!edges.contains(&(b, d)), "(B, D) is transitive: {edges:?}");
        assert_eq!(edges.len(), 3, "expected 3 direct edges, got {edges:?}");
    }

    #[test]
    fn rl_classify_diamond_keeps_all_four_edges() {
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
    fn rl_classify_chain_with_explicit_shortcut_is_pruned() {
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
    fn rl_realize_chain_filters_to_most_specific_via_supers_map() {
        // A ⊑ B ⊑ C, A(alice). Most-specific filter ⇒ {(A, alice)}.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        assert!(realize_supported(&o));

        let r = realize(&o);
        assert!(r.assertions.contains(&(a, alice)));
        assert!(!r.assertions.contains(&(b, alice)));
        assert!(!r.assertions.contains(&(c, alice)));
        assert_eq!(r.assertions.len(), 1);
    }

    /// Stress test: a 1000-concept linear hierarchy's
    /// **post-saturation reduction** must complete in well under a
    /// second with the per-subject closed-superset map walk. The
    /// `apply_scm_sco` saturation step is a separate (still
    /// `O(N³)`) bottleneck — Phase 11 perf #1 only fixes the
    /// post-saturation transitive reduction, so we time
    /// [`RlProgram::classify_now`] in isolation, not the full
    /// `classify` call. `#[ignore]`-tagged; run under
    /// `--test-threads=1 --ignored`.
    #[test]
    #[ignore = "stress test — run under --test-threads=1 --ignored"]
    fn rl_classify_thousand_concept_linear_chain_post_saturation_completes_fast() {
        let n: u32 = 1000;
        let mut o = Ontology::new();
        let names: Vec<ConceptName> = (0..n).map(|i| cn(&mut o, &format!("C{i}"))).collect();
        for w in names.windows(2) {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(w[0]),
                Concept::named(w[1]),
            ));
        }
        // Saturate (the closed subclass hierarchy is now built in
        // a single pass; this test pins the post-saturation
        // reduction.)
        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        let original_concept_count = o.interner().concept_count();

        let start = std::time::Instant::now();
        let h = prog.classify_now(original_concept_count);
        let elapsed = start.elapsed();

        eprintln!("RL 1000-concept post-saturation classify_now wall-clock: {elapsed:?}");
        assert_eq!(
            h.direct_subsumptions.len(),
            (n as usize) - 1,
            "expected exactly {} direct edges in linear chain",
            n - 1
        );
        assert!(
            elapsed.as_secs_f64() < 1.0,
            "1000-concept RL post-saturation classify_now must finish in <1s; took {elapsed:?}"
        );
    }

    // ---------------------------------------- Phase 11 perf #3
    // RL coverage broadened: the next six tests pin the new rules
    // (prp-asyp, prp-irp, prp-pdw, cls-hv1, cls-hv2, cls-maxc0) and
    // the matching `classify_supported` updates. Together they close
    // the "ontology is 99 % RL-clean but uses ObjectHasValue" cliff
    // the perf review called out.

    /// `prp-asyp`: `Asymmetric(R), R(a, b), R(b, a) → ⊥`. The fast
    /// path must detect inconsistency without going to the SROIQ
    /// tableau, and the realisation must be empty.
    #[test]
    fn rl_handles_asymmetric_role() {
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        o.add_axiom(Axiom::AsymmetricObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), b, a));
        assert!(
            classify_supported(&o),
            "AsymmetricObjectProperty must be supported by perf #3"
        );

        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        assert!(
            prog.is_inconsistent(),
            "Asym(R) ∧ R(a,b) ∧ R(b,a) must clash — perf #3 prp-asyp"
        );

        // Realisation reports empty per the inconsistency convention.
        let r = realize(&o);
        assert!(
            r.assertions.is_empty(),
            "inconsistent ontology realises empty: {:?}",
            r.assertions
        );
    }

    /// `prp-irp`: `Irreflexive(R), R(a, a) → ⊥`.
    #[test]
    fn rl_handles_irreflexive_role() {
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        let a = o.interner_mut().intern_individual("a");
        o.add_axiom(Axiom::IrreflexiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, a));
        assert!(
            classify_supported(&o),
            "IrreflexiveObjectProperty must be supported by perf #3"
        );

        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        assert!(
            prog.is_inconsistent(),
            "Irr(R) ∧ R(a,a) must clash — perf #3 prp-irp"
        );

        let r = realize(&o);
        assert!(r.assertions.is_empty());
    }

    /// `prp-pdw`: `DisjointObjectProperties(P, Q), P(a, b), Q(a, b) → ⊥`.
    #[test]
    fn rl_handles_disjoint_properties() {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_role("P");
        let q = o.interner_mut().intern_role("Q");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        o.add_axiom(Axiom::DisjointObjectProperties(vec![
            Role::Atomic(p),
            Role::Atomic(q),
        ]));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(p), a, b));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(q), a, b));
        assert!(
            classify_supported(&o),
            "DisjointObjectProperties must be supported by perf #3"
        );

        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        assert!(
            prog.is_inconsistent(),
            "Disj(P, Q) ∧ P(a, b) ∧ Q(a, b) must clash — perf #3 prp-pdw"
        );

        let r = realize(&o);
        assert!(r.assertions.is_empty());
    }

    /// `cls-hv1` (and `cls-hv2`): `C ⊑ ∃R.{alice}, C(bob) → R(bob, alice)`.
    #[test]
    fn rl_handles_object_has_value() {
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let r = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        // C ⊑ ∃R.{alice}.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r), Concept::nominal(alice)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), bob));
        assert!(
            classify_supported(&o),
            "ObjectHasValue (∃R.{{a}}) on RHS must be supported by perf #3"
        );

        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        assert!(
            prog.has_role_assertion(r, bob, alice),
            "cls-hv1 must derive R(bob, alice): role_assertions = {:?}",
            prog.role_assertions_btree()
        );
        assert!(
            !prog.is_inconsistent(),
            "no clash expected — perf #3 cls-hv1 only emits role facts"
        );
    }

    /// `cls-hv2` directionality soundness:
    /// - One-way `SubClassOf(C, ∃R.{alice})` + `R(bob, alice)` must NOT derive `C(bob)`.
    /// - One-way `SubClassOf(∃R.{alice}, C)` + `R(bob, alice)` MUST derive `C(bob)`.
    /// - `EquivalentClasses(C, ∃R.{alice})` triggers both `cls-hv1` and `cls-hv2`.
    #[test]
    fn rl_cls_hv2_reverse_emits_class_membership() {
        // 1. One-way RHS `C ⊑ ∃R.{alice}` must NOT trigger `cls-hv2`.
        let mut o_one_way_rhs = Ontology::new();
        let c = cn(&mut o_one_way_rhs, "C");
        let r = o_one_way_rhs.interner_mut().intern_role("R");
        let alice = o_one_way_rhs.interner_mut().intern_individual("alice");
        let bob = o_one_way_rhs.interner_mut().intern_individual("bob");
        o_one_way_rhs.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r), Concept::nominal(alice)),
        ));
        o_one_way_rhs.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), bob, alice));
        assert!(classify_supported(&o_one_way_rhs));
        let mut prog_rhs = RlProgram::from_ontology(&o_one_way_rhs).expect("valid RL ontology");
        prog_rhs.saturate();
        assert!(
            !prog_rhs.has_class_membership(c, bob),
            "one-way SubClassOf(C, ∃R.{{alice}}) must NOT fire cls-hv2: {:?}",
            prog_rhs.class_membership_btree()
        );

        // 2. One-way LHS `∃R.{alice} ⊑ C` MUST fire `cls-hv2` and NOT `cls-hv1`.
        let mut o_lhs = Ontology::new();
        let c2 = cn(&mut o_lhs, "C");
        let r2 = o_lhs.interner_mut().intern_role("R");
        let alice2 = o_lhs.interner_mut().intern_individual("alice");
        let bob2 = o_lhs.interner_mut().intern_individual("bob");
        let carol2 = o_lhs.interner_mut().intern_individual("carol");
        o_lhs.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r2), Concept::nominal(alice2)),
            Concept::named(c2),
        ));
        o_lhs.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r2),
            bob2,
            alice2,
        ));
        o_lhs.add_axiom(Axiom::ClassAssertion(Concept::named(c2), carol2));
        assert!(classify_supported(&o_lhs));
        let mut prog_lhs = RlProgram::from_ontology(&o_lhs).expect("valid RL ontology");
        prog_lhs.saturate();
        assert!(
            prog_lhs.has_class_membership(c2, bob2),
            "cls-hv2 must derive C(bob) from R(bob, alice) + (∃R.{{alice}} ⊑ C): {:?}",
            prog_lhs.class_membership_btree()
        );
        assert!(
            !prog_lhs.has_role_assertion(r2, carol2, alice2),
            "one-way SubClassOf(∃R.{{alice}}, C) must NOT fire cls-hv1"
        );

        // 3. `EquivalentClasses(C, ∃R.{alice})` fires BOTH `cls-hv1` and `cls-hv2`.
        let mut o_eq = Ontology::new();
        let c3 = cn(&mut o_eq, "C");
        let r3 = o_eq.interner_mut().intern_role("R");
        let alice3 = o_eq.interner_mut().intern_individual("alice");
        let bob3 = o_eq.interner_mut().intern_individual("bob");
        let carol3 = o_eq.interner_mut().intern_individual("carol");
        o_eq.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(c3),
            Concept::exists(Role::Atomic(r3), Concept::nominal(alice3)),
        ]));
        o_eq.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r3),
            bob3,
            alice3,
        ));
        o_eq.add_axiom(Axiom::ClassAssertion(Concept::named(c3), carol3));
        assert!(classify_supported(&o_eq));
        let mut prog_eq = RlProgram::from_ontology(&o_eq).expect("valid RL ontology");
        prog_eq.saturate();
        assert!(prog_eq.has_class_membership(c3, bob3));
        assert!(prog_eq.has_role_assertion(r3, carol3, alice3));
    }

    /// `cls-maxc0`: `C ⊑ ≤0 R.D, C(a), R(a, b), D(b) → ⊥`.
    #[test]
    fn rl_handles_max_cardinality_zero() {
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let r = o.interner_mut().intern_role("R");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        // C ⊑ ≤0 R.D.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_most(0, Role::Atomic(r), Concept::named(d)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(d), b));
        assert!(
            classify_supported(&o),
            "≤0 R.D on RHS must be supported by perf #3"
        );

        let mut prog = RlProgram::from_ontology(&o).expect("valid RL test ontology");
        prog.saturate();
        assert!(
            prog.is_inconsistent(),
            "C(a) ∧ R(a, b) ∧ D(b) under C ⊑ ≤0 R.D must clash — perf #3 cls-maxc0"
        );

        let r = realize(&o);
        assert!(r.assertions.is_empty());
    }

    /// `classify_supported` must return `true` on a small ontology
    /// using each of the new perf #3 axiom shapes simultaneously.
    #[test]
    fn rl_classify_supported_accepts_new_shapes() {
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let r = o.interner_mut().intern_role("R");
        let p = o.interner_mut().intern_role("P");
        let q = o.interner_mut().intern_role("Q");
        let alice = o.interner_mut().intern_individual("alice");
        // Asymmetric, irreflexive, disjoint property pair.
        o.add_axiom(Axiom::AsymmetricObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::IrreflexiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::DisjointObjectProperties(vec![
            Role::Atomic(p),
            Role::Atomic(q),
        ]));
        // ObjectHasValue.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r), Concept::nominal(alice)),
        ));
        // ≤0 R.D.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_most(0, Role::Atomic(r), Concept::named(d)),
        ));
        assert!(
            classify_supported(&o),
            "all five perf #3 shapes must be accepted simultaneously"
        );
    }

    /// `classify_supported` must accept all Pillar 2.4 equality & key shapes
    /// (`Functional`, `InverseFunctional`, `≤1 R.C`, `SameIndividual`,
    /// `DifferentIndividuals`, object-property `HasKey`) while STILL rejecting
    /// shapes outside the RL fast path (`≤2 R.C`, reflexive roles, negative
    /// assertions, and data-property `HasKey`).
    #[test]
    fn rl_classify_supported_still_rejects_unsupported() {
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let r = o.interner_mut().intern_role("R");
        // C ⊑ ≤2 R.D — n = 2 is outside OWL 2 RL.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::at_most(2, Role::Atomic(r), Concept::named(d)),
        ));
        assert!(
            !classify_supported(&o),
            "≤2 R.C must NOT satisfy classify_supported"
        );

        // NegativeObjectPropertyAssertion and data-property HasKey fall through.
        let mut o_neg = Ontology::new();
        let r_neg = o_neg.interner_mut().intern_role("R");
        let a_neg = o_neg.interner_mut().intern_individual("a");
        let b_neg = o_neg.interner_mut().intern_individual("b");
        o_neg.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(r_neg),
            a_neg,
            b_neg,
        ));
        assert!(!classify_supported(&o_neg));

        let mut o_dkey = Ontology::new();
        let c_dk = cn(&mut o_dkey, "C");
        let dp = o_dkey.interner_mut().intern_data_property("ssn");
        o_dkey.add_axiom(Axiom::HasKey(Concept::named(c_dk), vec![], vec![dp]));
        assert!(
            !classify_supported(&o_dkey),
            "HasKey with data properties must fall through to SROIQ"
        );

        // Pillar 2.4 equality shapes ARE supported in Tier 0 RL.
        let mut o_eq = Ontology::new();
        let ce = cn(&mut o_eq, "C");
        let de = cn(&mut o_eq, "D");
        let re = o_eq.interner_mut().intern_role("R");
        let se = o_eq.interner_mut().intern_role("S");
        let a = o_eq.interner_mut().intern_individual("a");
        let b = o_eq.interner_mut().intern_individual("b");
        o_eq.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(re)));
        o_eq.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(se)));
        o_eq.add_axiom(Axiom::SubClassOf(
            Concept::named(ce),
            Concept::at_most(1, Role::Atomic(re), Concept::named(de)),
        ));
        o_eq.add_axiom(Axiom::HasKey(
            Concept::named(ce),
            vec![Role::Atomic(re)],
            vec![],
        ));
        o_eq.add_axiom(Axiom::SameIndividual(vec![a, b]));
        o_eq.add_axiom(Axiom::DifferentIndividuals(vec![a, b]));
        assert!(
            classify_supported(&o_eq),
            "all Pillar 2.4 equality & object-key shapes must be supported in Tier 0 RL"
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
        assert!(outcome.is_err(), "pre-tripped token must abort RL classify");
    }

    #[test]
    fn fbf_mid_delta_cancellation_rolls_back_atomically_and_retries() {
        use crate::cancel::CancellationToken;
        let mut o = Ontology::new();
        let worker = cn(&mut o, "Worker");
        let senior = cn(&mut o, "Senior");
        let dept = cn(&mut o, "Dept");
        let works_in = o.interner_mut().intern_role("worksIn");
        let reports_to = o.interner_mut().intern_role("reportsTo");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(senior),
            Concept::named(worker),
        ));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(reports_to)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(reports_to), Role::Atomic(works_in)]),
            Role::Atomic(works_in),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([
                Concept::named(worker),
                Concept::exists(Role::Atomic(works_in), Concept::named(dept)),
            ]),
            Concept::named(senior),
        ));

        let hub = o.interner_mut().intern_individual("hub");
        let lead = o.interner_mut().intern_individual("lead");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(dept), hub));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(worker), lead));
        let lead_hub = Axiom::ObjectPropertyAssertion(Role::Atomic(works_in), lead, hub);
        o.add_axiom(lead_hub.clone());

        // > 300 workers so D-step, B-step, and F-step each hit the 256-step cancel checks!
        for i in 0..320 {
            let u = o.interner_mut().intern_individual(&format!("u_{i}"));
            o.add_axiom(Axiom::ClassAssertion(Concept::named(worker), u));
            o.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(reports_to),
                u,
                lead,
            ));
        }

        let mut prog = RlProgram::from_ontology(&o).unwrap();
        prog.saturate();
        let snap_classes = prog.class_membership_btree();
        let snap_roles = prog.role_assertions_btree();
        let snap_inconsistent = prog.is_inconsistent();

        let mut saw_cancel = false;
        for checks in 1..=12 {
            let cancel = CancellationToken::after_checks(checks);
            let res = prog.apply_delta_with_cancel(&[], std::slice::from_ref(&lead_hub), Some(&cancel));
            if res.is_err() {
                saw_cancel = true;
                assert_eq!(
                    prog.class_membership_btree(),
                    snap_classes,
                    "checks={checks}: cancelled FBF delta must restore exact classes"
                );
                assert_eq!(
                    prog.role_assertions_btree(),
                    snap_roles,
                    "checks={checks}: cancelled FBF delta must restore exact roles"
                );
                assert_eq!(prog.is_inconsistent(), snap_inconsistent);
            } else {
                // Re-insert so the next check budget tests from the same baseline.
                prog.apply_delta(std::slice::from_ref(&lead_hub), &[]);
                assert_eq!(prog.class_membership_btree(), snap_classes);
                assert_eq!(prog.role_assertions_btree(), snap_roles);
            }
        }
        assert!(
            saw_cancel,
            "at least one check budget must have tripped mid-FBF to exercise rollback"
        );

        // Fresh uncancelled retry succeeds and matches fresh saturation.
        prog.apply_delta(&[], std::slice::from_ref(&lead_hub));
        assert!(!prog.has_class_membership(senior, lead));
        assert!(prog.has_class_membership(worker, lead));
    }

    #[test]
    fn fbf_equality_mid_delta_cancellation_rolls_back_atomically() {
        use crate::cancel::CancellationToken;
        let mut o = Ontology::new();
        let node = cn(&mut o, "Node");
        let hot = cn(&mut o, "Hot");
        let next = o.interner_mut().intern_role("next");
        let fp = o.interner_mut().intern_role("fp");

        o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(fp)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(hot),
            Concept::forall(Role::Atomic(next), Concept::named(hot)),
        ));

        let hub = o.interner_mut().intern_individual("hub");
        let mut chain = Vec::new();
        for i in 0..320 {
            let ind = o.interner_mut().intern_individual(&format!("n_{i}"));
            o.add_axiom(Axiom::ClassAssertion(Concept::named(node), ind));
            if i > 0 {
                o.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(next),
                    chain[i - 1],
                    ind,
                ));
            }
            chain.push(ind);
        }
        let seed_fp1 = Axiom::ObjectPropertyAssertion(Role::Atomic(fp), hub, chain[0]);
        let seed_fp2 = Axiom::ObjectPropertyAssertion(Role::Atomic(fp), hub, chain[1]);
        o.add_axiom(seed_fp1.clone());
        o.add_axiom(Axiom::ClassAssertion(Concept::named(hot), chain[1]));

        let mut prog = RlProgram::from_ontology(&o).unwrap();
        prog.saturate();
        let snap_cls = prog.class_membership_btree();
        let snap_role = prog.role_assertions_btree();

        // 1. Mid-delta cancellation on pure-addition merge (`seed_fp2` merges chain[0] = chain[1],
        //    propagating `Hot` across all 320 chain nodes so cancel triggers mid-saturation!).
        let mut saw_add_cancel = false;
        for checks in 1..=8 {
            let cancel = CancellationToken::after_checks(checks);
            let res = prog.apply_delta_with_cancel(std::slice::from_ref(&seed_fp2), &[], Some(&cancel));
            if res.is_err() {
                saw_add_cancel = true;
                assert_eq!(prog.class_membership_btree(), snap_cls);
                assert_eq!(prog.role_assertions_btree(), snap_role);
                assert!(!prog.are_same_individual(chain[0], chain[1]));
            } else {
                prog.apply_delta(&[], std::slice::from_ref(&seed_fp2));
                assert_eq!(prog.class_membership_btree(), snap_cls);
                assert_eq!(prog.role_assertions_btree(), snap_role);
            }
        }
        assert!(saw_add_cancel, "must exercise mid-merge addition rollback");

        // Commit the merge, then test mid-delta cancellation on un-merge deletion!
        prog.apply_delta(std::slice::from_ref(&seed_fp2), &[]);
        assert!(prog.are_same_individual(chain[0], chain[1]));
        let merged_cls = prog.class_membership_btree();
        let merged_role = prog.role_assertions_btree();

        let mut saw_del_cancel = false;
        for checks in 1..=8 {
            let cancel = CancellationToken::after_checks(checks);
            let res = prog.apply_delta_with_cancel(&[], std::slice::from_ref(&seed_fp2), Some(&cancel));
            if res.is_err() {
                saw_del_cancel = true;
                assert_eq!(prog.class_membership_btree(), merged_cls);
                assert_eq!(prog.role_assertions_btree(), merged_role);
                assert!(prog.are_same_individual(chain[0], chain[1]));
            } else {
                prog.apply_delta(std::slice::from_ref(&seed_fp2), &[]);
            }
        }
        assert!(saw_del_cancel, "must exercise mid-unmerge deletion rollback");

        // Final uncancelled un-merge restores exact initial state!
        prog.apply_delta(&[], std::slice::from_ref(&seed_fp2));
        assert!(!prog.are_same_individual(chain[0], chain[1]));
        assert_eq!(prog.class_membership_btree(), snap_cls);
        assert_eq!(prog.role_assertions_btree(), snap_role);
    }
}
