//! Phase 16b chunk 1 — planner oracle types and evaluation core.
//!
//! [PLAN.md §16 — Planner Integration / Inferred-Fact Preconditions](
//! ../../../docs/design/sroiq-reasoner/PLAN.md) lays out the goal: turn
//! the SROIQ reasoner into a service the planner can ask, "is this PDDL
//! atom true in the world I'd be in if I applied this action effect?"
//!
//! Phase 16a (already shipped) materialised the deductive closure of the
//! starting ABox up-front, then ran a vanilla PDDL planner over the
//! enlarged init-state. That handles preconditions about the initial
//! world, but loses any inference whose trigger is produced by an
//! action effect mid-search. Phase 16b adds the per-state oracle:
//! [`evaluate_precondition`] takes the original ontology snapshot plus a
//! per-state [`AboxDelta`] (the action's adds and removes), and answers
//! whether a [`PreconditionAtom`] is entailed.
//!
//! # Boundary
//!
//! This module's job is the atom-level "is X entailed?" question. PDDL's
//! closed-world / open-world handling for *negated* preconditions — the
//! `(not (P x))` case — lives at the [`crate::services::ReasonerSession`]
//! caller layer (and the `sroiq-planning` wrapper that translates PDDL
//! atoms into [`PreconditionAtom`] values). Two reasons:
//!
//! 1. The session has no privileged information about which atoms are
//!    "asserted-only" vs. "DL-derivable" — that's the wrapper's
//!    responsibility, since closed-world failure-as-negation is a
//!    PDDL-level convention.
//! 2. Open-world handling for negated class atoms reduces to "evaluate
//!    `¬C(a)` as a positive query"; for role atoms it reduces to
//!    `NegativeObjectPropertyAssertion`. Both stay positive at this
//!    layer; the wrapper picks which one to ask.
//!
//! # Adds-only fast path vs. removes fall-back
//!
//! When `delta.removes` is empty the implementation chains
//! [`CompiledOntology::extend_with_augmentation`] for each add, reusing
//! the session's compiled state. When any removes are present the
//! implementation rebuilds a fresh `Ontology` (source axioms minus
//! removed assertions plus added assertions) and recompiles. The naïve
//! rebuild is correct but slow; the docstring on
//! [`evaluate_precondition`] flags this as the chunk 4 optimisation
//! target.

use crate::input_validation::{
    validate_delta_axiom_references, validate_query_concept, validate_query_individual,
    validate_query_role,
};
use crate::reasoner::{AlchReasoner, CompiledOntology, ReasonerError};
use sroiq_syntax::{Axiom, Concept, IndividualName, Ontology, Role};
use std::sync::Arc;

/// A planning-time edit to the asserted ABox.
///
/// The precondition evaluator applies removals before additions. Session
/// updates use the cancellation and multiset rules documented on
/// [`crate::services::ReasonerSession::apply_abox_delta`]. A negative property
/// assertion is a logical denial, not a request to remove a positive assertion.
///
/// Entries may be [`Axiom::ClassAssertion`], [`Axiom::ObjectPropertyAssertion`],
/// [`Axiom::NegativeObjectPropertyAssertion`], [`Axiom::DataPropertyAssertion`]
/// [`Axiom::NegativeDataPropertyAssertion`], [`Axiom::SameIndividual`] or
/// [`Axiom::DifferentIndividuals`].
/// Other axiom shapes are rejected by the precondition evaluator with
/// [`ReasonerError::InvalidArgument`]. Literal removals match the asserted
/// lexical form, datatype and tag exactly; value aliases remain separate assertions.
/// PDDL action effects don't change the TBox; if a domain models that,
/// it falls outside Phase 16b's scope (see PLAN §16 — "Bidirectional
/// fact flow: out of scope for v2").
///
/// # Examples
///
/// ```
/// use sroiq_syntax::{Axiom, Concept, Ontology};
/// use sroiq_tableau::precondition::AboxDelta;
///
/// let mut o = Ontology::new();
/// let cheese = o.interner_mut().intern_concept("Cheese");
/// let topping0 = o.interner_mut().intern_individual("topping0");
///
/// let delta = AboxDelta {
///     adds: vec![Axiom::ClassAssertion(Concept::named(cheese), topping0)],
///     removes: vec![],
/// };
/// assert_eq!(delta.adds.len(), 1);
/// assert_eq!(delta.removes.len(), 0);
/// ```
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct AboxDelta {
    /// Supported assertions added by an action's effect.
    pub adds: Vec<Axiom>,
    /// Supported assertions removed by an action's effect.
    pub removes: Vec<Axiom>,
}

impl AboxDelta {
    /// Empty delta — the world is the original ABox unchanged. Useful as
    /// the "initial state" probe.
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    /// True iff both `adds` and `removes` are empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.adds.is_empty() && self.removes.is_empty()
    }

    /// True iff `removes` is empty — the adds-only fast path applies.
    #[must_use]
    pub fn is_adds_only(&self) -> bool {
        self.removes.is_empty()
    }
}

/// A positive ground atom asked of the oracle.
///
/// Mirrors PDDL's atom shape: unary class membership `C(a)` or binary
/// role assertion `R(a, b)`. Negated atoms are *not* expressed at this
/// layer; see the module-level docs for the rationale.
///
/// # Examples
///
/// ```
/// use sroiq_syntax::{Concept, Ontology, Role};
/// use sroiq_tableau::precondition::PreconditionAtom;
///
/// let mut o = Ontology::new();
/// let cheesy = o.interner_mut().intern_concept("CheesyPizza");
/// let pizza0 = o.interner_mut().intern_individual("pizza0");
/// let class_atom = PreconditionAtom::Class {
///     individual: pizza0,
///     concept: Concept::named(cheesy),
/// };
/// drop(class_atom);
///
/// let has_topping = o.interner_mut().intern_role("hasTopping");
/// let topping0 = o.interner_mut().intern_individual("topping0");
/// let role_atom = PreconditionAtom::Role {
///     subject: pizza0,
///     role: Role::Atomic(has_topping),
///     object: topping0,
/// };
/// drop(role_atom);
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PreconditionAtom {
    /// `C(a)` — does individual `a` belong to class `C` in every model
    /// of the ontology + delta?
    Class {
        individual: IndividualName,
        concept: Concept,
    },
    /// `R(a, b)` — is the role assertion entailed by the ontology + delta?
    /// Reduces to "is `O ∪ delta ∪ {¬R(a, b)}` inconsistent?".
    Role {
        subject: IndividualName,
        role: Role,
        object: IndividualName,
    },
}

/// Assertion shapes supported by both session updates and precondition overlays.
/// Removal uses asserted (structural) identity, not datatype value equality.
pub(crate) fn is_supported_delta_axiom(axiom: &Axiom) -> bool {
    matches!(
        axiom,
        Axiom::ClassAssertion(..)
            | Axiom::ObjectPropertyAssertion(..)
            | Axiom::NegativeObjectPropertyAssertion(..)
            | Axiom::DataPropertyAssertion(..)
            | Axiom::NegativeDataPropertyAssertion(..)
            | Axiom::SameIndividual(..)
            | Axiom::DifferentIndividuals(..)
    )
}

fn validate_delta_axiom(axiom: &Axiom) -> Result<(), ReasonerError> {
    if is_supported_delta_axiom(axiom) {
        Ok(())
    } else {
        Err(ReasonerError::InvalidArgument(format!(
            "AboxDelta entries must be class, property, or individual identity assertions, got {}",
            axiom.kind()
        )))
    }
}

/// Evaluate a precondition atom against the session's ontology extended
/// with `delta`.
///
/// Reduction strategy:
///
/// - **Class atom `C(a)`** — augment with `¬C(a)` and check the
///   resulting compiled ontology for inconsistency. Same trick the
///   existing [`crate::services::ReasonerSession::is_instance_of`] uses;
///   we reuse the augmented compile path so the session's compiled
///   state is borrowed, not recompiled.
/// - **Role atom `R(a, b)`** — augment with
///   [`Axiom::NegativeObjectPropertyAssertion`] and check for
///   inconsistency. The augmentation gets clausified into a `≤0 R.{b}`
///   constraint anchored at `a`, which clashes iff `R(a, b)` is
///   entailed.
///
/// # Adds vs. removes
///
/// - `delta.adds` is processed by chaining
///   [`CompiledOntology::extend_with_augmentation`]. Cost is
///   O(|adds| × clausifier-resume) per evaluation; the resume itself
///   is sub-linear in the TBox via the snapshot-then-mutate path
///   established in Phase 12 v2.
/// - `delta.removes` triggers a rebuild: clone the source ontology,
///   filter out the removed assertions, append the added assertions,
///   and recompile. This is correct but pays the full
///   [`CompiledOntology::compile`] cost. Phase 16b chunk 4 optimises
///   this case if it ever lands on the hot path; for now PDDL action
///   effects in the corpus are add-dominant, so the path stays cold.
///
/// # Errors
///
/// - [`ReasonerError::InvalidArgument`] if any delta axiom is not a supported
///   class, object-property, or positive/negative data-property assertion.
/// - Any error propagated from the underlying compile / saturation.
///
/// # Determinism
///
/// The verdict is byte-deterministic across runs for the same input
/// `(compiled, delta, atom)` triple. The augmentation path inherits
/// determinism from `extend_with_augmentation`; the rebuild path
/// inherits it from `CompiledOntology::compile` and the deterministic
/// `axioms()` iteration order.
pub fn evaluate_precondition(
    compiled: &Arc<CompiledOntology>,
    atom: &PreconditionAtom,
    delta: &AboxDelta,
) -> Result<bool, ReasonerError> {
    let interner = compiled.source_ontology.interner();
    for axiom in delta.adds.iter().chain(delta.removes.iter()) {
        validate_delta_axiom(axiom)?;
        validate_delta_axiom_references(interner, axiom, "evaluate_precondition delta entry")?;
    }
    match atom {
        PreconditionAtom::Class {
            individual,
            concept,
        } => {
            validate_query_individual(interner, *individual, "evaluate_precondition atom")?;
            validate_query_concept(interner, concept, "evaluate_precondition atom")?;
        }
        PreconditionAtom::Role {
            subject,
            role,
            object,
        } => {
            validate_query_role(interner, *role, "evaluate_precondition atom")?;
            validate_query_individual(interner, *subject, "evaluate_precondition atom")?;
            validate_query_individual(interner, *object, "evaluate_precondition atom")?;
        }
    }

    if delta.is_adds_only() {
        evaluate_with_augmentation(compiled, atom, &delta.adds)
    } else {
        evaluate_with_rebuild(compiled, atom, delta)
    }
}

/// Adds-only fast path: pack the `adds` plus the negated-atom probe
/// into a single batch and run one
/// [`CompiledOntology::extend_with_batch_augmentation`] pass over the
/// source.
///
/// Phase 16b adversarial #1: a per-axiom chain would clone the
/// immutable snapshot fields (clauses / plans / interest / definitions
/// / interner) once *per* extension, so a 100-add action effect would
/// pay 100× the snapshot cost. The batch path pays it once regardless
/// of `adds.len()`, which keeps allocator pressure flat as deltas grow.
fn evaluate_with_augmentation(
    compiled: &Arc<CompiledOntology>,
    atom: &PreconditionAtom,
    adds: &[Axiom],
) -> Result<bool, ReasonerError> {
    let mut batch: Vec<Axiom> = Vec::with_capacity(adds.len() + 1);
    batch.extend(adds.iter().cloned());
    batch.push(build_negated_probe(atom));
    let extended = compiled.extend_with_batch_augmentation(&batch);
    let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended));
    let consistency = reasoner.check_consistency();
    consistency.try_is_inconsistent()
}

/// Rebuild path: source ontology - removes + adds, recompile, then
/// dispatch through the augmentation probe.
fn evaluate_with_rebuild(
    compiled: &Arc<CompiledOntology>,
    atom: &PreconditionAtom,
    delta: &AboxDelta,
) -> Result<bool, ReasonerError> {
    let rebuilt = rebuild_ontology(compiled, delta)?;
    let recompiled = CompiledOntology::compile(rebuilt)?;
    let probe = build_negated_probe(atom);
    let extended = recompiled.extend_with_augmentation(probe);
    let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended));
    let consistency = reasoner.check_consistency();
    consistency.try_is_inconsistent()
}

/// Build the negated-atom axiom whose absence-of-clash means the atom
/// is entailed.
///
/// Role atoms reduce to a class question via the standard nominal
/// trick: `R(a, b)` is entailed iff `a ∈ ∃R.{b}`, so the negated probe
/// is `¬∃R.{b}(a)`. This nominal reduction uses the same universal and
/// nominal rules as the clausifier's negative object-assertion lowering.
fn build_negated_probe(atom: &PreconditionAtom) -> Axiom {
    match atom {
        PreconditionAtom::Class {
            individual,
            concept,
        } => Axiom::ClassAssertion(Concept::not(concept.clone()), *individual),
        PreconditionAtom::Role {
            subject,
            role,
            object,
        } => Axiom::ClassAssertion(
            Concept::not(Concept::exists(*role, Concept::Nominal(*object))),
            *subject,
        ),
    }
}

/// Build a fresh `Ontology` whose ABox = source.ABox - removes + adds.
/// TBox and RBox axioms are passed through unchanged.
fn rebuild_ontology(
    compiled: &Arc<CompiledOntology>,
    delta: &AboxDelta,
) -> Result<Ontology, ReasonerError> {
    let source = &compiled.source_ontology;
    // Two equality predicates so we don't churn `Vec` lookups inside the
    // hot loop. Rare-case path; correctness over micro-opt.
    let removes: Vec<&Axiom> = delta.removes.iter().collect();

    let mut rebuilt = Ontology::with_interner(source.interner().clone());
    'next_axiom: for (_, axiom) in source.axioms() {
        if is_supported_delta_axiom(axiom) {
            for remove in &removes {
                if axiom_matches(axiom, remove) {
                    continue 'next_axiom;
                }
            }
        }
        rebuilt.add_axiom(axiom.clone());
    }
    for add in &delta.adds {
        rebuilt.add_axiom(add.clone());
    }
    Ok(rebuilt)
}

/// Equality on ABox-edit axioms. `Concept` and `Role` derive `Eq`, so
/// this is a structural compare.
fn axiom_matches(a: &Axiom, b: &Axiom) -> bool {
    is_supported_delta_axiom(a) && a == b
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reasoner::CompiledOntology;
    use sroiq_syntax::{Axiom, Concept, Ontology, Role};

    fn fresh_session(o: Ontology) -> Arc<CompiledOntology> {
        Arc::new(CompiledOntology::compile(o).expect("compile"))
    }

    /// Build the canonical CheesyPizza fixture.
    ///
    /// `CheesyPizza ≡ Pizza ⊓ ∃hasTopping.Cheese`.
    /// `Pizza(pizza0)`, `Cheese(topping0)`. Without `hasTopping(pizza0,
    /// topping0)`, pizza0 is not yet a CheesyPizza; once that role
    /// assertion is added, the inference fires.
    fn cheesy_pizza_fixture() -> (
        Ontology,
        /* pizza */ IndividualName,
        /* topping */ IndividualName,
        /* role */ sroiq_syntax::RoleName,
        /* cheesy */ sroiq_syntax::ConceptName,
        /* pizza-cls */ sroiq_syntax::ConceptName,
        /* cheese-cls */ sroiq_syntax::ConceptName,
    ) {
        let ns = "http://x#";
        let mut o = Ontology::new();
        let pizza_cls = o.interner_mut().intern_concept(&format!("{ns}Pizza"));
        let cheese_cls = o.interner_mut().intern_concept(&format!("{ns}Cheese"));
        let cheesy_cls = o.interner_mut().intern_concept(&format!("{ns}CheesyPizza"));
        let has_topping = o.interner_mut().intern_role(&format!("{ns}hasTopping"));
        let pizza0 = o.interner_mut().intern_individual(&format!("{ns}pizza0"));
        let topping0 = o.interner_mut().intern_individual(&format!("{ns}topping0"));

        // Pizza ⊓ ∃hasTopping.Cheese ⊑ CheesyPizza  (one direction)
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([
                Concept::named(pizza_cls),
                Concept::exists(Role::Atomic(has_topping), Concept::named(cheese_cls)),
            ]),
            Concept::named(cheesy_cls),
        ));
        // CheesyPizza ⊑ Pizza ⊓ ∃hasTopping.Cheese (other direction)
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cheesy_cls),
            Concept::and([
                Concept::named(pizza_cls),
                Concept::exists(Role::Atomic(has_topping), Concept::named(cheese_cls)),
            ]),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza_cls), pizza0));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(cheese_cls), topping0));
        (
            o,
            pizza0,
            topping0,
            has_topping,
            cheesy_cls,
            pizza_cls,
            cheese_cls,
        )
    }

    // ---------- AboxDelta basics ------------------------------------------

    #[test]
    fn abox_delta_empty_is_empty() {
        let d = AboxDelta::empty();
        assert!(d.is_empty());
        assert!(d.is_adds_only());
    }

    #[test]
    fn abox_delta_with_adds_only_is_adds_only() {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_concept("P");
        let a = o.interner_mut().intern_individual("a");
        let d = AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::named(p), a)],
            removes: vec![],
        };
        assert!(!d.is_empty());
        assert!(d.is_adds_only());
    }

    #[test]
    fn abox_delta_with_removes_not_adds_only() {
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_concept("P");
        let a = o.interner_mut().intern_individual("a");
        let d = AboxDelta {
            adds: vec![],
            removes: vec![Axiom::ClassAssertion(Concept::named(p), a)],
        };
        assert!(!d.is_empty());
        assert!(!d.is_adds_only());
    }

    // ---------- validation ------------------------------------------------

    #[test]
    fn rejects_tbox_axiom_in_delta() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let compiled = fresh_session(o);
        let delta = AboxDelta {
            adds: vec![Axiom::SubClassOf(Concept::named(a), Concept::named(b))],
            removes: vec![],
        };
        let alice = IndividualName::from_raw(0);
        let atom = PreconditionAtom::Class {
            individual: alice,
            concept: Concept::named(a),
        };
        let err = evaluate_precondition(&compiled, &atom, &delta).unwrap_err();
        assert!(matches!(err, ReasonerError::InvalidArgument(_)));
    }

    // ---------- adds-only fast path ---------------------------------------

    #[test]
    fn class_entailed_via_added_role_assertion() {
        let (o, pizza0, topping0, has_topping, cheesy_cls, _, _) = cheesy_pizza_fixture();
        let compiled = fresh_session(o);

        // Without the action effect, pizza0 is NOT a CheesyPizza.
        let atom = PreconditionAtom::Class {
            individual: pizza0,
            concept: Concept::named(cheesy_cls),
        };
        assert!(
            !evaluate_precondition(&compiled, &atom, &AboxDelta::empty()).unwrap(),
            "pizza0 should not be a CheesyPizza without the hasTopping edge"
        );

        // Action effect: add hasTopping(pizza0, topping0). NOW pizza0 is
        // a CheesyPizza by inference.
        let delta = AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(
                Role::Atomic(has_topping),
                pizza0,
                topping0,
            )],
            removes: vec![],
        };
        assert!(
            evaluate_precondition(&compiled, &atom, &delta).unwrap(),
            "pizza0 should be a CheesyPizza after hasTopping(pizza0, topping0) is added"
        );
    }

    #[test]
    fn role_atom_entailed_via_added_assertion() {
        let (o, pizza0, topping0, has_topping, _, _, _) = cheesy_pizza_fixture();
        let compiled = fresh_session(o);

        let role_atom = PreconditionAtom::Role {
            subject: pizza0,
            role: Role::Atomic(has_topping),
            object: topping0,
        };
        // Not in the source ABox.
        assert!(
            !evaluate_precondition(&compiled, &role_atom, &AboxDelta::empty()).unwrap(),
            "hasTopping(pizza0, topping0) should not be entailed without the add"
        );
        // Add it; now it's directly asserted (and thus trivially entailed).
        let delta = AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(
                Role::Atomic(has_topping),
                pizza0,
                topping0,
            )],
            removes: vec![],
        };
        assert!(
            evaluate_precondition(&compiled, &role_atom, &delta).unwrap(),
            "hasTopping(pizza0, topping0) must be entailed once added"
        );
    }

    #[test]
    fn class_entailed_in_source_without_delta() {
        // An asserted membership is entailed under the empty delta.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
        let compiled = fresh_session(o);

        let atom = PreconditionAtom::Class {
            individual: alice,
            concept: Concept::named(person),
        };
        assert!(evaluate_precondition(&compiled, &atom, &AboxDelta::empty()).unwrap());
    }

    // ---------- removes path ---------------------------------------------

    #[test]
    fn class_no_longer_entailed_after_remove() {
        // `Person(alice)` is the only path to `(Person alice)` being
        // entailed. Removing it makes the precondition fail.
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let alice = o.interner_mut().intern_individual("alice");
        let person_assert = Axiom::ClassAssertion(Concept::named(person), alice);
        o.add_axiom(person_assert.clone());
        let compiled = fresh_session(o);

        let atom = PreconditionAtom::Class {
            individual: alice,
            concept: Concept::named(person),
        };
        let delta = AboxDelta {
            adds: vec![],
            removes: vec![person_assert],
        };
        assert!(
            !evaluate_precondition(&compiled, &atom, &delta).unwrap(),
            "Person(alice) should no longer be entailed after the assertion is removed"
        );
    }

    #[test]
    fn role_atom_dropped_by_remove() {
        let (mut o, pizza0, topping0, has_topping, _, _, _) = cheesy_pizza_fixture();
        // Pre-assert hasTopping so we can test removing it.
        let asserted = Axiom::ObjectPropertyAssertion(Role::Atomic(has_topping), pizza0, topping0);
        o.add_axiom(asserted.clone());
        let compiled = fresh_session(o);

        let atom = PreconditionAtom::Role {
            subject: pizza0,
            role: Role::Atomic(has_topping),
            object: topping0,
        };
        // Source: asserted ⇒ entailed.
        assert!(evaluate_precondition(&compiled, &atom, &AboxDelta::empty()).unwrap());

        // Delta removes the assertion.
        let delta = AboxDelta {
            adds: vec![],
            removes: vec![asserted],
        };
        assert!(
            !evaluate_precondition(&compiled, &atom, &delta).unwrap(),
            "after the role assertion is removed, the role atom should no longer be entailed"
        );
    }

    // ---------- determinism ----------------------------------------------

    #[test]
    fn precondition_evaluation_is_byte_deterministic_100_times() {
        let (o, pizza0, topping0, has_topping, cheesy_cls, _, _) = cheesy_pizza_fixture();
        let compiled = fresh_session(o);
        let atom = PreconditionAtom::Class {
            individual: pizza0,
            concept: Concept::named(cheesy_cls),
        };
        let delta = AboxDelta {
            adds: vec![Axiom::ObjectPropertyAssertion(
                Role::Atomic(has_topping),
                pizza0,
                topping0,
            )],
            removes: vec![],
        };
        let baseline = evaluate_precondition(&compiled, &atom, &delta).unwrap();
        for run in 1..100 {
            let again = evaluate_precondition(&compiled, &atom, &delta).unwrap();
            assert_eq!(
                baseline, again,
                "non-deterministic precondition verdict on run {run}"
            );
        }
    }
}
