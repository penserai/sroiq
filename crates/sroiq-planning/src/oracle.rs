//! Phase 16b chunk 2 — PDDL-shaped oracle wrapper.
//!
//! [PLAN.md §16](../../../docs/design/sroiq-reasoner/PLAN.md) sets the
//! contract: when a PDDL planner is mid-search, it needs to ask "given
//! this action effect, is this precondition true?". Phase 16b chunk 1
//! shipped the SROIQ-side answer
//! ([`sroiq_tableau::evaluate_precondition`]); chunk 2 adds the
//! translation layer between PDDL's surface vocabulary
//! (`(IsCheesy pizza0)` strings) and the SROIQ side's interned ids.
//!
//! The wrapper is [`OracleSession`]. It owns:
//!
//! - a [`ReasonerSession`] (compiled-once, query-many),
//! - a [`PddlSroiqMapping`] (concept/role/individual surface names ↔
//!   IRIs), and
//! - reverse-lookup tables built once at construction so per-query
//!   translation is O(predicate-name length), not O(|interner|).
//!
//! API shape:
//!
//! - [`OracleSession::evaluate`] takes a [`PlannerLiteral`] (positive or
//!   negative atom) plus a [`PlannerDelta`] (PDDL-shaped action effect),
//!   and returns a `bool`.
//! - PDDL's closed-world / open-world semantics for negated atoms is
//!   surfaced via [`NegationMode`] on the session. The default
//!   ([`NegationMode::ClosedWorld`]) matches PDDL's negation-as-failure
//!   convention; opt in to [`NegationMode::OpenWorld`] if your domain
//!   requires the reasoner to *prove* the negation.
//!
//! # Open-world negation for role atoms
//!
//! `(not (R x y))` under [`NegationMode::OpenWorld`] reduces to "is
//! `¬∃R.{y}(x)` entailed?" — the same nominal trick the *positive*
//! role-atom path uses internally. Both class and role negations are
//! supported in both modes; the only artefact of the original
//! limitation is the legacy [`OracleError::OpenWorldRoleNegationUnsupported`]
//! variant, kept for ABI stability but no longer produced.
//!
//! # Boundary with the materialiser
//!
//! Phase 16a's [`crate::materialise_planning_facts`] computes the
//! deductive closure *up-front* for the initial state. Phase 16b's
//! oracle answers per-state queries against the original ontology +
//! per-action-effect deltas. The two are complementary: a planner can
//! seed `:init` with the chunk-2 closure (cheap pre-compute), then use
//! the oracle to evaluate preconditions whose truth depends on
//! mid-search effects.

use crate::{PddlSroiqMapping, PlannerFact, default_local_name};
use sroiq_syntax::{Axiom, Concept, ConceptName, IndividualName, Role, RoleName};
use sroiq_tableau::{
    AboxDelta, PreconditionAtom, ReasonerError, ReasonerSession,
    precondition::evaluate_precondition,
};
use std::collections::BTreeMap;

/// Closed- vs. open-world handling for negative literals.
///
/// PDDL's stock semantics is closed-world: a `(not (P x))` precondition
/// is satisfied iff `P(x)` is *not* entailed. DL's open-world semantics
/// requires `¬P(x)` to be *positively* entailed before
/// `(not (P x))` is satisfied; the gap matters in domains where
/// "absence of evidence" is not "evidence of absence".
///
/// # Examples
///
/// ```
/// use sroiq_planning::NegationMode;
/// // Default — what the average PDDL domain expects.
/// let mode: NegationMode = Default::default();
/// assert_eq!(mode, NegationMode::ClosedWorld);
/// ```
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum NegationMode {
    /// PDDL convention: `(not (P x))` ⇔ `P(x)` is not entailed.
    #[default]
    ClosedWorld,
    /// DL convention: `(not (P x))` ⇔ `¬P(x)` is entailed.
    OpenWorld,
}

/// A PDDL ground literal — positive or negated atom.
///
/// Wraps [`PlannerFact`] so call sites that need to express "the
/// precondition `(not (IsCheesy ?p))` is satisfied" can hand a single
/// value to [`OracleSession::evaluate`] without splitting the
/// positive/negative cases at every call site.
///
/// # Examples
///
/// ```
/// use sroiq_planning::{PlannerFact, PlannerLiteral};
/// let fact = PlannerFact { predicate: "IsCheesy".into(), args: vec!["pizza0".into()] };
/// let positive = PlannerLiteral::Positive(fact.clone());
/// let negative = PlannerLiteral::Negative(fact);
/// drop((positive, negative));
/// ```
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum PlannerLiteral {
    Positive(PlannerFact),
    Negative(PlannerFact),
}

/// PDDL-shaped action effect: ground atoms added or removed by an
/// effect.
///
/// Mirrors [`sroiq_tableau::AboxDelta`] one rung up the stack — every
/// entry is a [`PlannerFact`] (predicate + object names), not yet
/// translated into SROIQ atoms. [`OracleSession::evaluate`] performs
/// the translation.
///
/// # Examples
///
/// ```
/// use sroiq_planning::{PlannerDelta, PlannerFact};
/// let add_topping = PlannerFact {
///     predicate: "hasTopping".into(),
///     args: vec!["pizza0".into(), "topping0".into()],
/// };
/// let delta = PlannerDelta { adds: vec![add_topping], removes: vec![] };
/// assert_eq!(delta.adds.len(), 1);
/// ```
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PlannerDelta {
    pub adds: Vec<PlannerFact>,
    pub removes: Vec<PlannerFact>,
}

impl PlannerDelta {
    /// True iff both `adds` and `removes` are empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.adds.is_empty() && self.removes.is_empty()
    }
}

/// Translation / query errors specific to the planner oracle.
///
/// Lifted out of [`ReasonerError`] so callers can decide how to handle
/// "predicate `(P x)` doesn't map to anything in this ontology" without
/// confusing it with reasoning failures.
#[derive(Debug)]
pub enum OracleError {
    /// A PDDL predicate name didn't map back to any interned concept or
    /// role. Usually means the planner domain is using a vocabulary
    /// that wasn't registered in the [`PddlSroiqMapping`].
    UnknownPredicate { predicate: String, arity: usize },
    /// A PDDL object name didn't map back to any interned individual.
    UnknownObject { object: String },
    /// A planner literal didn't have the right arity (must be 1 or 2).
    BadArity(usize),
    /// Legacy variant from the chunk-2 era when open-world role
    /// negation was unimplemented. Adversarial review #2 closed that
    /// gap (`¬R(x, y)` reduces to `¬∃R.{y}(x)` via the same nominal
    /// trick used for positive role atoms), so this variant is no
    /// longer produced. Kept for ABI stability and so existing match
    /// arms don't have to be rewritten.
    OpenWorldRoleNegationUnsupported,
    /// Two distinct concepts/roles/individuals would map to the same
    /// PDDL surface name under the supplied [`PddlSroiqMapping`].
    /// Resolve by registering an explicit override on one of them.
    AmbiguousMapping { name: String, kind: &'static str },
    /// Underlying reasoner failure (compile error, cancellation, etc.).
    Reasoner(ReasonerError),
}

impl From<ReasonerError> for OracleError {
    fn from(err: ReasonerError) -> Self {
        Self::Reasoner(err)
    }
}

/// Oracle wrapper that gives a PDDL planner direct access to the SROIQ
/// reasoner over a per-state delta.
///
/// Construction (`OracleSession::new`) walks the session's interner once
/// to build reverse-lookup tables (predicate name → `ConceptName` /
/// `RoleName`, object name → `IndividualName`). After that, every
/// `evaluate` call is O(arity × hash-lookup) on the translation side,
/// so the dominant cost is the underlying reasoner saturation.
///
/// # Examples
///
/// ```
/// use sroiq_planning::{NegationMode, OracleSession, PddlSroiqMapping, PlannerDelta, PlannerFact, PlannerLiteral};
/// use sroiq_syntax::{Axiom, Concept, Ontology, Role};
/// use sroiq_tableau::ReasonerSession;
///
/// let mut o = Ontology::new();
/// let pizza = o.interner_mut().intern_concept("Pizza");
/// let cheese = o.interner_mut().intern_concept("Cheese");
/// let cheesy = o.interner_mut().intern_concept("CheesyPizza");
/// let has_topping = o.interner_mut().intern_role("hasTopping");
/// let p = o.interner_mut().intern_individual("p");
/// let t = o.interner_mut().intern_individual("t");
/// o.add_axiom(Axiom::SubClassOf(
///     Concept::and([
///         Concept::named(pizza),
///         Concept::exists(Role::Atomic(has_topping), Concept::named(cheese)),
///     ]),
///     Concept::named(cheesy),
/// ));
/// o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), p));
/// o.add_axiom(Axiom::ClassAssertion(Concept::named(cheese), t));
///
/// let session = ReasonerSession::from_ontology(o).unwrap();
/// let oracle = OracleSession::new(session, PddlSroiqMapping::new()).unwrap();
///
/// let cheesy_pred = PlannerFact { predicate: "CheesyPizza".into(), args: vec!["p".into()] };
///
/// // Empty delta — pizza isn't yet a CheesyPizza.
/// assert!(!oracle.evaluate(&PlannerLiteral::Positive(cheesy_pred.clone()), &PlannerDelta::default()).unwrap());
///
/// // Action effect adds the topping edge → inference fires.
/// let delta = PlannerDelta {
///     adds: vec![PlannerFact { predicate: "hasTopping".into(), args: vec!["p".into(), "t".into()] }],
///     removes: vec![],
/// };
/// assert!(oracle.evaluate(&PlannerLiteral::Positive(cheesy_pred.clone()), &delta).unwrap());
///
/// // Negation under closed-world: `(not CheesyPizza)` becomes `!evaluate(CheesyPizza)`.
/// assert!(oracle.evaluate(&PlannerLiteral::Negative(cheesy_pred), &PlannerDelta::default()).unwrap());
/// ```
#[derive(Debug)]
pub struct OracleSession {
    session: ReasonerSession,
    mapping: PddlSroiqMapping,
    /// Reverse lookup: PDDL predicate → SROIQ concept.
    concept_by_predicate: BTreeMap<String, ConceptName>,
    /// Reverse lookup: PDDL predicate → SROIQ role.
    role_by_predicate: BTreeMap<String, RoleName>,
    /// Reverse lookup: PDDL object → SROIQ individual.
    individual_by_object: BTreeMap<String, IndividualName>,
    /// Closed- vs. open-world handling for `Negative` literals. Default
    /// is [`NegationMode::ClosedWorld`].
    negation_mode: NegationMode,
}

impl OracleSession {
    /// Build the wrapper, computing reverse-lookup tables from the
    /// session's interner.
    ///
    /// Walks every interned concept / role / individual once;
    /// total work is O(|interner|). Two distinct concepts (or roles, or
    /// individuals) that collapse to the same PDDL surface name under
    /// `mapping` cause [`OracleError::AmbiguousMapping`] — the wrapper
    /// can't tell which one to pick at query time, so we surface the
    /// ambiguity at construction.
    pub fn new(session: ReasonerSession, mapping: PddlSroiqMapping) -> Result<Self, OracleError> {
        let interner = &session.compiled().clausifier_state.interner;

        // Reverse lookup: every public name → PDDL predicate via the
        // mapping. Detect collisions so a domain-vocabulary clash
        // doesn't silently masquerade as the wrong concept.
        let mut concept_by_predicate: BTreeMap<String, ConceptName> = BTreeMap::new();
        for idx in 0..interner.concept_count() {
            let name = ConceptName::from_raw(idx as u32);
            if !interner.is_public_concept(name) {
                continue;
            }
            let predicate = mapping.concept_to_predicate(name, interner);
            if let Some(existing) = concept_by_predicate.insert(predicate.clone(), name)
                && existing != name
            {
                return Err(OracleError::AmbiguousMapping {
                    name: predicate,
                    kind: "concept",
                });
            }
        }

        let mut role_by_predicate: BTreeMap<String, RoleName> = BTreeMap::new();
        for idx in 0..interner.role_count() {
            let name = RoleName::from_raw(idx as u32);
            if !interner.is_public_role(name) {
                continue;
            }
            let predicate = mapping.role_to_predicate(name, interner);
            if let Some(existing) = role_by_predicate.insert(predicate.clone(), name)
                && existing != name
            {
                return Err(OracleError::AmbiguousMapping {
                    name: predicate,
                    kind: "role",
                });
            }
        }

        let mut individual_by_object: BTreeMap<String, IndividualName> = BTreeMap::new();
        for idx in 0..interner.individual_count() {
            let name = IndividualName::from_raw(idx as u32);
            // Anonymous source objects participate in reasoning, but only
            // named individuals are addressable by the planner. Spelling is
            // not identity: public IRIs can have generated-looking labels.
            if !interner.is_named_individual(name) {
                continue;
            }
            let object = mapping.individual_to_object(name, interner);
            if let Some(existing) = individual_by_object.insert(object.clone(), name)
                && existing != name
            {
                return Err(OracleError::AmbiguousMapping {
                    name: object,
                    kind: "individual",
                });
            }
        }

        // Default-name fallback: if a PDDL fact uses, say, `Pizza` and
        // the mapping wasn't registered for that IRI, the loop above
        // already handles it because `concept_to_predicate` falls back
        // to `default_local_name`. So no additional bookkeeping needed.
        let _ = default_local_name;

        Ok(Self {
            session,
            mapping,
            concept_by_predicate,
            role_by_predicate,
            individual_by_object,
            negation_mode: NegationMode::default(),
        })
    }

    /// Override the negation policy. Default: [`NegationMode::ClosedWorld`].
    #[must_use]
    pub fn with_negation_mode(mut self, mode: NegationMode) -> Self {
        self.negation_mode = mode;
        self
    }

    /// Borrow the underlying [`ReasonerSession`] for callers that want
    /// to ask SROIQ-level questions directly.
    #[must_use]
    pub fn session(&self) -> &ReasonerSession {
        &self.session
    }

    /// Borrow the [`PddlSroiqMapping`] this oracle was built with.
    #[must_use]
    pub fn mapping(&self) -> &PddlSroiqMapping {
        &self.mapping
    }

    /// Borrow the active [`NegationMode`].
    #[must_use]
    pub fn negation_mode(&self) -> NegationMode {
        self.negation_mode
    }

    /// Evaluate a planner literal under a planner-shaped delta.
    ///
    /// Translates each entry of `delta` to a SROIQ-side
    /// [`AboxDelta`], translates `lit` to a [`PreconditionAtom`], and
    /// dispatches through the reasoner.
    ///
    /// # When to prefer the batch / pre-translated alternatives
    ///
    /// - If you're checking many literals against the SAME planner
    ///   delta (e.g. all preconditions of one action against one
    ///   state), use [`Self::evaluate_many`]: it translates the
    ///   delta once and reuses it across every literal.
    /// - If you already hold a pre-translated [`AboxDelta`], call
    ///   [`Self::evaluate_with_abox_delta`] directly. The PDDL→SROIQ
    ///   translation step takes a single hash-map lookup per atom
    ///   argument and is cheap, but in tight planner loops it adds up.
    ///
    /// # Errors
    ///
    /// - [`OracleError::UnknownPredicate`] / [`OracleError::UnknownObject`]
    ///   if the literal or delta references a name that wasn't interned
    ///   in the source ontology.
    /// - [`OracleError::OpenWorldRoleNegationUnsupported`] under
    ///   [`NegationMode::OpenWorld`] for negated role atoms.
    /// - [`OracleError::Reasoner`] for any error propagated from the
    ///   underlying reasoner (compile, cancellation, etc.).
    pub fn evaluate(
        &self,
        lit: &PlannerLiteral,
        delta: &PlannerDelta,
    ) -> Result<bool, OracleError> {
        let abox_delta = self.translate_delta(delta)?;
        self.evaluate_with_abox_delta(lit, &abox_delta)
    }

    /// Phase 16b polish — batch evaluation against a single delta.
    ///
    /// Translates `delta` once, then evaluates each `literals[i]`
    /// against the resulting [`AboxDelta`]. Returns one verdict per
    /// literal in the same order. If any individual evaluation
    /// errors, the whole call short-circuits with that error.
    ///
    /// This is the right primitive for a planner that's checking
    /// every precondition of an action against the same state, or
    /// fanning out a goal-test over a candidate set of literals.
    /// Saves N−1 redundant `translate_delta` calls compared to a
    /// loop of [`Self::evaluate`].
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_planning::{OracleSession, PddlSroiqMapping, PlannerDelta, PlannerFact, PlannerLiteral};
    /// use sroiq_syntax::{Axiom, Concept, Ontology};
    /// use sroiq_tableau::ReasonerSession;
    ///
    /// let mut o = Ontology::new();
    /// let person = o.interner_mut().intern_concept("Person");
    /// let alice = o.interner_mut().intern_individual("alice");
    /// o.add_axiom(Axiom::ClassAssertion(Concept::named(person), alice));
    /// let session = ReasonerSession::from_ontology(o).unwrap();
    /// let oracle = OracleSession::new(session, PddlSroiqMapping::new()).unwrap();
    ///
    /// let lits = vec![
    ///     PlannerLiteral::Positive(PlannerFact { predicate: "Person".into(), args: vec!["alice".into()] }),
    ///     PlannerLiteral::Negative(PlannerFact { predicate: "Person".into(), args: vec!["alice".into()] }),
    /// ];
    /// let verdicts = oracle.evaluate_many(&lits, &PlannerDelta::default()).unwrap();
    /// assert_eq!(verdicts, vec![true, false]);
    /// ```
    pub fn evaluate_many(
        &self,
        literals: &[PlannerLiteral],
        delta: &PlannerDelta,
    ) -> Result<Vec<bool>, OracleError> {
        let abox_delta = self.translate_delta(delta)?;
        let mut out = Vec::with_capacity(literals.len());
        for lit in literals {
            out.push(self.evaluate_with_abox_delta(lit, &abox_delta)?);
        }
        Ok(out)
    }

    /// Evaluate a planner literal against an already-translated
    /// [`AboxDelta`]. Skips the PDDL→SROIQ translation step. Useful
    /// when the caller is amortising the translation across many
    /// queries (use [`Self::translate_delta`] to obtain the
    /// `AboxDelta`).
    ///
    /// Same error / negation contract as [`Self::evaluate`].
    pub fn evaluate_with_abox_delta(
        &self,
        lit: &PlannerLiteral,
        abox_delta: &AboxDelta,
    ) -> Result<bool, OracleError> {
        match lit {
            PlannerLiteral::Positive(fact) => {
                let atom = self.translate_atom(fact)?;
                Ok(self.session.evaluate_precondition(&atom, abox_delta)?)
            }
            PlannerLiteral::Negative(fact) => match self.negation_mode {
                NegationMode::ClosedWorld => {
                    let atom = self.translate_atom(fact)?;
                    Ok(!self.session.evaluate_precondition(&atom, abox_delta)?)
                }
                NegationMode::OpenWorld => self.evaluate_open_world_negation(fact, abox_delta),
            },
        }
    }

    /// Open-world negation: positive entailment of `¬P`.
    ///
    /// Both arities reduce to a class-level entailment via the same
    /// nominal trick the SROIQ-side oracle uses for *positive* role
    /// atoms (chunk 1):
    ///
    /// - Class atom `(P x)` → ask `¬P(x)` via
    ///   [`PreconditionAtom::Class`] with `Concept::not(P)`.
    /// - Role atom `(R x y)` → ask `¬∃R.{y}(x)` via
    ///   [`PreconditionAtom::Class`] with
    ///   `Concept::not(Concept::exists(R, Concept::Nominal(y)))`. The
    ///   probe inside [`evaluate_precondition`] negates the concept
    ///   one more time, so the eventual augmentation axiom is
    ///   `∃R.{y}(x)`; if `O ∪ delta ∪ {∃R.{y}(x)}` is inconsistent
    ///   then `¬∃R.{y}(x)` — i.e. `¬R(x, y)` — is entailed.
    ///
    /// (Adversarial review #2 closed the prior "role atoms unsupported
    /// in OpenWorld" cliff: the symmetry was already there in the
    /// SROIQ layer, so the wrapper just needed to use it.)
    fn evaluate_open_world_negation(
        &self,
        fact: &PlannerFact,
        abox_delta: &AboxDelta,
    ) -> Result<bool, OracleError> {
        match fact.args.len() {
            1 => {
                let individual = self.lookup_individual(&fact.args[0])?;
                let concept = self.lookup_concept(&fact.predicate, fact.args.len())?;
                let negated = PreconditionAtom::Class {
                    individual,
                    concept: Concept::not(Concept::named(concept)),
                };
                Ok(evaluate_precondition(
                    self.session.compiled(),
                    &negated,
                    abox_delta,
                )?)
            }
            2 => {
                let subject = self.lookup_individual(&fact.args[0])?;
                let object = self.lookup_individual(&fact.args[1])?;
                let role = self.lookup_role(&fact.predicate)?;
                let negated = PreconditionAtom::Class {
                    individual: subject,
                    concept: Concept::not(Concept::exists(
                        Role::Atomic(role),
                        Concept::Nominal(object),
                    )),
                };
                Ok(evaluate_precondition(
                    self.session.compiled(),
                    &negated,
                    abox_delta,
                )?)
            }
            other => Err(OracleError::BadArity(other)),
        }
    }

    /// Translate a [`PlannerDelta`] into [`AboxDelta`] by resolving
    /// every fact's predicate and object names.
    ///
    /// Public so callers that hold the same delta across many
    /// [`Self::evaluate_with_abox_delta`] calls can amortise the
    /// translation cost themselves. For the common case of "many
    /// literals against one delta" use [`Self::evaluate_many`]
    /// instead — it does the translation once internally.
    pub fn translate_delta(&self, delta: &PlannerDelta) -> Result<AboxDelta, OracleError> {
        let mut adds = Vec::with_capacity(delta.adds.len());
        for fact in &delta.adds {
            adds.push(self.translate_fact_to_axiom(fact)?);
        }
        let mut removes = Vec::with_capacity(delta.removes.len());
        for fact in &delta.removes {
            removes.push(self.translate_fact_to_axiom(fact)?);
        }
        Ok(AboxDelta { adds, removes })
    }

    /// Translate a [`PlannerFact`] into the matching [`PreconditionAtom`].
    fn translate_atom(&self, fact: &PlannerFact) -> Result<PreconditionAtom, OracleError> {
        match fact.args.len() {
            1 => {
                let individual = self.lookup_individual(&fact.args[0])?;
                let concept = self.lookup_concept(&fact.predicate, 1)?;
                Ok(PreconditionAtom::Class {
                    individual,
                    concept: Concept::named(concept),
                })
            }
            2 => {
                let subject = self.lookup_individual(&fact.args[0])?;
                let object = self.lookup_individual(&fact.args[1])?;
                let role = self.lookup_role(&fact.predicate)?;
                Ok(PreconditionAtom::Role {
                    subject,
                    role: Role::Atomic(role),
                    object,
                })
            }
            other => Err(OracleError::BadArity(other)),
        }
    }

    /// Translate a [`PlannerFact`] into the matching ABox [`Axiom`] —
    /// `ClassAssertion` for arity 1, `ObjectPropertyAssertion` for
    /// arity 2.
    fn translate_fact_to_axiom(&self, fact: &PlannerFact) -> Result<Axiom, OracleError> {
        match fact.args.len() {
            1 => {
                let individual = self.lookup_individual(&fact.args[0])?;
                let concept = self.lookup_concept(&fact.predicate, 1)?;
                Ok(Axiom::ClassAssertion(Concept::named(concept), individual))
            }
            2 => {
                let subject = self.lookup_individual(&fact.args[0])?;
                let object = self.lookup_individual(&fact.args[1])?;
                let role = self.lookup_role(&fact.predicate)?;
                Ok(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(role),
                    subject,
                    object,
                ))
            }
            other => Err(OracleError::BadArity(other)),
        }
    }

    fn lookup_concept(&self, predicate: &str, arity: usize) -> Result<ConceptName, OracleError> {
        self.concept_by_predicate
            .get(predicate)
            .copied()
            .ok_or_else(|| OracleError::UnknownPredicate {
                predicate: predicate.to_string(),
                arity,
            })
    }

    fn lookup_role(&self, predicate: &str) -> Result<RoleName, OracleError> {
        self.role_by_predicate
            .get(predicate)
            .copied()
            .ok_or_else(|| OracleError::UnknownPredicate {
                predicate: predicate.to_string(),
                arity: 2,
            })
    }

    fn lookup_individual(&self, object: &str) -> Result<IndividualName, OracleError> {
        self.individual_by_object
            .get(object)
            .copied()
            .ok_or_else(|| OracleError::UnknownObject {
                object: object.to_string(),
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{Axiom, Concept, Ontology, Role};
    use sroiq_tableau::ReasonerSession;

    /// Build the canonical CheesyPizza fixture. Same shape as the
    /// chunk-1 SROIQ-level test.
    fn build_cheesy_fixture() -> Ontology {
        let mut o = Ontology::new();
        let pizza = o.interner_mut().intern_concept("Pizza");
        let cheese = o.interner_mut().intern_concept("Cheese");
        let cheesy = o.interner_mut().intern_concept("CheesyPizza");
        let has_topping = o.interner_mut().intern_role("hasTopping");
        let p = o.interner_mut().intern_individual("p");
        let t = o.interner_mut().intern_individual("t");
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([
                Concept::named(pizza),
                Concept::exists(Role::Atomic(has_topping), Concept::named(cheese)),
            ]),
            Concept::named(cheesy),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(cheesy),
            Concept::and([
                Concept::named(pizza),
                Concept::exists(Role::Atomic(has_topping), Concept::named(cheese)),
            ]),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), p));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(cheese), t));
        o
    }

    fn build_oracle(o: Ontology) -> OracleSession {
        let session = ReasonerSession::from_ontology(o).expect("compile");
        OracleSession::new(session, PddlSroiqMapping::new()).expect("build oracle")
    }

    fn cheesy_fact() -> PlannerFact {
        PlannerFact {
            predicate: "CheesyPizza".into(),
            args: vec!["p".into()],
        }
    }

    fn has_topping_fact() -> PlannerFact {
        PlannerFact {
            predicate: "hasTopping".into(),
            args: vec!["p".into(), "t".into()],
        }
    }

    // ---------- positive evaluation ---------------------------------------

    #[test]
    fn positive_class_atom_entailed_via_delta() {
        let oracle = build_oracle(build_cheesy_fixture());
        // Empty delta: not yet a CheesyPizza.
        assert!(
            !oracle
                .evaluate(
                    &PlannerLiteral::Positive(cheesy_fact()),
                    &PlannerDelta::default()
                )
                .unwrap()
        );
        // Add the topping; CheesyPizza inference fires.
        let delta = PlannerDelta {
            adds: vec![has_topping_fact()],
            removes: vec![],
        };
        assert!(
            oracle
                .evaluate(&PlannerLiteral::Positive(cheesy_fact()), &delta)
                .unwrap()
        );
    }

    #[test]
    fn positive_role_atom_entailed_via_delta() {
        let oracle = build_oracle(build_cheesy_fixture());
        // Without the add, hasTopping(p,t) isn't asserted or inferred.
        assert!(
            !oracle
                .evaluate(
                    &PlannerLiteral::Positive(has_topping_fact()),
                    &PlannerDelta::default()
                )
                .unwrap()
        );
        // Add it; trivially entailed.
        let delta = PlannerDelta {
            adds: vec![has_topping_fact()],
            removes: vec![],
        };
        assert!(
            oracle
                .evaluate(&PlannerLiteral::Positive(has_topping_fact()), &delta)
                .unwrap()
        );
    }

    // ---------- negation: closed-world (default) --------------------------

    #[test]
    fn negative_class_atom_under_closed_world_negates_positive() {
        let oracle = build_oracle(build_cheesy_fixture());
        // Empty delta: NOT a CheesyPizza ⇒ closed-world (not CheesyPizza) is true.
        assert!(
            oracle
                .evaluate(
                    &PlannerLiteral::Negative(cheesy_fact()),
                    &PlannerDelta::default()
                )
                .unwrap()
        );
        // After the add: IS a CheesyPizza ⇒ (not CheesyPizza) is false.
        let delta = PlannerDelta {
            adds: vec![has_topping_fact()],
            removes: vec![],
        };
        assert!(
            !oracle
                .evaluate(&PlannerLiteral::Negative(cheesy_fact()), &delta)
                .unwrap()
        );
    }

    // ---------- negation: open-world --------------------------------------

    #[test]
    fn negative_class_atom_under_open_world_requires_proof() {
        let mut o = Ontology::new();
        let cheese = o.interner_mut().intern_concept("Cheese");
        let pizza = o.interner_mut().intern_concept("Pizza");
        let p = o.interner_mut().intern_individual("p");
        // Pizza ⊑ ¬Cheese. (Disjoint via subclass-of-negation.)
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::not(Concept::named(cheese)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), p));
        let oracle = build_oracle(o).with_negation_mode(NegationMode::OpenWorld);

        let cheese_p = PlannerFact {
            predicate: "Cheese".into(),
            args: vec!["p".into()],
        };
        // Open-world: `¬Cheese(p)` IS entailed (because Pizza ⊑ ¬Cheese
        // and Pizza(p)). So `(not Cheese p)` is true.
        assert!(
            oracle
                .evaluate(
                    &PlannerLiteral::Negative(cheese_p),
                    &PlannerDelta::default()
                )
                .unwrap()
        );
    }

    #[test]
    fn negative_class_atom_under_open_world_returns_false_when_not_proved() {
        // No disjointness axiom — so `¬Cheese(p)` is NOT entailed even
        // though `Cheese(p)` isn't either (true open-world: absence of
        // evidence is not evidence of absence).
        let mut o = Ontology::new();
        let _cheese = o.interner_mut().intern_concept("Cheese");
        let pizza = o.interner_mut().intern_concept("Pizza");
        let p = o.interner_mut().intern_individual("p");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), p));
        let oracle = build_oracle(o).with_negation_mode(NegationMode::OpenWorld);

        let cheese_p = PlannerFact {
            predicate: "Cheese".into(),
            args: vec!["p".into()],
        };
        assert!(
            !oracle
                .evaluate(
                    &PlannerLiteral::Negative(cheese_p),
                    &PlannerDelta::default()
                )
                .unwrap()
        );
    }

    #[test]
    fn negative_role_atom_under_open_world_returns_false_when_not_proved() {
        // Adversarial review #2: previously errored. Now it should
        // resolve via `¬∃hasTopping.{t}(p)` — but no disjointness or
        // functional-property axiom forces that, so the negation is
        // NOT entailed (true open-world: absence of evidence ≠
        // evidence of absence). Verdict: false.
        let oracle =
            build_oracle(build_cheesy_fixture()).with_negation_mode(NegationMode::OpenWorld);
        assert!(
            !oracle
                .evaluate(
                    &PlannerLiteral::Negative(has_topping_fact()),
                    &PlannerDelta::default()
                )
                .unwrap(),
            "without a disjointness/functional axiom, open-world (not (R x y)) must be false"
        );
    }

    #[test]
    fn negative_role_atom_under_open_world_returns_true_when_proved() {
        // Force the role-negation to be ENTAILED via a ∀-range axiom:
        //   Pizza ⊑ ∀hasTopping.⊥
        // means a Pizza individual has NO hasTopping successors. With
        // Pizza(p) asserted, hasTopping(p, t) for any t would force
        // ⊥(t) — a clash. So `¬hasTopping(p, t)` is entailed.
        //
        // Reduction inside the wrapper: open-world (not (hasTopping p t))
        // becomes "is `¬∃hasTopping.{t}(p)` entailed?" — which inside
        // `evaluate_precondition` augments with `∃hasTopping.{t}(p)`.
        // The ∃-rule mints a successor x with hasTopping(p, x), x ∈ {t};
        // ∀hasTopping.⊥ propagates ⊥ to x → clash.
        let mut o = Ontology::new();
        let pizza = o.interner_mut().intern_concept("Pizza");
        let has_topping = o.interner_mut().intern_role("hasTopping");
        let p = o.interner_mut().intern_individual("p");
        let _t = o.interner_mut().intern_individual("t");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(pizza),
            Concept::forall(Role::Atomic(has_topping), Concept::Bottom),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), p));
        let oracle = build_oracle(o).with_negation_mode(NegationMode::OpenWorld);

        let lit = PlannerLiteral::Negative(PlannerFact {
            predicate: "hasTopping".into(),
            args: vec!["p".into(), "t".into()],
        });
        assert!(
            oracle.evaluate(&lit, &PlannerDelta::default()).unwrap(),
            "under Pizza ⊑ ∀hasTopping.⊥ and Pizza(p), ¬hasTopping(p,t) IS entailed"
        );
    }

    // ---------- error paths ----------------------------------------------

    #[test]
    fn unknown_predicate_returns_unknown_predicate_error() {
        let oracle = build_oracle(build_cheesy_fixture());
        let bad = PlannerFact {
            predicate: "DoesNotExist".into(),
            args: vec!["p".into()],
        };
        let err = oracle
            .evaluate(&PlannerLiteral::Positive(bad), &PlannerDelta::default())
            .unwrap_err();
        assert!(matches!(err, OracleError::UnknownPredicate { .. }));
    }

    #[test]
    fn unknown_object_returns_unknown_object_error() {
        let oracle = build_oracle(build_cheesy_fixture());
        let bad = PlannerFact {
            predicate: "CheesyPizza".into(),
            args: vec!["does-not-exist".into()],
        };
        let err = oracle
            .evaluate(&PlannerLiteral::Positive(bad), &PlannerDelta::default())
            .unwrap_err();
        assert!(matches!(err, OracleError::UnknownObject { .. }));
    }

    #[test]
    fn bad_arity_returns_bad_arity_error() {
        let oracle = build_oracle(build_cheesy_fixture());
        let bad = PlannerFact {
            predicate: "ZeroArity".into(),
            args: vec![],
        };
        let err = oracle
            .evaluate(&PlannerLiteral::Positive(bad), &PlannerDelta::default())
            .unwrap_err();
        assert!(matches!(err, OracleError::BadArity(0)));
    }

    // ---------- batch / pre-translated APIs (Phase 16b polish) ------------

    #[test]
    fn evaluate_many_returns_one_verdict_per_literal_in_order() {
        let oracle = build_oracle(build_cheesy_fixture());
        let lits = vec![
            PlannerLiteral::Positive(cheesy_fact()),
            PlannerLiteral::Positive(has_topping_fact()),
            PlannerLiteral::Negative(cheesy_fact()),
        ];
        // Empty delta — pizza is NOT a CheesyPizza yet, hasTopping is
        // not asserted.
        let verdicts = oracle
            .evaluate_many(&lits, &PlannerDelta::default())
            .unwrap();
        assert_eq!(verdicts, vec![false, false, true]);
    }

    #[test]
    fn evaluate_many_propagates_first_error() {
        let oracle = build_oracle(build_cheesy_fixture());
        // Mix a valid positive with a literal whose predicate is
        // unknown. The valid one comes first; the unknown one should
        // error.
        let lits = vec![
            PlannerLiteral::Positive(cheesy_fact()),
            PlannerLiteral::Positive(PlannerFact {
                predicate: "DoesNotExist".into(),
                args: vec!["p".into()],
            }),
        ];
        let err = oracle
            .evaluate_many(&lits, &PlannerDelta::default())
            .unwrap_err();
        assert!(matches!(err, OracleError::UnknownPredicate { .. }));
    }

    #[test]
    fn evaluate_with_abox_delta_matches_evaluate() {
        let oracle = build_oracle(build_cheesy_fixture());
        let delta = PlannerDelta {
            adds: vec![has_topping_fact()],
            removes: vec![],
        };
        let abox = oracle.translate_delta(&delta).unwrap();
        let lit = PlannerLiteral::Positive(cheesy_fact());
        assert_eq!(
            oracle.evaluate(&lit, &delta).unwrap(),
            oracle.evaluate_with_abox_delta(&lit, &abox).unwrap(),
            "translated and untranslated paths must agree"
        );
    }

    #[test]
    fn evaluate_many_amortises_translation() {
        // Smoke test: evaluate_many over N literals should produce the
        // same N verdicts that N separate evaluate calls produce.
        let oracle = build_oracle(build_cheesy_fixture());
        let delta = PlannerDelta {
            adds: vec![has_topping_fact()],
            removes: vec![],
        };
        let lits = vec![
            PlannerLiteral::Positive(cheesy_fact()),
            PlannerLiteral::Positive(has_topping_fact()),
            PlannerLiteral::Negative(cheesy_fact()),
        ];
        let batch = oracle.evaluate_many(&lits, &delta).unwrap();
        let one_at_a_time: Vec<bool> = lits
            .iter()
            .map(|l| oracle.evaluate(l, &delta).unwrap())
            .collect();
        assert_eq!(batch, one_at_a_time);
    }

    // ---------- mapping override path -------------------------------------

    #[test]
    fn mapping_override_propagates_to_lookup() {
        let mut o = Ontology::new();
        let pizza = o.interner_mut().intern_concept("http://x/Pizza");
        let alice = o.interner_mut().intern_individual("http://x/alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), alice));

        let mut mapping = PddlSroiqMapping::new();
        mapping
            .map_concept("http://x/Pizza", "is-pizza")
            .map_individual("http://x/alice", "alice0");

        let session = ReasonerSession::from_ontology(o).unwrap();
        let oracle = OracleSession::new(session, mapping).unwrap();

        // The override surface name resolves; the default-local-name
        // path doesn't.
        let by_override = PlannerFact {
            predicate: "is-pizza".into(),
            args: vec!["alice0".into()],
        };
        assert!(
            oracle
                .evaluate(
                    &PlannerLiteral::Positive(by_override),
                    &PlannerDelta::default()
                )
                .unwrap()
        );

        let by_default_name = PlannerFact {
            predicate: "Pizza".into(),
            args: vec!["alice0".into()],
        };
        assert!(matches!(
            oracle.evaluate(
                &PlannerLiteral::Positive(by_default_name),
                &PlannerDelta::default()
            ),
            Err(OracleError::UnknownPredicate { .. })
        ));
    }
}
