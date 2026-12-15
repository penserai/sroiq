//! Minimal justification finding (PLAN §5.3).
//!
//! A *justification* for an entailment `O ⊨ ψ` is a subset `J ⊆ O`
//! such that `J ⊨ ψ`. A *minimal* justification is one whose every
//! proper subset fails to entail `ψ` — there's no axiom in `J` that
//! can be removed without losing the entailment.
//!
//! Phase 5's [`Proof::used_axioms`] already produces *some* superset
//! of a justification (every input axiom cited in the proof DAG).
//! This module shrinks that to a single minimal justification (linear
//! minimisation) and to *all* minimal justifications (Reiter's
//! Hitting Set Tree algorithm, 1987).
//!
//! ## Linear minimisation
//!
//! Take the candidate set `J`. For each axiom `α ∈ J`, evaluate the
//! entailment over `O \ {α}`; if it still holds, `α` is unnecessary
//! and can be dropped. Iterate until removing any axiom breaks
//! entailment. Cost: `|J|` reasoner runs. Always returns *one*
//! minimal justification.
//!
//! ## Hitting Set Tree (Reiter 1987)
//!
//! To enumerate every minimal justification:
//! 1. Run the reasoner; if entailed, get a justification `J₀`.
//! 2. For each `α ∈ J₀`, recurse on `O \ {α}` to find more
//!    justifications. The "hitting set" of axioms removed along the
//!    path forms a candidate minimal justification of the
//!    *non-entailment* of `ψ`.
//! 3. Closed branches (entailment lost) yield a new minimal
//!    justification (the complement of the hitting set, intersected
//!    with `J₀`).
//! 4. Prune branches via early-pruning lemma: if the current hitting
//!    set is a superset of any previously closed hitting set, prune.
//!
//! See Horridge's PhD thesis (Manchester, 2011) for the modern
//! treatment with explanation rendering.

use crate::cancel::CancellationToken;
use crate::explanation::{Proof, format_axiom_canonical, format_axiom_id};
use crate::reasoner::{AlchReasoner, ReasonerError};
use crate::services::{
    ReasonerSession, explain_inconsistency, explain_instance, explain_named_subsumption,
    explain_subsumption, explain_unsatisfiability, is_instance_of, is_named_subsumed_by,
    is_satisfiable, is_subsumed_by,
};
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology};
use std::collections::BTreeSet;

/// A high-level entailment query. Used by minimisation and HSDT to
/// re-evaluate the same question against pruned subsets of the
/// ontology.
#[derive(Clone, Debug)]
pub enum EntailmentQuery {
    /// `O` is itself inconsistent.
    Inconsistency,
    /// `concept` is unsatisfiable in `O`.
    Unsatisfiability(Concept),
    /// `sub ⊑ sup` holds in `O`.
    Subsumption { sub: Concept, sup: Concept },
    /// `sub ⊑ sup` between two atomic concept names.
    NamedSubsumption { sub: ConceptName, sup: ConceptName },
    /// `concept(individual)` holds in `O`.
    Instance {
        individual: IndividualName,
        concept: Concept,
    },
}

impl EntailmentQuery {
    /// Run the reasoner and report whether the entailment holds.
    pub fn evaluate(&self, ontology: &Ontology) -> Result<bool, ReasonerError> {
        match self {
            Self::Inconsistency => {
                let mut reasoner = AlchReasoner::new(ontology.clone())?;
                reasoner.check_consistency().try_is_inconsistent()
            }
            Self::Unsatisfiability(c) => Ok(!is_satisfiable(ontology, c)?.try_is_satisfiable()?),
            Self::Subsumption { sub, sup } => is_subsumed_by(ontology, sub, sup)?.try_holds(),
            Self::NamedSubsumption { sub, sup } => {
                is_named_subsumed_by(ontology, *sub, *sup)?.try_holds()
            }
            Self::Instance {
                individual,
                concept,
            } => is_instance_of(ontology, *individual, concept),
        }
    }

    /// Run the reasoner and return a proof of the entailment, or
    /// `None` if it doesn't hold.
    pub fn explain(&self, ontology: &Ontology) -> Result<Option<Proof>, ReasonerError> {
        match self {
            Self::Inconsistency => explain_inconsistency(ontology),
            Self::Unsatisfiability(c) => explain_unsatisfiability(ontology, c),
            Self::Subsumption { sub, sup } => explain_subsumption(ontology, sub, sup),
            Self::NamedSubsumption { sub, sup } => explain_named_subsumption(ontology, *sub, *sup),
            Self::Instance {
                individual,
                concept,
            } => explain_instance(ontology, *individual, concept),
        }
    }

    /// Session-configured and cancellation-aware sibling of [`Self::evaluate`].
    pub fn evaluate_in_session(
        &self,
        session: &ReasonerSession,
        token: &CancellationToken,
    ) -> Result<bool, ReasonerError> {
        match self {
            Self::Inconsistency => session
                .check_consistency_with_cancel(token)
                .map_err(ReasonerError::from)?
                .try_is_inconsistent(),
            Self::Unsatisfiability(c) => Ok(!session
                .is_satisfiable_with_cancel(c, token)?
                .try_is_satisfiable()?),
            Self::Subsumption { sub, sup } => session
                .is_subsumed_by_with_cancel(sub, sup, token)?
                .try_holds(),
            Self::NamedSubsumption { sub, sup } => session
                .is_named_subsumed_by_with_cancel(*sub, *sup, token)?
                .try_holds(),
            Self::Instance {
                individual,
                concept,
            } => session.is_instance_of_with_cancel(*individual, concept, token),
        }
    }

    /// Session-configured and cancellation-aware sibling of [`Self::explain`].
    pub fn explain_in_session(
        &self,
        session: &ReasonerSession,
        token: &CancellationToken,
    ) -> Result<Option<Proof>, ReasonerError> {
        match self {
            Self::Inconsistency => session.explain_inconsistency_with_cancel(token),
            Self::Unsatisfiability(c) => session.explain_unsatisfiability_with_cancel(c, token),
            Self::Subsumption { sub, sup } => {
                session.explain_subsumption_with_cancel(sub, sup, token)
            }
            Self::NamedSubsumption { sub, sup } => {
                session.explain_named_subsumption_with_cancel(*sub, *sup, token)
            }
            Self::Instance {
                individual,
                concept,
            } => session.explain_instance_with_cancel(*individual, concept, token),
        }
    }
}

// ---------------------------------------------------------------- one-shot

/// Find one minimal justification for `query` against `ontology`,
/// or `None` if `query` does not hold.
///
/// Implementation: take [`Proof::source_axiom_ids`] as the initial
/// candidate, then linearly drop each axiom and re-test the
/// entailment over the remainder. Anything droppable wasn't part of
/// any minimal justification including this one. Returns the
/// irreducible kernel.
///
/// **Determinism**: axioms are tried in [`AxiomId`] order, so the
/// returned justification is the one that prefers keeping
/// lower-numbered axioms. The set itself is sorted via
/// [`BTreeSet`].
pub fn find_one_minimal_justification(
    ontology: &Ontology,
    query: &EntailmentQuery,
) -> Result<Option<BTreeSet<AxiomId>>, ReasonerError> {
    find_one_minimal_justification_with_cancel(ontology, query, &CancellationToken::new())
}

/// Cancellation-aware sibling of [`find_one_minimal_justification`].
pub fn find_one_minimal_justification_with_cancel(
    ontology: &Ontology,
    query: &EntailmentQuery,
    token: &CancellationToken,
) -> Result<Option<BTreeSet<AxiomId>>, ReasonerError> {
    find_one_minimal_justification_configured(
        ontology,
        query,
        token,
        |sub, tok| {
            let session = ReasonerSession::from_ontology(sub.clone())?;
            query.evaluate_in_session(&session, tok)
        },
        |sub, tok| {
            let session = ReasonerSession::from_ontology(sub.clone())?;
            query.explain_in_session(&session, tok)
        },
    )
}

pub(crate) fn find_one_minimal_justification_configured(
    ontology: &Ontology,
    query: &EntailmentQuery,
    token: &CancellationToken,
    mut evaluate: impl FnMut(&Ontology, &CancellationToken) -> Result<bool, ReasonerError>,
    mut explain: impl FnMut(&Ontology, &CancellationToken) -> Result<Option<Proof>, ReasonerError>,
) -> Result<Option<BTreeSet<AxiomId>>, ReasonerError> {
    if token.is_cancelled() {
        return Err(ReasonerError::Cancelled);
    }
    let _ = query;
    let Some(proof) = explain(ontology, token)? else {
        return Ok(None);
    };
    let mut candidate: BTreeSet<AxiomId> = proof.source_axiom_ids(ontology);
    let to_try: Vec<AxiomId> = candidate
        .iter()
        .copied()
        .filter(|id| !matches!(ontology.axiom(*id), Some(Axiom::DatatypeDefinition(..))))
        .collect();
    for axiom_id in to_try {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        // Try removing it. If entailment still holds, drop it.
        candidate.remove(&axiom_id);
        let pruned = ontology_with_subset(ontology, &candidate);
        let still_holds = evaluate(&pruned, token)?;
        if !still_holds {
            // Necessary — put it back.
            candidate.insert(axiom_id);
        }
    }
    retain_required_datatype_definitions(ontology, &mut candidate);
    Ok(Some(candidate))
}

fn retain_required_datatype_definitions(ontology: &Ontology, candidate: &mut BTreeSet<AxiomId>) {
    let non_definitions = candidate
        .iter()
        .copied()
        .filter(|id| !matches!(ontology.axiom(*id), Some(Axiom::DatatypeDefinition(..))))
        .collect::<BTreeSet<_>>();
    let required = crate::explanation::datatype_definition_dependencies(ontology, &non_definitions);
    candidate.retain(|id| {
        !matches!(ontology.axiom(*id), Some(Axiom::DatatypeDefinition(..))) || required.contains(id)
    });
    candidate.extend(required);
}

// ------------------------------------------------------------- HSDT (all)

/// Find every minimal justification for `query`, up to `max_count`.
///
/// Implements Reiter's Hitting Set Tree algorithm: at each node, run
/// the reasoner over the ontology with the path's hitting set
/// removed. If entailment holds, harvest a (locally minimal)
/// justification; recurse on each axiom in it. If entailment fails,
/// the path's hitting set is itself a minimal justification of
/// non-entailment for that branch — close it. Track closed hitting
/// sets and prune any branch whose hitting set is a superset (the
/// "early pruning" lemma), plus deduplicate visited hitting-set states
/// so distinct path permutations never re-explore the same subtree.
///
/// Stops once `max_count` distinct minimal justifications have been
/// found (a guard against pathological cases — the worst-case
/// number of minimal justifications is exponential in the size of
/// the ontology).
pub fn find_all_minimal_justifications(
    ontology: &Ontology,
    query: &EntailmentQuery,
    max_count: usize,
) -> Result<Vec<BTreeSet<AxiomId>>, ReasonerError> {
    find_all_minimal_justifications_with_cancel(
        ontology,
        query,
        max_count,
        &CancellationToken::new(),
    )
}

/// Cancellation-aware sibling of [`find_all_minimal_justifications`].
pub fn find_all_minimal_justifications_with_cancel(
    ontology: &Ontology,
    query: &EntailmentQuery,
    max_count: usize,
    token: &CancellationToken,
) -> Result<Vec<BTreeSet<AxiomId>>, ReasonerError> {
    find_all_minimal_justifications_configured(
        ontology,
        query,
        max_count,
        token,
        |sub, tok| {
            let session = ReasonerSession::from_ontology(sub.clone())?;
            query.evaluate_in_session(&session, tok)
        },
        |sub, tok| {
            let session = ReasonerSession::from_ontology(sub.clone())?;
            query.explain_in_session(&session, tok)
        },
    )
}

pub(crate) fn find_all_minimal_justifications_configured(
    ontology: &Ontology,
    query: &EntailmentQuery,
    max_count: usize,
    token: &CancellationToken,
    mut evaluate: impl FnMut(&Ontology, &CancellationToken) -> Result<bool, ReasonerError>,
    mut explain: impl FnMut(&Ontology, &CancellationToken) -> Result<Option<Proof>, ReasonerError>,
) -> Result<Vec<BTreeSet<AxiomId>>, ReasonerError> {
    if token.is_cancelled() {
        return Err(ReasonerError::Cancelled);
    }
    if max_count == 0 {
        return Ok(Vec::new());
    }
    let mut justifications: Vec<BTreeSet<AxiomId>> = Vec::new();
    let mut closed_hitting_sets: Vec<BTreeSet<AxiomId>> = Vec::new();
    let mut visited_hitting_sets: BTreeSet<BTreeSet<AxiomId>> = BTreeSet::new();
    let initial_hitting: BTreeSet<AxiomId> = BTreeSet::new();
    let scope = query_module_axioms(ontology, query);
    let mut ctx = HsdtContext {
        ontology,
        scope: scope.as_ref(),
        token,
        evaluate: &mut evaluate,
        explain: &mut explain,
        justifications: &mut justifications,
        closed_hitting_sets: &mut closed_hitting_sets,
        visited_hitting_sets: &mut visited_hitting_sets,
        max_count,
    };
    expand_hsdt(&mut ctx, initial_hitting)?;
    justifications.sort();
    justifications.dedup();
    Ok(justifications)
}

struct HsdtContext<'a, Eval, Expl> {
    ontology: &'a Ontology,
    scope: Option<&'a BTreeSet<AxiomId>>,
    token: &'a CancellationToken,
    evaluate: &'a mut Eval,
    explain: &'a mut Expl,
    justifications: &'a mut Vec<BTreeSet<AxiomId>>,
    closed_hitting_sets: &'a mut Vec<BTreeSet<AxiomId>>,
    visited_hitting_sets: &'a mut BTreeSet<BTreeSet<AxiomId>>,
    max_count: usize,
}

fn expand_hsdt<Eval, Expl>(
    ctx: &mut HsdtContext<'_, Eval, Expl>,
    hitting: BTreeSet<AxiomId>,
) -> Result<(), ReasonerError>
where
    Eval: FnMut(&Ontology, &CancellationToken) -> Result<bool, ReasonerError>,
    Expl: FnMut(&Ontology, &CancellationToken) -> Result<Option<Proof>, ReasonerError>,
{
    if ctx.token.is_cancelled() {
        return Err(ReasonerError::Cancelled);
    }
    if ctx.justifications.len() >= ctx.max_count {
        return Ok(());
    }
    if !ctx.visited_hitting_sets.insert(hitting.clone()) {
        return Ok(());
    }
    if ctx
        .closed_hitting_sets
        .iter()
        .any(|prior| prior.is_subset(&hitting))
    {
        return Ok(());
    }
    let kept: BTreeSet<AxiomId> = match ctx.scope {
        Some(module) => module
            .iter()
            .copied()
            .filter(|id| !hitting.contains(id))
            .collect(),
        None => (0..ctx.ontology.len() as u32)
            .map(AxiomId::from_raw)
            .filter(|id| !hitting.contains(id))
            .collect(),
    };
    let pruned = ontology_with_subset(ctx.ontology, &kept);

    let Some(proof) = (ctx.explain)(&pruned, ctx.token)? else {
        ctx.closed_hitting_sets.push(hitting);
        return Ok(());
    };
    let raw: BTreeSet<AxiomId> = proof.source_axiom_ids(&pruned);
    let minimal = minimise_over_configured(&pruned, raw, ctx.token, ctx.evaluate)?;
    if !ctx.justifications.contains(&minimal) {
        ctx.justifications.push(minimal.clone());
        if ctx.justifications.len() >= ctx.max_count {
            return Ok(());
        }
    }
    let to_try: Vec<AxiomId> = minimal
        .iter()
        .copied()
        .filter(|id| !matches!(ctx.ontology.axiom(*id), Some(Axiom::DatatypeDefinition(..))))
        .collect();
    for axiom_id in to_try {
        if ctx.token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let mut next_hitting = hitting.clone();
        next_hitting.insert(axiom_id);
        expand_hsdt(ctx, next_hitting)?;
        if ctx.justifications.len() >= ctx.max_count {
            return Ok(());
        }
    }
    Ok(())
}

/// ⊥-module scope for `query` — the axiom set every minimal
/// justification must lie within (locality-based modules are
/// justification-preserving for entailments over their seed
/// signature). `None` = no narrowing possible.
fn query_module_axioms(ontology: &Ontology, query: &EntailmentQuery) -> Option<BTreeSet<AxiomId>> {
    use crate::locality::{Signature, extract_module};
    let mut sig = Signature::new();
    match query {
        // Inconsistency has no signature seed — any axiom can matter.
        EntailmentQuery::Inconsistency => return None,
        EntailmentQuery::Unsatisfiability(c) => {
            sig.extend_with_axiom(&Axiom::SubClassOf(c.clone(), Concept::Top));
        }
        EntailmentQuery::Subsumption { sub, sup } => {
            sig.extend_with_axiom(&Axiom::SubClassOf(sub.clone(), sup.clone()));
        }
        EntailmentQuery::NamedSubsumption { sub, sup } => {
            sig.add_concept(*sub);
            sig.add_concept(*sup);
        }
        EntailmentQuery::Instance {
            individual,
            concept,
        } => {
            sig.add_individual(*individual);
            sig.extend_with_axiom(&Axiom::SubClassOf(concept.clone(), Concept::Top));
        }
    }
    Some(extract_module(ontology, sig).axioms)
}

/// Linear minimisation of `candidate` over `ontology`.
fn minimise_over_configured<Eval>(
    ontology: &Ontology,
    candidate: BTreeSet<AxiomId>,
    token: &CancellationToken,
    evaluate: &mut Eval,
) -> Result<BTreeSet<AxiomId>, ReasonerError>
where
    Eval: FnMut(&Ontology, &CancellationToken) -> Result<bool, ReasonerError>,
{
    let mut current = candidate;
    let to_try: Vec<AxiomId> = current
        .iter()
        .copied()
        .filter(|id| !matches!(ontology.axiom(*id), Some(Axiom::DatatypeDefinition(..))))
        .collect();
    for axiom_id in to_try {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        current.remove(&axiom_id);
        let pruned = ontology_with_subset(ontology, &current);
        let still_holds = evaluate(&pruned, token)?;
        if !still_holds {
            current.insert(axiom_id);
        }
    }
    retain_required_datatype_definitions(ontology, &mut current);
    Ok(current)
}

// ---------------------------------------------------------------- rendering

/// Format a justification as multiline readable text.
///
/// One axiom per line, in [`AxiomId`] order, using the same
/// short-name + Unicode-DL conventions as [`Proof::render`]. The
/// returned string is empty for an empty justification (e.g., a
/// query that holds vacuously without any input axioms).
///
/// ```text
/// axiom #0: A ⊑ B
/// axiom #1: B ⊑ C
/// ```
pub fn render_justification(ontology: &Ontology, justification: &BTreeSet<AxiomId>) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    for &id in justification {
        let _ = writeln!(out, "{}", format_axiom_id(id, ontology));
    }
    out
}

/// Format a justification as sorted, position-independent multiline text.
///
/// Unlike [`render_justification`], positional `axiom #N:` prefixes are omitted
/// and lines are sorted lexicographically so the output is byte-identical
/// across arbitrary axiom permutations and edit/retract histories.
#[must_use]
pub fn render_canonical_justification(
    ontology: &Ontology,
    justification: &BTreeSet<AxiomId>,
) -> String {
    use std::fmt::Write as _;
    let mut lines: Vec<String> = justification
        .iter()
        .filter_map(|&id| format_axiom_canonical(id, ontology))
        .collect();
    lines.sort();
    let mut out = String::new();
    for line in lines {
        let _ = writeln!(out, "{line}");
    }
    out
}

/// Project a list of justifications onto a canonical, order-invariant set of
/// sorted rendered-axiom vectors.
#[must_use]
pub fn canonical_justification_set(
    ontology: &Ontology,
    justifications: &[BTreeSet<AxiomId>],
) -> BTreeSet<Vec<String>> {
    justifications
        .iter()
        .map(|just| {
            let mut lines: Vec<String> = just
                .iter()
                .filter_map(|&id| format_axiom_canonical(id, ontology))
                .collect();
            lines.sort();
            lines
        })
        .collect()
}

// ---------------------------------------------------------------- helpers

/// Build a fresh [`Ontology`] containing exactly the axioms in
/// `included`, in their original order, with **AxiomId positions
/// preserved** by padding excluded slots with `⊤ ⊑ ⊤` tautologies.
///
/// The clausifier constant-folds `⊤ ⊑ ⊤` to nothing, so the no-ops
/// have zero runtime cost — but they keep the surviving axioms at
/// their original positions, which matters for HSDT: hitting-set
/// recursion extends with the *original* AxiomId values, and
/// post-recursion minimisation reports its results in the same
/// numbering space.
pub(crate) fn ontology_with_subset(original: &Ontology, included: &BTreeSet<AxiomId>) -> Ontology {
    let interner = original.interner().clone();
    let mut subset = Ontology::with_interner(interner);
    let placeholder = Axiom::SubClassOf(Concept::Top, Concept::Top);
    for (id, axiom) in original.axioms() {
        if included.contains(&id) {
            subset.add_axiom(axiom.clone());
        } else {
            subset.add_axiom(placeholder.clone());
        }
    }
    subset
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::Axiom;

    fn cn(o: &mut Ontology, name: &str) -> ConceptName {
        o.interner_mut().intern_concept(name)
    }

    fn ind(o: &mut Ontology, name: &str) -> IndividualName {
        o.interner_mut().intern_individual(name)
    }

    #[test]
    fn render_justification_resolves_axiom_text() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        let q = EntailmentQuery::NamedSubsumption { sub: a, sup: c };
        let just = find_one_minimal_justification(&o, &q).unwrap().unwrap();
        let text = render_justification(&o, &just);
        assert!(text.contains("axiom #0: A ⊑ B"), "{text}");
        assert!(text.contains("axiom #1: B ⊑ C"), "{text}");
    }

    #[test]
    fn render_empty_justification_yields_empty_string() {
        let o = Ontology::new();
        let empty: BTreeSet<AxiomId> = BTreeSet::new();
        assert_eq!(render_justification(&o, &empty), "");
    }

    #[test]
    fn no_justification_when_query_does_not_hold() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let q = EntailmentQuery::NamedSubsumption { sub: a, sup: b };
        assert!(find_one_minimal_justification(&o, &q).unwrap().is_none());
    }

    #[test]
    fn linear_minimisation_drops_irrelevant_axioms() {
        // Three GCIs; only two are needed to prove A ⊑ C.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b))); // 0
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c))); // 1
        // Irrelevant axiom about an unrelated concept.
        o.add_axiom(Axiom::SubClassOf(Concept::named(d), Concept::named(c))); // 2
        let q = EntailmentQuery::NamedSubsumption { sub: a, sup: c };
        let just = find_one_minimal_justification(&o, &q).unwrap().unwrap();
        assert_eq!(just.len(), 2);
        assert!(just.contains(&AxiomId::from_raw(0)));
        assert!(just.contains(&AxiomId::from_raw(1)));
    }

    #[test]
    fn linear_minimisation_handles_inconsistency() {
        // Direct inconsistency: A(alice) and ¬A(alice).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let alice = ind(&mut o, "alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice)); //   0
        o.add_axiom(Axiom::ClassAssertion(
            Concept::not(Concept::named(a)),
            alice,
        )); //                                                              1
        // Decoy: an irrelevant subclass axiom.
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c))); // 2
        let just = find_one_minimal_justification(&o, &EntailmentQuery::Inconsistency)
            .unwrap()
            .unwrap();
        assert_eq!(just.len(), 2);
        assert!(just.contains(&AxiomId::from_raw(0)));
        assert!(just.contains(&AxiomId::from_raw(1)));
        assert!(!just.contains(&AxiomId::from_raw(2)));
    }

    #[test]
    fn hsdt_finds_both_independent_justifications() {
        // Two independent ways to prove A ⊑ ⊥ — that is, A is
        // unsatisfiable. The HSDT should enumerate both.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        // Path 1: A ⊑ B, A ⊑ ¬B  ⇒  A ⊑ ⊥
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b))); //                 0
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::not(Concept::named(b)),
        )); //                                                                                    1
        // Path 2: A ⊑ C, A ⊑ ¬C  ⇒  A ⊑ ⊥
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c))); //                 2
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::not(Concept::named(c)),
        )); //                                                                                    3
        let q = EntailmentQuery::Unsatisfiability(Concept::named(a));
        let justs = find_all_minimal_justifications(&o, &q, 8).unwrap();
        // Expect at least two minimal justifications: {0, 1} and {2, 3}.
        let just_01: BTreeSet<AxiomId> = [AxiomId::from_raw(0), AxiomId::from_raw(1)]
            .into_iter()
            .collect();
        let just_23: BTreeSet<AxiomId> = [AxiomId::from_raw(2), AxiomId::from_raw(3)]
            .into_iter()
            .collect();
        assert!(justs.contains(&just_01), "found {justs:?}");
        assert!(justs.contains(&just_23), "found {justs:?}");
    }

    #[test]
    fn hsdt_respects_max_count() {
        // Same shape as above; ask for only 1 justification.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::not(Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::not(Concept::named(c)),
        ));
        let q = EntailmentQuery::Unsatisfiability(Concept::named(a));
        let justs = find_all_minimal_justifications(&o, &q, 1).unwrap();
        assert_eq!(justs.len(), 1);
    }
}
