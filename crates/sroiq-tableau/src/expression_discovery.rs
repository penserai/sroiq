//! Bounded expression proposals, certified against an unchanged source.
//!
//! Completion motifs propose expressions only. Every published consequence
//! receives a fresh refutation and a second refutation over original source
//! support, with expansion provenance (`SourceOrigins`) and certificate
//! supports lifted back to original source axiom IDs. This is semantic replay,
//! not an independent proof checker. Count budgets do not promise hard
//! deadlines or bound transient solver memory; cooperative cancellation tokens
//! are observed at every reasoner checkpoint.

mod harvest;

use crate::cancel::CancellationToken;
use crate::closure_discovery::{SupportVerification, same_snapshot};
use crate::explanation::Proof;
use crate::justification::ontology_with_subset;
use crate::proof::ProofConclusion;
use crate::reasoner::{AlchReasoner, Consistency, ReasonerError};
use crate::services::ReasonerSession;
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, IndividualName, Ontology, Role};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub use harvest::{canonical_expression, expression_cost, expression_key, modal_depth};

/// Consequences use only the original class, role and individual vocabulary.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum ExpressionConsequence {
    Subsumption {
        sub: Concept,
        sup: Concept,
    },
    Instance {
        individual: IndividualName,
        class: Concept,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExpressionDiscoveryOptions {
    pub max_contexts: usize,
    pub max_features_per_context: usize,
    pub max_expressions: usize,
    pub max_candidates: usize,
    pub max_reasoner_calls: usize,
    pub max_results: usize,
    pub max_retained_proof_nodes: usize,
    /// May lower the grammar's hard cost ceiling of twelve.
    pub max_expression_cost: usize,
    /// May lower the grammar's hard modal depth ceiling of two.
    pub max_modal_depth: usize,
}

impl Default for ExpressionDiscoveryOptions {
    fn default() -> Self {
        Self {
            max_contexts: 128,
            max_features_per_context: 32,
            max_expressions: 512,
            max_candidates: 2_048,
            max_reasoner_calls: 4_096,
            max_results: 128,
            max_retained_proof_nodes: 200_000,
            max_expression_cost: 12,
            max_modal_depth: 2,
        }
    }
}

/// Shared counted budget; optional naming and support-indexed retention use the
/// same counter semantics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpressionBudget {
    pub max_reasoner_calls: usize,
    pub max_retained_proof_nodes: usize,
    pub reasoner_calls: usize,
    pub retained_proof_nodes: usize,
    pub reasoner_call_limit_reached: bool,
    pub proof_node_limit_reached: bool,
}

impl ExpressionBudget {
    pub fn new(max_reasoner_calls: usize, max_retained_proof_nodes: usize) -> Self {
        Self {
            max_reasoner_calls,
            max_retained_proof_nodes,
            reasoner_calls: 0,
            retained_proof_nodes: 0,
            reasoner_call_limit_reached: false,
            proof_node_limit_reached: false,
        }
    }

    pub fn consume_call(&mut self) -> bool {
        if self.reasoner_calls >= self.max_reasoner_calls {
            self.reasoner_call_limit_reached = true;
            false
        } else {
            self.reasoner_calls += 1;
            true
        }
    }

    pub fn remaining_proof_nodes(&self) -> usize {
        self.max_retained_proof_nodes
            .saturating_sub(self.retained_proof_nodes)
    }

    pub fn retain_proofs(&mut self, nodes: usize) -> bool {
        if nodes > self.remaining_proof_nodes() {
            self.proof_node_limit_reached = true;
            false
        } else {
            self.retained_proof_nodes += nodes;
            true
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum ExpressionOrigin {
    Source,
    ClassContext(ConceptName),
    IndividualContext(IndividualName),
    RoleRewrite,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpressionCandidate {
    pub expression: Concept,
    pub cost: usize,
    pub modal_depth: usize,
    pub origins: Vec<ExpressionOrigin>,
}

#[derive(Clone, Debug)]
pub struct VerifiedExpressionClosure {
    pub consequence: ExpressionConsequence,
    pub support: BTreeSet<AxiomId>,
    /// Both proof ontologies include their explicitly appended denial.
    pub proof: Proof,
    pub replay_proof: Proof,
    certified_consequence: ExpressionConsequence,
    certified_support: BTreeSet<AxiomId>,
    source: Arc<Ontology>,
}

impl VerifiedExpressionClosure {
    /// The immutable claim accepted by discovery/rebinding, independent of
    /// mutable diagnostic/export fields. Conservative naming and support
    /// indexing use only this claim.
    pub fn certified_consequence(&self) -> &ExpressionConsequence {
        &self.certified_consequence
    }

    /// The immutable original-source support accepted by discovery/rebinding.
    pub fn certified_support(&self) -> &BTreeSet<AxiomId> {
        &self.certified_support
    }

    pub fn matches_source(&self, source: &Ontology) -> bool {
        same_snapshot(&self.source, source)
    }

    pub(crate) fn source_arc(&self) -> &Arc<Ontology> {
        &self.source
    }

    pub(crate) fn from_rebound(
        consequence: ExpressionConsequence,
        support: BTreeSet<AxiomId>,
        proof: Proof,
        replay_proof: Proof,
        source: Arc<Ontology>,
    ) -> Self {
        Self {
            certified_consequence: consequence.clone(),
            certified_support: support.clone(),
            consequence,
            support,
            proof,
            replay_proof,
            source,
        }
    }

    /// Verify the current claim/support against the exact original snapshot.
    /// Mutable proof fields are not authenticated by this semantic replay.
    pub fn verify_against(&self, source: &Ontology) -> Result<SupportVerification, ReasonerError> {
        self.verify_against_with_cancel(source, None)
    }

    /// Cancellation-aware sibling of [`Self::verify_against`].
    pub fn verify_against_with_cancel(
        &self,
        source: &Ontology,
        cancel: Option<&CancellationToken>,
    ) -> Result<SupportVerification, ReasonerError> {
        check_cancel(cancel)?;
        if !same_snapshot(&self.source, source) {
            return Ok(SupportVerification::SnapshotMismatch);
        }
        if !valid_query(source, &self.consequence)
            || self.support.iter().any(|id| source.axiom(*id).is_none())
        {
            return Ok(SupportVerification::InvalidSupport);
        }
        let mut base = AlchReasoner::new(source.clone())?;
        match check_consistency(&mut base, cancel)? {
            Consistency::Inconsistent => return Ok(SupportVerification::InconsistentBase),
            Consistency::Unknown => return Ok(SupportVerification::Unknown),
            Consistency::Consistent => {}
        }
        let subset = ontology_with_subset(source, &self.support);
        Ok(
            match refute_with_cancel(&subset, &self.consequence, usize::MAX, cancel)? {
                Refutation::Proved(_) => SupportVerification::Verified,
                Refutation::Countermodel => SupportVerification::NotEntailed,
                Refutation::Unknown | Refutation::ProofLimit => SupportVerification::Unknown,
                Refutation::MissingProof => SupportVerification::MissingProof,
            },
        )
    }
}

#[derive(Clone, Debug)]
pub struct ExpressionDiscoveryReport {
    pub base_consistency: Consistency,
    pub base_checked: bool,
    pub expressions: Vec<ExpressionCandidate>,
    pub closures: Vec<VerifiedExpressionClosure>,
    pub budget: ExpressionBudget,
    pub contexts_considered: usize,
    pub candidates_considered: usize,
    pub non_entailments: usize,
    pub unknown_candidates: usize,
    pub missing_proofs: usize,
    pub replay_failures: usize,
    pub unsatisfiable_antecedents: usize,
    pub unknown_antecedents: usize,
    pub trivial_consequences: usize,
    pub context_limit_reached: bool,
    pub feature_limit_reached: bool,
    pub expression_limit_reached: bool,
    pub candidate_limit_reached: bool,
    pub result_limit_reached: bool,
    source: Arc<Ontology>,
}

impl ExpressionDiscoveryReport {
    /// Exhaustion of this configured harvesting procedure, never all logical
    /// expression consequences. Limit flags record actual omitted work.
    pub fn complete(&self) -> bool {
        self.base_checked
            && self.base_consistency == Consistency::Consistent
            && !self.context_limit_reached
            && !self.feature_limit_reached
            && !self.expression_limit_reached
            && !self.candidate_limit_reached
            && !self.result_limit_reached
            && !self.budget.reasoner_call_limit_reached
            && !self.budget.proof_node_limit_reached
            && self.unknown_candidates == 0
            && self.unknown_antecedents == 0
            && self.missing_proofs == 0
            && self.replay_failures == 0
    }

    pub fn matches_source(&self, source: &Ontology) -> bool {
        same_snapshot(&self.source, source)
    }

    pub(crate) fn source_arc(&self) -> &Arc<Ontology> {
        &self.source
    }

    fn new(source: Arc<Ontology>, options: ExpressionDiscoveryOptions) -> Self {
        Self {
            base_consistency: Consistency::Unknown,
            base_checked: false,
            expressions: Vec::new(),
            closures: Vec::new(),
            budget: ExpressionBudget::new(
                options.max_reasoner_calls,
                options.max_retained_proof_nodes,
            ),
            contexts_considered: 0,
            candidates_considered: 0,
            non_entailments: 0,
            unknown_candidates: 0,
            missing_proofs: 0,
            replay_failures: 0,
            unsatisfiable_antecedents: 0,
            unknown_antecedents: 0,
            trivial_consequences: 0,
            context_limit_reached: false,
            feature_limit_reached: false,
            expression_limit_reached: false,
            candidate_limit_reached: false,
            result_limit_reached: false,
            source,
        }
    }
}

/// Counted eligibility checks return a distinct limit/unknown outcome.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExpressionCheck {
    Yes,
    No,
    Unknown,
    Limit,
}

pub(crate) fn check_cancel(cancel: Option<&CancellationToken>) -> Result<(), ReasonerError> {
    if cancel.is_some_and(CancellationToken::is_cancelled) {
        Err(ReasonerError::from(crate::cancel::Cancelled))
    } else {
        Ok(())
    }
}

pub(crate) fn check_consistency(
    reasoner: &mut AlchReasoner,
    cancel: Option<&CancellationToken>,
) -> Result<Consistency, ReasonerError> {
    match cancel {
        Some(token) => reasoner
            .check_consistency_with_cancel(token)
            .map_err(ReasonerError::from),
        None => Ok(reasoner.check_consistency()),
    }
}

pub(crate) fn check_expression_satisfiability(
    source: &Ontology,
    expression: &Concept,
    budget: &mut ExpressionBudget,
    cancel: Option<&CancellationToken>,
) -> Result<ExpressionCheck, ReasonerError> {
    check_cancel(cancel)?;
    if !valid_old_signature(source, expression) {
        return Err(ReasonerError::InvalidArgument(
            "expression probe uses an invalid or overlarge source expression".into(),
        ));
    }
    if !budget.consume_call() {
        return Ok(ExpressionCheck::Limit);
    }
    let (mut reasoner, _) = expression_probe(source, expression)?;
    Ok(match check_consistency(&mut reasoner, cancel)? {
        Consistency::Consistent => ExpressionCheck::Yes,
        Consistency::Inconsistent => ExpressionCheck::No,
        Consistency::Unknown => ExpressionCheck::Unknown,
    })
}

pub(crate) fn check_expression_entailment(
    source: &Ontology,
    query: &ExpressionConsequence,
    budget: &mut ExpressionBudget,
    cancel: Option<&CancellationToken>,
) -> Result<ExpressionCheck, ReasonerError> {
    check_cancel(cancel)?;
    if !valid_query(source, query) {
        return Err(ReasonerError::InvalidArgument(
            "expression query uses an invalid source signature".into(),
        ));
    }
    if !budget.consume_call() {
        return Ok(ExpressionCheck::Limit);
    }
    let mut reasoner = AlchReasoner::new(denial_ontology(source, query))?;
    Ok(match check_consistency(&mut reasoner, cancel)? {
        Consistency::Consistent => ExpressionCheck::No,
        Consistency::Inconsistent => ExpressionCheck::Yes,
        Consistency::Unknown => ExpressionCheck::Unknown,
    })
}

fn expression_probe(
    source: &Ontology,
    concept: &Concept,
) -> Result<(AlchReasoner, IndividualName), ReasonerError> {
    let mut augmented = source.clone();
    let probe = augmented.interner_mut().intern_anonymous_individual();
    augmented.add_axiom(Axiom::ClassAssertion(concept.clone(), probe));
    Ok((AlchReasoner::new(augmented)?, probe))
}

pub(crate) enum Refutation {
    Proved(Box<Proof>),
    Countermodel,
    Unknown,
    MissingProof,
    ProofLimit,
}

pub(crate) fn denial_ontology(source: &Ontology, query: &ExpressionConsequence) -> Ontology {
    let mut augmented = source.clone();
    let denial = match query {
        ExpressionConsequence::Subsumption { sub, sup } => {
            let probe = augmented.interner_mut().intern_anonymous_individual();
            Axiom::ClassAssertion(
                Concept::and([sub.clone(), Concept::not(sup.clone())]),
                probe,
            )
        }
        ExpressionConsequence::Instance { individual, class } => {
            Axiom::ClassAssertion(Concept::not(class.clone()), *individual)
        }
    };
    augmented.add_axiom(denial);
    augmented
}

pub(crate) fn refute_with_cancel(
    source: &Ontology,
    query: &ExpressionConsequence,
    proof_limit: usize,
    cancel: Option<&CancellationToken>,
) -> Result<Refutation, ReasonerError> {
    check_cancel(cancel)?;
    let augmented = denial_ontology(source, query);
    let mut reasoner = AlchReasoner::new(augmented.clone())?;
    match check_consistency(&mut reasoner, cancel)? {
        Consistency::Consistent => return Ok(Refutation::Countermodel),
        Consistency::Unknown => return Ok(Refutation::Unknown),
        Consistency::Inconsistent => {}
    }
    let Some(root) = reasoner
        .witness_clash
        .or_else(|| reasoner.tableau.clashes.last().copied())
    else {
        return Ok(Refutation::MissingProof);
    };
    if !matches!(
        reasoner.tableau.proof.get(root).map(|p| &p.conclusion),
        Some(ProofConclusion::Clash { .. })
    ) {
        return Ok(Refutation::MissingProof);
    }
    if reasoner.tableau.proof.len() > proof_limit {
        return Ok(Refutation::ProofLimit);
    }
    Ok(Refutation::Proved(Box::new(Proof {
        root,
        graph: reasoner.tableau.proof.clone(),
        ontology: augmented,
        clause_sources: reasoner
            .compiled
            .absorbed
            .iter()
            .map(|c| c.source_axiom)
            .collect(),
        source_origins: reasoner.compiled.source_origins.clone(),
    })))
}

pub(crate) fn valid_old_signature(source: &Ontology, expression: &Concept) -> bool {
    // Public report fields are mutable. Validate iteratively before accepting
    // a caller-replaced expression into recursive normalization or reasoning.
    let mut pending = vec![(expression, 0usize)];
    let mut visited = 0usize;
    while let Some((expression, depth)) = pending.pop() {
        visited += 1;
        if depth > 64 || visited > 65_536 {
            return false;
        }
        match expression {
            Concept::Top | Concept::Bottom => {}
            Concept::Named(name) if public_class(source, *name) => {}
            Concept::Not(inner) => pending.push((inner, depth + 1)),
            Concept::And(parts) | Concept::Or(parts) => {
                if parts.len() > 65_536usize.saturating_sub(visited + pending.len()) {
                    return false;
                }
                pending.extend(parts.iter().map(|p| (p, depth + 1)));
            }
            Concept::Exists(role, inner) | Concept::Forall(role, inner)
                if public_role(source, *role) =>
            {
                pending.push((inner, depth + 1));
            }
            _ => return false,
        }
    }
    true
}

pub(crate) fn public_class(source: &Ontology, class: ConceptName) -> bool {
    source.interner().is_public_concept(class)
        && source.interner().resolve_concept(class).is_some_and(|iri| {
            iri != "http://www.w3.org/2002/07/owl#Thing"
                && iri != "http://www.w3.org/2002/07/owl#Nothing"
        })
}

pub(crate) fn public_role(source: &Ontology, role: Role) -> bool {
    role.name().is_some_and(|name| {
        source.interner().is_public_role(name)
            && source.interner().resolve_role(name).is_some_and(|iri| {
                iri != "http://www.w3.org/2002/07/owl#topObjectProperty"
                    && iri != "http://www.w3.org/2002/07/owl#bottomObjectProperty"
            })
    })
}

pub(crate) fn valid_query(source: &Ontology, query: &ExpressionConsequence) -> bool {
    match query {
        ExpressionConsequence::Subsumption { sub, sup } => {
            valid_old_signature(source, sub) && valid_old_signature(source, sup)
        }
        ExpressionConsequence::Instance { individual, class } => {
            source.interner().is_named_individual(*individual) && valid_old_signature(source, class)
        }
    }
}

pub(crate) fn query_key(query: &ExpressionConsequence) -> String {
    match query {
        ExpressionConsequence::Subsumption { sub, sup } => {
            format!("S:{}:{}", expression_key(sub), expression_key(sup))
        }
        ExpressionConsequence::Instance { individual, class } => {
            format!("I:{}:{}", individual.as_u32(), expression_key(class))
        }
    }
}

fn projection(sub: &Concept, sup: &Concept) -> bool {
    sub == sup
        || matches!(sup, Concept::Top)
        || matches!(sub, Concept::Bottom)
        || matches!(sub, Concept::And(parts) if parts.iter().any(|part| projection(part, sup)))
        || matches!(sup, Concept::And(parts) if parts.iter().all(|part| projection(sub, part)))
}

pub(crate) fn asserted(source: &Ontology, query: &ExpressionConsequence) -> bool {
    source.axioms().any(|(_, axiom)| match (query, axiom) {
        (ExpressionConsequence::Subsumption { sub, sup }, Axiom::SubClassOf(a, b)) => {
            canonical_expression(a).as_ref() == Some(sub)
                && canonical_expression(b).as_ref() == Some(sup)
        }
        (ExpressionConsequence::Subsumption { sub, sup }, Axiom::EquivalentClasses(parts)) => {
            let parts: Vec<_> = parts.iter().filter_map(canonical_expression).collect();
            parts.contains(sub) && parts.contains(sup)
        }
        (ExpressionConsequence::Instance { individual, class }, Axiom::ClassAssertion(c, i)) => {
            individual == i && canonical_expression(c).as_ref() == Some(class)
        }
        _ => false,
    })
}

/// Discover a bounded harvested fragment, without modifying the source or
/// injecting its proposed expressions into the logical premise set.
pub fn discover_expressions(
    source: &Ontology,
    options: ExpressionDiscoveryOptions,
) -> Result<ExpressionDiscoveryReport, ReasonerError> {
    discover_expressions_with_cancel(source, options, None)
}

/// Cancellation-aware sibling of [`discover_expressions`].
pub fn discover_expressions_with_cancel(
    source: &Ontology,
    options: ExpressionDiscoveryOptions,
    cancel: Option<&CancellationToken>,
) -> Result<ExpressionDiscoveryReport, ReasonerError> {
    check_cancel(cancel)?;
    if !source.imports().is_empty() {
        return Err(ReasonerError::InvalidArgument(
            "expression discovery requires a materialized ontology without unresolved imports"
                .into(),
        ));
    }
    let mut report = ExpressionDiscoveryReport::new(Arc::new(source.clone()), options);
    if !report.budget.consume_call() {
        return Ok(report);
    }
    let mut base = AlchReasoner::new(source.clone())?;
    report.base_consistency = check_consistency(&mut base, cancel)?;
    report.base_checked = true;
    if report.base_consistency != Consistency::Consistent {
        return Ok(report);
    }
    let (expressions, proposals, mut eligibility) =
        harvest::harvest(source, options, &base, &mut report, cancel)?;
    report.expressions = expressions;
    for consequence in proposals {
        check_cancel(cancel)?;
        if report.closures.len() >= options.max_results {
            report.result_limit_reached = true;
            break;
        }
        if report.candidates_considered >= options.max_candidates {
            report.candidate_limit_reached = true;
            break;
        }
        report.candidates_considered += 1;
        if let ExpressionConsequence::Subsumption { sub, .. } = &consequence {
            let key = expression_key(sub);
            let status = if let Some(status) = eligibility.get(&key) {
                *status
            } else {
                let status =
                    check_expression_satisfiability(source, sub, &mut report.budget, cancel)?;
                eligibility.insert(key, status);
                status
            };
            match status {
                ExpressionCheck::No => {
                    report.unsatisfiable_antecedents += 1;
                    continue;
                }
                ExpressionCheck::Unknown => {
                    report.unknown_antecedents += 1;
                    continue;
                }
                ExpressionCheck::Limit => break,
                ExpressionCheck::Yes => {}
            }
        }
        if !report.budget.consume_call() {
            break;
        }
        let proof = match refute_with_cancel(
            source,
            &consequence,
            report.budget.remaining_proof_nodes(),
            cancel,
        )? {
            Refutation::Proved(proof) => proof,
            Refutation::Countermodel => {
                report.non_entailments += 1;
                continue;
            }
            Refutation::Unknown => {
                report.unknown_candidates += 1;
                continue;
            }
            Refutation::MissingProof => {
                report.missing_proofs += 1;
                continue;
            }
            Refutation::ProofLimit => {
                report.budget.proof_node_limit_reached = true;
                break;
            }
        };
        let support: BTreeSet<_> = proof
            .used_axioms()
            .into_iter()
            .filter(|id| source.axiom(*id).is_some())
            .collect();
        if support.is_empty() {
            report.trivial_consequences += 1;
            continue;
        }
        if !report.budget.consume_call() {
            break;
        }
        let subset = ontology_with_subset(source, &support);
        let remaining = report
            .budget
            .remaining_proof_nodes()
            .saturating_sub(proof.graph.len());
        match refute_with_cancel(&subset, &consequence, remaining, cancel)? {
            Refutation::Proved(replay) => {
                let nodes = proof.graph.len().saturating_add(replay.graph.len());
                if !report.budget.retain_proofs(nodes) {
                    break;
                }
                report.closures.push(VerifiedExpressionClosure {
                    certified_consequence: consequence.clone(),
                    certified_support: support.clone(),
                    consequence,
                    support,
                    proof: *proof,
                    replay_proof: *replay,
                    source: Arc::clone(&report.source),
                });
            }
            Refutation::Countermodel => report.replay_failures += 1,
            Refutation::Unknown => {
                report.unknown_candidates += 1;
                report.replay_failures += 1;
            }
            Refutation::MissingProof => {
                report.missing_proofs += 1;
                report.replay_failures += 1;
            }
            Refutation::ProofLimit => {
                report.budget.proof_node_limit_reached = true;
                break;
            }
        }
    }
    Ok(report)
}

impl ReasonerSession {
    /// Discover bounded object-expression consequences over this complete
    /// materialized source snapshot.
    pub fn discover_expressions(
        &self,
        options: ExpressionDiscoveryOptions,
    ) -> Result<ExpressionDiscoveryReport, ReasonerError> {
        self.discover_expressions_with_cancel(options, None)
    }

    /// Cancellation-aware sibling of [`Self::discover_expressions`].
    pub fn discover_expressions_with_cancel(
        &self,
        options: ExpressionDiscoveryOptions,
        cancel: Option<&CancellationToken>,
    ) -> Result<ExpressionDiscoveryReport, ReasonerError> {
        let ontology = &self.compiled().source_ontology;
        if !ontology.imports().is_empty()
            || self.compiled().source_axiom_count as usize != ontology.len()
        {
            return Err(ReasonerError::InvalidArgument(
                "expression discovery requires a complete materialized source view".into(),
            ));
        }
        discover_expressions_with_cancel(ontology, options, cancel)
    }
}
