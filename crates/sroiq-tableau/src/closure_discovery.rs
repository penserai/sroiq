//! Bounded discovery of named consequences with source-support replay.
//!
//! Completion labels only order proposals. Every published consequence has a
//! fresh refutation against the source and another against its cited source
//! axioms. This is semantic replay by the same reasoner, not an independent
//! proof-calculus checker. Limits count candidates/results; they are not timeouts.

use crate::explanation::Proof;
use crate::finite_model::{CandidateLimits, ModelQuery, QueryLimits};
use crate::justification::ontology_with_subset;
use crate::proof::ProofConclusion;
use crate::reasoner::{AlchReasoner, Consistency, ReasonerError};
use crate::services::ReasonerSession;
use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, DataPropertyName, IndividualName, LiteralId, Ontology,
    Polarity, RoleName,
};
use std::collections::BTreeSet;
use std::sync::Arc;

/// Named consequences over the original source vocabulary; no predicates are invented.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum NamedConsequence {
    Subsumption {
        sub: ConceptName,
        sup: ConceptName,
    },
    Instance {
        individual: IndividualName,
        class: ConceptName,
    },
}

/// Count limits, with no promise about the duration of an individual reasoning call.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DiscoveryOptions {
    pub max_candidates: usize,
    pub max_results: usize,
}

impl Default for DiscoveryOptions {
    fn default() -> Self {
        Self {
            max_candidates: 4_096,
            max_results: 256,
        }
    }
}

/// A consequence checked both on the source and on its source-only support.
/// Proof snapshots retain their explicitly appended counterexample assumption;
/// `support` contains only original source IDs. Supports need not be minimal.
#[derive(Clone, Debug)]
pub struct VerifiedClosure {
    pub consequence: NamedConsequence,
    pub support: BTreeSet<AxiomId>,
    pub proof: Proof,
    pub replay_proof: Proof,
    certified_consequence: NamedConsequence,
    certified_support: BTreeSet<AxiomId>,
    source: Arc<Ontology>,
}

/// Result of checking a claimed support. Unknown never means non-entailment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SupportVerification {
    Verified,
    SnapshotMismatch,
    InvalidSupport,
    InconsistentBase,
    Unknown,
    NotEntailed,
    MissingProof,
}

impl VerifiedClosure {
    /// Immutable claim certified at discovery/rebinding time, independent of
    /// caller edits to the public diagnostic fields.
    pub fn certified_consequence(&self) -> &NamedConsequence {
        &self.certified_consequence
    }

    /// Immutable original-source support certified at discovery/rebinding time.
    pub fn certified_support(&self) -> &BTreeSet<AxiomId> {
        &self.certified_support
    }

    /// Exact comparison of axioms and source name/anonymous-identity mappings.
    pub fn matches_source(&self, source: &Ontology) -> bool {
        same_snapshot(&self.source, source)
    }

    pub(crate) fn source_arc(&self) -> &Arc<Ontology> {
        &self.source
    }

    pub(crate) fn from_rebound(
        consequence: NamedConsequence,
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

    /// Check the exact source snapshot, then re-run the consequence over the
    /// supplied support. Neither mutable proof fields nor numeric IDs are trusted.
    pub fn verify_against(&self, source: &Ontology) -> Result<SupportVerification, ReasonerError> {
        if !same_snapshot(&self.source, source) {
            return Ok(SupportVerification::SnapshotMismatch);
        }
        if !valid_consequence(source, &self.consequence)
            || self.support.iter().any(|id| source.axiom(*id).is_none())
        {
            return Ok(SupportVerification::InvalidSupport);
        }
        match ReasonerSession::from_ontology(source.clone())?.check_consistency() {
            Consistency::Inconsistent => return Ok(SupportVerification::InconsistentBase),
            Consistency::Unknown => return Ok(SupportVerification::Unknown),
            Consistency::Consistent => {}
        }
        let subset = ontology_with_subset(source, &self.support);
        let positive_replay = self.proof.graph.get(self.proof.root).is_some_and(|p| {
            matches!(
                p.justification,
                crate::proof::Justification::CheckedImplicationClash { .. }
            )
        });
        Ok(
            match refute_with_positive(&subset, &self.consequence, positive_replay)? {
                Refutation::Proved(_) => SupportVerification::Verified,
                Refutation::Countermodel => SupportVerification::NotEntailed,
                Refutation::Unknown => SupportVerification::Unknown,
                Refutation::MissingProof => SupportVerification::MissingProof,
            },
        )
    }
}

/// Deterministic results and explicit reasons the configured search is incomplete.
#[derive(Clone, Debug)]
pub struct DiscoveryReport {
    pub base_consistency: Consistency,
    pub closures: Vec<VerifiedClosure>,
    /// Proposed consequences processed, including the first proposal for a
    /// skipped unsatisfiable/unknown antecedent. Skipped remaining pairs are not counted.
    pub candidates_considered: usize,
    pub non_entailments: usize,
    /// Source-validated model witnesses among the non-entailments.
    pub countermodel_non_entailments: usize,
    /// Full source-denial refutations dispatched, excluding support replay.
    pub source_refutations: usize,
    pub unknown_candidates: usize,
    pub missing_proofs: usize,
    pub replay_failures: usize,
    pub unsatisfiable_antecedents: usize,
    pub unknown_antecedents: usize,
    pub candidate_limit_reached: bool,
    pub result_limit_reached: bool,
    source: Arc<Ontology>,
}

impl DiscoveryReport {
    /// Whether the configured finite named-candidate procedure finished without
    /// a budget stop or unresolved verification. This says nothing about unnamed
    /// concepts, role consequences, or logical consequences outside this procedure.
    pub fn complete(&self) -> bool {
        self.base_consistency == Consistency::Consistent
            && !self.candidate_limit_reached
            && !self.result_limit_reached
            && self.unknown_candidates == 0
            && self.unknown_antecedents == 0
            && self.missing_proofs == 0
            && self.replay_failures == 0
    }

    /// Exact comparison of axioms and source name/anonymous-identity mappings.
    /// Axiom IDs are valid only for this snapshot, not for a reordered ontology.
    pub fn matches_source(&self, source: &Ontology) -> bool {
        same_snapshot(&self.source, source)
    }

    pub(crate) fn source_arc(&self) -> &Arc<Ontology> {
        &self.source
    }

    fn stopped(&mut self, options: DiscoveryOptions) -> bool {
        self.candidate_limit_reached |= self.candidates_considered >= options.max_candidates;
        self.result_limit_reached |= self.closures.len() >= options.max_results;
        self.candidate_limit_reached || self.result_limit_reached
    }

    fn consider(
        &mut self,
        session: &ReasonerSession,
        consequence: NamedConsequence,
    ) -> Result<(), ReasonerError> {
        self.candidates_considered += 1;
        let checked = match consequence {
            NamedConsequence::Subsumption { sub, sup } => {
                session.checked_subsumption(sub, sup, None)?
            }
            NamedConsequence::Instance { individual, class } => {
                session.checked_instance(individual, class, None)?
            }
        };
        let witnessed = if checked.is_some() {
            false
        } else {
            match &consequence {
                NamedConsequence::Subsumption { sub, sup } => session.model_witness(
                    ModelQuery::NotSubsumed(&Concept::Named(*sub), &Concept::Named(*sup)),
                    None,
                )?,
                NamedConsequence::Instance { individual, class } => session.model_witness(
                    ModelQuery::NotInstance(*individual, &Concept::Named(*class)),
                    None,
                )?,
            }
        };
        if witnessed {
            self.non_entailments += 1;
            self.countermodel_non_entailments += 1;
            return Ok(());
        }
        self.source_refutations += 1;
        let positive_replay = checked.is_some();
        let proof = match refute_with_checked(&self.source, &consequence, checked)? {
            Refutation::Proved(proof) => *proof,
            Refutation::Countermodel => {
                self.non_entailments += 1;
                return Ok(());
            }
            Refutation::Unknown => {
                self.unknown_candidates += 1;
                return Ok(());
            }
            Refutation::MissingProof => {
                self.missing_proofs += 1;
                return Ok(());
            }
        };
        // Explanation reductions append real IDs, unlike u32::MAX internal
        // assumptions. Project against the original ontology, not that sentinel.
        let support = proof
            .used_axioms()
            .into_iter()
            .filter(|id| self.source.axiom(*id).is_some())
            .collect();
        let subset = ontology_with_subset(&self.source, &support);
        match refute_with_positive(&subset, &consequence, positive_replay)? {
            Refutation::Proved(replay_proof) => self.closures.push(VerifiedClosure {
                certified_consequence: consequence.clone(),
                certified_support: support.clone(),
                consequence,
                support,
                proof,
                replay_proof: *replay_proof,
                source: Arc::clone(&self.source),
            }),
            Refutation::Countermodel => self.replay_failures += 1,
            Refutation::Unknown => {
                self.unknown_candidates += 1;
                self.replay_failures += 1;
            }
            Refutation::MissingProof => {
                self.missing_proofs += 1;
                self.replay_failures += 1;
            }
        }
        Ok(())
    }
}

/// Discover unasserted named subsumptions with satisfiable antecedents and
/// named instance consequences. Existing named equivalences count as asserted
/// subsumptions; reflexive pairs and anonymous individuals are excluded.
///
/// Input must be a materialized ontology with no unresolved import metadata.
/// An inconsistent or Unknown base returns an explicit empty report. Compilation
/// failures remain errors. Source vocabulary and results are visited in stable
/// ID order, with completion labels tried first within each source subject.
pub fn discover_closures(
    ontology: &Ontology,
    options: DiscoveryOptions,
) -> Result<DiscoveryReport, ReasonerError> {
    if !ontology.imports().is_empty() {
        return Err(ReasonerError::InvalidArgument(
            "closure discovery requires a materialized ontology without unresolved imports".into(),
        ));
    }
    ReasonerSession::from_ontology(ontology.clone())?.discover_closures(options)
}

impl ReasonerSession {
    /// Discover named consequences over this complete source snapshot. A
    /// retained model may reject a proposal, while positive results still need
    /// the existing fresh denial refutation and original-source support replay.
    pub fn discover_closures(
        &self,
        options: DiscoveryOptions,
    ) -> Result<DiscoveryReport, ReasonerError> {
        let ontology = &self.compiled().source_ontology;
        if !ontology.imports().is_empty()
            || self.compiled().source_axiom_count as usize != ontology.len()
        {
            return Err(ReasonerError::InvalidArgument(
                "closure discovery requires a complete materialized source view".into(),
            ));
        }
        self.warm_countermodel(&crate::CancellationToken::new())?;
        let source = Arc::clone(ontology);
        // A checked exact-source model already establishes base consistency.
        // Its labels may ORDER proposals, never prove positive consequences.
        let checked_base = self
            .conditioned_model_selected()
            .then(|| self.cached_countermodel())
            .flatten();
        let mut base = checked_base.is_none().then(|| self.fresh_reasoner());
        let base_consistency = match &mut base {
            Some(base) => base.check_consistency(),
            None => Consistency::Consistent,
        };
        let mut report = DiscoveryReport {
            base_consistency,
            closures: Vec::new(),
            candidates_considered: 0,
            non_entailments: 0,
            countermodel_non_entailments: 0,
            source_refutations: 0,
            unknown_candidates: 0,
            missing_proofs: 0,
            replay_failures: 0,
            unsatisfiable_antecedents: 0,
            unknown_antecedents: 0,
            candidate_limit_reached: false,
            result_limit_reached: false,
            source,
        };
        if base_consistency != Consistency::Consistent {
            return Ok(report);
        }
        let classes: Vec<_> = (0..ontology.interner().concept_count())
            .map(|raw| ConceptName::from_raw(raw as u32))
            .filter(|name| public_class(ontology, *name))
            .collect();
        for &sub in &classes {
            let mut supers: Vec<_> = classes
                .iter()
                .copied()
                .filter(|&sup| {
                    sub != sup && !asserted(ontology, &NamedConsequence::Subsumption { sub, sup })
                })
                .collect();
            if supers.is_empty() {
                continue;
            }
            if report.stopped(options) {
                return Ok(report);
            }
            // Full seeded source: ABox/nominal constraints may affect satisfiability.
            // Never freeze the particular completed base model as a query premise.
            let concept = Concept::Named(sub);
            let checked = if checked_base.is_some() {
                self.countermodel_witness(
                    ModelQuery::Satisfiable(&concept),
                    &QueryLimits::default(),
                    None,
                )?
                .or_else(|| {
                    self.prepare_query_countermodel(
                        ModelQuery::Satisfiable(&concept),
                        &CandidateLimits::default(),
                        None,
                    )
                    .ok()
                })
            } else {
                None
            };
            let (verdict, labels) = if let Some(witness) = checked {
                let m = witness.model();
                let labels: BTreeSet<_> = classes
                    .iter()
                    .copied()
                    .filter(|c| m.class_member(*c, witness.object()))
                    .collect();
                (Consistency::Consistent, Some(labels))
            } else {
                let mut proposer = AlchReasoner::seeded(Arc::clone(self.compiled()))
                    .with_process_admission(Arc::clone(self.process_admission()));
                let (verdict, model) = proposer
                    .probe_named_satisfiable_extracting(sub, None)
                    .map_err(ReasonerError::from)?;
                (verdict, model.map(|m| m.pos))
            };
            match verdict {
                Consistency::Inconsistent => {
                    report.candidates_considered += 1;
                    report.unsatisfiable_antecedents += 1;
                    continue;
                }
                Consistency::Unknown => {
                    report.candidates_considered += 1;
                    report.unknown_antecedents += 1;
                    continue;
                }
                Consistency::Consistent => {}
            }
            if let Some(labels) = labels {
                supers.sort_by_key(|sup| (!labels.contains(sup), *sup));
            }
            for sup in supers {
                if report.stopped(options) {
                    return Ok(report);
                }
                report.consider(self, NamedConsequence::Subsumption { sub, sup })?;
            }
        }
        for raw in 0..ontology.interner().individual_count() {
            let individual = IndividualName::from_raw(raw as u32);
            if !ontology.interner().is_named_individual(individual) {
                continue;
            }
            let labels: BTreeSet<_> = if let Some(model) = &checked_base {
                let x = model.individual_object(individual);
                classes
                    .iter()
                    .copied()
                    .filter(|c| model.class_member(*c, x))
                    .collect()
            } else {
                let base = base.as_ref().expect("unchecked source has a tableau base");
                base.tableau
                    .abox
                    .node_for_individual(individual)
                    .map(|node| base.tableau.abox.canonical(node))
                    .into_iter()
                    .flat_map(|node| base.tableau.index.concept_labels_for(node))
                    .filter_map(|(class, polarity, _)| (polarity == Polarity::Pos).then_some(class))
                    .collect()
            };
            let mut candidates: Vec<_> = classes
                .iter()
                .copied()
                .filter(|&class| {
                    !asserted(ontology, &NamedConsequence::Instance { individual, class })
                })
                .collect();
            candidates.sort_by_key(|class| (!labels.contains(class), *class));
            for class in candidates {
                if report.stopped(options) {
                    return Ok(report);
                }
                report.consider(self, NamedConsequence::Instance { individual, class })?;
            }
        }
        Ok(report)
    }
}

pub(crate) enum Refutation {
    Proved(Box<Proof>),
    Countermodel,
    Unknown,
    MissingProof,
}

/// Same reductions as services::explain_*, preserving the distinction between
/// a consistent counterexample and an inconsistent run with no proof root.
pub(crate) fn refute_with_positive(
    ontology: &Ontology,
    query: &NamedConsequence,
    positive: bool,
) -> Result<Refutation, ReasonerError> {
    let source = Arc::new(ontology.clone());
    let checked = if positive {
        let session =
            ReasonerSession::from_ontology(ontology.clone())?.with_positive_implications(true);
        match *query {
            NamedConsequence::Subsumption { sub, sup } => {
                session.checked_subsumption(sub, sup, None)?
            }
            NamedConsequence::Instance { individual, class } => {
                session.checked_instance(individual, class, None)?
            }
        }
    } else {
        None
    };
    // The session owns a different Arc. Use its exact source when a theorem was
    // produced; equal source text alone does not authorize rebinding it.
    if let Some(certificate) = checked {
        let source = Arc::clone(certificate.source());
        refute_with_checked(&source, query, Some(certificate))
    } else {
        refute_with_checked(&source, query, None)
    }
}

fn refute_with_checked(
    source: &Arc<Ontology>,
    query: &NamedConsequence,
    checked: Option<Arc<crate::implication::ImplicationCertificate>>,
) -> Result<Refutation, ReasonerError> {
    refute_source(source, query, checked, None)
}

fn refute_source(
    source: &Arc<Ontology>,
    query: &NamedConsequence,
    checked: Option<Arc<crate::implication::ImplicationCertificate>>,
    proof_limit: Option<usize>,
) -> Result<Refutation, ReasonerError> {
    // Preserve stable original support selection for existing cheap proofs.
    // Ground universal proofs avoid repeating expensive tableau expansion of
    // their source definition chains. Both routes are independently checked;
    // a legacy Unknown never replaces a certified theorem.
    const LEGACY_PROOF_AXIOMS: usize = 256;
    const LEGACY_PROOF_ITERATIONS: usize = 2_048;
    if checked.as_ref().is_some_and(|p| !p.uses_ground_forall())
        && source.len() <= LEGACY_PROOF_AXIOMS
    {
        match refute_source(source, query, None, Some(LEGACY_PROOF_ITERATIONS))? {
            Refutation::Proved(proof) => return Ok(Refutation::Proved(proof)),
            // A validated theorem and a source-denial model cannot both hold.
            Refutation::Countermodel => return Ok(Refutation::MissingProof),
            Refutation::Unknown | Refutation::MissingProof => {}
        }
    }
    let mut augmented = source.as_ref().clone();
    let assumption = match *query {
        NamedConsequence::Subsumption { sub, sup } => {
            let probe = augmented.interner_mut().intern_anonymous_individual();
            Axiom::ClassAssertion(
                Concept::and([Concept::named(sub), Concept::not(Concept::named(sup))]),
                probe,
            )
        }
        NamedConsequence::Instance { individual, class } => {
            Axiom::ClassAssertion(Concept::not(Concept::named(class)), individual)
        }
    };
    let denial = augmented.add_axiom(assumption);
    if let Some(certificate) = checked {
        let valid = match *query {
            NamedConsequence::Subsumption { sub, sup } => {
                certificate.proves_subsumption(source, sub, sup)
            }
            NamedConsequence::Instance { individual, class } => {
                certificate.proves_instance(source, individual, class)
            }
        };
        if !valid {
            return Ok(Refutation::MissingProof);
        }
        let mut graph = crate::proof::ProofGraph::new();
        let root = graph.add(crate::proof::ProofNode {
            conclusion: ProofConclusion::Clash {
                kind: crate::proof::ClashKind::ConceptPolarity,
                witnesses: Default::default(),
            },
            justification: crate::proof::Justification::CheckedImplicationClash {
                certificate,
                denial,
            },
            deps: Default::default(),
            depth: 0,
        });
        return Ok(Refutation::Proved(Box::new(Proof {
            root,
            graph,
            ontology: augmented,
            source_origins: Arc::new(Default::default()),
            clause_sources: Vec::new(),
        })));
    }
    let mut reasoner = AlchReasoner::new(augmented.clone())?;
    let verdict = match proof_limit {
        Some(limit) => reasoner.check_consistency_bounded(limit),
        None => reasoner.check_consistency(),
    };
    match verdict {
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
    let proof = Proof {
        root,
        graph: reasoner.tableau.proof.clone(),
        ontology: augmented,
        source_origins: reasoner.compiled.source_origins.clone(),
        clause_sources: reasoner
            .compiled
            .absorbed
            .iter()
            .map(|clause| clause.source_axiom)
            .collect(),
    };
    if !matches!(proof.root_conclusion(), Some(ProofConclusion::Clash { .. })) {
        return Ok(Refutation::MissingProof);
    }
    Ok(Refutation::Proved(Box::new(proof)))
}

pub(crate) fn denial_ontology_named(ontology: &Ontology, query: &NamedConsequence) -> Ontology {
    let mut augmented = ontology.clone();
    let assumption = match *query {
        NamedConsequence::Subsumption { sub, sup } => {
            let probe = augmented.interner_mut().intern_anonymous_individual();
            Axiom::ClassAssertion(
                Concept::and([Concept::named(sub), Concept::not(Concept::named(sup))]),
                probe,
            )
        }
        NamedConsequence::Instance { individual, class } => {
            Axiom::ClassAssertion(Concept::not(Concept::named(class)), individual)
        }
    };
    augmented.add_axiom(assumption);
    augmented
}

pub(crate) fn public_class(ontology: &Ontology, class: ConceptName) -> bool {
    // The source interner is the boundary: normalization-only names live in
    // the compiled interner, and private slots never count as public IRIs.
    ontology.interner().is_public_concept(class)
        && ontology
            .interner()
            .resolve_concept(class)
            .is_some_and(|iri| {
                iri != "http://www.w3.org/2002/07/owl#Thing"
                    && iri != "http://www.w3.org/2002/07/owl#Nothing"
            })
}

pub(crate) fn valid_consequence(ontology: &Ontology, consequence: &NamedConsequence) -> bool {
    match *consequence {
        NamedConsequence::Subsumption { sub, sup } => {
            public_class(ontology, sub) && public_class(ontology, sup)
        }
        NamedConsequence::Instance { individual, class } => {
            ontology.interner().is_named_individual(individual) && public_class(ontology, class)
        }
    }
}

pub(crate) fn asserted(ontology: &Ontology, query: &NamedConsequence) -> bool {
    ontology.axioms().any(|(_, axiom)| match (query, axiom) {
        (
            NamedConsequence::Subsumption { sub, sup },
            Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)),
        ) => sub == a && sup == b,
        (NamedConsequence::Subsumption { sub, sup }, Axiom::EquivalentClasses(parts)) => {
            parts.contains(&Concept::Named(*sub)) && parts.contains(&Concept::Named(*sup))
        }
        (
            NamedConsequence::Instance { individual, class },
            Axiom::ClassAssertion(Concept::Named(c), i),
        ) => individual == i && class == c,
        _ => false,
    })
}

/// Compare every ID-bearing pool, not only axiom syntax (whose names are IDs).
pub(crate) fn same_snapshot(left: &Ontology, right: &Ontology) -> bool {
    if left.axioms_slice() != right.axioms_slice() || left.imports() != right.imports() {
        return false;
    }
    let (a, b) = (left.interner(), right.interner());
    a.concept_count() == b.concept_count()
        && a.role_count() == b.role_count()
        && a.individual_count() == b.individual_count()
        && a.data_property_count() == b.data_property_count()
        && a.literal_count() == b.literal_count()
        && (0..a.concept_count()).all(|raw| {
            let id = ConceptName::from_raw(raw as u32);
            a.resolve_concept(id) == b.resolve_concept(id)
                && a.is_public_concept(id) == b.is_public_concept(id)
        })
        && (0..a.role_count()).all(|raw| {
            let id = RoleName::from_raw(raw as u32);
            a.resolve_role(id) == b.resolve_role(id) && a.is_public_role(id) == b.is_public_role(id)
        })
        && (0..a.individual_count()).all(|raw| {
            let id = IndividualName::from_raw(raw as u32);
            a.resolve_individual(id) == b.resolve_individual(id)
                && a.is_anonymous_individual(id) == b.is_anonymous_individual(id)
        })
        && (0..a.data_property_count()).all(|raw| {
            let id = DataPropertyName::from_raw(raw as u32);
            a.resolve_data_property(id) == b.resolve_data_property(id)
        })
        && (0..a.literal_count()).all(|raw| {
            let id = LiteralId::from_raw(raw as u32);
            a.resolve_literal(id) == b.resolve_literal(id)
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn snapshot_identity_includes_interners_and_anonymous_identity() {
        let mut named = Ontology::new();
        named.interner_mut().intern_concept("A");
        named.interner_mut().intern_individual("same-spelling");
        let mut anonymous = Ontology::new();
        anonymous.interner_mut().intern_concept("A");
        anonymous
            .interner_mut()
            .intern_anonymous_individual_with_label("same-spelling");
        assert_eq!(named.axioms_slice(), anonymous.axioms_slice());
        assert!(!same_snapshot(&named, &anonymous));
        assert!(same_snapshot(&named, &named.clone()));
        let mut changed = named.clone();
        changed.interner_mut().intern_role("unused-role");
        assert!(!same_snapshot(&named, &changed));
    }

    #[test]
    fn support_subset_preserves_source_positions_without_query_assumptions() {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("A");
        source.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
        let wanted = source.add_axiom(Axiom::SubClassOf(Concept::Named(a), Concept::Bottom));
        let subset = ontology_with_subset(&source, &BTreeSet::from([wanted]));
        assert_eq!(subset.len(), source.len());
        assert_eq!(subset.axiom(wanted), source.axiom(wanted));
        assert_eq!(subset.interner().resolve_concept(a), Some("A"));
    }
}
