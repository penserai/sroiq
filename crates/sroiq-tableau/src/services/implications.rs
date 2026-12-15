//! Build-once source theorem publication. No solver or mutable proof crosses requests.
use super::*;
use crate::implication::{
    CheckedProgram, ImplicationCertificate, ImplicationLimits, ImplicationMiss, ImplicationStats,
};
use std::sync::atomic::AtomicBool;

#[derive(Default, Debug)]
pub(super) struct ImplicationStore {
    published: Mutex<Option<Arc<CheckedProgram>>>,
    building: AtomicBool,
    bounded_miss: AtomicBool,
    builds: AtomicU64,
    hits: AtomicU64,
    misses: AtomicU64,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct PositiveQueryStats {
    pub builds: u64,
    pub hits: u64,
    pub misses: u64,
    pub program: Option<ImplicationStats>,
}

struct BuildLease<'a>(&'a AtomicBool);
impl Drop for BuildLease<'_> {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

pub(super) fn enabled_from_env() -> bool {
    matches!(
        std::env::var("SROIQ_POSITIVE_IMPLICATIONS").as_deref(),
        Ok("1") | Ok("true") | Err(std::env::VarError::NotPresent)
    )
}
impl ReasonerSession {
    #[must_use]
    pub fn with_positive_implications(mut self, enabled: bool) -> Self {
        self.positive_implications = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self
    }
    pub fn positive_query_stats(&self) -> PositiveQueryStats {
        let program = self
            .implications
            .published
            .lock()
            .unwrap()
            .as_ref()
            .map(|p| p.stats());
        PositiveQueryStats {
            builds: self.implications.builds.load(Ordering::Relaxed),
            hits: self.implications.hits.load(Ordering::Relaxed),
            misses: self.implications.misses.load(Ordering::Relaxed),
            program,
        }
    }
    pub(crate) fn checked_implication_program(
        &self,
        token: Option<&CancellationToken>,
    ) -> Result<Option<Arc<CheckedProgram>>, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let compiled = self.compiled();
        if !self.positive_implications
            || compiled.clausifier_state.normalization_error.is_some()
            || compiled.source_axiom_count as usize != compiled.source_ontology.len()
            || !compiled.source_ontology.imports_are_resolved()
        {
            return Ok(None);
        }
        if let Some(p) = self.implications.published.lock().unwrap().as_ref() {
            return Ok(Arc::ptr_eq(p.source(), &compiled.source_ontology).then(|| Arc::clone(p)));
        }
        if self.implications.bounded_miss.load(Ordering::Acquire)
            || self
                .implications
                .building
                .compare_exchange(false, true, Ordering::Acquire, Ordering::Relaxed)
                .is_err()
        {
            return Ok(None);
        }
        let _lease = BuildLease(&self.implications.building);
        // A racing predecessor may have published between our lookup and lease.
        if let Some(p) = self.implications.published.lock().unwrap().as_ref() {
            return Ok(Some(Arc::clone(p)));
        }
        match CheckedProgram::build(
            Arc::clone(&compiled.source_ontology),
            ImplicationLimits::default(),
            token,
        ) {
            Ok(p) => {
                if token.is_some_and(CancellationToken::is_cancelled) {
                    return Err(ReasonerError::Cancelled);
                }
                self.implications.builds.fetch_add(1, Ordering::Relaxed);
                *self.implications.published.lock().unwrap() = Some(Arc::clone(&p));
                Ok(Some(p))
            }
            Err(ImplicationMiss::Cancelled) => Err(ReasonerError::Cancelled),
            Err(_) => {
                self.implications
                    .bounded_miss
                    .store(true, Ordering::Release);
                Ok(None)
            }
        }
    }
    pub(crate) fn checked_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<Arc<ImplicationCertificate>>, ReasonerError> {
        let Some(p) = self.checked_implication_program(token)? else {
            return Ok(None);
        };
        self.checked_certificate(p.subsumption(&self.compiled().source_ontology, sub, sup, token))
    }
    pub(crate) fn checked_instance(
        &self,
        individual: IndividualName,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<Arc<ImplicationCertificate>>, ReasonerError> {
        let Some(p) = self.checked_implication_program(token)? else {
            return Ok(None);
        };
        self.checked_certificate(p.instance(
            &self.compiled().source_ontology,
            individual,
            class,
            token,
        ))
    }
    fn checked_certificate(
        &self,
        result: Result<Option<Arc<ImplicationCertificate>>, ImplicationMiss>,
    ) -> Result<Option<Arc<ImplicationCertificate>>, ReasonerError> {
        match result {
            Ok(Some(p)) => {
                self.implications.hits.fetch_add(1, Ordering::Relaxed);
                Ok(Some(p))
            }
            Err(ImplicationMiss::Cancelled) => Err(ReasonerError::Cancelled),
            _ => {
                self.implications.misses.fetch_add(1, Ordering::Relaxed);
                Ok(None)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::precondition::AboxDelta;
    fn fixture() -> (ReasonerSession, ConceptName, ConceptName, IndividualName) {
        let mut s = Ontology::new();
        let a = s.interner_mut().intern_concept("A");
        let b = s.interner_mut().intern_concept("B");
        let n = s.interner_mut().intern_individual("n");
        s.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        s.add_axiom(Axiom::ClassAssertion(Concept::named(a), n));
        (
            ReasonerSession::from_ontology(s)
                .unwrap()
                .with_positive_implications(true),
            a,
            b,
            n,
        )
    }
    #[test]
    fn concurrent_queries_publish_once_and_cancelled_build_can_retry() {
        let (s, a, b, _) = fixture();
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            s.checked_subsumption(a, b, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        std::thread::scope(|scope| {
            for _ in 0..8 {
                let s = &s;
                scope.spawn(move || {
                    assert_eq!(
                        s.is_named_subsumed_by(a, b).unwrap(),
                        SubsumptionResult::Subsumed
                    );
                });
            }
        });
        assert_eq!(s.positive_query_stats().builds, 1);
        let p = s.checked_subsumption(a, b, None).unwrap().unwrap();
        let off = s.clone().with_positive_implications(false);
        assert!(off.checked_subsumption(a, b, None).unwrap().is_none());
        assert!(Arc::ptr_eq(p.source(), &s.compiled().source_ontology));
    }
    #[test]
    fn edits_detach_source_proofs_and_failed_staging_preserves_old_snapshot() {
        let (mut s, a, b, n) = fixture();
        let old = s.clone();
        assert!(s.checked_instance(n, b, None).unwrap().is_some());
        let remove = Axiom::ClassAssertion(Concept::named(a), n);
        s.apply_abox_delta(&AboxDelta {
            adds: vec![],
            removes: vec![remove],
        })
        .unwrap();
        assert!(s.checked_instance(n, b, None).unwrap().is_none());
        assert!(old.checked_instance(n, b, None).unwrap().is_some());
        let retained = s.checked_subsumption(a, b, None).unwrap().unwrap();
        assert!(
            s.apply_abox_delta(&AboxDelta {
                adds: vec![Axiom::SubClassOf(Concept::named(b), Concept::named(a))],
                removes: vec![]
            })
            .is_err()
        );
        assert!(Arc::ptr_eq(
            retained.source(),
            &s.compiled().source_ontology
        ));
        s.intern_concepts(&["C"]);
        assert!(!Arc::ptr_eq(
            retained.source(),
            &s.compiled().source_ontology
        ));
        assert_eq!(s.positive_query_stats().builds, 0);
    }
    #[test]
    fn discovery_keeps_fresh_denial_and_support_replay_and_rejects_missing_support() {
        let (s, a, b, n) = fixture();
        let mut source = s.compiled().source_ontology.as_ref().clone();
        // Exceed the bounded legacy-proof preparation allowance so this test
        // exercises the checked source denial and its independently built replay.
        source.extend_axioms((0..257).map(|_| Axiom::SubClassOf(Concept::Top, Concept::Top)));
        let s = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(true);
        let report = s
            .discover_closures(crate::closure_discovery::DiscoveryOptions::default())
            .unwrap();
        let closure = report
            .closures
            .iter()
            .find(|c| {
                c.consequence
                    == crate::closure_discovery::NamedConsequence::Instance {
                        individual: n,
                        class: b,
                    }
            })
            .unwrap();
        assert!(matches!(
            closure
                .proof
                .graph
                .get(closure.proof.root)
                .unwrap()
                .justification,
            crate::proof::Justification::CheckedImplicationClash { .. }
        ));
        assert_eq!(closure.support.len(), 2);
        assert_eq!(
            closure
                .verify_against(&s.compiled().source_ontology)
                .unwrap(),
            crate::closure_discovery::SupportVerification::Verified
        );
        let mut corrupt = closure.clone();
        corrupt.support.clear();
        assert_eq!(
            corrupt
                .verify_against(&s.compiled().source_ontology)
                .unwrap(),
            crate::closure_discovery::SupportVerification::NotEntailed
        );
        assert_eq!(
            s.is_named_subsumed_by(a, b).unwrap(),
            SubsumptionResult::Subsumed
        );
    }
    #[test]
    fn cheap_discovery_preserves_existing_source_support_selection() {
        let (s, _, b, n) = fixture();
        let mut source = s.compiled().source_ontology.as_ref().clone();
        let c = source.interner_mut().intern_concept("unrelated");
        source.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::or([Concept::named(c), Concept::not(Concept::named(c))]),
        ));
        let s = ReasonerSession::from_ontology(source).unwrap();
        let options = crate::closure_discovery::DiscoveryOptions::default();
        let before = s
            .clone()
            .with_positive_implications(false)
            .discover_closures(options)
            .unwrap();
        let after = s
            .with_positive_implications(true)
            .discover_closures(options)
            .unwrap();
        let consequence = crate::closure_discovery::NamedConsequence::Instance {
            individual: n,
            class: b,
        };
        let prior = before
            .closures
            .iter()
            .find(|c| c.consequence == consequence)
            .unwrap();
        let current = after
            .closures
            .iter()
            .find(|c| c.consequence == consequence)
            .unwrap();
        assert_eq!(prior.support, current.support);
        assert!(!matches!(
            current
                .proof
                .graph
                .get(current.proof.root)
                .unwrap()
                .justification,
            crate::proof::Justification::CheckedImplicationClash { .. }
        ));
        assert!(
            current
                .support
                .iter()
                .all(|id| current.proof.ontology.axiom(*id).is_some())
        );
    }
    #[test]
    fn complete_source_normalization_and_import_guards_precede_positive_shortcuts() {
        let (s, a, b, _) = fixture();
        let mut partial = s.compiled().as_ref().clone();
        partial.source_axiom_count -= 1;
        let partial =
            ReasonerSession::from_compiled(Arc::new(partial)).with_positive_implications(true);
        assert!(partial.checked_subsumption(a, b, None).unwrap().is_none());
        let mut overflow = s.compiled().source_ontology.as_ref().clone();
        let r = sroiq_syntax::Role::Atomic(overflow.interner_mut().intern_role("r"));
        overflow.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::not(Concept::at_most(u32::MAX, r, Concept::Top)),
        ));
        let error = crate::reasoner::CompiledOntology::compile(overflow.clone()).unwrap_err();
        let ReasonerError::Normalization { source, error } = error else {
            panic!("MAX+1 source must report its exact normalization failure");
        };
        // from_compiled is the public entry for externally staged snapshots.
        // Preserve the actual compiler failure rather than bypassing its guard.
        let mut guarded = s.compiled().as_ref().clone();
        guarded.source_axiom_count = overflow.len() as u32;
        guarded.source_ontology = Arc::new(overflow);
        guarded.clausifier_state.normalization_error = Some((source, error));
        let overflow =
            ReasonerSession::from_compiled(Arc::new(guarded)).with_positive_implications(true);
        assert!(
            overflow
                .compiled()
                .clausifier_state
                .normalization_error
                .is_some()
        );
        assert!(overflow.checked_subsumption(a, b, None).unwrap().is_none());
        assert_eq!(
            overflow.is_named_subsumed_by(a, b).unwrap(),
            SubsumptionResult::Unknown
        );
        let mut unresolved = s.compiled().source_ontology.as_ref().clone();
        unresolved.add_import("urn:missing");
        let unresolved = ReasonerSession::from_ontology(unresolved)
            .unwrap()
            .with_positive_implications(true);
        assert!(
            unresolved
                .checked_subsumption(a, b, None)
                .unwrap()
                .is_none()
        );
    }
    #[test]
    fn datatype_guard_reuses_a_checked_complete_source_consistency_model() {
        let (s, _, _, _) = fixture();
        let mut source = s.compiled().source_ontology.as_ref().clone();
        source.interner_mut().intern_data_property("unused");
        let s = ReasonerSession::from_ontology(source).unwrap();
        s.prepare_countermodel(&crate::finite_model::CandidateLimits::default(), None)
            .unwrap();
        s.ensure_decided_datatypes(&CancellationToken::new())
            .unwrap();
        assert_eq!(s.countermodel_stats().consistency_hits, 1);
    }
    #[test]
    fn classifier_checked_negative_survives_witness_eviction_in_pair_cache() {
        let (mut s, a, _, _) = fixture();
        let c = s.intern_concepts(&["C"])[0];
        s = s
            .with_positive_implications(false)
            .with_checked_type_extensions(false);
        s.prepare_query_countermodel(
            ModelQuery::NotSubsumed(&Concept::named(a), &Concept::named(c)),
            &crate::finite_model::CandidateLimits::default(),
            None,
        )
        .unwrap();
        let classifier =
            SessionClassifier::new(&s, ToldFacts::extract(&s.compiled().source_ontology));
        assert_eq!(
            classifier.subsumed_with_cancel_opt(a, c, None).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert!(matches!(
            s.sub_cache.get(&(a, c)).as_deref(),
            Some(CacheEntry::Ready(SubsumptionResult::NotSubsumed))
        ));
        s.countermodels = Arc::new(countermodels::CountermodelStore::default());
        let classifier =
            SessionClassifier::new(&s, ToldFacts::extract(&s.compiled().source_ontology));
        assert_eq!(
            classifier
                .subsumed_reusing_completion(a, c, None, false)
                .unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(s.countermodel_stats().sub_fallbacks, 0);
    }
    #[test]
    fn older_incomplete_subsumption_cannot_erase_a_concurrent_checked_witness() {
        let (mut s, a, _, _) = fixture();
        let b = s.intern_concepts(&["unconstrained"])[0];
        let result = s
            .cached_subsumption(a, b, || {
                // Interleave publication with an already running pending probe.
                s.admit_subsumption_verdict((a, b), SubsumptionResult::NotSubsumed);
                Ok(SubsumptionResult::Unknown)
            })
            .unwrap();
        assert_eq!(result, SubsumptionResult::NotSubsumed);
        assert!(matches!(
            s.sub_cache.get(&(a, b)).as_deref(),
            Some(CacheEntry::Ready(SubsumptionResult::NotSubsumed))
        ));
    }
}
