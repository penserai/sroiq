//! Result-only admission for checked conservative one-point extensions.
use super::*;
use crate::extension::{
    Budget, CheckedExtensionFacts, CheckedTypeExtension, ExtensionLimits, ExtensionMiss,
    propose_with_budget, supports_source, verify_with_budget,
};
use std::collections::BTreeMap;
use std::mem::size_of;
use std::sync::atomic::AtomicBool;

const MAX_UNPRODUCTIVE_ATTEMPTS: u64 = 64;
const MAX_FRONTIER_CLASSES: usize = 64;
const MAX_FRONTIER_CANDIDATES: usize = 128;
const FRONTIER_ALTERNATIVES: usize = 2;
const MAX_RESULT_CACHE_ENTRIES: usize = 4_096;
const MAX_RESULT_CACHE_BYTES: usize = 8 * 1024 * 1024;
// BTree node links, allocator metadata, and occupancy slack. Certificate-owned
// allocations are charged separately by `CheckedTypeExtension::retained_bytes`.
const RESULT_CACHE_ENTRY_OVERHEAD: usize = 128;

type ExtensionResultKey = (ConceptName, Option<ConceptName>);

#[derive(Default, Debug)]
struct ExtensionResultCache {
    entries: BTreeMap<ExtensionResultKey, Option<Arc<CheckedTypeExtension>>>,
    bytes: usize,
}

impl ExtensionResultCache {
    fn entry_bytes(value: &Option<Arc<CheckedTypeExtension>>) -> usize {
        RESULT_CACHE_ENTRY_OVERHEAD
            .saturating_add(size_of::<ExtensionResultKey>())
            .saturating_add(size_of::<Option<Arc<CheckedTypeExtension>>>())
            .saturating_add(
                value
                    .as_ref()
                    .map_or(0, |certificate| certificate.retained_bytes()),
            )
    }

    fn get(&self, key: &ExtensionResultKey) -> Option<Option<Arc<CheckedTypeExtension>>> {
        self.entries.get(key).cloned()
    }

    fn admit(
        &mut self,
        key: ExtensionResultKey,
        value: Option<Arc<CheckedTypeExtension>>,
        max_entries: usize,
        max_bytes: usize,
    ) -> bool {
        if let Some(existing) = self.entries.get(&key) {
            // Positive evidence dominates an earlier negative cache result.
            // All other duplicate admissions retain the first stable value.
            if existing.is_some() || value.is_none() {
                return true;
            }
            let extra = value
                .as_ref()
                .map_or(0, |certificate| certificate.retained_bytes());
            let Some(next_bytes) = self.bytes.checked_add(extra) else {
                return false;
            };
            if next_bytes > max_bytes {
                return false;
            }
            self.entries.insert(key, value);
            self.bytes = next_bytes;
            return true;
        }

        if self.entries.len() >= max_entries {
            return false;
        }
        let charge = Self::entry_bytes(&value);
        let Some(next_bytes) = self.bytes.checked_add(charge) else {
            return false;
        };
        if next_bytes > max_bytes {
            return false;
        }
        self.entries.insert(key, value);
        self.bytes = next_bytes;
        true
    }
}

#[derive(Default, Debug)]
pub(super) struct ExtensionStore {
    attempts: AtomicU64,
    hits: AtomicU64,
    misses: AtomicU64,
    miss_streak: AtomicU64,
    source_checks: AtomicU64,
    source_rejections: AtomicU64,
    source_supported: OnceCell<bool>,
    circuit_open: AtomicBool,
    circuit_breaks: AtomicU64,
    transaction_work: AtomicU64,
    transaction_bytes: AtomicU64,
    transaction_budget_misses: AtomicU64,
    transaction_cancellations: AtomicU64,
    prepublication_cancellations: AtomicU64,
    type_facts: Mutex<Option<CheckedExtensionFacts>>,
    fact_observations: AtomicU64,
    derived_facts: AtomicU64,
    fact_queries: AtomicU64,
    fact_hits: AtomicU64,
    fact_bytes: AtomicU64,
    frontier: OnceCell<bool>,
    frontier_runs: AtomicU64,
    frontier_candidates: AtomicU64,
    frontier_certificates: AtomicU64,
    frontier_facts: AtomicU64,
    frontier_cancellations: AtomicU64,
    frontier_skips: AtomicU64,
    frontier_work: AtomicU64,
    frontier_bytes: AtomicU64,
    frontier_budget_misses: AtomicU64,
    result_cache_entries: AtomicU64,
    result_cache_bytes: AtomicU64,
    result_cache_admission_skips: AtomicU64,
    results: Mutex<ExtensionResultCache>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypeExtensionStats {
    pub source_checks: u64,
    pub source_rejections: u64,
    pub attempts: u64,
    pub hits: u64,
    pub misses: u64,
    pub circuit_breaks: u64,
    pub transaction_work: u64,
    pub transaction_bytes: usize,
    pub transaction_budget_misses: u64,
    pub transaction_cancellations: u64,
    pub prepublication_cancellations: u64,
    pub fact_observations: u64,
    pub derived_facts: u64,
    pub fact_queries: u64,
    pub fact_hits: u64,
    pub fact_bytes: usize,
    pub frontier_runs: u64,
    pub frontier_candidates: u64,
    pub frontier_certificates: u64,
    pub frontier_facts: u64,
    pub frontier_cancellations: u64,
    pub frontier_skips: u64,
    pub frontier_work: u64,
    pub frontier_bytes: usize,
    pub frontier_budget_misses: u64,
    pub result_cache_entries: usize,
    pub result_cache_bytes: usize,
    pub result_cache_limit_entries: usize,
    pub result_cache_limit_bytes: usize,
    pub result_cache_admission_skips: u64,
}

impl Default for TypeExtensionStats {
    fn default() -> Self {
        Self {
            source_checks: 0,
            source_rejections: 0,
            attempts: 0,
            hits: 0,
            misses: 0,
            circuit_breaks: 0,
            transaction_work: 0,
            transaction_bytes: 0,
            transaction_budget_misses: 0,
            transaction_cancellations: 0,
            prepublication_cancellations: 0,
            fact_observations: 0,
            derived_facts: 0,
            fact_queries: 0,
            fact_hits: 0,
            fact_bytes: 0,
            frontier_runs: 0,
            frontier_candidates: 0,
            frontier_certificates: 0,
            frontier_facts: 0,
            frontier_cancellations: 0,
            frontier_skips: 0,
            frontier_work: 0,
            frontier_bytes: 0,
            frontier_budget_misses: 0,
            result_cache_entries: 0,
            result_cache_bytes: 0,
            result_cache_limit_entries: MAX_RESULT_CACHE_ENTRIES,
            result_cache_limit_bytes: MAX_RESULT_CACHE_BYTES,
            result_cache_admission_skips: 0,
        }
    }
}

impl ExtensionStore {
    fn cached_result(&self, key: &ExtensionResultKey) -> Option<Option<Arc<CheckedTypeExtension>>> {
        self.results.lock().ok().and_then(|cache| cache.get(key))
    }

    fn admit_result_with_limits(
        &self,
        key: ExtensionResultKey,
        value: Option<Arc<CheckedTypeExtension>>,
        max_entries: usize,
        max_bytes: usize,
    ) -> bool {
        let admitted = self.results.lock().ok().is_some_and(|mut cache| {
            if !cache.admit(key, value, max_entries, max_bytes) {
                return false;
            }
            self.result_cache_entries
                .store(cache.entries.len() as u64, Ordering::Relaxed);
            self.result_cache_bytes
                .store(cache.bytes as u64, Ordering::Relaxed);
            true
        });
        if !admitted {
            self.result_cache_admission_skips
                .fetch_add(1, Ordering::Relaxed);
        }
        admitted
    }

    fn admit_result(
        &self,
        key: ExtensionResultKey,
        value: Option<Arc<CheckedTypeExtension>>,
    ) -> bool {
        self.admit_result_with_limits(key, value, MAX_RESULT_CACHE_ENTRIES, MAX_RESULT_CACHE_BYTES)
    }

    fn record_transaction_budget(&self, budget: &Budget<'_>) {
        self.transaction_work
            .fetch_add(budget.work() as u64, Ordering::Relaxed);
        self.transaction_bytes
            .fetch_add(budget.bytes() as u64, Ordering::Relaxed);
        if budget.exhausted() {
            self.transaction_budget_misses
                .fetch_add(1, Ordering::Relaxed);
        }
    }

    fn record_frontier_budget(&self, budget: &Budget<'_>) {
        self.frontier_work
            .fetch_add(budget.work() as u64, Ordering::Relaxed);
        self.frontier_bytes
            .fetch_add(budget.bytes() as u64, Ordering::Relaxed);
        if budget.exhausted() {
            self.frontier_budget_misses.fetch_add(1, Ordering::Relaxed);
        }
    }

    fn record_miss(&self) {
        self.misses.fetch_add(1, Ordering::Relaxed);
        let streak = self.miss_streak.fetch_add(1, Ordering::Relaxed) + 1;
        if streak >= MAX_UNPRODUCTIVE_ATTEMPTS && !self.circuit_open.swap(true, Ordering::AcqRel) {
            self.circuit_breaks.fetch_add(1, Ordering::Relaxed);
        }
    }

    fn record_hit(&self) {
        self.hits.fetch_add(1, Ordering::Relaxed);
        self.miss_streak.store(0, Ordering::Release);
    }

    fn contains_fact(
        &self,
        source: &Arc<Ontology>,
        positive: ConceptName,
        negative: Option<ConceptName>,
    ) -> bool {
        self.fact_queries.fetch_add(1, Ordering::Relaxed);
        if self.fact_observations.load(Ordering::Acquire) == 0 {
            return false;
        }
        let hit = self
            .type_facts
            .lock()
            .ok()
            .and_then(|facts| {
                facts
                    .as_ref()
                    .map(|facts| facts.contains(source, positive, negative))
            })
            .unwrap_or(false);
        if hit {
            self.fact_hits.fetch_add(1, Ordering::Relaxed);
        }
        hit
    }

    fn observe_certificate(
        &self,
        source: &Arc<Ontology>,
        certificate: &CheckedTypeExtension,
    ) -> Result<u64, ExtensionMiss> {
        let mut facts = self.type_facts.lock().map_err(|_| ExtensionMiss::Budget)?;
        if facts.is_none() {
            *facts = CheckedExtensionFacts::new(source);
        }
        let Some(facts) = facts.as_mut() else {
            return Err(ExtensionMiss::Budget);
        };
        let added = facts.observe(certificate)?;
        self.fact_observations.fetch_add(1, Ordering::Release);
        self.derived_facts.fetch_add(added, Ordering::Relaxed);
        self.fact_bytes
            .store(facts.bytes() as u64, Ordering::Relaxed);
        Ok(added)
    }

    fn merge_frontier(
        &self,
        source: &Arc<Ontology>,
        frontier: &CheckedExtensionFacts,
        certificates: u64,
    ) -> Result<u64, ExtensionMiss> {
        let mut facts = self.type_facts.lock().map_err(|_| ExtensionMiss::Budget)?;
        if facts.is_none() {
            *facts = CheckedExtensionFacts::new(source);
        }
        let Some(facts) = facts.as_mut() else {
            return Err(ExtensionMiss::Budget);
        };
        let added = facts.merge(frontier)?;
        self.fact_observations
            .fetch_add(certificates, Ordering::Release);
        self.derived_facts.fetch_add(added, Ordering::Relaxed);
        self.frontier_facts.fetch_add(added, Ordering::Relaxed);
        self.fact_bytes
            .store(facts.bytes() as u64, Ordering::Relaxed);
        Ok(added)
    }
}

pub(super) fn enabled_from_env() -> bool {
    enabled_from_value(
        std::env::var("SROIQ_CHECKED_TYPE_EXTENSIONS")
            .ok()
            .as_deref(),
    )
}

fn enabled_from_value(value: Option<&str>) -> bool {
    !matches!(value, Some("0" | "false"))
}

impl ReasonerSession {
    /// Enable or disable result-only checked one-point extensions. Switching
    /// policy detaches query caches so an earlier theorem cannot leak through
    /// a disabled caller.
    #[must_use]
    pub fn with_checked_type_extensions(mut self, enabled: bool) -> Self {
        self.checked_type_extensions = enabled;
        self.invalidate_query_caches();
        self.pool = Arc::new(Mutex::new(None));
        self.extensions = Arc::new(ExtensionStore::default());
        self
    }

    pub fn type_extension_stats(&self) -> TypeExtensionStats {
        TypeExtensionStats {
            source_checks: self.extensions.source_checks.load(Ordering::Relaxed),
            source_rejections: self.extensions.source_rejections.load(Ordering::Relaxed),
            attempts: self.extensions.attempts.load(Ordering::Relaxed),
            hits: self.extensions.hits.load(Ordering::Relaxed),
            misses: self.extensions.misses.load(Ordering::Relaxed),
            circuit_breaks: self.extensions.circuit_breaks.load(Ordering::Relaxed),
            transaction_work: self.extensions.transaction_work.load(Ordering::Relaxed),
            transaction_bytes: self.extensions.transaction_bytes.load(Ordering::Relaxed) as usize,
            transaction_budget_misses: self
                .extensions
                .transaction_budget_misses
                .load(Ordering::Relaxed),
            transaction_cancellations: self
                .extensions
                .transaction_cancellations
                .load(Ordering::Relaxed),
            prepublication_cancellations: self
                .extensions
                .prepublication_cancellations
                .load(Ordering::Relaxed),
            fact_observations: self.extensions.fact_observations.load(Ordering::Relaxed),
            derived_facts: self.extensions.derived_facts.load(Ordering::Relaxed),
            fact_queries: self.extensions.fact_queries.load(Ordering::Relaxed),
            fact_hits: self.extensions.fact_hits.load(Ordering::Relaxed),
            fact_bytes: self.extensions.fact_bytes.load(Ordering::Relaxed) as usize,
            frontier_runs: self.extensions.frontier_runs.load(Ordering::Relaxed),
            frontier_candidates: self.extensions.frontier_candidates.load(Ordering::Relaxed),
            frontier_certificates: self
                .extensions
                .frontier_certificates
                .load(Ordering::Relaxed),
            frontier_facts: self.extensions.frontier_facts.load(Ordering::Relaxed),
            frontier_cancellations: self
                .extensions
                .frontier_cancellations
                .load(Ordering::Relaxed),
            frontier_skips: self.extensions.frontier_skips.load(Ordering::Relaxed),
            frontier_work: self.extensions.frontier_work.load(Ordering::Relaxed),
            frontier_bytes: self.extensions.frontier_bytes.load(Ordering::Relaxed) as usize,
            frontier_budget_misses: self
                .extensions
                .frontier_budget_misses
                .load(Ordering::Relaxed),
            result_cache_entries: self.extensions.result_cache_entries.load(Ordering::Relaxed)
                as usize,
            result_cache_bytes: self.extensions.result_cache_bytes.load(Ordering::Relaxed) as usize,
            result_cache_limit_entries: MAX_RESULT_CACHE_ENTRIES,
            result_cache_limit_bytes: MAX_RESULT_CACHE_BYTES,
            result_cache_admission_skips: self
                .extensions
                .result_cache_admission_skips
                .load(Ordering::Relaxed),
        }
    }

    pub(super) fn checked_extension_satisfiable(
        &self,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        self.checked_type_extension(class, None, token)
    }

    pub(super) fn checked_extension_non_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        self.checked_type_extension(sub, Some(sup), token)
    }

    fn checked_type_extension(
        &self,
        positive: ConceptName,
        negative: Option<ConceptName>,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let compiled = self.compiled();
        if !self.checked_type_extensions
            || compiled.source_axiom_count as usize != compiled.source_ontology.len()
            || !compiled.source_ontology.imports_are_resolved()
        {
            return Ok(false);
        }
        let limits = ExtensionLimits::default();
        let source_supported = *self.extensions.source_supported.get_or_try_init(
            || -> Result<bool, ReasonerError> {
                self.extensions
                    .source_checks
                    .fetch_add(1, Ordering::Relaxed);
                match supports_source(&compiled.source_ontology, &compiled.registry, limits, token)
                {
                    Ok(()) => Ok(true),
                    Err(ExtensionMiss::Cancelled) => Err(ReasonerError::Cancelled),
                    Err(_) => {
                        self.extensions
                            .source_rejections
                            .fetch_add(1, Ordering::Relaxed);
                        Ok(false)
                    }
                }
            },
        )?;
        if !source_supported {
            return Ok(false);
        }
        let key = (positive, negative);
        if self
            .extensions
            .contains_fact(&compiled.source_ontology, positive, negative)
        {
            return Ok(true);
        }
        let cached = self.extensions.cached_result(&key);
        if cached.as_ref().is_some_and(|certificate| {
            certificate
                .as_ref()
                .is_some_and(|certificate| match negative {
                    None => certificate.witnesses_satisfiable(&compiled.source_ontology, positive),
                    Some(negative) => certificate.witnesses_non_subsumption(
                        &compiled.source_ontology,
                        positive,
                        negative,
                    ),
                })
        }) {
            return Ok(true);
        }
        if !self
            .source_consistency
            .get()
            .is_some_and(|authority| authority.is_for(&compiled.source_ontology))
        {
            match self.check_consistency_portfolio(token)? {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
            }
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(false);
        };
        if !authority.is_for(&compiled.source_ontology) {
            return Ok(false);
        }

        if self.extensions.fact_observations.load(Ordering::Acquire) > 0 {
            let frontier =
                self.extensions
                    .frontier
                    .get_or_try_init(|| -> Result<bool, ReasonerError> {
                        self.extensions
                            .frontier_runs
                            .fetch_add(1, Ordering::Relaxed);
                        match self.populate_extension_frontier(compiled, authority, token) {
                            Err(ReasonerError::Cancelled) => {
                                self.extensions
                                    .frontier_cancellations
                                    .fetch_add(1, Ordering::Relaxed);
                                Err(ReasonerError::Cancelled)
                            }
                            result => result,
                        }
                    })?;
            if *frontier
                && self
                    .extensions
                    .contains_fact(&compiled.source_ontology, positive, negative)
            {
                return Ok(true);
            }
        }
        if cached.is_some() {
            return Ok(false);
        }
        if self.extensions.circuit_open.load(Ordering::Acquire) {
            return Ok(false);
        }

        self.extensions.attempts.fetch_add(1, Ordering::Relaxed);
        let mut budget = Budget::new(limits, token);
        let transaction = (|| -> Result<Option<CheckedTypeExtension>, ExtensionMiss> {
            let proposals = propose_with_budget(
                Arc::clone(&compiled.source_ontology),
                &compiled.registry,
                positive,
                negative,
                &mut budget,
            )?;
            for proposal in proposals {
                match verify_with_budget(
                    &compiled.source_ontology,
                    authority,
                    &compiled.registry,
                    proposal,
                    &mut budget,
                ) {
                    Ok(certificate)
                        if certificate.is_for(&compiled.source_ontology)
                            && authority.is_for(&compiled.source_ontology) =>
                    {
                        return Ok(Some(certificate));
                    }
                    Err(miss @ (ExtensionMiss::Budget | ExtensionMiss::Cancelled)) => {
                        return Err(miss);
                    }
                    Ok(_) | Err(_) => {}
                }
            }
            Ok(None)
        })();
        self.extensions.record_transaction_budget(&budget);
        // Verification is deliberately separated from authority publication.
        // This check is the linearization boundary: cancellation observed here
        // publishes neither positive facts nor a negative cache result. A
        // cancellation racing after this check may return the checked result.
        if !matches!(transaction, Err(ExtensionMiss::Cancelled))
            && matches!(budget.check(), Err(ExtensionMiss::Cancelled))
        {
            self.extensions
                .transaction_cancellations
                .fetch_add(1, Ordering::Relaxed);
            self.extensions
                .prepublication_cancellations
                .fetch_add(1, Ordering::Relaxed);
            return Err(ReasonerError::Cancelled);
        }
        match transaction {
            Ok(Some(certificate)) => {
                let certificate = Arc::new(certificate);
                let observed = self
                    .extensions
                    .observe_certificate(&compiled.source_ontology, &certificate)
                    .is_ok();
                self.extensions.record_hit();
                if !observed {
                    self.extensions.admit_result(key, Some(certificate));
                }
                Ok(true)
            }
            Err(ExtensionMiss::Cancelled) => {
                self.extensions
                    .transaction_cancellations
                    .fetch_add(1, Ordering::Relaxed);
                Err(ReasonerError::Cancelled)
            }
            Ok(None) | Err(_) => {
                self.extensions.record_miss();
                self.extensions.admit_result(key, None);
                Ok(false)
            }
        }
    }

    /// Build a small deterministic frontier in local storage, then publish its
    /// existential facts atomically. A cancellation or limit publishes no
    /// partial frontier.
    fn populate_extension_frontier(
        &self,
        compiled: &CompiledOntology,
        authority: &CheckedConsistency,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let source = &compiled.source_ontology;
        let public = (0..source.interner().concept_count())
            .map(|raw| ConceptName::from_raw(raw as u32))
            .filter(|concept| source.interner().is_public_concept(*concept))
            .collect::<Vec<_>>();
        if public.is_empty() || public.len() > MAX_FRONTIER_CLASSES {
            self.extensions
                .frontier_skips
                .fetch_add(1, Ordering::Relaxed);
            return Ok(false);
        }
        let Some(mut facts) = CheckedExtensionFacts::new(source) else {
            self.extensions
                .frontier_skips
                .fetch_add(1, Ordering::Relaxed);
            return Ok(false);
        };
        let limits = ExtensionLimits {
            alternatives: FRONTIER_ALTERNATIVES,
            work: 250_000,
            bytes: 512 * 1024,
            ..ExtensionLimits::default()
        };
        let mut budget = Budget::new(limits, token);
        let result = (|| -> Result<bool, ReasonerError> {
            let mut candidates = 0usize;
            let mut certificates = 0u64;
            'classes: for positive in public {
                if token.is_some_and(CancellationToken::is_cancelled) {
                    return Err(ReasonerError::Cancelled);
                }
                let proposals = match propose_with_budget(
                    Arc::clone(source),
                    &compiled.registry,
                    positive,
                    None,
                    &mut budget,
                ) {
                    Ok(proposals) => proposals,
                    Err(ExtensionMiss::Cancelled) => return Err(ReasonerError::Cancelled),
                    Err(ExtensionMiss::Budget) => {
                        self.extensions
                            .frontier_skips
                            .fetch_add(1, Ordering::Relaxed);
                        return Ok(false);
                    }
                    Err(_) => continue,
                };
                for proposal in proposals {
                    if candidates >= MAX_FRONTIER_CANDIDATES {
                        break 'classes;
                    }
                    candidates += 1;
                    self.extensions
                        .frontier_candidates
                        .fetch_add(1, Ordering::Relaxed);
                    match verify_with_budget(
                        source,
                        authority,
                        &compiled.registry,
                        proposal,
                        &mut budget,
                    ) {
                        Ok(certificate)
                            if certificate.is_for(source) && authority.is_for(source) =>
                        {
                            if facts.observe(&certificate).is_err() {
                                self.extensions
                                    .frontier_skips
                                    .fetch_add(1, Ordering::Relaxed);
                                return Ok(false);
                            }
                            certificates += 1;
                            self.extensions
                                .frontier_certificates
                                .fetch_add(1, Ordering::Relaxed);
                        }
                        Err(ExtensionMiss::Cancelled) => return Err(ReasonerError::Cancelled),
                        Err(ExtensionMiss::Budget) => {
                            self.extensions
                                .frontier_skips
                                .fetch_add(1, Ordering::Relaxed);
                            return Ok(false);
                        }
                        Ok(_) | Err(_) => {}
                    }
                }
            }
            if token.is_some_and(CancellationToken::is_cancelled) || !authority.is_for(source) {
                return Err(ReasonerError::Cancelled);
            }
            if self
                .extensions
                .merge_frontier(source, &facts, certificates)
                .is_err()
            {
                self.extensions
                    .frontier_skips
                    .fetch_add(1, Ordering::Relaxed);
                return Ok(false);
            }
            Ok(true)
        })();
        self.extensions.record_frontier_budget(&budget);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::precondition::AboxDelta;

    fn empty_named_source() -> (Ontology, ConceptName, ConceptName) {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("A");
        let b = source.interner_mut().intern_concept("B");
        (source, a, b)
    }

    #[test]
    fn extensions_default_on_and_accept_an_explicit_kill_switch() {
        assert!(enabled_from_value(None));
        assert!(enabled_from_value(Some("1")));
        assert!(enabled_from_value(Some("true")));
        assert!(!enabled_from_value(Some("0")));
        assert!(!enabled_from_value(Some("false")));
    }

    #[test]
    fn result_only_extensions_answer_sat_and_non_subsumption_without_a_model() {
        let (source, a, b) = empty_named_source();
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_finite_models(false)
            .with_checked_type_extensions(true);
        assert_eq!(
            session.is_named_satisfiable(a).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert_eq!(
            session.is_named_subsumed_by(a, b).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        let stats = session.type_extension_stats();
        assert_eq!(stats.attempts, 1);
        assert_eq!(stats.hits, 1);
        assert_eq!(stats.misses, 0);
        assert_eq!(stats.source_checks, 1);
        assert_eq!(stats.source_rejections, 0);
        assert_eq!(stats.fact_observations, 1);
        assert_eq!(stats.derived_facts, 2);
        assert_eq!(stats.fact_queries, 2);
        assert_eq!(stats.fact_hits, 1);
        assert!(stats.fact_bytes > 0);
        assert_eq!(stats.frontier_runs, 0);
        assert_eq!(stats.result_cache_entries, 0);
        assert_eq!(stats.result_cache_bytes, 0);
        assert_eq!(session.countermodel_stats().retained_models, 0);
        assert!(session.cached_countermodel().is_none());
        assert!(session.cached_countermodels().is_empty());
    }

    #[test]
    fn explicit_disablement_routes_both_queries_to_ordinary_reasoning() {
        let (source, a, b) = empty_named_source();
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_checked_type_extensions(false);
        assert_eq!(
            session.is_named_satisfiable(a).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert_eq!(
            session.is_named_subsumed_by(a, b).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(
            session.type_extension_stats(),
            TypeExtensionStats::default()
        );
    }

    #[test]
    fn inconsistent_sources_never_authorize_an_extension() {
        let (mut source, a, _) = empty_named_source();
        source.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Bottom));
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_checked_type_extensions(true);
        assert_eq!(
            session.is_named_satisfiable(a).unwrap(),
            SatisfiabilityResult::Unsatisfiable
        );
        assert_eq!(
            session.type_extension_stats(),
            TypeExtensionStats {
                source_checks: 1,
                fact_queries: 1,
                ..TypeExtensionStats::default()
            }
        );
    }

    #[test]
    fn unsupported_sources_miss_and_fall_back_without_a_wrong_answer() {
        let (mut source, a, b) = empty_named_source();
        let role = source.interner_mut().intern_role("r");
        source.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(role)));
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_checked_type_extensions(true);
        assert_eq!(
            session.is_named_subsumed_by(a, b).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(
            session.type_extension_stats(),
            TypeExtensionStats {
                source_checks: 1,
                source_rejections: 1,
                attempts: 0,
                hits: 0,
                misses: 0,
                circuit_breaks: 0,
                ..TypeExtensionStats::default()
            }
        );
    }

    #[test]
    fn cancellation_publishes_nothing_and_a_fresh_retry_succeeds() {
        let (source, a, _) = empty_named_source();
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_checked_type_extensions(true);
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.is_named_satisfiable_with_cancel(a, &token),
            Err(ReasonerError::Cancelled)
        ));
        assert_eq!(
            session.type_extension_stats(),
            TypeExtensionStats::default()
        );
        assert_eq!(
            session.is_named_satisfiable(a).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert_eq!(session.type_extension_stats().hits, 1);
    }

    fn assert_every_direct_publication_checkpoint_is_atomic(
        source: Ontology,
        positive: ConceptName,
        negative: Option<ConceptName>,
        expected: bool,
    ) {
        let mut saw_prepublication_cancellation = false;
        let mut completed = false;
        for checks in 0..512 {
            let session = ReasonerSession::from_ontology(source.clone())
                .unwrap()
                .with_positive_implications(false)
                .with_finite_models(false)
                .with_checked_type_extensions(true);
            assert_eq!(session.check_consistency(), Consistency::Consistent);
            session.extensions.source_supported.set(true).unwrap();
            let token = CancellationToken::after_checks(checks);
            match session.checked_type_extension(positive, negative, Some(&token)) {
                Err(ReasonerError::Cancelled) => {
                    let stats = session.type_extension_stats();
                    assert_eq!(stats.fact_observations, 0);
                    assert_eq!(stats.derived_facts, 0);
                    assert_eq!(stats.result_cache_entries, 0);
                    assert_eq!(stats.result_cache_bytes, 0);
                    assert_eq!(stats.hits, 0);
                    assert_eq!(stats.misses, 0);
                    if stats.prepublication_cancellations == 1 {
                        saw_prepublication_cancellation = true;
                        assert_eq!(stats.attempts, 1);
                        assert_eq!(stats.transaction_cancellations, 1);
                        assert_eq!(
                            session
                                .checked_type_extension(positive, negative, None)
                                .unwrap(),
                            expected
                        );
                    } else {
                        assert_eq!(stats.prepublication_cancellations, 0);
                    }
                }
                Ok(actual) => {
                    assert_eq!(actual, expected);
                    completed = true;
                    break;
                }
                Err(error) => panic!("unexpected extension error: {error:?}"),
            }
        }
        assert!(
            saw_prepublication_cancellation,
            "fault injection never reached the final publication checkpoint"
        );
        assert!(completed, "fault injection never reached a successful call");
    }

    #[test]
    fn cancellation_at_every_direct_publication_checkpoint_retains_no_result() {
        let (source, a, _) = empty_named_source();
        assert_every_direct_publication_checkpoint_is_atomic(source, a, None, true);

        let (mut source, a, b) = empty_named_source();
        let individual = source.interner_mut().intern_individual("only");
        source.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::Nominal(individual),
        ));
        assert_every_direct_publication_checkpoint_is_atomic(source, a, Some(b), false);
    }

    #[test]
    fn vocabulary_mutation_detaches_authority_while_a_sibling_keeps_its_snapshot() {
        let (source, a, b) = empty_named_source();
        let mut changed = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_checked_type_extensions(true);
        let sibling = changed.clone();
        assert_eq!(
            changed.is_named_subsumed_by(a, b).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(sibling.type_extension_stats().hits, 1);

        let fresh = changed.intern_concepts(&["Fresh"])[0];
        assert_eq!(
            changed.type_extension_stats(),
            TypeExtensionStats::default()
        );
        assert_eq!(
            changed.is_named_satisfiable(fresh).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert_eq!(changed.type_extension_stats().hits, 1);
        assert_eq!(sibling.type_extension_stats().hits, 1);
        assert_eq!(
            sibling.is_named_satisfiable(a).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert_eq!(sibling.type_extension_stats().hits, 1);
        assert_eq!(sibling.type_extension_stats().fact_hits, 1);
    }

    #[test]
    fn repeated_queries_reuse_a_checked_result_without_replaying_the_source() {
        let (source, a, b) = empty_named_source();
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_finite_models(false)
            .with_checked_type_extensions(true);
        for _ in 0..3 {
            assert_eq!(
                session.is_named_subsumed_by(a, b).unwrap(),
                SubsumptionResult::NotSubsumed
            );
        }
        let stats = session.type_extension_stats();
        assert_eq!(stats.source_checks, 1);
        assert_eq!(stats.attempts, 1);
        assert_eq!(stats.hits, 1);
        assert_eq!(stats.misses, 0);
        assert_eq!(stats.fact_observations, 1);
        assert_eq!(stats.fact_queries, 3);
        assert_eq!(stats.fact_hits, 2);
    }

    #[test]
    fn unproductive_supported_sources_open_a_bounded_fallback_circuit() {
        let mut source = Ontology::new();
        let classes = (0..12)
            .map(|index| source.interner_mut().intern_concept(&format!("C{index}")))
            .collect::<Vec<_>>();
        let individual = source.interner_mut().intern_individual("only");
        source.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::Nominal(individual),
        ));
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_finite_models(false)
            .with_checked_type_extensions(true);
        for &sub in &classes {
            for &sup in &classes {
                if sub != sup {
                    assert!(
                        !session
                            .checked_extension_non_subsumption(sub, sup, None)
                            .unwrap()
                    );
                }
            }
        }
        let stats = session.type_extension_stats();
        assert!(stats.transaction_work > 0);
        assert_eq!(
            stats,
            TypeExtensionStats {
                source_checks: 1,
                source_rejections: 0,
                attempts: MAX_UNPRODUCTIVE_ATTEMPTS,
                hits: 0,
                misses: MAX_UNPRODUCTIVE_ATTEMPTS,
                circuit_breaks: 1,
                fact_queries: 132,
                transaction_work: stats.transaction_work,
                result_cache_entries: MAX_UNPRODUCTIVE_ATTEMPTS as usize,
                result_cache_bytes: stats.result_cache_bytes,
                ..TypeExtensionStats::default()
            }
        );
        assert!(stats.result_cache_bytes <= MAX_RESULT_CACHE_BYTES);
    }

    #[test]
    fn productive_stores_still_bound_a_later_direct_miss_streak() {
        let store = ExtensionStore::default();
        store.record_hit();
        for _ in 0..MAX_UNPRODUCTIVE_ATTEMPTS - 1 {
            store.record_miss();
            assert!(!store.circuit_open.load(Ordering::Acquire));
        }
        store.record_miss();
        assert!(store.circuit_open.load(Ordering::Acquire));
        assert_eq!(store.hits.load(Ordering::Relaxed), 1);
        assert_eq!(store.misses.load(Ordering::Relaxed), 64);
        assert_eq!(store.circuit_breaks.load(Ordering::Relaxed), 1);
    }

    #[test]
    fn result_cache_declines_entry_and_byte_overflow_without_evicting_authority() {
        let first = (ConceptName::from_raw(1), None);
        let second = (ConceptName::from_raw(2), Some(ConceptName::from_raw(3)));
        let charge = ExtensionResultCache::entry_bytes(&None);
        let store = ExtensionStore::default();

        assert!(store.admit_result_with_limits(first, None, 1, charge));
        assert!(store.admit_result_with_limits(first, None, 1, charge));
        assert!(!store.admit_result_with_limits(second, None, 1, charge));
        assert!(matches!(store.cached_result(&first), Some(None)));
        assert!(store.cached_result(&second).is_none());
        assert_eq!(store.result_cache_entries.load(Ordering::Relaxed), 1);
        assert_eq!(
            store.result_cache_bytes.load(Ordering::Relaxed),
            charge as u64
        );
        assert_eq!(
            store.result_cache_admission_skips.load(Ordering::Relaxed),
            1
        );

        let byte_limited = ExtensionStore::default();
        assert!(!byte_limited.admit_result_with_limits(first, None, 1, charge.saturating_sub(1)));
        assert!(byte_limited.cached_result(&first).is_none());
        assert_eq!(
            byte_limited
                .result_cache_admission_skips
                .load(Ordering::Relaxed),
            1
        );
    }

    #[test]
    fn saturated_result_cache_declines_reuse_but_preserves_current_fallback() {
        let (mut source, a, b) = empty_named_source();
        let individual = source.interner_mut().intern_individual("only");
        source.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::Nominal(individual),
        ));
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_finite_models(false)
            .with_checked_type_extensions(true);
        for raw in 10_000..10_000 + MAX_RESULT_CACHE_ENTRIES as u32 {
            assert!(
                session
                    .extensions
                    .admit_result((ConceptName::from_raw(raw), None), None)
            );
        }

        assert!(
            !session
                .checked_extension_non_subsumption(a, b, None)
                .unwrap()
        );
        assert_eq!(
            session.is_named_subsumed_by(a, b).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        let stats = session.type_extension_stats();
        assert_eq!(stats.result_cache_entries, MAX_RESULT_CACHE_ENTRIES);
        assert!(stats.result_cache_bytes <= MAX_RESULT_CACHE_BYTES);
        assert_eq!(stats.result_cache_admission_skips, 2);
    }

    #[test]
    fn abox_add_and_retract_detach_results_but_preserve_a_sibling_snapshot() {
        let (mut source, a, b) = empty_named_source();
        let individual = source.interner_mut().intern_individual("old");
        let assertion = Axiom::ClassAssertion(Concept::Named(a), individual);
        let mut changed = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_finite_models(false)
            .with_checked_type_extensions(true);
        let sibling = changed.clone();
        assert_eq!(
            changed.is_named_subsumed_by(b, a).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(sibling.type_extension_stats().hits, 1);

        changed
            .apply_abox_delta(&AboxDelta {
                adds: vec![assertion.clone()],
                removes: Vec::new(),
            })
            .unwrap();
        assert_eq!(
            changed.type_extension_stats(),
            TypeExtensionStats::default()
        );
        assert_eq!(
            changed.is_named_subsumed_by(b, a).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(changed.type_extension_stats().hits, 1);

        changed
            .apply_abox_delta(&AboxDelta {
                adds: Vec::new(),
                removes: vec![assertion],
            })
            .unwrap();
        assert_eq!(
            changed.type_extension_stats(),
            TypeExtensionStats::default()
        );
        assert_eq!(
            changed.is_named_subsumed_by(b, a).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(changed.type_extension_stats().hits, 1);
        assert_eq!(sibling.type_extension_stats().hits, 1);
    }

    #[test]
    fn concurrent_sat_queries_publish_one_checked_extension() {
        let (source, a, _) = empty_named_source();
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_checked_type_extensions(true);
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    assert_eq!(
                        session.is_named_satisfiable(a).unwrap(),
                        SatisfiabilityResult::Satisfiable
                    );
                });
            }
        });
        let stats = session.type_extension_stats();
        assert_eq!(stats.source_checks, 1);
        assert_eq!(stats.attempts, 1);
        assert_eq!(stats.hits, 1);
        assert_eq!(stats.misses, 0);
        assert_eq!(stats.fact_observations, 1);
    }

    #[test]
    fn bounded_frontier_learns_complementary_union_types_without_a_model() {
        let mut source = Ontology::new();
        let request = source.interner_mut().intern_concept("Request");
        let a = source.interner_mut().intern_concept("A");
        let b = source.interner_mut().intern_concept("B");
        source.add_axiom(Axiom::SubClassOf(
            Concept::Named(request),
            Concept::Or(vec![Concept::Named(a), Concept::Named(b)]),
        ));
        source.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(a),
            Concept::Named(b),
        ]));
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_finite_models(false)
            .with_checked_type_extensions(true);

        assert_eq!(
            session.is_named_subsumed_by(request, a).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(session.type_extension_stats().attempts, 1);
        assert_eq!(session.type_extension_stats().frontier_runs, 0);

        assert_eq!(
            session.is_named_subsumed_by(request, b).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        let stats = session.type_extension_stats();
        assert_eq!(stats.attempts, 1);
        assert_eq!(stats.hits, 1);
        assert_eq!(stats.frontier_runs, 1);
        assert!(stats.frontier_candidates >= 2);
        assert!(stats.frontier_certificates >= 2);
        assert!(stats.frontier_facts > 0);
        assert!(stats.fact_hits >= 1);
        assert_eq!(session.countermodel_stats().retained_models, 0);
        assert!(session.cached_countermodel().is_none());
        assert!(session.cached_countermodels().is_empty());
    }

    #[test]
    fn oversized_frontier_skips_once_and_preserves_direct_fallback() {
        let mut source = Ontology::new();
        let classes = (0..=MAX_FRONTIER_CLASSES)
            .map(|index| source.interner_mut().intern_concept(&format!("C{index}")))
            .collect::<Vec<_>>();
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_finite_models(false)
            .with_checked_type_extensions(true);

        assert_eq!(
            session.is_named_satisfiable(classes[0]).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert_eq!(
            session.is_named_satisfiable(classes[1]).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        let stats = session.type_extension_stats();
        assert_eq!(stats.frontier_runs, 1);
        assert_eq!(stats.frontier_skips, 1);
        assert_eq!(stats.frontier_candidates, 0);
        assert_eq!(stats.attempts, 2);
        assert_eq!(stats.hits, 2);
    }

    #[test]
    fn cancelled_frontier_publishes_no_partial_facts_and_can_retry() {
        let mut source = Ontology::new();
        let classes = (0..MAX_FRONTIER_CLASSES)
            .map(|index| source.interner_mut().intern_concept(&format!("C{index}")))
            .collect::<Vec<_>>();
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_finite_models(false)
            .with_checked_type_extensions(true);

        assert!(
            session
                .checked_extension_satisfiable(classes[0], None)
                .unwrap()
        );
        let before = session.type_extension_stats();
        let token = CancellationToken::after_checks(50);
        assert!(matches!(
            session.checked_extension_satisfiable(classes[1], Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        let cancelled = session.type_extension_stats();
        assert_eq!(cancelled.frontier_runs, 1);
        assert_eq!(cancelled.frontier_cancellations, 1);
        assert!(cancelled.frontier_certificates > 0);
        assert_eq!(cancelled.fact_observations, before.fact_observations);
        assert_eq!(cancelled.derived_facts, before.derived_facts);
        assert_eq!(cancelled.frontier_facts, 0);

        assert!(
            session
                .checked_extension_satisfiable(classes[1], None)
                .unwrap()
        );
        let retried = session.type_extension_stats();
        assert_eq!(retried.frontier_runs, 2);
        assert_eq!(retried.frontier_cancellations, 1);
        assert!(retried.frontier_facts > 0);
        assert_eq!(retried.attempts, 1);
    }

    #[test]
    fn aggregate_frontier_budget_discards_partial_certificates() {
        let mut source = Ontology::new();
        let classes = (0..MAX_FRONTIER_CLASSES)
            .map(|index| source.interner_mut().intern_concept(&format!("C{index}")))
            .collect::<Vec<_>>();
        for _ in 0..1_000 {
            source.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
        }
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_positive_implications(false)
            .with_finite_models(false)
            .with_checked_type_extensions(true);

        assert!(
            session
                .checked_extension_satisfiable(classes[0], None)
                .unwrap()
        );
        let before = session.type_extension_stats();
        assert!(
            session
                .checked_extension_satisfiable(classes[1], None)
                .unwrap()
        );
        let stats = session.type_extension_stats();
        assert_eq!(stats.frontier_runs, 1);
        assert_eq!(stats.frontier_budget_misses, 1);
        assert_eq!(stats.frontier_skips, 1);
        assert!(stats.frontier_candidates > 0);
        assert!(stats.frontier_certificates > 0);
        assert_eq!(stats.frontier_facts, 0);
        assert!(stats.frontier_work <= 250_001);
        assert!(stats.frontier_bytes <= 512 * 1024);
        assert_eq!(stats.fact_observations, before.fact_observations + 1);
        assert_eq!(stats.attempts, 2);
        assert_eq!(stats.hits, 2);
    }
}
