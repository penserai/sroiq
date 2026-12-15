//! Query witnesses over an independently validated, immutable source model.
//! Neither membership nor failure to find a witness establishes entailment.
use super::{Evaluator, ModelRejection, ValidatedModel, check_concept};
use crate::CancellationToken;
use crate::finite_model::CandidateMiss;
use crate::finite_model::packed::{ModelStorage, ObjectView, PackedInterpretation};
use crate::finite_model::{Budget, CandidateLimits, CandidateStats, Interpretation};
use sroiq_syntax::{Concept, ConceptName, FxMap, IndividualName, Ontology};
use std::borrow::Cow;
use std::sync::Arc;
use std::time::Duration;

/// Only the original-source validator can create this transferable model.
/// Its vocabulary and meaning are bound to the exact `Arc`, not a digest.
#[derive(Debug)]
pub struct OwnedValidatedModel {
    source: Arc<Ontology>,
    storage: ModelStorage,
    stats: CandidateStats,
}

impl ValidatedModel<'_> {
    /// Transfer the checked interpretation without cloning it. A structurally
    /// equal ontology or a replacement interner cannot rebind the validation.
    pub fn into_owned(self, source: Arc<Ontology>) -> Result<OwnedValidatedModel, ModelRejection> {
        if !std::ptr::eq(self.source, source.as_ref()) {
            return Err(ModelRejection::SourceMismatch);
        }
        Ok(OwnedValidatedModel {
            source,
            storage: ModelStorage::Expanded(self.interpretation),
            stats: self.stats,
        })
    }
}

/// A separate, short budget for pure query evaluation; no SAT is run here.
#[derive(Clone, Debug)]
pub struct QueryLimits {
    pub nodes: usize,
    pub expression_cells: usize,
    pub operations: usize,
    pub time: Duration,
}
impl Default for QueryLimits {
    fn default() -> Self {
        Self {
            nodes: 4_096,
            expression_cells: 65_536,
            operations: 1_000_000,
            time: Duration::from_millis(25),
        }
    }
}

/// The proposition for which a concrete object would supply a witness.
#[derive(Clone, Copy, Debug)]
pub enum ModelQuery<'a> {
    Satisfiable(&'a Concept),
    NotSubsumed(&'a Concept, &'a Concept),
    NotInstance(IndividualName, &'a Concept),
}

/// Owned query syntax accompanies a witness so it remains inspectable after
/// the caller's expressions and session have gone away.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WitnessQuery {
    Satisfiable(Concept),
    NotSubsumed(Concept, Concept),
    NotInstance(IndividualName, Concept),
}

/// A checked object in a checked model of the exact original source.
/// The model is immutable, and no unchecked witness constructor is exposed.
#[derive(Clone, Debug)]
pub struct ModelWitness {
    model: Arc<OwnedValidatedModel>,
    object: usize,
    query: WitnessQuery,
}
impl ModelWitness {
    pub(crate) fn compact_with_budget(
        self,
        budget: &Budget<'_>,
    ) -> (Self, Result<(), CandidateMiss>) {
        let (model, result) = self.model.compact_with_budget(budget);
        (
            Self {
                model,
                object: self.object,
                query: self.query,
            },
            result,
        )
    }
    pub fn model(&self) -> &Arc<OwnedValidatedModel> {
        &self.model
    }
    pub fn object(&self) -> usize {
        self.object
    }
    pub fn query(&self) -> &WitnessQuery {
        &self.query
    }
}

impl OwnedValidatedModel {
    pub fn source(&self) -> &Arc<Ontology> {
        &self.source
    }
    /// Borrow an expanded model or explicitly expand a compact model for diagnostics.
    /// The expanded copy is caller-owned and is never cached in the checked model.
    pub fn interpretation(&self) -> Cow<'_, Interpretation> {
        match &self.storage {
            ModelStorage::Expanded(m) => Cow::Borrowed(m),
            ModelStorage::Packed(m) => Cow::Owned(m.expand()),
        }
    }
    // Trusted original-signature IDs, used only to prioritize discovery
    // candidates. A true membership in one model never establishes entailment.
    pub(crate) fn class_member(&self, class: ConceptName, object: usize) -> bool {
        self.storage.class_member(class.as_u32() as usize, object)
    }
    pub(crate) fn individual_object(&self, individual: IndividualName) -> usize {
        self.storage.individual(individual.as_u32() as usize)
    }
    pub fn object_count(&self) -> usize {
        self.storage.objects()
    }
    pub fn is_compact(&self) -> bool {
        matches!(self.storage, ModelStorage::Packed(_))
    }
    pub(crate) fn same_interpretation(&self, other: &Self) -> bool {
        match (&self.storage, &other.storage) {
            (ModelStorage::Expanded(a), ModelStorage::Expanded(b)) => a == b,
            (ModelStorage::Packed(a), ModelStorage::Packed(b)) => a == b,
            (ModelStorage::Packed(a), ModelStorage::Expanded(b))
            | (ModelStorage::Expanded(b), ModelStorage::Packed(a)) => a.matches_expanded(b),
        }
    }
    pub(crate) fn expanded_with_budget(
        &self,
        budget: &Budget<'_>,
    ) -> Result<Cow<'_, Interpretation>, CandidateMiss> {
        budget.check()?;
        match &self.storage {
            ModelStorage::Expanded(m) => Ok(Cow::Borrowed(m)),
            ModelStorage::Packed(m) => {
                budget.allocate(m.expansion_charge())?;
                let expanded = m.expand_with_budget(budget)?;
                budget.check()?;
                Ok(Cow::Owned(expanded))
            }
        }
    }
    /// Optional optimization after source and direct-query checking. Failure
    /// returns the original checked model, without retaining a partial packing.
    pub(crate) fn compact_with_budget(
        self: Arc<Self>,
        budget: &Budget<'_>,
    ) -> (Arc<Self>, Result<(), CandidateMiss>) {
        if self.is_compact() {
            return (self, budget.check());
        }
        let mut model = match Arc::try_unwrap(self) {
            Ok(model) => model,
            Err(shared) => return (shared, Err(CandidateMiss::Rejected)),
        };
        let ModelStorage::Expanded(original) = &model.storage else {
            unreachable!()
        };
        match PackedInterpretation::pack(original, &model.source, budget) {
            Ok(packed) => {
                model.storage = ModelStorage::Packed(packed);
                (Arc::new(model), Ok(()))
            }
            Err(miss) => (Arc::new(model), Err(miss)),
        }
    }
    pub fn stats(&self) -> &CandidateStats {
        &self.stats
    }

    /// Accounting estimate for retained interpretation storage. Includes
    /// vector capacities and a per-edge tree-node allowance, but not the shared
    /// source snapshot, allocator bookkeeping or process RSS. This is an
    /// estimate rather than a hard allocation quota.
    pub fn estimated_bytes(&self) -> usize {
        let m = match &self.storage {
            ModelStorage::Expanded(m) => m,
            ModelStorage::Packed(m) => {
                return std::mem::size_of::<Self>() + m.estimated_bytes()
                    - std::mem::size_of::<PackedInterpretation>();
            }
        };
        let vectors =
            m.individuals
                .capacity()
                .saturating_mul(std::mem::size_of::<usize>())
                .saturating_add(
                    m.classes
                        .capacity()
                        .saturating_mul(std::mem::size_of::<Vec<bool>>()),
                )
                .saturating_add(m.roles.capacity().saturating_mul(std::mem::size_of::<
                    std::collections::BTreeSet<(usize, usize)>,
                >()))
                .saturating_add(m.data.capacity().saturating_mul(std::mem::size_of::<
                    std::collections::BTreeSet<(usize, i128)>,
                >()));
        let cells = m
            .classes
            .iter()
            .fold(0usize, |n, row| n.saturating_add(row.capacity()));
        let edges = m
            .roles
            .iter()
            .map(std::collections::BTreeSet::len)
            .chain(m.data.iter().map(std::collections::BTreeSet::len))
            .fold(0usize, usize::saturating_add);
        std::mem::size_of::<Self>()
            .saturating_add(vectors)
            .saturating_add(cells)
            .saturating_add(edges.saturating_mul(128))
    }

    /// Check the entire query grammar and vocabulary, then evaluate direct
    /// object semantics. `Ok(None)` and every rejection are inconclusive.
    /// Only `Ok(Some(_))` supplies the indicated satisfiability/non-entailment.
    pub fn witness(
        self: &Arc<Self>,
        source: &Arc<Ontology>,
        query: ModelQuery<'_>,
        limits: &QueryLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Option<ModelWitness>, ModelRejection> {
        let budget_limits = CandidateLimits {
            source_nodes: limits.nodes,
            expression_cells: limits.expression_cells,
            operations: limits.operations,
            time: limits.time,
            ..CandidateLimits::default()
        };
        self.witness_with_budget(source, query, &Budget::new(&budget_limits, token))
    }

    // Prepared programs share one request budget through the direct check.
    pub(crate) fn witness_with_budget(
        self: &Arc<Self>,
        source: &Arc<Ontology>,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Result<Option<ModelWitness>, ModelRejection> {
        let _phase = budget.phase(crate::finite_model::Phase::QueryCheck);
        budget.check()?;
        if !Arc::ptr_eq(&self.source, source) {
            return Err(ModelRejection::SourceMismatch);
        }
        let mut nodes = 0;
        match query {
            ModelQuery::Satisfiable(c) => check_concept(c, source, budget, 0, &mut nodes)?,
            ModelQuery::NotSubsumed(a, b) => {
                check_concept(a, source, budget, 0, &mut nodes)?;
                check_concept(b, source, budget, 0, &mut nodes)?;
            }
            ModelQuery::NotInstance(i, c) => {
                source
                    .interner()
                    .resolve_individual(i)
                    .ok_or(ModelRejection::Malformed)?;
                check_concept(c, source, budget, 0, &mut nodes)?;
            }
        }
        budget.check()?;
        if let Some(result) = self.compact_named_object(query, budget) {
            return self.finish_witness(query, result?, budget);
        }
        let mut evaluator = Evaluator::<_> {
            m: &self.storage,
            budget,
            cache: FxMap::default(),
            cells: 0,
        };
        let object = match query {
            ModelQuery::Satisfiable(c) => evaluator.expression(c)?.iter().position(|&x| x),
            ModelQuery::NotSubsumed(a, b) => evaluator
                .expression(a)?
                .iter()
                .zip(evaluator.expression(b)?)
                .position(|(&a, b)| a && !b),
            ModelQuery::NotInstance(i, c) => {
                let object = evaluator.individual(i);
                (!evaluator.expression(c)?[object]).then_some(object)
            }
        };
        self.finish_witness(query, object, budget)
    }

    fn finish_witness(
        self: &Arc<Self>,
        query: ModelQuery<'_>,
        object: Option<usize>,
        budget: &Budget<'_>,
    ) -> Result<Option<ModelWitness>, ModelRejection> {
        budget.check()?;
        let Some(object) = object else {
            return Ok(None);
        };
        let query = match query {
            ModelQuery::Satisfiable(c) => WitnessQuery::Satisfiable(c.clone()),
            ModelQuery::NotSubsumed(a, b) => WitnessQuery::NotSubsumed(a.clone(), b.clone()),
            ModelQuery::NotInstance(i, c) => WitnessQuery::NotInstance(i, c.clone()),
        };
        budget.check()?;
        Ok(Some(ModelWitness {
            model: Arc::clone(self),
            object,
            query,
        }))
    }
    fn compact_named_object(
        &self,
        query: ModelQuery<'_>,
        budget: &Budget<'_>,
    ) -> Option<Result<Option<usize>, ModelRejection>> {
        let ModelStorage::Packed(m) = &self.storage else {
            return None;
        };
        let primitive =
            |c: &Concept| matches!(c, Concept::Named(_) | Concept::Top | Concept::Bottom);
        let cells = match query {
            ModelQuery::Satisfiable(c) | ModelQuery::NotInstance(_, c) if primitive(c) => {
                m.objects()
            }
            ModelQuery::NotSubsumed(a, b) if primitive(a) && primitive(b) => {
                m.objects() * if a == b { 1 } else { 2 }
            }
            _ => return None,
        };
        Some((|| {
            budget.check()?;
            if cells > budget.limits.expression_cells {
                return Err(CandidateMiss::Budget.into());
            }
            let word = |c: &Concept, k: usize| match c {
                Concept::Named(n) => m.class_words(n.as_u32() as usize)[k],
                Concept::Bottom => 0,
                Concept::Top => {
                    if k + 1 == m.objects().div_ceil(64) && m.objects() % 64 != 0 {
                        (1u64 << (m.objects() % 64)) - 1
                    } else {
                        u64::MAX
                    }
                }
                _ => unreachable!(),
            };
            if let ModelQuery::NotInstance(i, c) = query {
                budget.tick()?;
                let x = m.individual(i.as_u32() as usize);
                budget.check()?;
                return Ok((word(c, x / 64) & (1 << (x % 64)) == 0).then_some(x));
            }
            for k in 0..m.objects().div_ceil(64) {
                budget.tick()?;
                let bits = match query {
                    ModelQuery::Satisfiable(c) => word(c, k),
                    ModelQuery::NotSubsumed(a, b) => word(a, k) & !word(b, k),
                    _ => unreachable!(),
                };
                if bits != 0 {
                    budget.check()?;
                    return Ok(Some(k * 64 + bits.trailing_zeros() as usize));
                }
            }
            budget.check()?;
            Ok(None)
        })())
    }
}

#[cfg(test)]
#[path = "query_tests.rs"]
mod tests;
