//! Untrusted interpretation transport between immutable source snapshots.
//!
//! Translation is only a proposer. Every translated interpretation is checked
//! against the complete target source before it can become an
//! [`OwnedValidatedModel`]. Numeric interner IDs never cross the source boundary:
//! public vocabulary is resolved by IRI and target-only predicates start empty.

use super::{
    Budget, CandidateMiss, Interpretation, ModelRejection, OwnedValidatedModel, UncheckedModel,
    validate,
};
use sroiq_syntax::{ConceptName, DataPropertyName, IndividualName, Ontology, RoleName};
use std::collections::BTreeSet;
use std::mem::size_of;
use std::sync::Arc;

fn allocation(bytes: usize, budget: &Budget<'_>) -> Result<(), ModelRejection> {
    budget.allocate(bytes).map_err(ModelRejection::from)
}

fn multiplied(a: usize, b: usize) -> Result<usize, ModelRejection> {
    a.checked_mul(b)
        .ok_or_else(|| ModelRejection::from(CandidateMiss::Budget))
}

fn relation_charge<T>(rows: usize, edges: usize) -> Result<usize, ModelRejection> {
    rows.checked_mul(size_of::<BTreeSet<T>>())
        .and_then(|bytes| {
            edges
                .checked_mul(128)
                .and_then(|edge_bytes| bytes.checked_add(edge_bytes))
        })
        .ok_or_else(|| ModelRejection::from(CandidateMiss::Budget))
}

/// Translate one exact-source checked model into an untrusted target proposal,
/// then validate the complete target AST under the caller's shared budget.
///
/// Target named individuals must already exist in the source vocabulary. Their
/// denotations are copied by IRI, preserving aliases. Target-only classes,
/// object properties and data properties are proposed empty; target validation
/// decides whether that choice is legal. Anonymous target individuals are
/// deliberately unsupported because their document-local identity is not an
/// IRI and must never be guessed across snapshots.
pub(crate) fn translate_model_proposal(
    model: &Arc<OwnedValidatedModel>,
    target: Arc<Ontology>,
    budget: &Budget<'_>,
) -> Result<Arc<OwnedValidatedModel>, ModelRejection> {
    budget.check()?;
    if Arc::ptr_eq(model.source(), &target) {
        return Ok(Arc::clone(model));
    }

    let source = model.source();
    let source_names = source.interner();
    let target_names = target.interner();
    let expanded = model.expanded_with_budget(budget)?;
    let objects = expanded.objects;

    allocation(
        multiplied(target_names.individual_count(), size_of::<usize>())?,
        budget,
    )?;
    let mut individuals = Vec::with_capacity(target_names.individual_count());
    for raw in 0..target_names.individual_count() {
        budget.tick()?;
        let target_name = IndividualName::from_raw(raw as u32);
        if !target_names.is_named_individual(target_name) {
            return Err(ModelRejection::Unsupported);
        }
        let iri = target_names
            .resolve_individual(target_name)
            .ok_or(ModelRejection::Malformed)?;
        let source_name = source_names
            .get_individual(iri)
            .filter(|name| source_names.is_named_individual(*name))
            .ok_or(ModelRejection::Unsupported)?;
        let object = *expanded
            .individuals
            .get(source_name.as_u32() as usize)
            .ok_or(ModelRejection::Malformed)?;
        if object >= objects {
            return Err(ModelRejection::Malformed);
        }
        individuals.push(object);
    }

    let class_cells = multiplied(target_names.concept_count(), objects)?;
    allocation(
        multiplied(target_names.concept_count(), size_of::<Vec<bool>>())?
            .checked_add(class_cells)
            .ok_or(CandidateMiss::Budget)?,
        budget,
    )?;
    let mut classes = Vec::with_capacity(target_names.concept_count());
    for raw in 0..target_names.concept_count() {
        budget.tick()?;
        let target_name = ConceptName::from_raw(raw as u32);
        let row = if target_names.is_public_concept(target_name) {
            let iri = target_names
                .resolve_concept(target_name)
                .ok_or(ModelRejection::Malformed)?;
            source_names
                .get_concept(iri)
                .filter(|name| source_names.is_public_concept(*name))
                .and_then(|name| expanded.classes.get(name.as_u32() as usize))
                .cloned()
                .unwrap_or_else(|| vec![false; objects])
        } else {
            vec![false; objects]
        };
        if row.len() != objects {
            return Err(ModelRejection::Malformed);
        }
        classes.push(row);
    }

    let mut role_edges = 0usize;
    allocation(
        multiplied(
            target_names.role_count(),
            size_of::<Option<&BTreeSet<(usize, usize)>>>(),
        )?,
        budget,
    )?;
    let mut role_sources = Vec::with_capacity(target_names.role_count());
    for raw in 0..target_names.role_count() {
        budget.tick()?;
        let target_name = RoleName::from_raw(raw as u32);
        let source_row = target_names
            .is_public_role(target_name)
            .then(|| target_names.resolve_role(target_name))
            .flatten()
            .and_then(|iri| source_names.get_role(iri))
            .filter(|name| source_names.is_public_role(*name))
            .and_then(|name| expanded.roles.get(name.as_u32() as usize));
        role_edges = role_edges
            .checked_add(source_row.map_or(0, BTreeSet::len))
            .ok_or(CandidateMiss::Budget)?;
        role_sources.push(source_row);
    }
    allocation(
        relation_charge::<(usize, usize)>(target_names.role_count(), role_edges)?,
        budget,
    )?;
    let mut roles = Vec::with_capacity(target_names.role_count());
    for source_row in role_sources {
        budget.charge(source_row.map_or(1, BTreeSet::len))?;
        roles.push(source_row.cloned().unwrap_or_default());
    }

    let mut data_edges = 0usize;
    allocation(
        multiplied(
            target_names.data_property_count(),
            size_of::<Option<&BTreeSet<(usize, i128)>>>(),
        )?,
        budget,
    )?;
    let mut data_sources = Vec::with_capacity(target_names.data_property_count());
    for raw in 0..target_names.data_property_count() {
        budget.tick()?;
        let target_name = DataPropertyName::from_raw(raw as u32);
        let source_row = target_names
            .resolve_data_property(target_name)
            .and_then(|iri| source_names.get_data_property(iri))
            .and_then(|name| expanded.data.get(name.as_u32() as usize));
        data_edges = data_edges
            .checked_add(source_row.map_or(0, BTreeSet::len))
            .ok_or(CandidateMiss::Budget)?;
        data_sources.push(source_row);
    }
    allocation(
        relation_charge::<(usize, i128)>(target_names.data_property_count(), data_edges)?,
        budget,
    )?;
    let mut data = Vec::with_capacity(target_names.data_property_count());
    for source_row in data_sources {
        budget.charge(source_row.map_or(1, BTreeSet::len))?;
        data.push(source_row.cloned().unwrap_or_default());
    }

    budget.check()?;
    let target_owner = Arc::clone(&target);
    let proposal = UncheckedModel::new(
        target.as_ref(),
        Interpretation {
            objects,
            individuals,
            classes,
            roles,
            data,
        },
    );
    let checked = validate::validate(target.as_ref(), proposal, budget)?;
    budget.check()?;
    Ok(Arc::new(checked.into_owned(target_owner)?))
}

#[cfg(test)]
#[path = "translate_tests.rs"]
mod tests;
