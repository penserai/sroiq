//! Locality is candidate-search guidance only. A module model is translated by
//! IRI and validated against EVERY original axiom before it can answer a query.
use super::{
    Budget, CandidateLimits, CandidateMiss, ModelQuery, ModelRejection, ModelWitness,
    PreparedCandidate, translate_model_proposal, validate,
};
use crate::locality::{Signature, extract_module_with_check};
use sroiq_syntax::{Concept, ConceptName, Ontology, RoleName};
use std::sync::Arc;

fn rejection(error: ModelRejection) -> CandidateMiss {
    match error {
        ModelRejection::Resource(miss) => miss,
        _ => CandidateMiss::Rejected,
    }
}

#[derive(Clone, Copy, Debug)]
enum Reduction {
    Ordinary,
    SignedEquivalences,
}

fn carrier_attempt(
    local: &Arc<Ontology>,
    local_sub: &Concept,
    local_sup: &Concept,
    additional: usize,
    reduction: Reduction,
    budget: &Budget<'_>,
) -> Result<ModelWitness, CandidateMiss> {
    let original =
        PreparedCandidate::prepare_extended_with_budget(Arc::clone(local), additional, budget)?;
    let program = match reduction {
        Reduction::Ordinary if additional != 1 => original.reduce_clauses_with_budget(budget)?,
        Reduction::SignedEquivalences if additional != 1 => {
            original.reduce_equivalences_with_budget(budget)?
        }
        _ => original,
    };
    let result =
        program.witness_with_budget(local, ModelQuery::NotSubsumed(local_sub, local_sup), budget);
    tracing::debug!(target: "sroiq::finite_model", additional, ?reduction,
        miss = ?result.as_ref().err(), work = budget.work.get(),
        bytes = budget.bytes.get(), sat_remaining = ?budget.shared_sat_remaining.get(),
        "locality carrier attempt");
    result
}

fn validate_full_source(
    source: &Arc<Ontology>,
    query: ModelQuery<'_>,
    local: &Arc<Ontology>,
    witness: &ModelWitness,
    budget: &Budget<'_>,
) -> Result<ModelWitness, CandidateMiss> {
    // No locality theorem, module verdict or numeric interner ID crosses this
    // boundary. The target validator independently checks the full AST.
    let full =
        translate_model_proposal(witness.model(), Arc::clone(source), budget).map_err(rejection)?;
    let full_witness = full
        .witness_with_budget(source, query, budget)
        .map_err(rejection)?
        .ok_or(CandidateMiss::Rejected)?;
    budget.check()?;
    tracing::debug!(target: "sroiq::finite_model", source_axioms = source.len(),
        module_axioms = local.len(), objects = full.object_count(),
        operations = budget.work.get(), bytes = budget.bytes.get(),
        "validated full-source extension of a locality countermodel");
    Ok(full_witness)
}

fn remaining_limits(parent: &Budget<'_>) -> CandidateLimits {
    let mut limits = parent.limits.clone();
    limits.operations = limits.operations.saturating_sub(parent.work.get());
    limits.rust_bytes = limits.rust_bytes.saturating_sub(parent.bytes.get());
    limits
}

fn child_attempt(
    parent: &Budget<'_>,
    run: impl FnOnce(&Budget<'_>) -> Result<ModelWitness, CandidateMiss>,
) -> Result<ModelWitness, CandidateMiss> {
    let limits = remaining_limits(parent);
    let child = parent.bounded_child(&limits);
    // Each representation gets one bounded SAT allowance. The ordinary and
    // quotient representations are independent candidate attempts; aggregate
    // wall time, Rust allocation and operation limits remain parent-bounded.
    child.share_sat_work();
    let result = run(&child);
    let child_work = child.work.get();
    let child_bytes = child.bytes.get();
    let accounted = parent.absorb_child(&child);
    tracing::debug!(target: "sroiq::finite_model", child_work, child_bytes,
        parent_work = parent.work.get(), parent_bytes = parent.bytes.get(),
        result = ?result.as_ref().err(), accounting = ?accounted.as_ref().err(),
        "locality child attempt");
    accounted?;
    result
}

pub(crate) fn witness(
    source: &Arc<Ontology>,
    query: ModelQuery<'_>,
    budget: &Budget<'_>,
) -> Result<ModelWitness, CandidateMiss> {
    budget.check()?;
    let ModelQuery::NotSubsumed(Concept::Named(sub), Concept::Named(sup)) = query else {
        return Err(CandidateMiss::Unsupported);
    };
    let names = source.interner();
    // The first portfolio handles object-only TBoxes. Other requests keep the
    // existing complete-source candidate path and tableau fallback.
    if names.individual_count() != 0 || names.data_property_count() != 0 {
        return Err(CandidateMiss::Unsupported);
    }
    let source_nodes = validate::check_source_nodes(source, budget).map_err(rejection)?;
    let sub_iri = names.resolve_concept(*sub).ok_or(CandidateMiss::Rejected)?;
    let sup_iri = names.resolve_concept(*sup).ok_or(CandidateMiss::Rejected)?;
    budget.allocate(
        source.len().saturating_mul(64).saturating_add(
            names
                .concept_count()
                .saturating_add(names.role_count())
                .saturating_mul(64),
        ),
    )?;
    let module = extract_module_with_check(
        source,
        Signature::new().with_concept(*sub).with_concept(*sup),
        || budget.tick(),
    )?;
    if module.len() >= source.len() {
        return Err(CandidateMiss::Unsupported);
    }
    // Reserve conservative storage for rebuilding the bounded source AST,
    // including containers, and charge all vocabulary bytes before cloning.
    // The grammar check above bounds recursive depth and total source nodes.
    budget.allocate(
        source_nodes
            .saturating_mul(128)
            .saturating_add(module.len().saturating_mul(128)),
    )?;
    for raw in 0..names.concept_count() {
        budget.tick()?;
        let iri = names
            .resolve_concept(ConceptName::from_raw(raw as u32))
            .ok_or(CandidateMiss::Rejected)?;
        budget.allocate(iri.len().saturating_mul(2))?;
    }
    for raw in 0..names.role_count() {
        budget.tick()?;
        let iri = names
            .resolve_role(RoleName::from_raw(raw as u32))
            .ok_or(CandidateMiss::Rejected)?;
        budget.allocate(iri.len().saturating_mul(2))?;
    }
    let mut local = crate::shif::reinterned_module_with_check(source, &module, || budget.tick())?;
    // A declaration-only query root need not occur in any retained axiom.
    let local_sub = Concept::Named(local.interner_mut().intern_concept(sub_iri));
    let local_sup = Concept::Named(local.interner_mut().intern_concept(sup_iri));
    let local = Arc::new(local);
    // Preserve the cheap ordinary one- and two-object probes first. They solve
    // many sources without paying for a second program representation.
    budget.share_sat_work();
    for additional in [1, 0] {
        budget.check()?;
        match carrier_attempt(
            &local,
            &local_sub,
            &local_sup,
            additional,
            Reduction::Ordinary,
            budget,
        ) {
            Ok(witness) => return validate_full_source(source, query, &local, &witness, budget),
            Err(CandidateMiss::BoundedUnsat | CandidateMiss::SolverUnknown) => continue,
            Err(miss) => return Err(miss),
        }
    }

    // A prior global substitution closed both authenticated Gastric denials
    // but lost the bounded Esophageal answer. Keep the ordinary program and
    // try signed equivalences only as an independently bounded alternate.
    let equivalent = child_attempt(budget, |child| {
        let witness = carrier_attempt(
            &local,
            &local_sub,
            &local_sup,
            2,
            Reduction::SignedEquivalences,
            child,
        )?;
        validate_full_source(source, query, &local, &witness, child)
    });
    let equivalent_three_unsat = match equivalent {
        Ok(witness) => return Ok(witness),
        Err(CandidateMiss::Cancelled) => return Err(CandidateMiss::Cancelled),
        Err(CandidateMiss::BoundedUnsat) => true,
        Err(miss) => {
            tracing::debug!(target: "sroiq::finite_model", ?miss,
                work = budget.work.get(), bytes = budget.bytes.get(),
                "signed-equivalence locality proposal missed");
            budget.check()?;
            false
        }
    };

    if equivalent_three_unsat {
        // The quotient preserves every completion, so its UNSAT result proves
        // only that this finite carrier has no model. Do not pay to rediscover
        // the same bounded fact in the ordinary representation; advance to the
        // four-object carrier with a fresh, separately bounded SAT allowance.
        let equivalent_four = child_attempt(budget, |child| {
            let witness = carrier_attempt(
                &local,
                &local_sub,
                &local_sup,
                3,
                Reduction::SignedEquivalences,
                child,
            )?;
            validate_full_source(source, query, &local, &witness, child)
        });
        match equivalent_four {
            Ok(witness) => return Ok(witness),
            Err(CandidateMiss::Cancelled) => return Err(CandidateMiss::Cancelled),
            Err(CandidateMiss::BoundedUnsat) => return Err(CandidateMiss::BoundedUnsat),
            Err(miss) => {
                tracing::debug!(target: "sroiq::finite_model", ?miss,
                    work = budget.work.get(), bytes = budget.bytes.get(),
                    "four-object signed-equivalence locality proposal missed");
                budget.check()?;
            }
        }
    }

    child_attempt(budget, |child| {
        let carrier_order: &[usize] = if equivalent_three_unsat {
            &[3]
        } else {
            &[2, 3]
        };
        for &additional in carrier_order {
            child.check()?;
            match carrier_attempt(
                &local,
                &local_sub,
                &local_sup,
                additional,
                Reduction::Ordinary,
                child,
            ) {
                Ok(witness) => {
                    return validate_full_source(source, query, &local, &witness, child);
                }
                Err(CandidateMiss::BoundedUnsat | CandidateMiss::SolverUnknown) => continue,
                Err(miss) => return Err(miss),
            }
        }
        Err(CandidateMiss::BoundedUnsat)
    })
}

#[cfg(test)]
mod tests;
