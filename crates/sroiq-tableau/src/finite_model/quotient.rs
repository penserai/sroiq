//! Bounded untrusted mappings for declaration-heavy finite-model proposals.
//! A coloring failure and every finite UNSAT are misses, never ontology proofs.
use super::{
    Budget, CandidateLimits, CandidateMiss, ModelQuery, ModelWitness, OwnedValidatedModel,
    PreparedCandidate,
};
use sroiq_syntax::{Axiom, Concept, FxMap, Ontology, RoleName};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::mem::size_of;
use std::sync::Arc;

const MAX_FRESH_OBJECTS: usize = 5;
const MAX_EXACT_COLOR_COMPONENTS: usize = 128;
const MAX_ALTERNATE_MAPPINGS: usize = 6;

#[derive(Debug, Eq, PartialEq)]
struct Mapping {
    individuals: Vec<usize>,
    objects: usize,
}

#[derive(Debug, Eq, PartialEq)]
struct Proposal {
    individuals: Vec<usize>,
    objects: usize,
    components: Vec<usize>,
    conflicts: Vec<BTreeSet<usize>>,
    colors: Vec<usize>,
}

/// Default automatic-dispatch envelope for declaration-heavy quotient search.
/// Explicit callers remain governed by their own complete candidate limits.
pub(crate) fn quotient_source_admissible(source: &Ontology) -> bool {
    let signature = source.interner();
    if signature.individual_count() <= 256
        || signature.individual_count() > CandidateLimits::default().individual_names
        || source.len() > 128
        || signature.concept_count() > 128
        || signature.role_count() > 8
        || signature.data_property_count() != 0
    {
        return false;
    }
    let limits = CandidateLimits {
        objects: 8,
        axioms: 128,
        source_nodes: 100_000,
        operations: 250_000,
        rust_bytes: 1024 * 1024,
        ..CandidateLimits::default()
    };
    super::validate::check_source(source, &Budget::new(&limits, None)).is_ok()
}

fn root(parent: &[usize], mut value: usize) -> usize {
    while parent[value] != value {
        value = parent[value];
    }
    value
}

fn merge(parent: &mut [usize], left: usize, right: usize) {
    let (left, right) = (root(parent, left), root(parent, right));
    if left != right {
        parent[left.max(right)] = left.min(right);
    }
}

fn concept_polarity(mut concept: &Concept) -> (bool, &Concept) {
    let mut positive = true;
    while let Concept::Not(inner) = concept {
        positive = !positive;
        concept = inner;
    }
    (positive, concept)
}

fn canonical_mapping(
    components: &[usize],
    colors: &[usize],
    budget: &Budget<'_>,
) -> Result<Mapping, CandidateMiss> {
    let color_slots = colors
        .iter()
        .copied()
        .max()
        .and_then(|color| color.checked_add(1))
        .unwrap_or(1);
    budget.allocate(
        color_slots
            .checked_add(components.len())
            .and_then(|cells| cells.checked_mul(size_of::<usize>()))
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut canonical = vec![usize::MAX; color_slots];
    let mut objects = 0;
    for &color in colors {
        budget.tick()?;
        if canonical[color] == usize::MAX {
            canonical[color] = objects;
            objects += 1;
        }
    }
    let mut individuals = Vec::with_capacity(components.len());
    for &component in components {
        budget.tick()?;
        individuals.push(canonical[colors[component]]);
    }
    Ok(Mapping {
        individuals,
        objects: objects.max(1),
    })
}

fn record_alternate(
    alternatives: &mut Vec<Mapping>,
    primary: &Mapping,
    mapping: Mapping,
    budget: &Budget<'_>,
) -> Result<(), CandidateMiss> {
    budget.charge(
        mapping
            .individuals
            .len()
            .checked_mul(alternatives.len().saturating_add(1))
            .ok_or(CandidateMiss::Budget)?,
    )?;
    if mapping != *primary && !alternatives.contains(&mapping) {
        alternatives.push(mapping);
    }
    Ok(())
}

/// Complete the small hard cases that the deterministic greedy coloring
/// misses. Search is deliberately bounded by both component count and the
/// caller's ordinary operation/time/cancellation budget.
fn exact_coloring(
    conflicts: &[BTreeSet<usize>],
    max_objects: usize,
    colors: &mut [usize],
    colored: usize,
    budget: &Budget<'_>,
) -> Result<bool, CandidateMiss> {
    budget.tick()?;
    if colored == colors.len() {
        return Ok(true);
    }

    // DSATUR: maximum colored-neighbour diversity, then degree, then stable
    // component id. The last tie-break makes evidence reproducible.
    let mut selected = None::<(usize, usize, usize)>;
    let mut seen = [false; 256];
    for component in 0..colors.len() {
        if colors[component] != usize::MAX {
            continue;
        }
        budget.tick()?;
        seen.fill(false);
        let mut saturation = 0;
        for &neighbor in &conflicts[component] {
            budget.tick()?;
            let color = colors[neighbor];
            if color != usize::MAX && !seen[color] {
                seen[color] = true;
                saturation += 1;
            }
        }
        let degree = conflicts[component].len();
        if selected.is_none_or(|(best_saturation, best_degree, best_component)| {
            saturation > best_saturation
                || (saturation == best_saturation && degree > best_degree)
                || (saturation == best_saturation
                    && degree == best_degree
                    && component < best_component)
        }) {
            selected = Some((saturation, degree, component));
        }
    }
    let component = selected.expect("an uncolored component remains").2;
    let mut unavailable = [false; 256];
    for &neighbor in &conflicts[component] {
        budget.tick()?;
        let color = colors[neighbor];
        if color != usize::MAX {
            unavailable[color] = true;
        }
    }
    let used = colors
        .iter()
        .copied()
        .filter(|&color| color != usize::MAX)
        .max()
        .map_or(0, |color| color + 1);
    // Existing colors plus at most one canonical new color eliminate pure
    // label permutations without excluding any partition.
    let choices = max_objects.min(used.saturating_add(1));
    for (color, &blocked) in unavailable.iter().enumerate().take(choices) {
        budget.tick()?;
        if blocked {
            continue;
        }
        colors[component] = color;
        if exact_coloring(conflicts, max_objects, colors, colored + 1, budget)? {
            return Ok(true);
        }
        colors[component] = usize::MAX;
    }
    Ok(false)
}

fn alternate_mappings(
    source: &Ontology,
    components: &[usize],
    conflicts: &[BTreeSet<usize>],
    colors: &[usize],
    primary: &Mapping,
    max_objects: usize,
    preferred_individual: Option<usize>,
    budget: &Budget<'_>,
) -> Result<Vec<Mapping>, CandidateMiss> {
    if components.is_empty() || colors.len() <= 1 {
        return Ok(Vec::new());
    }
    budget.allocate(
        colors
            .len()
            .checked_mul(size_of::<usize>() * 3)
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut activity = vec![0usize; colors.len()];
    let mut bump = |individual: usize| -> Result<(), CandidateMiss> {
        budget.tick()?;
        let component = components[individual];
        activity[component] = activity[component].saturating_add(1);
        Ok(())
    };
    for (_, axiom) in source.axioms() {
        budget.tick()?;
        match axiom {
            Axiom::ClassAssertion(concept, individual) => {
                bump(individual.as_u32() as usize)?;
                let (_, core) = concept_polarity(concept);
                if let Concept::Nominal(nominal) = core {
                    bump(nominal.as_u32() as usize)?;
                }
            }
            Axiom::ObjectPropertyAssertion(_, left, right)
            | Axiom::NegativeObjectPropertyAssertion(_, left, right) => {
                bump(left.as_u32() as usize)?;
                bump(right.as_u32() as usize)?;
            }
            Axiom::SameIndividual(individuals) | Axiom::DifferentIndividuals(individuals) => {
                for individual in individuals {
                    bump(individual.as_u32() as usize)?;
                }
            }
            Axiom::DataPropertyAssertion(_, individual, _)
            | Axiom::NegativeDataPropertyAssertion(_, individual, _) => {
                bump(individual.as_u32() as usize)?;
            }
            _ => {}
        }
    }
    let preferred_component = preferred_individual
        .and_then(|individual| components.get(individual))
        .copied();
    let mut ranked: Vec<_> = (0..colors.len()).collect();
    budget.charge(
        colors
            .len()
            .saturating_mul(colors.len().max(1).ilog2() as usize + 1),
    )?;
    ranked.sort_by_key(|&component| {
        (
            Some(component) != preferred_component,
            Reverse(activity[component]),
            Reverse(conflicts[component].len()),
            component,
        )
    });

    let mut alternatives = Vec::new();
    let mut group_sizes = vec![0usize; primary.objects];
    for &color in colors {
        group_sizes[color] += 1;
    }

    // First isolate the most query/source-active components one at a time.
    // This addresses hidden binary distinctions without multiplying carriers.
    if primary.objects < max_objects {
        for &component in &ranked {
            if alternatives.len() >= 2 {
                break;
            }
            if group_sizes[colors[component]] <= 1 {
                continue;
            }
            budget.allocate(
                colors
                    .len()
                    .checked_mul(size_of::<usize>())
                    .ok_or(CandidateMiss::Budget)?,
            )?;
            let mut refined = colors.to_vec();
            refined[component] = primary.objects;
            let mapping = canonical_mapping(components, &refined, budget)?;
            record_alternate(&mut alternatives, primary, mapping, budget)?;
        }

        // Then retain a small cumulative refinement so ternary and quaternary
        // hidden distinctions can be represented within the same mapping.
        budget.allocate(
            colors
                .len()
                .checked_mul(size_of::<usize>())
                .ok_or(CandidateMiss::Budget)?,
        )?;
        let mut refined = colors.to_vec();
        budget.allocate(
            group_sizes
                .len()
                .checked_mul(size_of::<usize>())
                .ok_or(CandidateMiss::Budget)?,
        )?;
        let mut refined_sizes = group_sizes.clone();
        let mut next_color = primary.objects;
        for &component in &ranked {
            if alternatives.len() >= 4 || next_color >= max_objects {
                break;
            }
            let old = refined[component];
            if refined_sizes[old] <= 1 {
                continue;
            }
            refined_sizes[old] -= 1;
            refined_sizes.push(1);
            refined[component] = next_color;
            next_color += 1;
            let mapping = canonical_mapping(components, &refined, budget)?;
            record_alternate(&mut alternatives, primary, mapping, budget)?;
        }
    }

    // Finally try conflict-safe moves between existing colors. These cover
    // alternate partitions that do not need a larger named carrier.
    'components: for &component in &ranked {
        for target in 0..primary.objects {
            if alternatives.len() >= MAX_ALTERNATE_MAPPINGS {
                break 'components;
            }
            if target == colors[component]
                || conflicts[component]
                    .iter()
                    .any(|&neighbor| colors[neighbor] == target)
            {
                continue;
            }
            budget.allocate(
                colors
                    .len()
                    .checked_mul(size_of::<usize>())
                    .ok_or(CandidateMiss::Budget)?,
            )?;
            let mut recolored = colors.to_vec();
            recolored[component] = target;
            let mapping = canonical_mapping(components, &recolored, budget)?;
            record_alternate(&mut alternatives, primary, mapping, budget)?;
        }
    }
    alternatives.truncate(MAX_ALTERNATE_MAPPINGS);
    Ok(alternatives)
}

fn proposed_mapping(source: &Ontology, budget: &Budget<'_>) -> Result<Proposal, CandidateMiss> {
    budget.check()?;
    let names = source.interner().individual_count();
    if names > budget.limits.individual_names {
        return Err(CandidateMiss::Budget);
    }
    if names == 0 {
        return Ok(Proposal {
            individuals: Vec::new(),
            objects: 1,
            components: Vec::new(),
            conflicts: Vec::new(),
            colors: Vec::new(),
        });
    }
    let bytes = names
        .checked_mul(size_of::<usize>())
        .and_then(|bytes| bytes.checked_mul(5))
        .ok_or(CandidateMiss::Budget)?;
    budget.allocate(bytes)?;
    let mut parent: Vec<_> = (0..names).collect();
    for (_, axiom) in source.axioms() {
        budget.tick()?;
        match axiom {
            Axiom::SameIndividual(individuals) => {
                for pair in individuals.windows(2) {
                    budget.tick()?;
                    merge(
                        &mut parent,
                        pair[0].as_u32() as usize,
                        pair[1].as_u32() as usize,
                    );
                }
            }
            // A positive nominal assertion is semantic equality even when the
            // source does not spell it as SameIndividual.
            Axiom::ClassAssertion(concept, individual) => {
                let (positive, concept) = concept_polarity(concept);
                if positive && let Concept::Nominal(nominal) = concept {
                    merge(
                        &mut parent,
                        individual.as_u32() as usize,
                        nominal.as_u32() as usize,
                    );
                }
            }
            _ => {}
        }
    }

    let mut component_ids = BTreeMap::new();
    let mut components = Vec::with_capacity(names);
    for individual in 0..names {
        budget.tick()?;
        let representative = root(&parent, individual);
        let component = if let Some(&component) = component_ids.get(&representative) {
            component
        } else {
            budget.allocate(128)?;
            let component = component_ids.len();
            component_ids.insert(representative, component);
            component
        };
        components.push(component);
    }
    budget.allocate(
        component_ids
            .len()
            .checked_mul(size_of::<BTreeSet<usize>>())
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut conflicts = vec![BTreeSet::new(); component_ids.len()];

    let mut irreflexive = BTreeSet::<RoleName>::new();
    for (_, axiom) in source.axioms() {
        budget.tick()?;
        if let Axiom::IrreflexiveObjectProperty(role) | Axiom::AsymmetricObjectProperty(role) =
            axiom
            && let Some(name) = role.name()
            && !irreflexive.contains(&name)
        {
            budget.allocate(128)?;
            irreflexive.insert(name);
        }
    }

    let mut add_component_conflict = |left: usize, right: usize| -> Result<(), CandidateMiss> {
        budget.tick()?;
        if left == right {
            return Err(CandidateMiss::BoundedUnsat);
        }
        if !conflicts[left].contains(&right) {
            budget.allocate(256)?;
            conflicts[left].insert(right);
            conflicts[right].insert(left);
        }
        Ok(())
    };
    let mut add_conflict = |left: usize, right: usize| -> Result<(), CandidateMiss> {
        add_component_conflict(components[left], components[right])
    };
    for (_, axiom) in source.axioms() {
        budget.tick()?;
        match axiom {
            Axiom::DifferentIndividuals(individuals) => {
                for left in 0..individuals.len() {
                    for right in left + 1..individuals.len() {
                        add_conflict(
                            individuals[left].as_u32() as usize,
                            individuals[right].as_u32() as usize,
                        )?;
                    }
                }
            }
            Axiom::ObjectPropertyAssertion(role, left, right)
                if role.name().is_some_and(|name| irreflexive.contains(&name)) =>
            {
                add_conflict(left.as_u32() as usize, right.as_u32() as usize)?;
            }
            _ => {}
        }
    }

    // Preserve direct named semantic distinctions that are invisible to a
    // pure equality/disequality graph. These edges are necessary conditions
    // for any model, so they only remove impossible quotient mappings.
    let mut memberships = FxMap::<(bool, &Concept), Vec<usize>>::default();
    for (_, axiom) in source.axioms() {
        budget.tick()?;
        if let Axiom::ClassAssertion(concept, individual) = axiom {
            let (positive, core) = concept_polarity(concept);
            let component = components[individual.as_u32() as usize];
            if !positive && let Concept::Nominal(nominal) = core {
                add_component_conflict(component, components[nominal.as_u32() as usize])?;
            }
            budget.allocate(128 + size_of::<usize>())?;
            memberships
                .entry((positive, core))
                .or_default()
                .push(component);
        }
    }
    for (&(positive, concept), members) in &memberships {
        if !positive {
            continue;
        }
        if let Some(opposites) = memberships.get(&(false, concept)) {
            for &left in members {
                for &right in opposites {
                    add_component_conflict(left, right)?;
                }
            }
        }
    }
    for (_, axiom) in source.axioms() {
        budget.tick()?;
        let Axiom::DisjointClasses(classes) = axiom else {
            continue;
        };
        for left in 0..classes.len() {
            let left_key = concept_polarity(&classes[left]);
            let Some(left_members) = memberships.get(&left_key) else {
                continue;
            };
            for right in classes.iter().skip(left + 1) {
                let right_key = concept_polarity(right);
                let Some(right_members) = memberships.get(&right_key) else {
                    continue;
                };
                for &left_component in left_members {
                    for &right_component in right_members {
                        add_component_conflict(left_component, right_component)?;
                    }
                }
            }
        }
    }

    let max_objects = budget.limits.objects.min(256);
    if max_objects == 0 {
        return Err(CandidateMiss::Budget);
    }
    let mut order: Vec<_> = (0..conflicts.len()).collect();
    order.sort_by_key(|&component| (Reverse(conflicts[component].len()), component));
    let mut colors = vec![usize::MAX; conflicts.len()];
    let unavailable_len = max_objects.min(conflicts.len()).max(1);
    budget.allocate(unavailable_len)?;
    let mut unavailable = vec![false; unavailable_len];
    let mut greedy_complete = true;
    for component in order {
        budget.tick()?;
        unavailable.fill(false);
        for &neighbor in &conflicts[component] {
            budget.tick()?;
            let color = colors[neighbor];
            if color != usize::MAX {
                unavailable[color] = true;
            }
        }
        let Some(color) = unavailable.iter().position(|used| !used) else {
            greedy_complete = false;
            break;
        };
        colors[component] = color;
    }
    if !greedy_complete {
        if conflicts.len() > MAX_EXACT_COLOR_COMPONENTS {
            return Err(CandidateMiss::BoundedUnsat);
        }
        colors.fill(usize::MAX);
        if !exact_coloring(&conflicts, max_objects, &mut colors, 0, budget)? {
            return Err(CandidateMiss::BoundedUnsat);
        }
    }
    let primary = canonical_mapping(&components, &colors, budget)?;
    budget.check()?;
    Ok(Proposal {
        individuals: primary.individuals,
        objects: primary.objects,
        components,
        conflicts,
        colors,
    })
}

fn search_mapping<T>(
    source: &Arc<Ontology>,
    budget: &Budget<'_>,
    mapping: &Mapping,
    search: &mut impl FnMut(&PreparedCandidate) -> Result<T, CandidateMiss>,
) -> Result<T, CandidateMiss> {
    let additional = budget
        .limits
        .objects
        .min(256)
        .saturating_sub(mapping.objects)
        .min(MAX_FRESH_OBJECTS);
    for fresh in 0..=additional {
        budget.check()?;
        let program = match PreparedCandidate::prepare_mapped_with_budget(
            Arc::clone(source),
            &mapping.individuals,
            mapping.objects,
            fresh,
            budget,
        ) {
            Ok(program) => program,
            Err(CandidateMiss::BoundedUnsat) => return Err(CandidateMiss::BoundedUnsat),
            Err(miss) => return Err(miss),
        };
        match search(&program) {
            Ok(result) => return Ok(result),
            Err(CandidateMiss::BoundedUnsat) => {}
            Err(miss) => return Err(miss),
        }
    }
    Err(CandidateMiss::BoundedUnsat)
}

fn quotient_search<T>(
    source: &Arc<Ontology>,
    budget: &Budget<'_>,
    preferred_individual: Option<usize>,
    mut search: impl FnMut(&PreparedCandidate) -> Result<T, CandidateMiss>,
) -> Result<T, CandidateMiss> {
    // One caller allowance covers the primary and every alternate carrier.
    // Calling this twice cannot renew work already consumed by an outer path.
    budget.share_sat_work();
    let proposal = proposed_mapping(source, budget)?;
    let primary = Mapping {
        individuals: proposal.individuals,
        objects: proposal.objects,
    };
    match search_mapping(source, budget, &primary, &mut search) {
        Ok(result) => return Ok(result),
        Err(CandidateMiss::BoundedUnsat) => {}
        Err(miss) => return Err(miss),
    }
    // Refinements are materialized only after the complete primary fresh-
    // object ladder is bounded UNSAT, preserving the ordinary hit path.
    let alternatives = alternate_mappings(
        source,
        &proposal.components,
        &proposal.conflicts,
        &proposal.colors,
        &primary,
        budget.limits.objects.min(256),
        preferred_individual,
        budget,
    )?;
    for mapping in &alternatives {
        match search_mapping(source, budget, mapping, &mut search) {
            Ok(result) => return Ok(result),
            Err(CandidateMiss::BoundedUnsat) => {}
            Err(miss) => return Err(miss),
        }
    }
    Err(CandidateMiss::BoundedUnsat)
}

pub(crate) fn quotient_model_with_budget(
    source: &Arc<Ontology>,
    budget: &Budget<'_>,
) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
    quotient_search(source, budget, None, |program| {
        program.model_with_budget(source, None, budget)
    })
}

/// Explicit bounded quotient-model attempt for diagnostics and callers that
/// can afford the supplied limits. A miss remains non-semantic; every hit is
/// independently checked against the complete original source.
pub fn find_quotient_model(
    source: Arc<Ontology>,
    limits: &CandidateLimits,
    token: Option<&crate::CancellationToken>,
) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
    quotient_model_with_budget(&source, &Budget::new(limits, token))
}

/// Try the primary deterministic quotient mapping with an exact number of
/// anonymous carrier objects. Only a validated hit has semantic force.
pub fn find_primary_quotient_model_with_fresh_objects(
    source: Arc<Ontology>,
    additional_objects: usize,
    limits: &CandidateLimits,
    token: Option<&crate::CancellationToken>,
) -> Result<Arc<OwnedValidatedModel>, CandidateMiss> {
    let budget = Budget::new(limits, token);
    let proposal = proposed_mapping(&source, &budget)?;
    let program = PreparedCandidate::prepare_mapped_with_budget(
        Arc::clone(&source),
        &proposal.individuals,
        proposal.objects,
        additional_objects,
        &budget,
    )?;
    program.model_with_budget(&source, None, &budget)
}

pub(crate) fn quotient_witness_with_budget(
    source: &Arc<Ontology>,
    query: ModelQuery<'_>,
    budget: &Budget<'_>,
) -> Result<ModelWitness, CandidateMiss> {
    let preferred_individual = match query {
        ModelQuery::NotInstance(individual, _) => Some(individual.as_u32() as usize),
        _ => None,
    };
    quotient_search(source, budget, preferred_individual, |program| {
        program.witness_with_budget(source, query, budget)
    })
}

#[cfg(test)]
#[path = "quotient_tests.rs"]
mod tests;
