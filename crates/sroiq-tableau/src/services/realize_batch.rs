//! Top-down, class-grouped batch denial search for large-ABox realization.

use super::*;

impl ReasonerSession {
    /// Top-down, class-grouped batch denial search for large ABoxes.
    ///
    /// For small candidate sets (`<= 128`) or finite-model-supported ontologies
    /// with conditioned models enabled, this delegates directly to
    /// [`Self::batch_tableau_instance_denials`]. For larger ABoxes, grouping
    /// unresolved pairs by class in most-general-first (`probe_order`) order
    /// prevents a single positive instance of one class from poisoning denial
    /// batches of unrelated classes, and refuting a superclass immediately
    /// cascades to skip all of its told subclasses for the same individual.
    pub(super) fn batch_tableau_instance_denials_for_realize(
        &self,
        unresolved: Vec<(IndividualName, ConceptName)>,
        probe_order: &[ConceptName],
        told: &crate::told::ToldFacts,
        finite_batch_unsupported: bool,
        token: &CancellationToken,
    ) -> Result<FxSet<(IndividualName, ConceptName)>, ReasonerError> {
        const SMALL_BATCH_THRESHOLD: usize = 128;
        const CHUNK_SIZE: usize = 2_048;
        const MAX_CHUNK_ATTEMPTS: usize = 7;
        const MAX_TOTAL_ATTEMPTS: usize = 64;

        if unresolved.len() <= SMALL_BATCH_THRESHOLD
            || (!finite_batch_unsupported
                && !self.compiled().is_syntactically_horn()
                && self.conditioned_models
                && self.finite_model_selected())
        {
            return self.batch_tableau_instance_denials(unresolved, token);
        }
        if !self.batched_countermodels || token.is_cancelled() {
            return if token.is_cancelled() {
                Err(ReasonerError::Cancelled)
            } else {
                Ok(FxSet::default())
            };
        }

        let mut by_class: FxMap<ConceptName, Vec<IndividualName>> = FxMap::default();
        for (ind, cls) in unresolved {
            by_class.entry(cls).or_default().push(ind);
        }

        let batch_base = self.compiled();
        REALIZE_BATCH_DENIAL_RUNS.fetch_add(1, Ordering::Relaxed);
        let mut witnessed: FxSet<(IndividualName, ConceptName)> = FxSet::default();

        let harvest_neg_witnesses =
            |reasoner: &AlchReasoner, witnessed: &mut FxSet<(IndividualName, ConceptName)>| {
                if reasoner.tableau.had_checker_error
                    || reasoner.tableau.had_incomplete_role_provenance
                    || reasoner.last_resource_halt.is_some()
                {
                    return;
                }
                let interner = &self.compiled().clausifier_state.interner;
                let concept_count = interner.concept_count();
                let src_interner = self.compiled().source_ontology.interner();
                let individual_count = self.compiled().individual_count as usize;
                for raw in 0..individual_count {
                    let ind = IndividualName::from_raw(raw as u32);
                    if !src_interner.is_named_individual(ind) {
                        continue;
                    }
                    if let Some(node) = reasoner.tableau.abox.node_for_individual(ind) {
                        for (c, polarity, _) in reasoner.tableau.index.concept_labels_for(node) {
                            if polarity == Polarity::Neg
                                && (c.as_u32() as usize) < concept_count
                                && interner.is_public_concept(c)
                            {
                                witnessed.insert((ind, c));
                            }
                        }
                    }
                }
            };

        // Harvest `Polarity::Pos` public concept labels from the base consistent
        // model. Because `base_reasoner` is seeded with the full ontology (TBox,
        // RBox, and ABox), every named individual whose canonical node exists in
        // a clash-free, error-free, fully saturated completion maps to that
        // non-blocked node in the unraveled canonical model `I_base ⊨ O`, where
        // `a^{I_base} ∈ C^{I_base} ⇔ C ∈ L⁺(node(a))` for every non-eliminated
        // named concept `C`. Therefore any `(ind, c)` with `ind ∈ existing_named_inds`,
        // `!def_plan.eliminates_concept(c)`, and `(ind, c) ∉ model_pos_labels` is
        // immediately certified non-entailed (`O ⊭ c(ind)`) with zero additional
        // tableau calls.
        let mut model_pos_labels: FxSet<(IndividualName, ConceptName)> = FxSet::default();
        let mut existing_named_inds: FxSet<IndividualName> = FxSet::default();
        let mut canonical_model_valid = false;
        let mut reusable_base: Option<AlchReasoner> = {
            let (base_reasoner, _template, base_verdict) =
                self.get_or_build_saturated_base(Some(token))?;
            match base_verdict {
                Consistency::Inconsistent => return Ok(FxSet::default()),
                Consistency::Consistent => {
                    harvest_neg_witnesses(&base_reasoner, &mut witnessed);
                    let model_clean = !base_reasoner.tableau.had_checker_error
                        && !base_reasoner.tableau.had_incomplete_role_provenance
                        && base_reasoner.last_resource_halt.is_none();
                    canonical_model_valid = model_clean;
                    let interner = &self.compiled().clausifier_state.interner;
                    let concept_count = interner.concept_count();
                    let src_interner = self.compiled().source_ontology.interner();
                    let individual_count = self.compiled().individual_count as usize;
                    for raw in 0..individual_count {
                        let ind = IndividualName::from_raw(raw as u32);
                        if !src_interner.is_named_individual(ind) {
                            continue;
                        }
                        if let Some(raw_node) = base_reasoner.tableau.abox.node_for_individual(ind)
                        {
                            let node = base_reasoner.tableau.abox.canonical(raw_node);
                            existing_named_inds.insert(ind);
                            for (c, polarity, _) in
                                base_reasoner.tableau.index.concept_labels_for(node)
                            {
                                if polarity == Polarity::Pos
                                    && (c.as_u32() as usize) < concept_count
                                    && interner.is_public_concept(c)
                                {
                                    model_pos_labels.insert((ind, c));
                                }
                            }
                        }
                    }
                    (!base_reasoner.has_model_choices()).then(|| (*base_reasoner).clone())
                }
                Consistency::Unknown => None,
            }
        };

        if canonical_model_valid && !existing_named_inds.is_empty() {
            let def_plan = &self.compiled().definition_plan;
            for (&class, inds) in &by_class {
                if def_plan.eliminates_concept(class) {
                    continue;
                }
                for &ind in inds {
                    if existing_named_inds.contains(&ind)
                        && !model_pos_labels.contains(&(ind, class))
                    {
                        witnessed.insert((ind, class));
                    }
                }
            }
        }

        let mut total_attempts = 0usize;
        let max_total_attempts = if reusable_base.is_none() && batch_base.individual_count > 256 {
            16
        } else {
            MAX_TOTAL_ATTEMPTS
        };

        let remaining_class_count = probe_order
            .iter()
            .filter(|&&class| {
                by_class.get(&class).is_some_and(|inds| {
                    inds.iter().any(|&ind| {
                        !witnessed.contains(&(ind, class))
                            && !model_pos_labels.contains(&(ind, class))
                    })
                })
            })
            .count();

        // Pass 0 (Track 7A): cross-class chunked mega-batch over all unresolved
        // pairs absent from `model_pos_labels`. On ontologies with hundreds or
        // thousands of classes (e.g. ORE 2015 SHOIN benchmarks), refuting
        // non-entailed denials across all classes in 1–4 tableau calls avoids
        // exhausting `MAX_TOTAL_ATTEMPTS` after the first 64 classes. When few
        // classes remain after canonical-model harvesting (<= 16), go straight
        // to per-class probing (in parallel when `reusable_base.is_none()`) so
        // a single positive class doesn't poison unrelated classes.
        if remaining_class_count > 16 {
            let mut mega_pairs: Vec<(IndividualName, ConceptName)> = Vec::new();
            for &class in probe_order {
                let Some(inds) = by_class.get(&class) else {
                    continue;
                };
                for &ind in inds {
                    if !witnessed.contains(&(ind, class))
                        && !model_pos_labels.contains(&(ind, class))
                    {
                        mega_pairs.push((ind, class));
                    }
                }
            }
            let max_mega_attempts = max_total_attempts.min(16);
            const MAX_MEGA_CHUNK_ATTEMPTS: usize = 4;
            for chunk in mega_pairs.chunks(CHUNK_SIZE) {
                if total_attempts >= max_mega_attempts {
                    break;
                }
                let mut pending = vec![(0usize, chunk.len())];
                let mut chunk_attempts = 0usize;
                while let Some((start, end)) = pending.pop() {
                    if chunk_attempts >= MAX_MEGA_CHUNK_ATTEMPTS
                        || total_attempts >= max_mega_attempts
                    {
                        break;
                    }
                    if token.is_cancelled() {
                        return Err(ReasonerError::Cancelled);
                    }
                    let active_denials: Vec<_> = chunk[start..end]
                        .iter()
                        .copied()
                        .filter(|pair| !witnessed.contains(pair))
                        .collect();
                    if active_denials.is_empty() {
                        continue;
                    }
                    chunk_attempts += 1;
                    total_attempts += 1;
                    REALIZE_BATCH_DENIAL_ATTEMPTS.fetch_add(1, Ordering::Relaxed);

                    let verdict = if let Some(base) = reusable_base.as_mut() {
                        base.reset_to_seed_state();
                        match base
                            .probe_named_class_assertions_batch_reusable(
                                &active_denials,
                                Some(token),
                            )
                            .map_err(|_| ReasonerError::Cancelled)?
                        {
                            Some(v) => {
                                if matches!(v, Consistency::Consistent) {
                                    witnessed.extend(active_denials.iter().copied());
                                    harvest_neg_witnesses(base, &mut witnessed);
                                }
                                v
                            }
                            None => {
                                reusable_base = None;
                                let augmentations: Vec<_> = active_denials
                                    .iter()
                                    .map(|&(individual, c)| {
                                        Axiom::ClassAssertion(
                                            Concept::not(Concept::named(c)),
                                            individual,
                                        )
                                    })
                                    .collect();
                                let extended = batch_base
                                    .extend_with_batch_augmentation_with_source_sync(
                                        &augmentations,
                                    );
                                let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
                                    .with_forall_mode(self.forall_mode)
                                    .with_population_reasoning(self.population_reasoning)
                                    .with_reasoning_limits(self.reasoning_limits)
                                    .with_process_admission(Arc::clone(&self.process_admission));
                                let v = reasoner.check_consistency_with_cancel(token)?;
                                if matches!(v, Consistency::Consistent) {
                                    witnessed.extend(active_denials.iter().copied());
                                    harvest_neg_witnesses(&reasoner, &mut witnessed);
                                }
                                v
                            }
                        }
                    } else {
                        let augmentations: Vec<_> = active_denials
                            .iter()
                            .map(|&(individual, c)| {
                                Axiom::ClassAssertion(Concept::not(Concept::named(c)), individual)
                            })
                            .collect();
                        let extended = batch_base
                            .extend_with_batch_augmentation_with_source_sync(&augmentations);
                        let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
                            .with_forall_mode(self.forall_mode)
                            .with_population_reasoning(self.population_reasoning)
                            .with_reasoning_limits(self.reasoning_limits)
                            .with_process_admission(Arc::clone(&self.process_admission));
                        let v = reasoner.check_consistency_with_cancel(token)?;
                        if matches!(v, Consistency::Consistent) {
                            witnessed.extend(active_denials.iter().copied());
                            harvest_neg_witnesses(&reasoner, &mut witnessed);
                        }
                        v
                    };

                    match verdict {
                        Consistency::Consistent => {}
                        Consistency::Inconsistent | Consistency::Unknown if end - start > 1 => {
                            let middle = start + (end - start) / 2;
                            pending.push((middle, end));
                            pending.push((start, middle));
                        }
                        Consistency::Inconsistent | Consistency::Unknown => {}
                    }
                }
            }
        }

        if reusable_base.is_none() && remaining_class_count >= 2 && total_attempts < max_total_attempts
        {
            use rayon::prelude::*;
            let remaining_budget = max_total_attempts - total_attempts;
            let mut class_jobs: Vec<Vec<(IndividualName, ConceptName)>> = Vec::new();
            for &class in probe_order {
                if class_jobs.len() >= remaining_budget {
                    break;
                }
                let Some(mut inds) = by_class.swap_remove(&class) else {
                    continue;
                };
                inds.sort_unstable();
                inds.dedup();
                let told_supers = told.closure_supers.get(&class);
                let pairs: Vec<(IndividualName, ConceptName)> = inds
                    .into_iter()
                    .filter(|&ind| {
                        if witnessed.contains(&(ind, class))
                            || model_pos_labels.contains(&(ind, class))
                        {
                            return false;
                        }
                        if told_supers
                            .is_some_and(|sups| sups.iter().any(|&s| witnessed.contains(&(ind, s))))
                        {
                            return false;
                        }
                        true
                    })
                    .map(|ind| (ind, class))
                    .collect();
                if pairs.len() >= 2 {
                    class_jobs.push(pairs);
                }
            }
            if !class_jobs.is_empty() {
                let per_class_budget = if batch_base.individual_count > 256 {
                    3usize
                } else {
                    MAX_CHUNK_ATTEMPTS
                };
                let results: Result<Vec<FxSet<(IndividualName, ConceptName)>>, ReasonerError> =
                    class_jobs
                        .into_par_iter()
                        .map(|pairs| {
                            let mut local_witnessed: FxSet<(IndividualName, ConceptName)> =
                                FxSet::default();
                            for chunk in pairs.chunks(CHUNK_SIZE) {
                                let mut pending = vec![(0usize, chunk.len())];
                                let mut chunk_attempts = 0usize;
                                while let Some((start, end)) = pending.pop() {
                                    if chunk_attempts >= per_class_budget {
                                        break;
                                    }
                                    if token.is_cancelled() {
                                        return Err(ReasonerError::Cancelled);
                                    }
                                    let active_denials: Vec<_> = chunk[start..end]
                                        .iter()
                                        .copied()
                                        .filter(|pair| !local_witnessed.contains(pair))
                                        .collect();
                                    if active_denials.is_empty() {
                                        continue;
                                    }
                                    chunk_attempts += 1;
                                    REALIZE_BATCH_DENIAL_ATTEMPTS.fetch_add(1, Ordering::Relaxed);
                                    let augmentations: Vec<_> = active_denials
                                        .iter()
                                        .map(|&(individual, c)| {
                                            Axiom::ClassAssertion(
                                                Concept::not(Concept::named(c)),
                                                individual,
                                            )
                                        })
                                        .collect();
                                    let extended = batch_base
                                        .extend_with_batch_augmentation_with_source_sync(
                                            &augmentations,
                                        );
                                    let mut reasoner =
                                        AlchReasoner::for_compiled(Arc::new(extended))
                                            .with_forall_mode(self.forall_mode)
                                            .with_population_reasoning(self.population_reasoning)
                                            .with_reasoning_limits(self.reasoning_limits)
                                            .with_process_admission(Arc::clone(
                                                &self.process_admission,
                                            ));
                                    let v = reasoner.check_consistency_with_cancel(token)?;
                                    if matches!(v, Consistency::Consistent) {
                                        local_witnessed.extend(active_denials.iter().copied());
                                        harvest_neg_witnesses(&reasoner, &mut local_witnessed);
                                    } else if end - start > 1 {
                                        let middle = start + (end - start) / 2;
                                        pending.push((middle, end));
                                        pending.push((start, middle));
                                    }
                                }
                            }
                            Ok(local_witnessed)
                        })
                        .collect();
                for local in results? {
                    witnessed.extend(local);
                }
                REALIZE_BATCH_DENIAL_WITNESSES.fetch_add(witnessed.len() as u64, Ordering::Relaxed);
                return Ok(witnessed);
            }
        }

        'classes: for &class in probe_order {
            if total_attempts >= max_total_attempts {
                break;
            }
            let Some(mut inds) = by_class.swap_remove(&class) else {
                continue;
            };
            inds.sort_unstable();
            inds.dedup();
            let told_supers = told.closure_supers.get(&class);
            let pairs: Vec<(IndividualName, ConceptName)> = inds
                .into_iter()
                .filter(|&ind| {
                    if witnessed.contains(&(ind, class)) || model_pos_labels.contains(&(ind, class))
                    {
                        return false;
                    }
                    // If a told superclass was already refuted for `ind`, `realize_one`
                    // will prune `class` automatically without needing a batch probe.
                    if told_supers
                        .is_some_and(|sups| sups.iter().any(|&s| witnessed.contains(&(ind, s))))
                    {
                        return false;
                    }
                    true
                })
                .map(|ind| (ind, class))
                .collect();
            if pairs.len() < 2 {
                continue;
            }

            for chunk in pairs.chunks(CHUNK_SIZE) {
                if total_attempts >= max_total_attempts {
                    break 'classes;
                }
                let mut pending = vec![(0usize, chunk.len())];
                let mut chunk_attempts = 0usize;
                while let Some((start, end)) = pending.pop() {
                    if chunk_attempts >= MAX_CHUNK_ATTEMPTS || total_attempts >= max_total_attempts
                    {
                        break;
                    }
                    if token.is_cancelled() {
                        return Err(ReasonerError::Cancelled);
                    }
                    let active_denials: Vec<_> = chunk[start..end]
                        .iter()
                        .copied()
                        .filter(|pair| !witnessed.contains(pair))
                        .collect();
                    if active_denials.is_empty() {
                        continue;
                    }
                    chunk_attempts += 1;
                    total_attempts += 1;
                    REALIZE_BATCH_DENIAL_ATTEMPTS.fetch_add(1, Ordering::Relaxed);

                    let verdict = if let Some(base) = reusable_base.as_mut() {
                        base.reset_to_seed_state();
                        match base
                            .probe_named_class_assertions_batch_reusable(
                                &active_denials,
                                Some(token),
                            )
                            .map_err(|_| ReasonerError::Cancelled)?
                        {
                            Some(v) => {
                                if matches!(v, Consistency::Consistent) {
                                    witnessed.extend(active_denials.iter().copied());
                                    harvest_neg_witnesses(base, &mut witnessed);
                                }
                                v
                            }
                            None => {
                                reusable_base = None;
                                let augmentations: Vec<_> = active_denials
                                    .iter()
                                    .map(|&(individual, c)| {
                                        Axiom::ClassAssertion(
                                            Concept::not(Concept::named(c)),
                                            individual,
                                        )
                                    })
                                    .collect();
                                let extended = batch_base
                                    .extend_with_batch_augmentation_with_source_sync(
                                        &augmentations,
                                    );
                                let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
                                    .with_forall_mode(self.forall_mode)
                                    .with_population_reasoning(self.population_reasoning)
                                    .with_reasoning_limits(self.reasoning_limits)
                                    .with_process_admission(Arc::clone(&self.process_admission));
                                let v = reasoner.check_consistency_with_cancel(token)?;
                                if matches!(v, Consistency::Consistent) {
                                    witnessed.extend(active_denials.iter().copied());
                                    harvest_neg_witnesses(&reasoner, &mut witnessed);
                                }
                                v
                            }
                        }
                    } else {
                        let augmentations: Vec<_> = active_denials
                            .iter()
                            .map(|&(individual, c)| {
                                Axiom::ClassAssertion(Concept::not(Concept::named(c)), individual)
                            })
                            .collect();
                        let extended = batch_base
                            .extend_with_batch_augmentation_with_source_sync(&augmentations);
                        let mut reasoner = AlchReasoner::for_compiled(Arc::new(extended))
                            .with_forall_mode(self.forall_mode)
                            .with_population_reasoning(self.population_reasoning)
                            .with_reasoning_limits(self.reasoning_limits)
                            .with_process_admission(Arc::clone(&self.process_admission));
                        let v = reasoner.check_consistency_with_cancel(token)?;
                        if matches!(v, Consistency::Consistent) {
                            witnessed.extend(active_denials.iter().copied());
                            harvest_neg_witnesses(&reasoner, &mut witnessed);
                        }
                        v
                    };

                    match verdict {
                        Consistency::Consistent => {}
                        Consistency::Inconsistent | Consistency::Unknown if end - start > 1 => {
                            let middle = start + (end - start) / 2;
                            pending.push((middle, end));
                            pending.push((start, middle));
                        }
                        Consistency::Inconsistent | Consistency::Unknown => {}
                    }
                }
            }
        }

        REALIZE_BATCH_DENIAL_WITNESSES.fetch_add(witnessed.len() as u64, Ordering::Relaxed);
        Ok(witnessed)
    }
}
