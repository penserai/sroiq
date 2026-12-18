//! Incremental TBox, RBox, and ABox ontology updates on [`ReasonerSession`]
//! with ⊥-locality-module-based selective cache invalidation.
//!
//! Unlike [`ReasonerSession::apply_abox_delta`] (which is restricted to ABox
//! assertions), [`ReasonerSession::apply_ontology_delta`] accepts arbitrary
//! OWL 2 DL axiom additions and removals (TBox, RBox, and/or ABox), compiles
//! the updated ontology atomically, and uses syntactic ⊥-locality modules
//! ([`crate::locality`]) to preserve unaffected `sat_cache` and `sub_cache`
//! verdicts across edits.
//!
//! ## Soundness invariant
//!
//! Let `O_old` and `O_new` both be consistent (`Consistency::Consistent`), and
//! let `Δ = delta.adds ∪ delta.removes`.
//! - If any axiom in `Δ` is not ⊥-local with respect to the empty signature
//!   (e.g., `⊤ ⊑ C`, `ReflexiveObjectProperty`, `SameIndividual`,
//!   `DifferentIndividuals`, positive ABox assertions, or `DlSafeRule`), or if
//!   either `O_old` or `O_new` is not `Consistent`, all cached verdicts are
//!   invalidated (`full_invalidation = true`).
//! - Otherwise, for any cached query signature `Σ(ψ)`:
//!   - If `Σ(ψ)` is disjoint from the undirected symbol connected component of
//!     `Sig(Δ)` in `O_old ∪ Δ`, then `M_old(Σ(ψ)) = M_new(Σ(ψ))`, so `ψ`'s
//!     cached verdict is retained in `O(1)`.
//!   - Otherwise (within a bounded exact-module budget), if every axiom in `Δ`
//!     is ⊥-local with respect to `Sig(extract_module(O_old, Σ(ψ)))`, then by
//!     antitonicity of ⊥-locality `M_old(Σ(ψ))` is also a ⊥-module of `Σ(ψ)` in
//!     `O_new`, so `O_old ⊨ ψ ⇔ O_new ⊨ ψ` and the cached verdict is retained.

use std::collections::{BTreeSet, VecDeque};
use std::sync::Arc;

use sroiq_syntax::{
    Axiom, ConceptName, DataPropertyName, FxMap, IndividualName, Ontology, RoleName,
};

use super::{
    CacheEntry, ReasonerSession, SAT_CACHE_ENTRY_BYTES, SUB_CACHE_ENTRY_BYTES,
    validate_delta_axiom_references,
};
use crate::cancel::CancellationToken;
use crate::locality::{Signature, extract_module_with_check, is_axiom_locally_bot};
use crate::reasoner::{CompiledOntology, Consistency, ReasonerError};

/// Maximum number of exact per-entry ⊥-locality module extractions performed
/// for cached entries inside the connected component of `Sig(Δ)`. Beyond this
/// cap, remaining entries in the connected component are conservatively
/// invalidated.
const MAX_EXACT_MODULE_PROBES: usize = 256;

/// Arbitrary ontology edit (TBox, RBox, and/or ABox axioms) applied atomically
/// to a [`ReasonerSession`] via [`ReasonerSession::apply_ontology_delta`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct OntologyDelta {
    /// Axioms to add to the ontology.
    pub adds: Vec<Axiom>,
    /// Axioms to remove from the ontology (multiset semantics: each entry
    /// removes at most one matching occurrence).
    pub removes: Vec<Axiom>,
}

impl OntologyDelta {
    /// Create an empty ontology delta.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Builder method: append an axiom to `adds`.
    #[must_use]
    pub fn with_add(mut self, axiom: Axiom) -> Self {
        self.adds.push(axiom);
        self
    }

    /// Builder method: append an axiom to `removes`.
    #[must_use]
    pub fn with_remove(mut self, axiom: Axiom) -> Self {
        self.removes.push(axiom);
        self
    }

    /// True iff both `adds` and `removes` are empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.adds.is_empty() && self.removes.is_empty()
    }
}

/// Diagnostic summary returned by [`ReasonerSession::apply_ontology_delta`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OntologyDeltaReport {
    /// Public named concepts affected by the delta (symbols in `Sig(Δ)` plus
    /// any cached concepts invalidated by locality analysis, or all public
    /// concepts when `full_invalidation` is `true`).
    pub affected_concepts: BTreeSet<ConceptName>,
    /// Number of ready `sat_cache` entries retained across the edit.
    pub sat_cache_retained: usize,
    /// Number of ready `sat_cache` entries invalidated.
    pub sat_cache_invalidated: usize,
    /// Number of ready `sub_cache` entries retained across the edit.
    pub sub_cache_retained: usize,
    /// Number of ready `sub_cache` entries invalidated.
    pub sub_cache_invalidated: usize,
    /// True when global consistency or a non-empty-local axiom required full
    /// cache invalidation.
    pub full_invalidation: bool,
}

fn check_cancelled(token: &CancellationToken) -> Result<(), ReasonerError> {
    if token.is_cancelled() {
        Err(ReasonerError::Cancelled)
    } else {
        Ok(())
    }
}

/// Apply multiset removals and additions to `base` and return the updated
/// [`Ontology`], preserving the original interner and deterministic axiom order.
fn apply_multiset_delta(base: &Ontology, delta: &OntologyDelta) -> Ontology {
    let mut next = Ontology::with_interner(base.interner().clone());
    let mut removed = vec![false; delta.removes.len()];
    for (_, axiom) in base.axioms() {
        if let Some(pos) = delta
            .removes
            .iter()
            .enumerate()
            .position(|(idx, target)| !removed[idx] && target == axiom)
        {
            removed[pos] = true;
            continue;
        }
        next.add_axiom(axiom.clone());
    }
    for axiom in &delta.adds {
        next.add_axiom(axiom.clone());
    }
    next
}

/// Compute the undirected symbol connected component of `seed` in `ontology`.
/// Any query signature disjoint from the returned [`Signature`] cannot pull
/// any axiom touching `seed` into its ⊥-locality module.
fn connected_component_signature(
    ontology: &Ontology,
    seed: &Signature,
    token: &CancellationToken,
) -> Result<Signature, ReasonerError> {
    let axiom_sigs: Vec<Signature> = ontology
        .axioms()
        .map(|(_, ax)| {
            let mut s = Signature::new();
            s.extend_with_axiom(ax);
            s
        })
        .collect();

    let mut concept_to_ax: FxMap<ConceptName, Vec<usize>> = FxMap::default();
    let mut role_to_ax: FxMap<RoleName, Vec<usize>> = FxMap::default();
    let mut prop_to_ax: FxMap<DataPropertyName, Vec<usize>> = FxMap::default();
    let mut ind_to_ax: FxMap<IndividualName, Vec<usize>> = FxMap::default();

    for (idx, sig) in axiom_sigs.iter().enumerate() {
        if idx & 1023 == 0 {
            check_cancelled(token)?;
        }
        for &c in &sig.concepts {
            concept_to_ax.entry(c).or_default().push(idx);
        }
        for &r in &sig.roles {
            role_to_ax.entry(r).or_default().push(idx);
        }
        for &p in &sig.properties {
            prop_to_ax.entry(p).or_default().push(idx);
        }
        for &i in &sig.individuals {
            ind_to_ax.entry(i).or_default().push(idx);
        }
    }

    let mut visited_ax = vec![false; axiom_sigs.len()];
    let mut reached = seed.clone();
    let mut q_concepts: VecDeque<ConceptName> = seed.concepts.iter().copied().collect();
    let mut q_roles: VecDeque<RoleName> = seed.roles.iter().copied().collect();
    let mut q_props: VecDeque<DataPropertyName> = seed.properties.iter().copied().collect();
    let mut q_inds: VecDeque<IndividualName> = seed.individuals.iter().copied().collect();

    let enqueue_axiom = |ax_idx: usize,
                         visited_ax: &mut [bool],
                         reached: &mut Signature,
                         q_concepts: &mut VecDeque<ConceptName>,
                         q_roles: &mut VecDeque<RoleName>,
                         q_props: &mut VecDeque<DataPropertyName>,
                         q_inds: &mut VecDeque<IndividualName>| {
        if visited_ax[ax_idx] {
            return;
        }
        visited_ax[ax_idx] = true;
        let sig = &axiom_sigs[ax_idx];
        for &c in &sig.concepts {
            if reached.concepts.insert(c) {
                q_concepts.push_back(c);
            }
        }
        for &r in &sig.roles {
            if reached.roles.insert(r) {
                q_roles.push_back(r);
            }
        }
        for &p in &sig.properties {
            if reached.properties.insert(p) {
                q_props.push_back(p);
            }
        }
        for &i in &sig.individuals {
            if reached.individuals.insert(i) {
                q_inds.push_back(i);
            }
        }
    };

    let mut steps = 0usize;
    loop {
        if steps & 1023 == 0 {
            check_cancelled(token)?;
        }
        steps += 1;
        if let Some(c) = q_concepts.pop_front() {
            if let Some(idxs) = concept_to_ax.get(&c) {
                for &idx in idxs {
                    enqueue_axiom(
                        idx,
                        &mut visited_ax,
                        &mut reached,
                        &mut q_concepts,
                        &mut q_roles,
                        &mut q_props,
                        &mut q_inds,
                    );
                }
            }
        } else if let Some(r) = q_roles.pop_front() {
            if let Some(idxs) = role_to_ax.get(&r) {
                for &idx in idxs {
                    enqueue_axiom(
                        idx,
                        &mut visited_ax,
                        &mut reached,
                        &mut q_concepts,
                        &mut q_roles,
                        &mut q_props,
                        &mut q_inds,
                    );
                }
            }
        } else if let Some(p) = q_props.pop_front() {
            if let Some(idxs) = prop_to_ax.get(&p) {
                for &idx in idxs {
                    enqueue_axiom(
                        idx,
                        &mut visited_ax,
                        &mut reached,
                        &mut q_concepts,
                        &mut q_roles,
                        &mut q_props,
                        &mut q_inds,
                    );
                }
            }
        } else if let Some(i) = q_inds.pop_front() {
            if let Some(idxs) = ind_to_ax.get(&i) {
                for &idx in idxs {
                    enqueue_axiom(
                        idx,
                        &mut visited_ax,
                        &mut reached,
                        &mut q_concepts,
                        &mut q_roles,
                        &mut q_props,
                        &mut q_inds,
                    );
                }
            }
        } else {
            break;
        }
    }

    Ok(reached)
}

impl ReasonerSession {
    /// Atomically apply an arbitrary TBox, RBox, and/or ABox [`OntologyDelta`]
    /// to this session, using ⊥-locality modules to preserve unaffected
    /// satisfiability and subsumption cache entries.
    ///
    /// Clones of this session taken prior to the update retain their previous
    /// immutable snapshot and caches.
    pub fn apply_ontology_delta(
        &mut self,
        delta: &OntologyDelta,
    ) -> Result<OntologyDeltaReport, ReasonerError> {
        self.apply_ontology_delta_with_cancel(delta, &CancellationToken::new())
    }

    /// Cooperative-cancellation variant of
    /// [`ReasonerSession::apply_ontology_delta`].
    ///
    /// Observing cancellation returns [`ReasonerError::Cancelled`] and leaves
    /// the session's ontology and caches completely unchanged.
    pub fn apply_ontology_delta_with_cancel(
        &mut self,
        delta: &OntologyDelta,
        token: &CancellationToken,
    ) -> Result<OntologyDeltaReport, ReasonerError> {
        check_cancelled(token)?;
        let old_compiled = self.compiled().clone();
        let old_ontology = &old_compiled.source_ontology;
        let interner = old_ontology.interner();

        for axiom in delta.adds.iter().chain(delta.removes.iter()) {
            validate_delta_axiom_references(interner, axiom, "apply_ontology_delta entry")?;
        }

        // Snapshot existing ready cache entries up front (deterministically
        // sorted by key).
        let mut ready_sat: Vec<(ConceptName, crate::services::SatisfiabilityResult)> = self
            .sat_cache
            .iter()
            .filter_map(|entry| match entry.value() {
                CacheEntry::Ready(v) => Some((*entry.key(), *v)),
                CacheEntry::Pending(_) => None,
            })
            .collect();
        ready_sat.sort_by_key(|(c, _)| *c);

        let mut ready_sub: Vec<((ConceptName, ConceptName), crate::services::SubsumptionResult)> =
            self.sub_cache
                .iter()
                .filter_map(|entry| match entry.value() {
                    CacheEntry::Ready(v) => Some((*entry.key(), *v)),
                    CacheEntry::Pending(_) => None,
                })
                .collect();
        ready_sub.sort_by_key(|(k, _)| *k);

        if delta.is_empty() {
            return Ok(OntologyDeltaReport {
                affected_concepts: BTreeSet::new(),
                sat_cache_retained: ready_sat.len(),
                sat_cache_invalidated: 0,
                sub_cache_retained: ready_sub.len(),
                sub_cache_invalidated: 0,
                full_invalidation: false,
            });
        }

        check_cancelled(token)?;
        let new_ontology = apply_multiset_delta(old_ontology, delta);
        check_cancelled(token)?;
        let new_compiled = Arc::new(CompiledOntology::compile(new_ontology)?);
        let mut staged = self.fork_for_compiled(new_compiled);

        // Incremental RL TBox + ABox transfer: when `self.rl_program` is already
        // materialized and both the updated ontology and every delta axiom stay
        // within the OWL 2 RL fast path, update a clone of `RlProgram`
        // incrementally (`apply_tbox_delta_with_cancel` + `apply_delta_with_cancel`)
        // instead of discarding the materialized bitset/CSR store.
        if let Some(old_rl) = self.rl_program.get()
            && staged.compiled().is_rl_realize_supported()
            && delta.adds.iter().chain(delta.removes.iter()).all(|ax| {
                if ax.is_abox() {
                    crate::rl::is_rl_delta_axiom(ax)
                } else {
                    crate::rl::is_rl_axiom_supported(ax)
                }
            })
        {
            let mut tbox_adds = Vec::new();
            let mut tbox_removes = Vec::new();
            let mut abox_adds = Vec::new();
            let mut abox_removes = Vec::new();
            for ax in &delta.adds {
                if ax.is_abox() {
                    abox_adds.push(ax.clone());
                } else {
                    tbox_adds.push(ax.clone());
                }
            }
            for ax in &delta.removes {
                if ax.is_abox() {
                    abox_removes.push(ax.clone());
                } else {
                    tbox_removes.push(ax.clone());
                }
            }
            let mut next_rl = old_rl.clone();
            next_rl.sync_vocabulary(staged.compiled().source_ontology.interner());
            if !tbox_adds.is_empty() || !tbox_removes.is_empty() {
                next_rl.apply_tbox_delta_with_cancel(&tbox_adds, &tbox_removes, Some(token))?;
            }
            if !abox_adds.is_empty() || !abox_removes.is_empty() {
                next_rl
                    .apply_delta_with_cancel(&abox_adds, &abox_removes, Some(token))
                    .map_err(|_| ReasonerError::Cancelled)?;
            }
            staged.rl_program = Arc::new(std::sync::OnceLock::from(next_rl));
        }

        // Determine whether selective locality-based cache transfer is sound.
        let empty_sig = Signature::new();
        let all_empty_local = delta
            .adds
            .iter()
            .chain(delta.removes.iter())
            .all(|ax| is_axiom_locally_bot(ax, &empty_sig));

        let both_consistent = if all_empty_local {
            let old_ok = matches!(
                self.check_consistency_with_cancel(token)?,
                Consistency::Consistent
            );
            let new_ok = if old_ok {
                matches!(
                    staged.check_consistency_with_cancel(token)?,
                    Consistency::Consistent
                )
            } else {
                false
            };
            old_ok && new_ok
        } else {
            false
        };

        let mut affected_concepts: BTreeSet<ConceptName> = BTreeSet::new();
        let mut sat_cache_retained = 0usize;
        let mut sat_cache_invalidated = 0usize;
        let mut sub_cache_retained = 0usize;
        let mut sub_cache_invalidated = 0usize;
        let full_invalidation = !(all_empty_local && both_consistent);

        if full_invalidation {
            for raw in 0..interner.concept_count() {
                let c = ConceptName::from_raw(raw as u32);
                if interner.is_public_concept(c) {
                    affected_concepts.insert(c);
                }
            }
            sat_cache_invalidated = ready_sat.len();
            sub_cache_invalidated = ready_sub.len();
        } else {
            let mut delta_sig = Signature::new();
            for ax in delta.adds.iter().chain(delta.removes.iter()) {
                delta_sig.extend_with_axiom(ax);
            }
            for &c in &delta_sig.concepts {
                if interner.is_public_concept(c) {
                    affected_concepts.insert(c);
                }
            }

            let connected = connected_component_signature(old_ontology, &delta_sig, token)?;
            let mut exact_probes = 0usize;

            let can_retain_sig = |sig: Signature,
                                  exact_probes: &mut usize|
             -> Result<bool, ReasonerError> {
                if *exact_probes >= MAX_EXACT_MODULE_PROBES {
                    return Ok(false);
                }
                *exact_probes += 1;
                let module =
                    extract_module_with_check(old_ontology, sig, || check_cancelled(token))?;
                Ok(delta
                    .adds
                    .iter()
                    .chain(delta.removes.iter())
                    .all(|ax| is_axiom_locally_bot(ax, &module.signature)))
            };

            for (c, val) in ready_sat {
                check_cancelled(token)?;
                let retain = if !connected.concepts.contains(&c) {
                    true
                } else {
                    can_retain_sig(Signature::new().with_concept(c), &mut exact_probes)?
                };
                if retain && staged.cache_arena.try_charge(SAT_CACHE_ENTRY_BYTES) {
                    staged.sat_cache.insert(c, CacheEntry::Ready(val));
                    sat_cache_retained += 1;
                } else {
                    if interner.is_public_concept(c) {
                        affected_concepts.insert(c);
                    }
                    sat_cache_invalidated += 1;
                }
            }

            for ((sub, sup), val) in ready_sub {
                check_cancelled(token)?;
                let retain =
                    if !connected.concepts.contains(&sub) && !connected.concepts.contains(&sup) {
                        true
                    } else {
                        let sig = Signature::new().with_concept(sub).with_concept(sup);
                        can_retain_sig(sig, &mut exact_probes)?
                    };
                if retain && staged.cache_arena.try_charge(SUB_CACHE_ENTRY_BYTES) {
                    staged.sub_cache.insert((sub, sup), CacheEntry::Ready(val));
                    sub_cache_retained += 1;
                } else {
                    if interner.is_public_concept(sub) {
                        affected_concepts.insert(sub);
                    }
                    if interner.is_public_concept(sup) {
                        affected_concepts.insert(sup);
                    }
                    sub_cache_invalidated += 1;
                }
            }
        }

        check_cancelled(token)?;
        *self = staged;
        Ok(OntologyDeltaReport {
            affected_concepts,
            sat_cache_retained,
            sat_cache_invalidated,
            sub_cache_retained,
            sub_cache_invalidated,
            full_invalidation,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{Concept, Role, SubRoleExpression};

    #[test]
    fn ontology_delta_preserves_unrelated_module_caches_and_invalidates_affected_tbox() {
        let mut o = Ontology::new();
        // Module 1: Animals
        let animal = o.interner_mut().intern_concept("Animal");
        let mammal = o.interner_mut().intern_concept("Mammal");
        let dog = o.interner_mut().intern_concept("Dog");
        let warm = o.interner_mut().intern_concept("WarmBlooded");
        // Module 2: Vehicles (completely disconnected; uses disjunction so
        // named subsumption goes through `sub_cache` rather than the EL fast path)
        let vehicle = o.interner_mut().intern_concept("Vehicle");
        let car = o.interner_mut().intern_concept("Car");
        let truck = o.interner_mut().intern_concept("Truck");

        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(dog), Concept::named(mammal)),
            Axiom::SubClassOf(Concept::named(mammal), Concept::named(animal)),
            Axiom::SubClassOf(
                Concept::named(vehicle),
                Concept::or(vec![Concept::named(car), Concept::named(truck)]),
            ),
        ]);

        let mut session = ReasonerSession::from_ontology(o)
            .unwrap()
            .with_finite_models(false)
            .with_checked_type_extensions(false);
        let snapshot_before = session.clone();

        // Warm sat_cache and sub_cache across both modules.
        let _ = session.classify().unwrap();
        assert!(
            session
                .is_satisfiable(&Concept::named(dog))
                .unwrap()
                .try_is_satisfiable()
                .unwrap()
        );
        assert!(
            session
                .is_satisfiable(&Concept::named(car))
                .unwrap()
                .try_is_satisfiable()
                .unwrap()
        );
        assert!(
            !session
                .is_subsumed_by(&Concept::named(dog), &Concept::named(warm))
                .unwrap()
                .try_holds()
                .unwrap()
        );
        // Non-told named subsumption populates `sub_cache`.
        assert!(
            !session
                .is_named_subsumed_by(vehicle, car)
                .unwrap()
                .try_holds()
                .unwrap()
        );

        // TBox edit in Animals module: Mammal ⊑ WarmBlooded.
        let delta = OntologyDelta::new().with_add(Axiom::SubClassOf(
            Concept::named(mammal),
            Concept::named(warm),
        ));
        let report = session.apply_ontology_delta(&delta).unwrap();

        assert!(!report.full_invalidation);
        assert!(report.affected_concepts.contains(&mammal));
        assert!(report.affected_concepts.contains(&warm));
        assert!(report.affected_concepts.contains(&dog));
        assert!(!report.affected_concepts.contains(&car));
        assert!(!report.affected_concepts.contains(&vehicle));
        // Car's sat entry and (Car, Vehicle) sub entry must be retained!
        assert!(report.sat_cache_retained >= 1);
        assert!(report.sub_cache_retained >= 1);

        // Updated session now entails Dog ⊑ WarmBlooded!
        assert!(
            session
                .is_subsumed_by(&Concept::named(dog), &Concept::named(warm))
                .unwrap()
                .try_holds()
                .unwrap()
        );
        // Prior cloned snapshot is isolated and still does NOT entail Dog ⊑ WarmBlooded.
        assert!(
            !snapshot_before
                .is_subsumed_by(&Concept::named(dog), &Concept::named(warm))
                .unwrap()
                .try_holds()
                .unwrap()
        );

        // Removing Mammal ⊑ WarmBlooded retracts Dog ⊑ WarmBlooded cleanly.
        let retract = OntologyDelta::new().with_remove(Axiom::SubClassOf(
            Concept::named(mammal),
            Concept::named(warm),
        ));
        let retract_report = session.apply_ontology_delta(&retract).unwrap();
        assert!(!retract_report.full_invalidation);
        assert!(
            !session
                .is_subsumed_by(&Concept::named(dog), &Concept::named(warm))
                .unwrap()
                .try_holds()
                .unwrap()
        );
    }

    #[test]
    fn ontology_delta_directional_locality_retains_superclasses_on_subclass_edit() {
        let mut o = Ontology::new();
        let animal = o.interner_mut().intern_concept("Animal");
        let mammal = o.interner_mut().intern_concept("Mammal");
        let dog = o.interner_mut().intern_concept("Dog");
        let pet = o.interner_mut().intern_concept("Pet");

        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(dog), Concept::named(mammal)),
            Axiom::SubClassOf(Concept::named(mammal), Concept::named(animal)),
        ]);

        let mut session = ReasonerSession::from_ontology(o).unwrap();
        assert!(
            session
                .is_satisfiable(&Concept::named(mammal))
                .unwrap()
                .try_is_satisfiable()
                .unwrap()
        );
        assert!(
            session
                .is_satisfiable(&Concept::named(dog))
                .unwrap()
                .try_is_satisfiable()
                .unwrap()
        );

        // Adding Dog ⊑ Pet is ⊥-local w.r.t. M({Mammal}) = {Mammal ⊑ Animal},
        // so Mammal's cache entry is retained even though Dog and Mammal are
        // in the same connected component!
        let delta = OntologyDelta::new().with_add(Axiom::SubClassOf(
            Concept::named(dog),
            Concept::named(pet),
        ));
        let report = session.apply_ontology_delta(&delta).unwrap();
        assert!(!report.full_invalidation);
        assert!(!report.affected_concepts.contains(&mammal));
        assert!(report.affected_concepts.contains(&dog));
        assert!(report.sat_cache_retained >= 1);
        assert!(
            session
                .is_subsumed_by(&Concept::named(dog), &Concept::named(pet))
                .unwrap()
                .try_holds()
                .unwrap()
        );
    }

    #[test]
    fn ontology_delta_handles_rbox_edits_inconsistency_and_cancellation() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let r = o.interner_mut().intern_role("r");
        let s = o.interner_mut().intern_role("s");
        let x = o.interner_mut().intern_individual("x");
        let y = o.interner_mut().intern_individual("y");

        o.extend_axioms([
            Axiom::ObjectPropertyDomain(Role::Atomic(s), Concept::named(a)),
            Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, y),
        ]);

        let mut session = ReasonerSession::from_ontology(o).unwrap();
        assert!(!session.is_instance_of(x, &Concept::named(a)).unwrap());

        // RBox edit: r ⊑ s immediately entails A(x) via domain of s.
        let rbox_delta = OntologyDelta::new().with_add(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(r)),
            Role::Atomic(s),
        ));
        let report = session.apply_ontology_delta(&rbox_delta).unwrap();
        assert!(!report.full_invalidation);
        assert!(session.is_instance_of(x, &Concept::named(a)).unwrap());

        // Making ontology inconsistent triggers full_invalidation.
        let clash_delta = OntologyDelta::new()
            .with_add(Axiom::DisjointClasses(vec![
                Concept::named(a),
                Concept::named(b),
            ]))
            .with_add(Axiom::ClassAssertion(Concept::named(b), x));
        let clash_report = session.apply_ontology_delta(&clash_delta).unwrap();
        assert!(clash_report.full_invalidation);
        assert_eq!(session.check_consistency(), Consistency::Inconsistent);

        // Cancelled delta leaves session untouched.
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.apply_ontology_delta_with_cancel(
                &OntologyDelta::new().with_remove(Axiom::ClassAssertion(Concept::named(b), x)),
                &token
            ),
            Err(ReasonerError::Cancelled)
        ));
        assert_eq!(session.check_consistency(), Consistency::Inconsistent);
    }

    #[test]
    fn ontology_delta_matches_fresh_session_classify_and_realize() {
        let mut base = Ontology::new();
        let a = base.interner_mut().intern_concept("A");
        let b = base.interner_mut().intern_concept("B");
        let c = base.interner_mut().intern_concept("C");
        let d = base.interner_mut().intern_concept("D");
        let r = base.interner_mut().intern_role("r");
        let x = base.interner_mut().intern_individual("x");
        let y = base.interner_mut().intern_individual("y");

        let ax1 = Axiom::SubClassOf(Concept::named(a), Concept::named(b));
        let ax2 = Axiom::SubClassOf(Concept::named(b), Concept::named(c));
        let ax3 = Axiom::ClassAssertion(Concept::named(a), x);
        let ax4 = Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, y);
        base.extend_axioms([ax1.clone(), ax2.clone(), ax3.clone(), ax4.clone()]);

        let mut inc = ReasonerSession::from_ontology(base.clone()).unwrap();
        let _ = inc.classify().unwrap();
        let _ = inc.realize().unwrap();

        let delta = OntologyDelta::new()
            .with_remove(ax2)
            .with_add(Axiom::ObjectPropertyRange(Role::Atomic(r), Concept::named(d)))
            .with_add(Axiom::SubClassOf(Concept::named(d), Concept::named(c)));
        inc.apply_ontology_delta(&delta).unwrap();

        let expected_ont = apply_multiset_delta(&base, &delta);
        let fresh = ReasonerSession::from_ontology(expected_ont).unwrap();

        let inc_cls = inc.classify().unwrap();
        let fresh_cls = fresh.classify().unwrap();
        assert_eq!(inc_cls.direct_subsumptions, fresh_cls.direct_subsumptions);
        assert_eq!(inc_cls.equivalence_classes, fresh_cls.equivalence_classes);
        assert_eq!(inc_cls.unsatisfiable, fresh_cls.unsatisfiable);
        assert_eq!(inc.realize().unwrap().assertions, fresh.realize().unwrap().assertions);
    }
}
