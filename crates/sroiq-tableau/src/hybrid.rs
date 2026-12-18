//! Automatic Hybrid Escalation (`RL/Datalog ↔ Full SROIQ(D)`).
//!
//! When an OWL 2 DL ontology mixes large ABox graphs with non-RL DL axioms
//! (such as right-hand-side existentials `A ⊑ ∃R.B`, disjunctions `A ⊑ B ⊔ C`,
//! qualified cardinality restrictions `≥n R.C` / `≤n R.C` for `n ≥ 2`,
//! `ObjectHasSelf`, `ReflexiveObjectProperty`, or complex datatype facets),
//! [`HybridReasoner`] automatically partitions the ontology and combines:
//!
//! 1. **Tier 0 Phase 2 Columnar/CSR RL+FBF (`O_rl`)**: Materializes all
//!    OWL 2 RL axioms into [`RlProgram`] (`~8.2 B/fact` packed `u32` CSR with
//!    microsecond FBF incremental updates).
//! 2. **Soundness-Guaranteed $\bot$-Locality Coupling Analysis**:
//!    Partitions named individuals into connected ABox components and extracts
//!    each distinct component signature's syntactic $\bot$-locality module
//!    (Cuenca Grau et al. 2008, via [`crate::locality::extract_module`]).
//!    - Any component whose $\bot$-locality module does **not** intersect the
//!      non-RL residue `O_dl` (and touches no non-RL ABox assertions or
//!      nominals) is provably **RL-pure**: by the $\bot$-locality conservativity
//!      theorem and disjoint-union model existence, its consistency and all
//!      entailed class memberships are 100% determined by `RlProgram`!
//!    - Only **coupled components** whose signatures actually interact with
//!      `O_dl` are escalated to `sroiq`'s full $\mathcal{SROIQ}(\mathcal{D})$
//!      hypertableau + finite-model refuter ([`ReasonerSession`]).
//! 3. **Incremental Hybrid Updates ([`HybridReasoner::apply_abox_delta`])**:
//!    - Edits touching strictly RL-pure components execute in microseconds
//!      inside Phase 2's FBF engine without touching the hypertableau.
//!    - Edits touching coupled components (or newly activating a DL residue
//!      axiom) automatically re-synchronize only the compact escalated module.
//!
//! Preserves **100% OWL 2 DL ($\mathcal{SROIQ}(\mathcal{D})$) soundness and
//! completeness** across consistency, classification, realization, and
//! instance queries.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, FxMap, FxSet, IndividualName, Ontology, Role, RoleName,
};

use crate::locality::{Signature, extract_module, is_axiom_locally_bot};
use crate::precondition::AboxDelta;
use crate::reasoner::{Consistency, ReasonerError};
use crate::rl::{RlProgram, is_rl_axiom_supported, is_rl_delta_axiom};
use crate::services::{ClassHierarchy, OntologyDelta, Realization, ReasonerSession};

#[path = "hybrid_snapshot.rs"]
mod snapshot;

/// Diagnostic breakdown of the automatic RL ↔ Full $\mathcal{SROIQ}(\mathcal{D})$
/// partition computed by [`HybridReasoner`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HybridStats {
    pub total_axioms: usize,
    pub rl_axioms: usize,
    pub dl_residue_axioms: usize,
    pub total_individuals: usize,
    pub rl_pure_individuals: usize,
    pub escalated_individuals: usize,
    pub total_components: usize,
    pub rl_pure_components: usize,
    pub escalated_components: usize,
    /// `true` iff a global non-$\bot$-local DL axiom (e.g. `⊤ ⊑ ∃R.C`,
    /// `ReflexiveObjectProperty`, `owl:topObjectProperty`, or empty `HasKey`)
    /// required escalating all ABox individuals.
    pub global_escalation: bool,
}

/// Outcome of an incremental [`HybridReasoner::apply_abox_delta`] update.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HybridDeltaOutcome {
    /// `true` iff the edit stayed strictly within RL-pure components and paid
    /// zero hypertableau cost.
    pub pure_rl_fast_path: bool,
    /// `true` iff the escalated full-$\mathcal{SROIQ}(\mathcal{D})$ session was
    /// updated or rebuilt.
    pub escalated_session_updated: bool,
    /// `true` iff the escalated full-$\mathcal{SROIQ}(\mathcal{D})$ session had
    /// to be built from scratch (e.g. first-ever non-RL ABox axiom added to a
    /// previously pure-RL ontology) rather than updated incrementally via
    /// [`ReasonerSession::apply_abox_delta`].
    pub escalated_session_rebuilt: bool,
    pub consistency: Option<Consistency>,
}

/// Automatic hybrid OWL 2 RL/FBF ↔ Full $\mathcal{SROIQ}(\mathcal{D})$ reasoner.
#[derive(Debug)]
pub struct HybridReasoner {
    /// TBox + RBox ontology (all non-ABox axioms, both RL and DL residue),
    /// carrying the authoritative vocabulary [`sroiq_syntax::Interner`].
    tbox_rbox: Ontology,
    /// `AxiomId`s inside `tbox_rbox` that belong to the non-RL DL residue `O_dl`.
    dl_residue_tbox_ids: FxSet<AxiomId>,
    /// Nominals mentioned anywhere in `tbox_rbox` (always coupled).
    tbox_nominals: FxSet<IndividualName>,
    /// Non-RL ABox assertions as exact multiset (`Axiom -> count`).
    dl_abox_counts: FxMap<Axiom, usize>,
    /// Non-RL ABox assertions indexed by endpoint individual for O(1) local BFS.
    dl_abox_by_ind: FxMap<IndividualName, Vec<Axiom>>,
    /// Individuals mentioned directly in `dl_abox_counts` or `tbox_nominals`.
    dl_direct_individuals: FxSet<IndividualName>,
    /// RL ABox assertions as exact multiset (`Axiom -> count`).
    rl_abox_counts: FxMap<Axiom, usize>,
    /// RL ABox assertions indexed by endpoint individual for O(1) local extraction.
    rl_abox_by_ind: FxMap<IndividualName, Vec<Axiom>>,
    /// Materialized Phase 2 columnar/CSR RL+FBF engine over `O_rl`.
    rl_program: RlProgram,
    /// Cached locality decision per distinct component signature `(concepts, roles)`.
    sig_coupled_cache: FxMap<(BTreeSet<ConceptName>, BTreeSet<RoleName>), bool>,
    /// Individuals currently escalated to the full $\mathcal{SROIQ}(\mathcal{D})$ session.
    escalated_individuals: FxSet<IndividualName>,
    /// Exact multiset of ABox axioms currently materialized inside `escalated_session`.
    escalated_session_abox: FxMap<Axiom, usize>,
    /// Compact full-$\mathcal{SROIQ}(\mathcal{D})$ session over `tbox_rbox ∪ ABox(escalated)`.
    escalated_session: Option<ReasonerSession>,
    /// `true` iff global escalation is forced (non-$\bot$-local DL TBox/RBox axiom).
    global_escalation: bool,
    stats: HybridStats,
}

impl HybridReasoner {
    /// Analyze `ontology`, partition it into `O_rl ⊎ O_dl`, materialize `O_rl`
    /// in the Phase 2 columnar FBF store, and escalate ONLY the $\bot$-locality
    /// coupled components to full $\mathcal{SROIQ}(\mathcal{D})$.
    pub fn from_ontology(ontology: Ontology) -> Result<Self, ReasonerError> {
        let interner = ontology.interner().clone();
        let mut rl_ont = Ontology::with_interner(interner.clone());
        let mut tbox_rbox = Ontology::with_interner(interner);
        let mut dl_residue_tbox_ids: FxSet<AxiomId> = FxSet::default();
        let mut dl_abox_counts: FxMap<Axiom, usize> = FxMap::default();
        let mut dl_abox_by_ind: FxMap<IndividualName, Vec<Axiom>> = FxMap::default();
        let mut rl_abox_counts: FxMap<Axiom, usize> = FxMap::default();
        let mut rl_abox_by_ind: FxMap<IndividualName, Vec<Axiom>> = FxMap::default();
        let mut tbox_nominals: FxSet<IndividualName> = FxSet::default();

        let mut total_axioms = 0usize;
        let mut rl_axioms = 0usize;
        let mut dl_residue_axioms = 0usize;
        let mut global_escalation = crate::builtins::present(&ontology);

        for (_, ax) in ontology.axioms() {
            total_axioms += 1;
            if ax.is_abox() {
                if is_rl_delta_axiom(ax) {
                    rl_axioms += 1;
                    rl_ont.add_axiom(ax.clone());
                    *rl_abox_counts.entry(ax.clone()).or_default() += 1;
                    index_abox_axiom_by_ind(ax, &mut rl_abox_by_ind);
                } else {
                    dl_residue_axioms += 1;
                    *dl_abox_counts.entry(ax.clone()).or_default() += 1;
                    index_abox_axiom_by_ind(ax, &mut dl_abox_by_ind);
                }
            } else {
                let tid = tbox_rbox.add_axiom(ax.clone());
                collect_axiom_nominals(ax, &mut tbox_nominals);
                if is_rl_axiom_supported(ax) {
                    rl_axioms += 1;
                    rl_ont.add_axiom(ax.clone());
                    // Empty HasKey (`HasKey(C, [], [])`) globally merges all C-instances.
                    if let Axiom::HasKey(_, roles, dprops) = ax
                        && roles.is_empty()
                        && dprops.is_empty()
                    {
                        global_escalation = true;
                    }
                } else {
                    dl_residue_axioms += 1;
                    dl_residue_tbox_ids.insert(tid);
                    // Any DL residue axiom that is NOT ⊥-local w.r.t. ∅ (such as
                    // `⊤ ⊑ ∃R.C`, `¬A ⊑ B`, `ReflexiveObjectProperty`) constrains
                    // the entire domain universally.
                    if !is_axiom_locally_bot(ax, &Signature::new()) {
                        global_escalation = true;
                    }
                    if let Axiom::HasKey(_, roles, dprops) = ax
                        && roles.is_empty()
                        && dprops.is_empty()
                    {
                        global_escalation = true;
                    }
                }
            }
        }

        // 1. Materialize O_rl in Phase 2's compact columnar/CSR `RlProgram`.
        let mut rl_program = RlProgram::from_ontology(&rl_ont)?;
        rl_program.saturate();

        // Collect directly coupled individuals (mentioned in dl_abox_counts or tbox_nominals).
        let mut dl_direct_individuals: FxSet<IndividualName> = tbox_nominals.clone();
        for ax in dl_abox_counts.keys() {
            collect_abox_individuals(ax, &mut dl_direct_individuals);
        }

        let mut hybrid = Self {
            tbox_rbox,
            dl_residue_tbox_ids,
            tbox_nominals,
            dl_abox_counts,
            dl_abox_by_ind,
            dl_direct_individuals,
            rl_abox_counts,
            rl_abox_by_ind,
            rl_program,
            sig_coupled_cache: FxMap::default(),
            escalated_individuals: FxSet::default(),
            escalated_session_abox: FxMap::default(),
            escalated_session: None,
            global_escalation,
            stats: HybridStats {
                total_axioms,
                rl_axioms,
                dl_residue_axioms,
                global_escalation,
                ..HybridStats::default()
            },
        };

        hybrid.rebuild_escalation()?;
        Ok(hybrid)
    }

    /// Read-only access to the authoritative vocabulary [`sroiq_syntax::Interner`].
    #[inline]
    #[must_use]
    pub fn interner(&self) -> &sroiq_syntax::Interner {
        self.tbox_rbox.interner()
    }

    /// Diagnostic statistics for the RL vs. Full-$\mathcal{SROIQ}(\mathcal{D})$ partition.
    #[inline]
    #[must_use]
    pub fn stats(&self) -> &HybridStats {
        &self.stats
    }

    /// Read-only access to the Phase 2 columnar/CSR [`RlProgram`] backing `O_rl`.
    #[inline]
    #[must_use]
    pub fn rl_program(&self) -> &RlProgram {
        &self.rl_program
    }

    /// `true` iff `ind` is provably RL-pure (decoupled from all non-RL axioms).
    #[inline]
    #[must_use]
    pub fn is_rl_pure_individual(&self, ind: IndividualName) -> bool {
        !self.escalated_individuals.contains(&ind)
    }

    /// Check full OWL 2 DL consistency of the mixed ontology.
    #[must_use]
    pub fn check_consistency(&self) -> Consistency {
        // Sound fast fail: O_rl ⊆ O, so RL inconsistency immediately implies O is inconsistent.
        if self.rl_program.is_inconsistent() {
            return Consistency::Inconsistent;
        }
        match &self.escalated_session {
            None => Consistency::Consistent,
            Some(sess) => sess.check_consistency(),
        }
    }

    /// Compute the exact full OWL 2 DL [`ClassHierarchy`] of the mixed ontology.
    pub fn classify(&self) -> Result<ClassHierarchy, ReasonerError> {
        let orig_concepts = self.tbox_rbox.interner().concept_count();
        if self.rl_program.is_inconsistent() {
            return Ok(self.rl_program.classify_now(orig_concepts));
        }
        match &self.escalated_session {
            None => Ok(self.rl_program.classify_now(orig_concepts)),
            Some(sess) => sess.classify(),
        }
    }

    /// Compute exact full OWL 2 DL [`Realization`] (most-specific named types
    /// for EVERY named individual):
    /// - Escalated individuals read directly from the full-DL `ReasonerSession`.
    /// - RL-pure individuals read directly from Phase 2's `CompactClassStore`,
    ///   projected cleanly onto most-specific types under the exact DL hierarchy!
    pub fn realize(&self) -> Result<Realization, ReasonerError> {
        if self.check_consistency() == Consistency::Inconsistent {
            return Ok(Realization::default());
        }
        let orig_concepts = self.tbox_rbox.interner().concept_count();
        let Some(sess) = &self.escalated_session else {
            let hier = self.rl_program.classify_now(orig_concepts);
            return Ok(self.rl_program.realize_now(&hier, orig_concepts));
        };

        // 1. Exact full-DL classification + realization of escalated individuals.
        let hier = sess.classify()?;
        let esc_real = sess.realize()?;
        let mut assertions: BTreeSet<(ConceptName, IndividualName)> = esc_real.assertions;

        // Build transitive subsumption closure `sub -> supers` from the exact
        // full-DL hierarchy so RL-pure individuals project to the EXACT same
        // most-specific types as monolithic realization!
        let supers_map = hierarchy_transitive_supers(&hier);
        let interner = self.tbox_rbox.interner();

        // 2. Realize all RL-pure named individuals directly from Phase 2's
        //    columnar `RlProgram` (zero tableau calls!).
        let ind_count = interner.individual_count();
        for raw in 0..ind_count {
            let ind = IndividualName::from_raw(raw as u32);
            if !interner.is_named_individual(ind) || self.escalated_individuals.contains(&ind) {
                continue;
            }
            let raw_types: Vec<ConceptName> = self
                .rl_program
                .saturated_classes_vec(ind)
                .into_iter()
                .filter(|&c| {
                    (c.as_u32() as usize) < orig_concepts
                        && interner.is_public_concept(c)
                        && !hier.unsatisfiable.contains(&c)
                })
                .collect();
            if raw_types.is_empty() {
                continue;
            }
            // Close under any equivalent/super classes in `hier` (for RL-pure
            // components, `M_K ⊆ O_rl` already derived all RL supers; closing
            // under `hier` ensures exact equivalence-class parity!).
            let mut closed: FxSet<ConceptName> = FxSet::default();
            for &c in &raw_types {
                closed.insert(c);
                if let Some(sups) = supers_map.get(&c) {
                    for &s in sups {
                        if (s.as_u32() as usize) < orig_concepts
                            && interner.is_public_concept(s)
                            && !hier.unsatisfiable.contains(&s)
                        {
                            closed.insert(s);
                        }
                    }
                }
            }
            for &c in &closed {
                let has_more_specific = closed.iter().any(|&d| {
                    if d == c {
                        return false;
                    }
                    let d_sub_c = supers_map.get(&d).is_some_and(|s| s.contains(&c));
                    let c_sub_d = supers_map.get(&c).is_some_and(|s| s.contains(&d));
                    d_sub_c && !c_sub_d
                });
                if !has_more_specific {
                    assertions.insert((c, ind));
                }
            }
        }

        Ok(Realization { assertions })
    }

    /// Exact full OWL 2 DL instance check `O ⊨ concept(ind)`.
    ///
    /// For RL-pure individuals and named concepts, answers in `O(1)` directly
    /// from Phase 2's packed `CompactClassStore`!
    pub fn is_instance_of(
        &self,
        ind: IndividualName,
        concept: &Concept,
    ) -> Result<bool, ReasonerError> {
        match self.check_consistency() {
            Consistency::Inconsistent => return Ok(true),
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Consistent => {}
        }
        if !self.escalated_individuals.contains(&ind) {
            match concept {
                Concept::Top => return Ok(true),
                Concept::Bottom => return Ok(false),
                Concept::Named(c) => {
                    return Ok(self.rl_program.has_class_membership(*c, ind));
                }
                _ => {
                    // Complex concept query on an RL-pure individual: build a
                    // fresh ontology over `ind`'s component (or full ontology if
                    // the query mentions nominals) so it always reflects post-delta
                    // ABox assertions.
                    let mut query_noms = FxSet::default();
                    collect_concept_nominals(concept, &mut query_noms);
                    let temp_ont = if query_noms.is_empty() {
                        let mut seeds = FxSet::default();
                        seeds.insert(ind);
                        let local = self.collect_local_components(&seeds);
                        self.build_ontology_for_individuals(&local.visited)
                    } else {
                        self.build_full_current_ontology()
                    };
                    let sess = ReasonerSession::from_ontology(temp_ont)?;
                    return sess.is_instance_of(ind, concept);
                }
            }
        }
        if let Some(sess) = &self.escalated_session {
            return sess.is_instance_of(ind, concept);
        }
        let sess = ReasonerSession::from_ontology(self.build_full_current_ontology())?;
        sess.is_instance_of(ind, concept)
    }

    /// Apply an incremental ABox delta (`adds`, `removes`).
    ///
    /// - Uses component-local BFS ($O(|\text{touched components}|)$ instead of
    ///   scanning the full graph) to determine coupling changes.
    /// - If every edited assertion is an RL assertion AND the connected
    ///   components touched by the delta remain strictly RL-pure, the edit runs
    ///   exclusively inside Phase 2's `RlProgram::apply_delta` with ZERO
    ///   hypertableau work (`pure_rl_fast_path == true`)!
    /// - Otherwise, computes the exact multiset diff against the escalated
    ///   session's ABox (including newly escalated / de-escalated component
    ///   axioms and non-RL DL ABox edits) and forwards it incrementally via
    ///   [`ReasonerSession::apply_abox_delta`] without rebuilding the escalated
    ///   session from scratch (`escalated_session_rebuilt == false`).
    pub fn apply_abox_delta(
        &mut self,
        adds: &[Axiom],
        removes: &[Axiom],
    ) -> Result<HybridDeltaOutcome, ReasonerError> {
        for ax in adds.iter().chain(removes.iter()) {
            if !ax.is_abox() {
                return Err(ReasonerError::TBoxChangeRequiresFullReclassify(format!(
                    "HybridReasoner::apply_abox_delta only accepts ABox assertions; got {}",
                    ax.kind()
                )));
            }
        }

        if adds.is_empty() && removes.is_empty() {
            return Ok(HybridDeltaOutcome {
                pure_rl_fast_path: !self.global_escalation,
                escalated_session_updated: false,
                escalated_session_rebuilt: false,
                consistency: Some(self.check_consistency()),
            });
        }

        let had_any_dl = !self.dl_residue_tbox_ids.is_empty() || !self.dl_abox_counts.is_empty();
        let all_rl_delta =
            adds.iter().all(is_rl_delta_axiom) && removes.iter().all(is_rl_delta_axiom);

        // Partition delta into RL vs non-RL ABox axioms and filter removes to
        // axioms actually present in our tracked multisets so counts stay exact.
        let mut rl_adds = Vec::new();
        let mut rl_removes = Vec::new();
        let mut dl_adds = Vec::new();
        let mut dl_removes = Vec::new();
        for ax in adds {
            if is_rl_delta_axiom(ax) {
                rl_adds.push(ax.clone());
            } else {
                dl_adds.push(ax.clone());
            }
        }
        // Track pending decrements per axiom so duplicate removes don't underflow.
        let mut pending_rl_rem: FxMap<&Axiom, usize> = FxMap::default();
        let mut pending_dl_rem: FxMap<&Axiom, usize> = FxMap::default();
        for ax in removes {
            if is_rl_delta_axiom(ax) {
                let avail = self.rl_abox_counts.get(ax).copied().unwrap_or(0);
                let used = pending_rl_rem.entry(ax).or_default();
                if *used < avail {
                    *used += 1;
                    rl_removes.push(ax.clone());
                }
            } else {
                let avail = self.dl_abox_counts.get(ax).copied().unwrap_or(0);
                let used = pending_dl_rem.entry(ax).or_default();
                if *used < avail {
                    *used += 1;
                    dl_removes.push(ax.clone());
                }
            }
        }

        // Fast global-escalation path: all individuals are already escalated, so
        // apply RL portion via FBF and forward the exact delta incrementally to
        // `escalated_session` without any graph scan or session rebuild!
        if self.global_escalation {
            self.apply_tracked_abox_mutations(&rl_adds, &rl_removes, &dl_adds, &dl_removes);
            if !rl_adds.is_empty() || !rl_removes.is_empty() {
                let _ = self.rl_program.apply_delta(&rl_adds, &rl_removes);
            }
            let mut affected_axioms: FxSet<Axiom> = FxSet::default();
            for ax in rl_adds
                .iter()
                .chain(rl_removes.iter())
                .chain(dl_adds.iter())
                .chain(dl_removes.iter())
            {
                affected_axioms.insert(ax.clone());
            }
            let (updated, rebuilt) = self.sync_escalated_session_incremental(&affected_axioms)?;
            let consistency = Some(self.check_consistency());
            return Ok(HybridDeltaOutcome {
                pure_rl_fast_path: false,
                escalated_session_updated: updated,
                escalated_session_rebuilt: rebuilt,
                consistency,
            });
        }

        // Collect pre-edit local components around all edited endpoints before
        // mutating `rl_program` or ABox indexes (so edge deletions and
        // `owl:sameAs` splits keep BOTH post-split halves seeded!).
        let mut pre_seeds: FxSet<IndividualName> = FxSet::default();
        for ax in rl_adds
            .iter()
            .chain(rl_removes.iter())
            .chain(dl_adds.iter())
            .chain(dl_removes.iter())
        {
            collect_abox_individuals(ax, &mut pre_seeds);
        }
        let pre_local = if had_any_dl {
            Some(self.collect_local_components(&pre_seeds))
        } else {
            None
        };

        // Mutate tracked ABox multisets, indexes, `dl_direct_individuals`, and RL engine.
        self.apply_tracked_abox_mutations(&rl_adds, &rl_removes, &dl_adds, &dl_removes);
        let rl_out = if !rl_adds.is_empty() || !rl_removes.is_empty() {
            Some(self.rl_program.apply_delta(&rl_adds, &rl_removes))
        } else {
            None
        };

        let has_any_dl = !self.dl_residue_tbox_ids.is_empty() || !self.dl_abox_counts.is_empty();

        // Pure-RL ontology with zero DL axioms before AND after: zero tableau work!
        if !had_any_dl && !has_any_dl {
            let consistency = Some(self.check_consistency());
            return Ok(HybridDeltaOutcome {
                pure_rl_fast_path: true,
                escalated_session_updated: false,
                escalated_session_rebuilt: false,
                consistency,
            });
        }

        // Transition between 0 DL axioms anywhere and >0 DL axioms (at most once
        // when the very first DL ABox axiom is added or the very last is removed).
        if had_any_dl != has_any_dl {
            self.rebuild_escalation()?;
            let consistency = Some(self.check_consistency());
            return Ok(HybridDeltaOutcome {
                pure_rl_fast_path: false,
                escalated_session_updated: true,
                escalated_session_rebuilt: has_any_dl,
                consistency,
            });
        }

        // Both before and after have DL axioms (`had_any_dl && has_any_dl`).
        let pre_local = pre_local.expect("pre_local computed when had_any_dl");
        let mut post_seeds = pre_local.visited.clone();
        let mut rl_escaped_pre = false;
        if let Some(out) = &rl_out {
            for &(_, ind) in out
                .net_added_class
                .iter()
                .chain(out.net_removed_class.iter())
            {
                if !pre_local.visited.contains(&ind) {
                    rl_escaped_pre = true;
                }
                post_seeds.insert(ind);
            }
            for &(_, a, b) in out
                .net_added_role
                .iter()
                .chain(out.net_removed_role.iter())
            {
                if !pre_local.visited.contains(&a) || !pre_local.visited.contains(&b) {
                    rl_escaped_pre = true;
                }
                post_seeds.insert(a);
                post_seeds.insert(b);
            }
        }

        let mut newly_escalated: Vec<IndividualName> = Vec::new();
        let mut newly_deescalated: Vec<IndividualName> = Vec::new();
        let mut any_touched_still_escalated = false;

        if rl_escaped_pre {
            // An equality rule (`HasKey`, `Functional`, `InverseFunctional`)
            // merged a previously disjoint component outside `pre_local`:
            // recompute exact global coupling partition, then still update
            // `escalated_session` incrementally via `apply_abox_delta`!
            let old_esc = self.escalated_individuals.clone();
            self.recompute_coupled_individuals();
            for &ind in &self.escalated_individuals {
                if !old_esc.contains(&ind) {
                    newly_escalated.push(ind);
                }
            }
            for &ind in &old_esc {
                if !self.escalated_individuals.contains(&ind) {
                    newly_deescalated.push(ind);
                }
            }
            any_touched_still_escalated = post_seeds
                .iter()
                .any(|ind| self.escalated_individuals.contains(ind));
        } else {
            // Component-local coupling update: O(|touched components|)!
            let pre_comp_count = pre_local.components.len();
            let pre_esc_comps = pre_local
                .components
                .iter()
                .filter(|c| {
                    c.members
                        .iter()
                        .any(|ind| self.escalated_individuals.contains(ind))
                })
                .count();
            let pre_rl_pure_comps = pre_comp_count - pre_esc_comps;

            let post_local = self.collect_local_components(&post_seeds);
            let post_comp_count = post_local.components.len();
            let mut post_esc_comps = 0usize;

            for comp in &post_local.components {
                let coupled = comp.has_direct_dl
                    || self.is_signature_dl_coupled(&comp.sig_c, &comp.sig_r);
                if coupled {
                    post_esc_comps += 1;
                    for &ind in &comp.members {
                        if self.escalated_individuals.insert(ind) {
                            newly_escalated.push(ind);
                        } else {
                            any_touched_still_escalated = true;
                        }
                    }
                } else {
                    for &ind in &comp.members {
                        if self.escalated_individuals.swap_remove(&ind) {
                            newly_deescalated.push(ind);
                        }
                    }
                }
            }
            let post_rl_pure_comps = post_comp_count - post_esc_comps;

            self.stats.total_components = self
                .stats
                .total_components
                .saturating_add(post_comp_count)
                .saturating_sub(pre_comp_count);
            self.stats.escalated_components = self
                .stats
                .escalated_components
                .saturating_add(post_esc_comps)
                .saturating_sub(pre_esc_comps);
            self.stats.rl_pure_components = self
                .stats
                .rl_pure_components
                .saturating_add(post_rl_pure_comps)
                .saturating_sub(pre_rl_pure_comps);
            self.stats.escalated_individuals = self.escalated_individuals.len();
            self.stats.rl_pure_individuals = self
                .stats
                .total_individuals
                .saturating_sub(self.stats.escalated_individuals);
        }

        if all_rl_delta
            && newly_escalated.is_empty()
            && newly_deescalated.is_empty()
            && !any_touched_still_escalated
        {
            // 100% RL-pure edit! Zero hypertableau work!
            let consistency = Some(self.check_consistency());
            return Ok(HybridDeltaOutcome {
                pure_rl_fast_path: true,
                escalated_session_updated: false,
                escalated_session_rebuilt: false,
                consistency,
            });
        }

        // Collect all candidate ABox axioms whose membership or multiplicity in
        // `escalated_session` may have changed, then apply incrementally via
        // `ReasonerSession::apply_abox_delta`!
        let mut affected_axioms: FxSet<Axiom> = FxSet::default();
        for ax in rl_adds
            .iter()
            .chain(rl_removes.iter())
            .chain(dl_adds.iter())
            .chain(dl_removes.iter())
        {
            affected_axioms.insert(ax.clone());
        }
        for &ind in newly_escalated.iter().chain(newly_deescalated.iter()) {
            if let Some(axs) = self.rl_abox_by_ind.get(&ind) {
                for ax in axs {
                    affected_axioms.insert(ax.clone());
                }
            }
            if let Some(axs) = self.dl_abox_by_ind.get(&ind) {
                for ax in axs {
                    affected_axioms.insert(ax.clone());
                }
            }
        }

        let (updated, rebuilt) = self.sync_escalated_session_incremental(&affected_axioms)?;
        let consistency = Some(self.check_consistency());
        Ok(HybridDeltaOutcome {
            pure_rl_fast_path: false,
            escalated_session_updated: updated,
            escalated_session_rebuilt: rebuilt,
            consistency,
        })
    }

    /// Incrementally apply non-ABox TBox/RBox additions and removals to this
    /// [`HybridReasoner`] without re-ingesting or re-saturating unaffected ABox
    /// facts.
    ///
    /// - RL-supported TBox/RBox edits are applied directly to `self.rl_program`
    ///   via [`RlProgram::apply_tbox_delta`] (monotonic incremental saturation
    ///   for additions, Rule-DRed for removals).
    /// - When `self.escalated_session` exists, it is updated incrementally via
    ///   [`ReasonerSession::apply_ontology_delta`] (preserving unaffected
    ///   ⊥-locality caches) plus incremental ABox synchronization for any
    ///   components whose coupling status changed.
    pub fn apply_tbox_delta(
        &mut self,
        adds: &[Axiom],
        removes: &[Axiom],
    ) -> Result<HybridDeltaOutcome, ReasonerError> {
        for ax in adds.iter().chain(removes.iter()) {
            if ax.is_abox() {
                return Err(ReasonerError::InvalidArgument(
                    "HybridReasoner::apply_tbox_delta accepts only non-ABox TBox/RBox axioms; use apply_abox_delta or apply_ontology_delta".to_owned(),
                ));
            }
        }
        if adds.is_empty() && removes.is_empty() {
            let consistency = Some(self.check_consistency());
            return Ok(HybridDeltaOutcome {
                pure_rl_fast_path: true,
                escalated_session_updated: false,
                escalated_session_rebuilt: false,
                consistency,
            });
        }

        // 1. Apply multiset removals and additions to `tbox_rbox`, tracking the
        //    exact RL-supported TBox delta and rebuilding DL residue metadata.
        let mut next_tbox = Ontology::with_interner(self.tbox_rbox.interner().clone());
        let mut removed_flags = vec![false; removes.len()];
        let mut actual_removes: Vec<Axiom> = Vec::new();
        for (_, ax) in self.tbox_rbox.axioms() {
            if let Some(pos) = removes
                .iter()
                .enumerate()
                .position(|(i, target)| !removed_flags[i] && target == ax)
            {
                removed_flags[pos] = true;
                actual_removes.push(ax.clone());
                continue;
            }
            next_tbox.add_axiom(ax.clone());
        }
        for ax in adds {
            next_tbox.add_axiom(ax.clone());
        }

        let mut rl_tbox_adds = Vec::new();
        let mut rl_tbox_removes = Vec::new();
        for ax in adds {
            if is_rl_axiom_supported(ax) {
                rl_tbox_adds.push(ax.clone());
            }
        }
        for ax in &actual_removes {
            if is_rl_axiom_supported(ax) {
                rl_tbox_removes.push(ax.clone());
            }
        }

        // Recompute `dl_residue_tbox_ids`, `tbox_nominals`, `global_escalation`, and stats.
        let mut dl_residue_tbox_ids: FxSet<AxiomId> = FxSet::default();
        let mut tbox_nominals: FxSet<IndividualName> = FxSet::default();
        let mut global_escalation = crate::builtins::present(&next_tbox);
        let mut tbox_rl_count = 0usize;
        let mut tbox_dl_count = 0usize;

        for (tid, ax) in next_tbox.axioms() {
            collect_axiom_nominals(ax, &mut tbox_nominals);
            if is_rl_axiom_supported(ax) {
                tbox_rl_count += 1;
                if let Axiom::HasKey(_, roles, dprops) = ax
                    && roles.is_empty()
                    && dprops.is_empty()
                {
                    global_escalation = true;
                }
            } else {
                tbox_dl_count += 1;
                dl_residue_tbox_ids.insert(tid);
                if !is_axiom_locally_bot(ax, &Signature::new()) {
                    global_escalation = true;
                }
                if let Axiom::HasKey(_, roles, dprops) = ax
                    && roles.is_empty()
                    && dprops.is_empty()
                {
                    global_escalation = true;
                }
            }
        }
        let abox_rl_count: usize = self.rl_abox_counts.values().copied().sum();
        let abox_dl_count: usize = self.dl_abox_counts.values().copied().sum();

        // 2. Apply RL TBox delta incrementally to `self.rl_program` BEFORE
        //    mutating `self`'s metadata so invalid arguments leave `self` untouched.
        if !rl_tbox_adds.is_empty() || !rl_tbox_removes.is_empty() {
            self.rl_program.sync_vocabulary(next_tbox.interner());
            self.rl_program
                .apply_tbox_delta(&rl_tbox_adds, &rl_tbox_removes)?;
        }

        // 3. Commit updated TBox metadata & recompute coupled components.
        let old_escalated = self.escalated_individuals.clone();
        self.tbox_rbox = next_tbox;
        self.dl_residue_tbox_ids = dl_residue_tbox_ids;
        self.tbox_nominals = tbox_nominals;
        self.global_escalation = global_escalation;
        self.sig_coupled_cache.clear();

        self.dl_direct_individuals = self.tbox_nominals.clone();
        for ax in self.dl_abox_counts.keys() {
            collect_abox_individuals(ax, &mut self.dl_direct_individuals);
        }

        self.stats.rl_axioms = tbox_rl_count + abox_rl_count;
        self.stats.dl_residue_axioms = tbox_dl_count + abox_dl_count;
        self.stats.total_axioms = self.stats.rl_axioms + self.stats.dl_residue_axioms;
        self.stats.global_escalation = global_escalation;

        self.recompute_coupled_individuals();

        // 4. Synchronize `escalated_session` incrementally.
        if self.dl_residue_tbox_ids.is_empty() && self.dl_abox_counts.is_empty() {
            let had = self.escalated_session.is_some();
            self.escalated_session = None;
            self.escalated_session_abox.clear();
            let consistency = Some(self.check_consistency());
            return Ok(HybridDeltaOutcome {
                pure_rl_fast_path: true,
                escalated_session_updated: had,
                escalated_session_rebuilt: false,
                consistency,
            });
        }

        if let Some(sess) = &mut self.escalated_session {
            // Update TBox/RBox on the existing session via ⊥-locality-preserving
            // `ReasonerSession::apply_ontology_delta`.
            let tbox_delta = OntologyDelta {
                adds: adds.to_vec(),
                removes: actual_removes,
            };
            let _ = sess.apply_ontology_delta(&tbox_delta)?;

            // Forward ABox membership changes for any individuals whose escalation
            // status flipped (`old_escalated △ self.escalated_individuals`).
            let mut affected_abox: FxSet<Axiom> = FxSet::default();
            for &ind in old_escalated.symmetric_difference(&self.escalated_individuals) {
                if let Some(axs) = self.rl_abox_by_ind.get(&ind) {
                    for ax in axs {
                        affected_abox.insert(ax.clone());
                    }
                }
            }
            if !affected_abox.is_empty() {
                let _ = self.sync_escalated_session_incremental(&affected_abox)?;
            }
            let consistency = Some(self.check_consistency());
            Ok(HybridDeltaOutcome {
                pure_rl_fast_path: false,
                escalated_session_updated: true,
                escalated_session_rebuilt: false,
                consistency,
            })
        } else {
            // First-ever DL TBox axiom added to a previously pure-RL HybridReasoner.
            self.rebuild_escalated_session_only()?;
            let consistency = Some(self.check_consistency());
            Ok(HybridDeltaOutcome {
                pure_rl_fast_path: false,
                escalated_session_updated: true,
                escalated_session_rebuilt: true,
                consistency,
            })
        }
    }

    /// Incrementally apply a mixed TBox, RBox, and/or ABox [`OntologyDelta`]
    /// to this [`HybridReasoner`].
    pub fn apply_ontology_delta(
        &mut self,
        delta: &OntologyDelta,
    ) -> Result<HybridDeltaOutcome, ReasonerError> {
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

        let mut pure_rl = true;
        let mut updated = false;
        let mut rebuilt = false;

        if !tbox_adds.is_empty() || !tbox_removes.is_empty() {
            let out = self.apply_tbox_delta(&tbox_adds, &tbox_removes)?;
            pure_rl &= out.pure_rl_fast_path;
            updated |= out.escalated_session_updated;
            rebuilt |= out.escalated_session_rebuilt;
        }
        if !abox_adds.is_empty() || !abox_removes.is_empty() {
            let out = self.apply_abox_delta(&abox_adds, &abox_removes)?;
            pure_rl &= out.pure_rl_fast_path;
            updated |= out.escalated_session_updated;
            rebuilt |= out.escalated_session_rebuilt;
        }

        let consistency = Some(self.check_consistency());
        Ok(HybridDeltaOutcome {
            pure_rl_fast_path: pure_rl,
            escalated_session_updated: updated,
            escalated_session_rebuilt: rebuilt,
            consistency,
        })
    }

    fn apply_tracked_abox_mutations(
        &mut self,
        rl_adds: &[Axiom],
        rl_removes: &[Axiom],
        dl_adds: &[Axiom],
        dl_removes: &[Axiom],
    ) {
        for ax in rl_adds {
            *self.rl_abox_counts.entry(ax.clone()).or_default() += 1;
            index_abox_axiom_by_ind(ax, &mut self.rl_abox_by_ind);
            self.stats.total_axioms += 1;
            self.stats.rl_axioms += 1;
        }
        for ax in rl_removes {
            if let Some(cnt) = self.rl_abox_counts.get_mut(ax) {
                *cnt -= 1;
                if *cnt == 0 {
                    self.rl_abox_counts.swap_remove(ax);
                }
                remove_abox_axiom_by_ind(ax, &mut self.rl_abox_by_ind);
                self.stats.total_axioms = self.stats.total_axioms.saturating_sub(1);
                self.stats.rl_axioms = self.stats.rl_axioms.saturating_sub(1);
            }
        }
        for ax in dl_adds {
            *self.dl_abox_counts.entry(ax.clone()).or_default() += 1;
            index_abox_axiom_by_ind(ax, &mut self.dl_abox_by_ind);
            collect_abox_individuals(ax, &mut self.dl_direct_individuals);
            self.stats.total_axioms += 1;
            self.stats.dl_residue_axioms += 1;
        }
        for ax in dl_removes {
            if let Some(cnt) = self.dl_abox_counts.get_mut(ax) {
                *cnt -= 1;
                if *cnt == 0 {
                    self.dl_abox_counts.swap_remove(ax);
                }
                remove_abox_axiom_by_ind(ax, &mut self.dl_abox_by_ind);
                self.stats.total_axioms = self.stats.total_axioms.saturating_sub(1);
                self.stats.dl_residue_axioms = self.stats.dl_residue_axioms.saturating_sub(1);
                let mut inds = FxSet::default();
                collect_abox_individuals(ax, &mut inds);
                for ind in inds {
                    if !self.tbox_nominals.contains(&ind)
                        && self.dl_abox_by_ind.get(&ind).is_none_or(Vec::is_empty)
                    {
                        self.dl_direct_individuals.swap_remove(&ind);
                    }
                }
            }
        }
    }

    /// Synchronize `self.escalated_session` incrementally for `affected_axioms`
    /// using [`ReasonerSession::apply_abox_delta`], returning
    /// `(session_updated, session_rebuilt)`.
    fn sync_escalated_session_incremental(
        &mut self,
        affected_axioms: &FxSet<Axiom>,
    ) -> Result<(bool, bool), ReasonerError> {
        if self.dl_residue_tbox_ids.is_empty() && self.dl_abox_counts.is_empty() {
            let had = self.escalated_session.is_some();
            self.escalated_session = None;
            self.escalated_session_abox.clear();
            return Ok((had, false));
        }

        let Some(sess) = &mut self.escalated_session else {
            self.rebuild_escalated_session_only()?;
            return Ok((true, true));
        };

        let mut session_adds = Vec::new();
        let mut session_removes = Vec::new();
        let mut pending_updates: Vec<(Axiom, usize)> = Vec::new();

        for ax in affected_axioms {
            let old_cnt = self.escalated_session_abox.get(ax).copied().unwrap_or(0);
            let new_cnt = if is_rl_delta_axiom(ax) {
                let mut inds = FxSet::default();
                collect_abox_individuals(ax, &mut inds);
                if inds.iter().any(|i| self.escalated_individuals.contains(i)) {
                    self.rl_abox_counts.get(ax).copied().unwrap_or(0)
                } else {
                    0
                }
            } else {
                self.dl_abox_counts.get(ax).copied().unwrap_or(0)
            };

            if new_cnt > old_cnt {
                for _ in 0..(new_cnt - old_cnt) {
                    session_adds.push(ax.clone());
                }
                pending_updates.push((ax.clone(), new_cnt));
            } else if old_cnt > new_cnt {
                for _ in 0..(old_cnt - new_cnt) {
                    session_removes.push(ax.clone());
                }
                pending_updates.push((ax.clone(), new_cnt));
            }
        }

        if session_adds.is_empty() && session_removes.is_empty() {
            return Ok((false, false));
        }

        let _ = sess.apply_abox_delta(&AboxDelta {
            adds: session_adds,
            removes: session_removes,
        })?;
        for (ax, new_cnt) in pending_updates {
            if new_cnt == 0 {
                self.escalated_session_abox.swap_remove(&ax);
            } else {
                self.escalated_session_abox.insert(ax, new_cnt);
            }
        }
        Ok((true, false))
    }

    fn build_ontology_for_individuals(&self, inds: &FxSet<IndividualName>) -> Ontology {
        let mut ont = self.tbox_rbox.clone();
        let mut seen: FxSet<Axiom> = FxSet::default();
        let mut sorted: Vec<IndividualName> = inds.iter().copied().collect();
        sorted.sort_unstable();
        for ind in sorted {
            if let Some(axs) = self.rl_abox_by_ind.get(&ind) {
                for ax in axs {
                    if seen.insert(ax.clone()) {
                        let cnt = self.rl_abox_counts.get(ax).copied().unwrap_or(1);
                        for _ in 0..cnt {
                            ont.add_axiom(ax.clone());
                        }
                    }
                }
            }
            if let Some(axs) = self.dl_abox_by_ind.get(&ind) {
                for ax in axs {
                    if seen.insert(ax.clone()) {
                        let cnt = self.dl_abox_counts.get(ax).copied().unwrap_or(1);
                        for _ in 0..cnt {
                            ont.add_axiom(ax.clone());
                        }
                    }
                }
            }
        }
        ont
    }

    fn build_full_current_ontology(&self) -> Ontology {
        let mut ont = self.tbox_rbox.clone();
        for (ax, &cnt) in &self.rl_abox_counts {
            for _ in 0..cnt {
                ont.add_axiom(ax.clone());
            }
        }
        for (ax, &cnt) in &self.dl_abox_counts {
            for _ in 0..cnt {
                ont.add_axiom(ax.clone());
            }
        }
        ont
    }

    /// Component-local undirected BFS over ONLY the connected components
    /// reachable from `seeds`, collecting exact member lists and materialized
    /// `(sig_c, sig_r)` signatures in $O(|\text{touched components}|)$ time.
    fn collect_local_components(&self, seeds: &FxSet<IndividualName>) -> LocalComponents {
        let orig_concepts = self.tbox_rbox.interner().concept_count();
        let orig_roles = self.tbox_rbox.interner().role_count();
        let mut visited: FxSet<IndividualName> = FxSet::default();
        let mut components: Vec<LocalComponent> = Vec::new();
        let mut sorted_seeds: Vec<IndividualName> = seeds.iter().copied().collect();
        sorted_seeds.sort_unstable();

        let mut queue: VecDeque<IndividualName> = VecDeque::new();
        for start in sorted_seeds {
            if !visited.insert(start) {
                continue;
            }
            let mut members = Vec::new();
            let mut has_direct_dl = false;
            let mut sig_c = BTreeSet::new();
            let mut sig_r = BTreeSet::new();
            let mut visited_reps: FxSet<IndividualName> = FxSet::default();
            queue.push_back(start);

            while let Some(u) = queue.pop_front() {
                members.push(u);
                if self.dl_direct_individuals.contains(&u) {
                    has_direct_dl = true;
                }
                for c in self.rl_program.saturated_classes_vec(u) {
                    if (c.as_u32() as usize) < orig_concepts {
                        sig_c.insert(c);
                    }
                }

                // 1. `owl:sameAs` equivalence siblings
                let rep = self.rl_program.canonical_individual(u);
                if visited.insert(rep) {
                    queue.push_back(rep);
                }
                if let Some(eq_members) = self.rl_program.equiv_members_slice(u) {
                    for &m in eq_members {
                        if visited.insert(m) {
                            queue.push_back(m);
                        }
                    }
                }

                // 2. Materialized RL role edges (once per canonical rep)
                if visited_reps.insert(rep) {
                    self.rl_program
                        .role_store()
                        .for_each_live_incident_to(rep, |rn, a, b| {
                            if (rn.as_u32() as usize) < orig_roles
                                && self.tbox_rbox.interner().is_public_role(rn)
                            {
                                sig_r.insert(rn);
                            }
                            if visited.insert(a) {
                                queue.push_back(a);
                            }
                            if visited.insert(b) {
                                queue.push_back(b);
                            }
                        });
                }

                // 3. Explicit RL ABox edges (`ObjectPropertyAssertion`, `SameIndividual`, `DifferentIndividuals`)
                if let Some(axs) = self.rl_abox_by_ind.get(&u) {
                    for ax in axs {
                        push_connected_abox_neighbors(ax, &mut visited, &mut queue);
                    }
                }

                // 4. Explicit non-RL DL ABox edges
                if let Some(axs) = self.dl_abox_by_ind.get(&u) {
                    for ax in axs {
                        push_connected_abox_neighbors(ax, &mut visited, &mut queue);
                    }
                }
            }

            components.push(LocalComponent {
                members,
                has_direct_dl,
                sig_c,
                sig_r,
            });
        }

        LocalComponents {
            visited,
            components,
        }
    }

    // --------------------------------------------------- Coupling & Locality

    /// Cached syntactic $\bot$-locality test: returns `true` iff the $\bot$-locality
    /// module of `tbox_rbox` seeded with `(sig_c, sig_r)` intersects
    /// `dl_residue_tbox_ids` or pulls in a nominal axiom.
    fn is_signature_dl_coupled(
        &mut self,
        sig_c: &BTreeSet<ConceptName>,
        sig_r: &BTreeSet<RoleName>,
    ) -> bool {
        if self.dl_residue_tbox_ids.is_empty() {
            return false;
        }
        if self.global_escalation {
            return true;
        }
        let key = (sig_c.clone(), sig_r.clone());
        if let Some(&cached) = self.sig_coupled_cache.get(&key) {
            return cached;
        }
        let mut sig = Signature::new();
        for &c in sig_c {
            sig.add_concept(c);
        }
        for &r in sig_r {
            sig.add_role(r);
        }
        let module = extract_module(&self.tbox_rbox, sig);
        let coupled = module
            .axioms
            .iter()
            .any(|aid| self.dl_residue_tbox_ids.contains(aid))
            || !module.signature.individuals.is_empty();
        self.sig_coupled_cache.insert(key, coupled);
        coupled
    }

    fn recompute_coupled_individuals(&mut self) {
        let interner = self.tbox_rbox.interner();
        let ind_count = interner.individual_count();
        self.escalated_individuals.clear();

        if self.dl_residue_tbox_ids.is_empty() && self.dl_abox_counts.is_empty() {
            self.stats.total_individuals = ind_count;
            self.stats.rl_pure_individuals = ind_count;
            self.stats.escalated_individuals = 0;
            self.stats.total_components = ind_count;
            self.stats.rl_pure_components = ind_count;
            self.stats.escalated_components = 0;
            return;
        }

        if self.global_escalation {
            for raw in 0..ind_count {
                self.escalated_individuals
                    .insert(IndividualName::from_raw(raw as u32));
            }
            self.stats.total_individuals = ind_count;
            self.stats.rl_pure_individuals = 0;
            self.stats.escalated_individuals = ind_count;
            self.stats.total_components = usize::from(ind_count > 0);
            self.stats.rl_pure_components = 0;
            self.stats.escalated_components = self.stats.total_components;
            return;
        }

        // Build undirected connected components over all individuals via Union-Find:
        // connect `(a, b)` for every materialized RL role edge, `owl:sameAs`
        // equivalence, and explicit `SameIndividual` / `DifferentIndividuals` axiom.
        let mut parent: Vec<u32> = (0..ind_count as u32).collect();
        fn uf_find(parent: &mut [u32], mut x: u32) -> u32 {
            while parent[x as usize] != x {
                parent[x as usize] = parent[parent[x as usize] as usize];
                x = parent[x as usize];
            }
            x
        }
        fn uf_union(parent: &mut [u32], a: u32, b: u32) {
            if (a as usize) >= parent.len() || (b as usize) >= parent.len() {
                return;
            }
            let ra = uf_find(parent, a);
            let rb = uf_find(parent, b);
            if ra != rb {
                if ra < rb {
                    parent[rb as usize] = ra;
                } else {
                    parent[ra as usize] = rb;
                }
            }
        }

        // Union materialized role endpoints + `owl:sameAs` equivalence classes.
        for rn in self.rl_program.active_public_roles() {
            self.rl_program
                .for_each_role_pair(Role::Atomic(rn), |a, b| {
                    uf_union(&mut parent, a.as_u32(), b.as_u32());
                });
        }
        for raw in 0..ind_count as u32 {
            let ind = IndividualName::from_raw(raw);
            let rep = self.rl_program.canonical_individual(ind);
            uf_union(&mut parent, raw, rep.as_u32());
        }
        // Union endpoints of explicit RL ABox axioms (`SameIndividual`, `DifferentIndividuals`, etc.).
        for axs in self.rl_abox_by_ind.values() {
            for ax in axs {
                match ax {
                    Axiom::SameIndividual(inds) | Axiom::DifferentIndividuals(inds) => {
                        if let Some(&first) = inds.first() {
                            for &other in &inds[1..] {
                                uf_union(&mut parent, first.as_u32(), other.as_u32());
                            }
                        }
                    }
                    Axiom::ObjectPropertyAssertion(_, a, b) => {
                        uf_union(&mut parent, a.as_u32(), b.as_u32());
                    }
                    _ => {}
                }
            }
        }
        // Union endpoints of non-RL ABox assertions too.
        for ax in self.dl_abox_counts.keys() {
            match ax {
                Axiom::ObjectPropertyAssertion(_, a, b)
                | Axiom::NegativeObjectPropertyAssertion(_, a, b) => {
                    uf_union(&mut parent, a.as_u32(), b.as_u32());
                }
                Axiom::SameIndividual(inds) | Axiom::DifferentIndividuals(inds) => {
                    if let Some(&first) = inds.first() {
                        for &other in &inds[1..] {
                            uf_union(&mut parent, first.as_u32(), other.as_u32());
                        }
                    }
                }
                _ => {}
            }
        }

        // Group individuals by component root and compute per-component signatures.
        let mut comp_members: BTreeMap<u32, Vec<IndividualName>> = BTreeMap::new();
        let mut comp_direct_dl: FxSet<u32> = FxSet::default();
        for raw in 0..ind_count as u32 {
            let root = uf_find(&mut parent, raw);
            let ind = IndividualName::from_raw(raw);
            comp_members.entry(root).or_default().push(ind);
            if self.dl_direct_individuals.contains(&ind) {
                comp_direct_dl.insert(root);
            }
        }

        // Collect per-component role signatures in a single linear pass over active roles!
        let mut comp_roles: FxMap<u32, BTreeSet<RoleName>> = FxMap::default();
        for rn in self.rl_program.active_public_roles() {
            self.rl_program
                .for_each_role_pair(Role::Atomic(rn), |a, _| {
                    if (a.as_u32() as usize) < parent.len() {
                        let root = uf_find(&mut parent, a.as_u32());
                        comp_roles.entry(root).or_default().insert(rn);
                    }
                });
        }

        let mut escalated_components = 0usize;
        let mut rl_pure_components = 0usize;
        let orig_concepts = self.tbox_rbox.interner().concept_count();

        for (root, members) in &comp_members {
            let coupled = if comp_direct_dl.contains(root) {
                true
            } else {
                let mut sig_c = BTreeSet::new();
                for &ind in members {
                    for c in self.rl_program.saturated_classes_vec(ind) {
                        if (c.as_u32() as usize) < orig_concepts {
                            sig_c.insert(c);
                        }
                    }
                }
                let sig_r = comp_roles.get(root).cloned().unwrap_or_default();
                self.is_signature_dl_coupled(&sig_c, &sig_r)
            };
            if coupled {
                escalated_components += 1;
                for &ind in members {
                    self.escalated_individuals.insert(ind);
                }
            } else {
                rl_pure_components += 1;
            }
        }

        self.stats.total_individuals = ind_count;
        self.stats.escalated_individuals = self.escalated_individuals.len();
        self.stats.rl_pure_individuals = ind_count.saturating_sub(self.escalated_individuals.len());
        self.stats.total_components = comp_members.len();
        self.stats.escalated_components = escalated_components;
        self.stats.rl_pure_components = rl_pure_components;
    }

    fn rebuild_escalation(&mut self) -> Result<(), ReasonerError> {
        self.recompute_coupled_individuals();
        self.rebuild_escalated_session_only()
    }

    fn rebuild_escalated_session_only(&mut self) -> Result<(), ReasonerError> {
        self.escalated_session_abox.clear();
        // If there are ZERO non-RL axioms anywhere in the ontology, no full-DL
        // session is needed at all (100% pure Tier 0 RL!).
        if self.dl_residue_tbox_ids.is_empty() && self.dl_abox_counts.is_empty() {
            self.escalated_session = None;
            return Ok(());
        }

        // Build compact escalated ontology: `tbox_rbox ∪ dl_abox ∪ rl_abox(escalated)`.
        let mut esc_ont = self.tbox_rbox.clone();
        for (ax, &cnt) in &self.dl_abox_counts {
            for _ in 0..cnt {
                esc_ont.add_axiom(ax.clone());
            }
            self.escalated_session_abox.insert(ax.clone(), cnt);
        }
        // Deduplicate shared binary / n-ary RL ABox axioms touching escalated individuals.
        let mut seen_esc_abox: FxSet<Axiom> = FxSet::default();
        let mut esc_inds_sorted: Vec<IndividualName> =
            self.escalated_individuals.iter().copied().collect();
        esc_inds_sorted.sort_unstable();
        for ind in esc_inds_sorted {
            if let Some(axs) = self.rl_abox_by_ind.get(&ind) {
                for ax in axs {
                    if seen_esc_abox.insert(ax.clone()) {
                        let cnt = self.rl_abox_counts.get(ax).copied().unwrap_or(1);
                        for _ in 0..cnt {
                            esc_ont.add_axiom(ax.clone());
                        }
                        self.escalated_session_abox.insert(ax.clone(), cnt);
                    }
                }
            }
        }
        self.escalated_session = Some(ReasonerSession::from_ontology(esc_ont)?);
        Ok(())
    }
}

// =========================================================== Internal Helpers

struct LocalComponent {
    members: Vec<IndividualName>,
    has_direct_dl: bool,
    sig_c: BTreeSet<ConceptName>,
    sig_r: BTreeSet<RoleName>,
}

struct LocalComponents {
    visited: FxSet<IndividualName>,
    components: Vec<LocalComponent>,
}

fn push_connected_abox_neighbors(
    ax: &Axiom,
    visited: &mut FxSet<IndividualName>,
    queue: &mut VecDeque<IndividualName>,
) {
    match ax {
        Axiom::ObjectPropertyAssertion(_, a, b)
        | Axiom::NegativeObjectPropertyAssertion(_, a, b) => {
            if visited.insert(*a) {
                queue.push_back(*a);
            }
            if visited.insert(*b) {
                queue.push_back(*b);
            }
        }
        Axiom::SameIndividual(inds) | Axiom::DifferentIndividuals(inds) => {
            for &ind in inds {
                if visited.insert(ind) {
                    queue.push_back(ind);
                }
            }
        }
        _ => {}
    }
}

fn hierarchy_transitive_supers(hier: &ClassHierarchy) -> FxMap<ConceptName, FxSet<ConceptName>> {
    let mut adj: FxMap<ConceptName, Vec<ConceptName>> = FxMap::default();
    for &(sub, sup) in &hier.direct_subsumptions {
        adj.entry(sub).or_default().push(sup);
    }
    for eq in &hier.equivalence_classes {
        for &a in eq {
            for &b in eq {
                if a != b {
                    adj.entry(a).or_default().push(b);
                }
            }
        }
    }
    let mut out: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
    for &start in adj.keys() {
        let mut visited: FxSet<ConceptName> = FxSet::default();
        let mut stack = vec![start];
        while let Some(cur) = stack.pop() {
            if let Some(nbs) = adj.get(&cur) {
                for &nb in nbs {
                    if nb != start && visited.insert(nb) {
                        stack.push(nb);
                    }
                }
            }
        }
        out.insert(start, visited);
    }
    out
}

fn collect_abox_individuals(ax: &Axiom, out: &mut FxSet<IndividualName>) {
    match ax {
        Axiom::ClassAssertion(_, a)
        | Axiom::DataPropertyAssertion(_, a, _)
        | Axiom::NegativeDataPropertyAssertion(_, a, _) => {
            out.insert(*a);
        }
        Axiom::ObjectPropertyAssertion(_, a, b)
        | Axiom::NegativeObjectPropertyAssertion(_, a, b) => {
            out.insert(*a);
            out.insert(*b);
        }
        Axiom::SameIndividual(inds) | Axiom::DifferentIndividuals(inds) => {
            out.extend(inds.iter().copied());
        }
        _ => {}
    }
}

fn index_abox_axiom_by_ind(ax: &Axiom, map: &mut FxMap<IndividualName, Vec<Axiom>>) {
    let mut inds = FxSet::default();
    collect_abox_individuals(ax, &mut inds);
    for ind in inds {
        map.entry(ind).or_default().push(ax.clone());
    }
}

fn remove_abox_axiom_by_ind(ax: &Axiom, map: &mut FxMap<IndividualName, Vec<Axiom>>) {
    let mut inds = FxSet::default();
    collect_abox_individuals(ax, &mut inds);
    for ind in inds {
        if let Some(list) = map.get_mut(&ind)
            && let Some(pos) = list.iter().position(|a| a == ax)
        {
            list.swap_remove(pos);
        }
    }
}

fn collect_concept_nominals(c: &Concept, out: &mut FxSet<IndividualName>) {
    match c {
        Concept::Nominal(a) => {
            out.insert(*a);
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => collect_concept_nominals(inner, out),
        Concept::And(parts) | Concept::Or(parts) => {
            for p in parts {
                collect_concept_nominals(p, out);
            }
        }
        _ => {}
    }
}

fn collect_axiom_nominals(ax: &Axiom, out: &mut FxSet<IndividualName>) {
    match ax {
        Axiom::SubClassOf(a, b) => {
            collect_concept_nominals(a, out);
            collect_concept_nominals(b, out);
        }
        Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
            for c in cs {
                collect_concept_nominals(c, out);
            }
        }
        Axiom::ObjectPropertyDomain(_, c)
        | Axiom::ObjectPropertyRange(_, c)
        | Axiom::DataPropertyDomain(_, c)
        | Axiom::HasKey(c, _, _) => collect_concept_nominals(c, out),
        _ => {}
    }
}

// ====================================================================== Tests

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hybrid_escalation_isolates_rl_pure_graph_and_matches_monolithic_sroiq_100_percent() {
        // Mixed ontology:
        // - 500 RL-pure individuals (`Sensor`, `Device`, `connectedTo` transitive chain)
        // - 10 DL-coupled individuals touching non-RL axioms:
        //   * Disjunction + case split: `Patient ⊑ (LowRisk ⊔ HighRisk)`, `LowRisk ⊑ Monitored`, `HighRisk ⊑ Monitored`
        //   * Qualified cardinality >=2: `ComplexCase ≡ Patient ⊓ ≥2 hasSymptom.Symptom`
        //   * RHS existential: `CriticalPatient ⊑ ∃assignedTo.Doctor`, `∃assignedTo.Doctor ⊑ HasCareTeam`
        let mut ont = Ontology::new();
        let device = ont.interner_mut().intern_concept("http://ex.org/Device");
        let sensor = ont.interner_mut().intern_concept("http://ex.org/Sensor");
        let smart_sensor = ont
            .interner_mut()
            .intern_concept("http://ex.org/SmartSensor");
        let connected = ont
            .interner_mut()
            .intern_role("http://ex.org/connectedTo");

        let patient = ont.interner_mut().intern_concept("http://ex.org/Patient");
        let low_risk = ont.interner_mut().intern_concept("http://ex.org/LowRisk");
        let high_risk = ont.interner_mut().intern_concept("http://ex.org/HighRisk");
        let monitored = ont.interner_mut().intern_concept("http://ex.org/Monitored");
        let symptom = ont.interner_mut().intern_concept("http://ex.org/Symptom");
        let complex_case = ont
            .interner_mut()
            .intern_concept("http://ex.org/ComplexCase");
        let critical = ont
            .interner_mut()
            .intern_concept("http://ex.org/CriticalPatient");
        let doctor = ont.interner_mut().intern_concept("http://ex.org/Doctor");
        let has_care_team = ont
            .interner_mut()
            .intern_concept("http://ex.org/HasCareTeam");
        let has_symptom = ont.interner_mut().intern_role("http://ex.org/hasSymptom");
        let assigned_to = ont.interner_mut().intern_role("http://ex.org/assignedTo");

        // RL TBox/RBox
        ont.extend_axioms([
            Axiom::SubClassOf(Concept::named(sensor), Concept::named(device)),
            Axiom::SubClassOf(Concept::named(smart_sensor), Concept::named(sensor)),
            Axiom::TransitiveObjectProperty(Role::Atomic(connected)),
            Axiom::SubClassOf(Concept::named(low_risk), Concept::named(monitored)),
            Axiom::SubClassOf(Concept::named(high_risk), Concept::named(monitored)),
            Axiom::SubClassOf(
                Concept::exists(Role::Atomic(assigned_to), Concept::named(doctor)),
                Concept::named(has_care_team),
            ),
        ]);

        // Non-RL DL residue axioms (disjunction, qualified cardinality >= 2, RHS existential!)
        ont.extend_axioms([
            Axiom::SubClassOf(
                Concept::named(patient),
                Concept::or(vec![Concept::named(low_risk), Concept::named(high_risk)]),
            ),
            Axiom::EquivalentClasses(vec![
                Concept::named(complex_case),
                Concept::and(vec![
                    Concept::named(patient),
                    Concept::at_least(2, Role::Atomic(has_symptom), Concept::named(symptom)),
                ]),
            ]),
            Axiom::SubClassOf(
                Concept::named(critical),
                Concept::exists(Role::Atomic(assigned_to), Concept::named(doctor)),
            ),
        ]);

        // 500 RL-pure sensors (in 250 connected pairs)
        let mut sensors = Vec::new();
        for i in 0..500 {
            let s = ont
                .interner_mut()
                .intern_individual(&format!("http://ex.org/sensor_{i}"));
            sensors.push(s);
            ont.add_axiom(Axiom::ClassAssertion(
                Concept::named(if i % 2 == 0 { smart_sensor } else { sensor }),
                s,
            ));
            if i % 2 == 1 {
                ont.add_axiom(Axiom::ObjectPropertyAssertion(
                    Role::Atomic(connected),
                    sensors[i - 1],
                    s,
                ));
            }
        }

        // 4 DL-coupled individuals: p1 (Patient with 2 distinct Symptoms -> ComplexCase + Monitored!),
        // p2 (CriticalPatient -> HasCareTeam via RHS existential!), sym1 != sym2!
        let p1 = ont.interner_mut().intern_individual("http://ex.org/p1");
        let p2 = ont.interner_mut().intern_individual("http://ex.org/p2");
        let sym1 = ont.interner_mut().intern_individual("http://ex.org/sym1");
        let sym2 = ont.interner_mut().intern_individual("http://ex.org/sym2");
        ont.extend_axioms([
            Axiom::ClassAssertion(Concept::named(patient), p1),
            Axiom::ClassAssertion(Concept::named(symptom), sym1),
            Axiom::ClassAssertion(Concept::named(symptom), sym2),
            Axiom::DifferentIndividuals(vec![sym1, sym2]),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_symptom), p1, sym1),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_symptom), p1, sym2),
            Axiom::ClassAssertion(Concept::named(critical), p2),
        ]);

        // Compare HybridReasoner against full monolithic ReasonerSession!
        let mut hybrid = HybridReasoner::from_ontology(ont.clone()).unwrap();
        let monolithic = ReasonerSession::from_ontology(ont).unwrap();

        let st = hybrid.stats();
        assert!(!st.global_escalation);
        assert_eq!(st.rl_pure_individuals, 500);
        assert_eq!(st.escalated_individuals, 4);
        assert_eq!(st.dl_residue_axioms, 3);

        assert_eq!(hybrid.check_consistency(), Consistency::Consistent);
        let h_cls = hybrid.classify().unwrap();
        let m_cls = monolithic.classify().unwrap();
        assert_eq!(h_cls.direct_subsumptions, m_cls.direct_subsumptions);
        assert_eq!(h_cls.equivalence_classes, m_cls.equivalence_classes);
        assert_eq!(h_cls.unsatisfiable, m_cls.unsatisfiable);
        assert_eq!(
            hybrid.realize().unwrap().assertions,
            monolithic.realize().unwrap().assertions
        );

        // Verify non-RL DL entailments on escalated individuals!
        assert!(hybrid.is_instance_of(p1, &Concept::named(monitored)).unwrap());
        assert!(hybrid.is_instance_of(p1, &Concept::named(complex_case)).unwrap());
        assert!(hybrid.is_instance_of(p2, &Concept::named(has_care_team)).unwrap());
        // Verify RL entailment on RL-pure sensor (O(1) CompactClassStore lookup!)
        assert!(hybrid.is_instance_of(sensors[0], &Concept::named(device)).unwrap());

        // Incremental edit 1: mutate an RL-pure sensor -> MUST take pure_rl_fast_path!
        let d_rl = hybrid
            .apply_abox_delta(
                &[Axiom::ClassAssertion(Concept::named(smart_sensor), sensors[1])],
                &[],
            )
            .unwrap();
        assert!(d_rl.pure_rl_fast_path);
        assert!(!d_rl.escalated_session_updated);
        assert!(
            hybrid
                .is_instance_of(sensors[1], &Concept::named(smart_sensor))
                .unwrap()
        );

        // Incremental edit 2: mutate an RL-pure sensor to ALSO become a CriticalPatient ->
        // automatically detects DL coupling and escalates ONLY that component INCREMENTALLY
        // (zero full escalated-session rebuild)!
        let d_esc = hybrid
            .apply_abox_delta(
                &[Axiom::ClassAssertion(Concept::named(critical), sensors[10])],
                &[],
            )
            .unwrap();
        assert!(!d_esc.pure_rl_fast_path);
        assert!(d_esc.escalated_session_updated);
        assert!(!d_esc.escalated_session_rebuilt);
        assert!(
            hybrid
                .is_instance_of(sensors[10], &Concept::named(has_care_team))
                .unwrap()
        );
        // Remaining 498 sensors stay RL-pure!
        assert_eq!(hybrid.stats().rl_pure_individuals, 498);
    }

    #[test]
    fn hybrid_catches_conjunctive_lhs_dl_residue_and_inconsistency() {
        // Adversarial test: `A ⊓ B ⊑ C ⊔ D` where neither `{A}` nor `{B}` alone
        // triggers non-locality, only `{A, B}` together!
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("http://ex.org/A");
        let b = ont.interner_mut().intern_concept("http://ex.org/B");
        let c = ont.interner_mut().intern_concept("http://ex.org/C");
        let d = ont.interner_mut().intern_concept("http://ex.org/D");
        let m = ont.interner_mut().intern_concept("http://ex.org/M");
        let x = ont.interner_mut().intern_individual("http://ex.org/x");
        let y = ont.interner_mut().intern_individual("http://ex.org/y");

        ont.extend_axioms([
            Axiom::SubClassOf(
                Concept::and(vec![Concept::named(a), Concept::named(b)]),
                Concept::or(vec![Concept::named(c), Concept::named(d)]),
            ),
            Axiom::SubClassOf(Concept::named(c), Concept::named(m)),
            Axiom::SubClassOf(Concept::named(d), Concept::named(m)),
            // x has ONLY A (RL-pure!)
            Axiom::ClassAssertion(Concept::named(a), x),
            // y has BOTH A and B (MUST escalate and derive M(y)!)
            Axiom::ClassAssertion(Concept::named(a), y),
            Axiom::ClassAssertion(Concept::named(b), y),
        ]);

        let hybrid = HybridReasoner::from_ontology(ont.clone()).unwrap();
        let mono = ReasonerSession::from_ontology(ont).unwrap();

        assert!(hybrid.is_rl_pure_individual(x));
        assert!(!hybrid.is_rl_pure_individual(y));
        assert_eq!(
            hybrid.realize().unwrap().assertions,
            mono.realize().unwrap().assertions
        );
        assert!(hybrid.is_instance_of(y, &Concept::named(m)).unwrap());
        assert!(!hybrid.is_instance_of(x, &Concept::named(m)).unwrap());
    }

    #[test]
    fn hybrid_incremental_escalation_deescalation_and_dl_abox_zero_rebuild() {
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("http://ex.org/A");
        let b = ont.interner_mut().intern_concept("http://ex.org/B");
        let c = ont.interner_mut().intern_concept("http://ex.org/C");
        let d = ont.interner_mut().intern_concept("http://ex.org/D");
        let m = ont.interner_mut().intern_concept("http://ex.org/M");
        let p = ont.interner_mut().intern_concept("http://ex.org/Pure");
        let r = ont.interner_mut().intern_role("http://ex.org/r");
        let link = ont.interner_mut().intern_role("http://ex.org/link");

        let x = ont.interner_mut().intern_individual("http://ex.org/x");
        let y = ont.interner_mut().intern_individual("http://ex.org/y");
        let z = ont.interner_mut().intern_individual("http://ex.org/z");
        let w = ont.interner_mut().intern_individual("http://ex.org/w");

        ont.extend_axioms([
            // Conjunctive existential DL residue: `A ⊓ ∃r.B ⊑ C ⊔ D`, `C ⊑ M`, `D ⊑ M`
            Axiom::SubClassOf(
                Concept::and(vec![
                    Concept::named(a),
                    Concept::exists(Role::Atomic(r), Concept::named(b)),
                ]),
                Concept::or(vec![Concept::named(c), Concept::named(d)]),
            ),
            Axiom::SubClassOf(Concept::named(c), Concept::named(m)),
            Axiom::SubClassOf(Concept::named(d), Concept::named(m)),
            // Initially: x --r--> y with A(x) only (RL-pure!), z and w isolated Pure
            Axiom::ClassAssertion(Concept::named(a), x),
            Axiom::ObjectPropertyAssertion(Role::Atomic(r), x, y),
            Axiom::ClassAssertion(Concept::named(p), z),
            Axiom::ClassAssertion(Concept::named(p), w),
        ]);

        let mut hybrid = HybridReasoner::from_ontology(ont.clone()).unwrap();
        assert!(hybrid.is_rl_pure_individual(x));
        assert!(hybrid.is_rl_pure_individual(y));
        assert_eq!(hybrid.stats().escalated_individuals, 0);

        // 1. Add B(y): crosses edge r(x, y) to trigger `A ⊓ ∃r.B ⊑ C ⊔ D`!
        //    Local component BFS MUST see {x, y} together and escalate incrementally (zero rebuild)!
        let add_by = Axiom::ClassAssertion(Concept::named(b), y);
        let out1 = hybrid.apply_abox_delta(&[add_by.clone()], &[]).unwrap();
        assert!(!out1.pure_rl_fast_path);
        assert!(out1.escalated_session_updated);
        assert!(!out1.escalated_session_rebuilt);
        assert!(!hybrid.is_rl_pure_individual(x));
        assert!(!hybrid.is_rl_pure_individual(y));
        assert!(hybrid.is_rl_pure_individual(z));
        assert!(hybrid.is_instance_of(x, &Concept::named(m)).unwrap());

        // 2. Add a bridge link `link(y, z)` + an unrelated RL-pure edit on `w` in the SAME batch!
        let bridge = Axiom::ObjectPropertyAssertion(Role::Atomic(link), y, z);
        let pure_w = Axiom::ClassAssertion(Concept::named(a), w);
        let out2 = hybrid
            .apply_abox_delta(&[bridge.clone(), pure_w], &[])
            .unwrap();
        assert!(!out2.pure_rl_fast_path);
        assert!(out2.escalated_session_updated);
        assert!(!out2.escalated_session_rebuilt);
        assert!(!hybrid.is_rl_pure_individual(z));
        assert!(hybrid.is_rl_pure_individual(w)); // w stays strictly RL-pure!

        // 3. Remove bridge link `link(y, z)`: z MUST de-escalate back to RL-pure incrementally!
        let out3 = hybrid.apply_abox_delta(&[], &[bridge]).unwrap();
        assert!(!out3.pure_rl_fast_path);
        assert!(out3.escalated_session_updated);
        assert!(!out3.escalated_session_rebuilt);
        assert!(hybrid.is_rl_pure_individual(z));
        assert!(!hybrid.is_rl_pure_individual(x));

        // 4. Add a non-RL DL ABox assertion `(C ⊔ D)(z)` incrementally (zero rebuild!)
        let dl_ax = Axiom::ClassAssertion(
            Concept::or(vec![Concept::named(c), Concept::named(d)]),
            z,
        );
        let out4 = hybrid.apply_abox_delta(&[dl_ax.clone()], &[]).unwrap();
        assert!(!out4.pure_rl_fast_path);
        assert!(out4.escalated_session_updated);
        assert!(!out4.escalated_session_rebuilt);
        assert!(!hybrid.is_rl_pure_individual(z));
        assert!(hybrid.is_instance_of(z, &Concept::named(m)).unwrap());

        // 5. Remove `(C ⊔ D)(z)` AND `B(y)`: ALL components de-escalate back to 0 escalated!
        let out5 = hybrid.apply_abox_delta(&[], &[dl_ax, add_by]).unwrap();
        assert!(!out5.pure_rl_fast_path);
        assert!(out5.escalated_session_updated);
        assert!(!out5.escalated_session_rebuilt);
        assert_eq!(hybrid.stats().escalated_individuals, 0);
        assert!(!hybrid.is_instance_of(x, &Concept::named(m)).unwrap());
        assert!(!hybrid.is_instance_of(z, &Concept::named(m)).unwrap());
    }

    #[test]
    fn hybrid_global_escalation_deltas_are_incremental_without_rebuild() {
        let mut ont = Ontology::new();
        let c = ont.interner_mut().intern_concept("http://ex.org/C");
        let d = ont.interner_mut().intern_concept("http://ex.org/D");
        let r = ont.interner_mut().intern_role("http://ex.org/r");
        let x = ont.interner_mut().intern_individual("http://ex.org/x");
        let y = ont.interner_mut().intern_individual("http://ex.org/y");

        // `⊤ ⊑ ∃r.C` forces `global_escalation == true`
        ont.extend_axioms([
            Axiom::SubClassOf(
                Concept::Top,
                Concept::exists(Role::Atomic(r), Concept::named(c)),
            ),
            Axiom::SubClassOf(
                Concept::exists(Role::Atomic(r), Concept::named(c)),
                Concept::named(d),
            ),
            Axiom::ClassAssertion(Concept::named(c), x),
        ]);

        let mut hybrid = HybridReasoner::from_ontology(ont.clone()).unwrap();
        assert!(hybrid.stats().global_escalation);
        assert!(hybrid.is_instance_of(x, &Concept::named(d)).unwrap());

        let ax = Axiom::ClassAssertion(Concept::named(c), y);
        let out = hybrid.apply_abox_delta(&[ax.clone()], &[]).unwrap();
        assert!(!out.pure_rl_fast_path);
        assert!(out.escalated_session_updated);
        assert!(!out.escalated_session_rebuilt);

        ont.add_axiom(ax);
        let oracle = ReasonerSession::from_ontology(ont).unwrap();
        assert_eq!(
            hybrid.realize().unwrap().assertions,
            oracle.realize().unwrap().assertions
        );
    }

    #[test]
    fn hybrid_randomized_delta_differential_parity_against_monolithic_oracle() {
        let mut tbox = Ontology::new();
        let a = tbox.interner_mut().intern_concept("http://ex.org/A");
        let b = tbox.interner_mut().intern_concept("http://ex.org/B");
        let c = tbox.interner_mut().intern_concept("http://ex.org/C");
        let d = tbox.interner_mut().intern_concept("http://ex.org/D");
        let m = tbox.interner_mut().intern_concept("http://ex.org/M");
        let bad = tbox.interner_mut().intern_concept("http://ex.org/Bad");
        let r = tbox.interner_mut().intern_role("http://ex.org/r");
        let s = tbox.interner_mut().intern_role("http://ex.org/s");

        let inds: Vec<IndividualName> = (0..10)
            .map(|i| tbox.interner_mut().intern_individual(&format!("http://ex.org/i{i}")))
            .collect();

        tbox.extend_axioms([
            Axiom::SubClassOf(Concept::named(a), Concept::named(b)),
            Axiom::TransitiveObjectProperty(Role::Atomic(r)),
            Axiom::SubClassOf(Concept::named(c), Concept::named(m)),
            Axiom::SubClassOf(Concept::named(d), Concept::named(m)),
            Axiom::DisjointClasses(vec![Concept::named(m), Concept::named(bad)]),
            // Non-RL DL axiom: `B ⊓ ∃s.A ⊑ C ⊔ D`
            Axiom::SubClassOf(
                Concept::and(vec![
                    Concept::named(b),
                    Concept::exists(Role::Atomic(s), Concept::named(a)),
                ]),
                Concept::or(vec![Concept::named(c), Concept::named(d)]),
            ),
        ]);

        let mut active_abox: Vec<Axiom> = vec![
            Axiom::ClassAssertion(Concept::named(a), inds[0]),
            Axiom::ClassAssertion(Concept::named(b), inds[1]),
        ];
        let mut init_ont = tbox.clone();
        init_ont.extend_axioms(active_abox.iter().cloned());
        let mut hybrid = HybridReasoner::from_ontology(init_ont).unwrap();

        let pool: Vec<Axiom> = vec![
            Axiom::ClassAssertion(Concept::named(a), inds[0]),
            Axiom::ClassAssertion(Concept::named(a), inds[2]),
            Axiom::ClassAssertion(Concept::named(b), inds[3]),
            Axiom::ClassAssertion(Concept::named(bad), inds[1]),
            Axiom::ClassAssertion(Concept::named(bad), inds[3]),
            Axiom::ObjectPropertyAssertion(Role::Atomic(s), inds[1], inds[0]),
            Axiom::ObjectPropertyAssertion(Role::Atomic(s), inds[3], inds[2]),
            Axiom::ObjectPropertyAssertion(Role::Atomic(r), inds[0], inds[4]),
            Axiom::ObjectPropertyAssertion(Role::Atomic(r), inds[4], inds[5]),
            Axiom::ObjectPropertyAssertion(Role::Atomic(r), inds[5], inds[6]),
            Axiom::SameIndividual(vec![inds[6], inds[7]]),
            Axiom::SameIndividual(vec![inds[2], inds[8]]),
            Axiom::ClassAssertion(
                Concept::or(vec![Concept::named(c), Concept::named(d)]),
                inds[9],
            ),
            Axiom::ObjectPropertyAssertion(Role::Atomic(r), inds[8], inds[9]),
        ];

        // Deterministic xorshift64 sequence of 30 mixed add/remove steps.
        let mut rng: u64 = 0x517c_c1b7_2722_0a95;
        for step in 0..30 {
            let mut adds = Vec::new();
            let mut removes = Vec::new();
            for _ in 0..2 {
                rng ^= rng << 13;
                rng ^= rng >> 7;
                rng ^= rng << 17;
                let idx = (rng as usize) % pool.len();
                let ax = pool[idx].clone();
                if let Some(pos) = active_abox.iter().position(|x| x == &ax) {
                    active_abox.swap_remove(pos);
                    removes.push(ax);
                } else {
                    active_abox.push(ax.clone());
                    adds.push(ax);
                }
            }

            let out = hybrid.apply_abox_delta(&adds, &removes).unwrap();
            assert!(
                !out.escalated_session_rebuilt,
                "step {step} unexpectedly rebuilt escalated session"
            );

            let mut oracle_ont = tbox.clone();
            oracle_ont.extend_axioms(active_abox.iter().cloned());
            let fresh_hybrid = HybridReasoner::from_ontology(oracle_ont.clone()).unwrap();
            let mono = ReasonerSession::from_ontology(oracle_ont).unwrap();

            assert_eq!(
                hybrid.check_consistency(),
                mono.check_consistency(),
                "consistency mismatch at step {step}"
            );
            assert_eq!(
                hybrid.stats().escalated_individuals,
                fresh_hybrid.stats().escalated_individuals,
                "escalated_individuals count mismatch at step {step}"
            );
            assert_eq!(
                hybrid.stats().escalated_components,
                fresh_hybrid.stats().escalated_components,
                "escalated_components count mismatch at step {step}"
            );
            assert_eq!(
                hybrid.stats().total_components,
                fresh_hybrid.stats().total_components,
                "total_components count mismatch at step {step}"
            );
            assert_eq!(
                hybrid.realize().unwrap().assertions,
                mono.realize().unwrap().assertions,
                "realization mismatch at step {step}"
            );
        }
    }
}
