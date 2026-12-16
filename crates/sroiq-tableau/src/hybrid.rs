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

use std::collections::{BTreeMap, BTreeSet};

use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, FxMap, FxSet, IndividualName, Ontology, Role, RoleName,
};

use crate::locality::{Signature, extract_module, is_axiom_locally_bot};
use crate::precondition::AboxDelta;
use crate::reasoner::{Consistency, ReasonerError};
use crate::rl::{RlProgram, is_rl_axiom_supported, is_rl_delta_axiom};
use crate::services::{ClassHierarchy, Realization, ReasonerSession};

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
    pub consistency: Option<Consistency>,
}

/// Automatic hybrid OWL 2 RL/FBF ↔ Full $\mathcal{SROIQ}(\mathcal{D})$ reasoner.
#[derive(Debug)]
pub struct HybridReasoner {
    source_ontology: Ontology,
    /// TBox + RBox ontology (all non-ABox axioms, both RL and DL residue).
    tbox_rbox: Ontology,
    /// `AxiomId`s inside `tbox_rbox` that belong to the non-RL DL residue `O_dl`.
    dl_residue_tbox_ids: FxSet<AxiomId>,
    /// Nominals mentioned anywhere in `tbox_rbox` (always coupled).
    tbox_nominals: FxSet<IndividualName>,
    /// Non-RL ABox assertions (complex class assertions, data assertions, etc.).
    dl_residue_abox: Vec<Axiom>,
    /// Individuals mentioned directly in `dl_residue_abox` or `tbox_nominals`.
    dl_direct_individuals: FxSet<IndividualName>,
    /// RL ABox assertions stored as exact multiset for clean escalated extraction.
    rl_abox_by_ind: FxMap<IndividualName, Vec<Axiom>>,
    /// Materialized Phase 2 columnar/CSR RL+FBF engine over `O_rl`.
    rl_program: RlProgram,
    /// Cached locality decision per distinct component signature `(concepts, roles)`.
    sig_coupled_cache: FxMap<(BTreeSet<ConceptName>, BTreeSet<RoleName>), bool>,
    /// Individuals currently escalated to the full $\mathcal{SROIQ}(\mathcal{D})$ session.
    escalated_individuals: FxSet<IndividualName>,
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
        let mut tbox_rbox = Ontology::with_interner(interner.clone());
        let mut dl_residue_tbox_ids: FxSet<AxiomId> = FxSet::default();
        let mut dl_residue_abox: Vec<Axiom> = Vec::new();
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
                    index_abox_axiom_by_ind(ax, &mut rl_abox_by_ind);
                } else {
                    dl_residue_axioms += 1;
                    dl_residue_abox.push(ax.clone());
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

        // Collect directly coupled individuals (mentioned in dl_residue_abox or tbox_nominals).
        let mut dl_direct_individuals: FxSet<IndividualName> = tbox_nominals.clone();
        for ax in &dl_residue_abox {
            collect_abox_individuals(ax, &mut dl_direct_individuals);
        }

        let mut hybrid = Self {
            source_ontology: ontology,
            tbox_rbox,
            dl_residue_tbox_ids,
            tbox_nominals,
            dl_residue_abox,
            dl_direct_individuals,
            rl_abox_by_ind,
            rl_program,
            sig_coupled_cache: FxMap::default(),
            escalated_individuals: FxSet::default(),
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
        let orig_concepts = self.source_ontology.interner().concept_count();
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
        let orig_concepts = self.source_ontology.interner().concept_count();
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
        let interner = self.source_ontology.interner();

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
                _ => {}
            }
        }
        if let Some(sess) = &self.escalated_session {
            return sess.is_instance_of(ind, concept);
        }
        // Pure-RL fallback for complex query concepts: construct temporary session.
        let sess = ReasonerSession::from_ontology(self.source_ontology.clone())?;
        sess.is_instance_of(ind, concept)
    }

    /// Apply an incremental ABox delta (`adds`, `removes`).
    ///
    /// - If every edited assertion is an RL assertion AND neither the edited
    ///   individuals nor their newly affected RL closure touch any DL-coupled
    ///   component or DL residue signature, the edit runs in **microseconds**
    ///   exclusively inside Phase 2's `RlProgram::apply_delta` with ZERO
    ///   hypertableau work (`pure_rl_fast_path == true`)!
    /// - Otherwise, only the compact escalated DL session is updated/rebuilt.
    pub fn apply_abox_delta(
        &mut self,
        adds: &[Axiom],
        removes: &[Axiom],
    ) -> Result<HybridDeltaOutcome, ReasonerError> {
        let all_rl_delta =
            adds.iter().all(is_rl_delta_axiom) && removes.iter().all(is_rl_delta_axiom);

        // Update source_ontology + tracked ABox maps cleanly.
        if all_rl_delta && !self.global_escalation {
            let rl_out = self.rl_program.apply_delta(adds, removes);
            for ax in adds {
                index_abox_axiom_by_ind(ax, &mut self.rl_abox_by_ind);
            }
            for ax in removes {
                remove_abox_axiom_by_ind(ax, &mut self.rl_abox_by_ind);
            }
            // Collect every individual whose assertions or materialized RL facts changed.
            let mut touched: FxSet<IndividualName> = FxSet::default();
            for ax in adds.iter().chain(removes.iter()) {
                collect_abox_individuals(ax, &mut touched);
            }
            for &(_, ind) in rl_out
                .net_added_class
                .iter()
                .chain(rl_out.net_removed_class.iter())
            {
                touched.insert(ind);
            }
            for &(_, a, b) in rl_out
                .net_added_role
                .iter()
                .chain(rl_out.net_removed_role.iter())
            {
                touched.insert(a);
                touched.insert(b);
            }

            // Check whether ANY touched individual was escalated OR now has a
            // DL-coupled component signature!
            let touches_existing_escalated = touched
                .iter()
                .any(|ind| self.escalated_individuals.contains(ind));

            let activates_dl = if touches_existing_escalated {
                true
            } else {
                // Check materialized signature of each touched individual's component!
                let mut sig_c = BTreeSet::new();
                let mut sig_r = BTreeSet::new();
                for &ind in &touched {
                    for c in self.rl_program.saturated_classes_vec(ind) {
                        sig_c.insert(c);
                    }
                    for rn in self.rl_program.active_public_roles() {
                        if let Some(st) = self.rl_program.role_store().role(rn) {
                            let rep = self.rl_program.canonical_individual(ind).as_u32();
                            if st.has_source(rep) || st.has_target(rep) {
                                sig_r.insert(rn);
                            }
                        }
                    }
                }
                self.is_signature_dl_coupled(&sig_c, &sig_r)
            };

            if !activates_dl {
                // 100% RL-pure edit! Zero hypertableau work!
                let consistency = Some(self.check_consistency());
                return Ok(HybridDeltaOutcome {
                    pure_rl_fast_path: true,
                    escalated_session_updated: false,
                    consistency,
                });
            }

            // If ONLY existing escalated individuals changed and no component
            // membership changed, try applying directly to `escalated_session`
            // via `ReasonerSession::apply_abox_delta` — or rebuild escalation cleanly!
            let old_esc = self.escalated_individuals.clone();
            self.recompute_coupled_individuals();
            if self.escalated_individuals == old_esc
                && let Some(sess) = &mut self.escalated_session
            {
                let _ = sess.apply_abox_delta(&AboxDelta {
                    adds: adds.to_vec(),
                    removes: removes.to_vec(),
                })?;
                let consistency = Some(self.check_consistency());
                return Ok(HybridDeltaOutcome {
                    pure_rl_fast_path: false,
                    escalated_session_updated: true,
                    consistency,
                });
            }
            self.rebuild_escalated_session_only()?;
            let consistency = Some(self.check_consistency());
            return Ok(HybridDeltaOutcome {
                pure_rl_fast_path: false,
                escalated_session_updated: true,
                consistency,
            });
        }

        // General path (non-RL ABox axioms or global escalation): update maps +
        // apply RL portion via FBF + rebuild compact escalated session.
        let mut rl_adds = Vec::new();
        let mut rl_removes = Vec::new();
        for ax in adds {
            if is_rl_delta_axiom(ax) {
                rl_adds.push(ax.clone());
                index_abox_axiom_by_ind(ax, &mut self.rl_abox_by_ind);
            } else {
                self.dl_residue_abox.push(ax.clone());
                collect_abox_individuals(ax, &mut self.dl_direct_individuals);
            }
        }
        for ax in removes {
            if is_rl_delta_axiom(ax) {
                rl_removes.push(ax.clone());
                remove_abox_axiom_by_ind(ax, &mut self.rl_abox_by_ind);
            } else if let Some(pos) = self.dl_residue_abox.iter().position(|a| a == ax) {
                self.dl_residue_abox.swap_remove(pos);
            }
        }
        // Recompute dl_direct_individuals cleanly after any dl_residue_abox removals.
        if removes.iter().any(|ax| !is_rl_delta_axiom(ax)) {
            self.dl_direct_individuals = self.tbox_nominals.clone();
            for ax in &self.dl_residue_abox {
                collect_abox_individuals(ax, &mut self.dl_direct_individuals);
            }
        }
        if !rl_adds.is_empty() || !rl_removes.is_empty() {
            let _ = self.rl_program.apply_delta(&rl_adds, &rl_removes);
        }
        self.rebuild_escalation()?;
        let consistency = Some(self.check_consistency());
        Ok(HybridDeltaOutcome {
            pure_rl_fast_path: false,
            escalated_session_updated: true,
            consistency,
        })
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
        let interner = self.source_ontology.interner();
        let ind_count = interner.individual_count();
        self.escalated_individuals.clear();

        if self.dl_residue_tbox_ids.is_empty() && self.dl_residue_abox.is_empty() {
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
        for ax in &self.dl_residue_abox {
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
        let orig_concepts = self.source_ontology.interner().concept_count();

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
        // If there are ZERO non-RL axioms anywhere in the ontology, no full-DL
        // session is needed at all (100% pure Tier 0 RL!).
        if self.dl_residue_tbox_ids.is_empty() && self.dl_residue_abox.is_empty() {
            self.escalated_session = None;
            return Ok(());
        }

        // Build compact escalated ontology: `tbox_rbox ∪ dl_residue_abox ∪ rl_abox(escalated)`.
        let mut esc_ont = self.tbox_rbox.clone();
        for ax in &self.dl_residue_abox {
            esc_ont.add_axiom(ax.clone());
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
                        esc_ont.add_axiom(ax.clone());
                    }
                }
            }
        }
        self.escalated_session = Some(ReasonerSession::from_ontology(esc_ont)?);
        Ok(())
    }
}

// =========================================================== Internal Helpers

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
        // automatically detects DL coupling and escalates ONLY that component!
        let d_esc = hybrid
            .apply_abox_delta(
                &[Axiom::ClassAssertion(Concept::named(critical), sensors[10])],
                &[],
            )
            .unwrap();
        assert!(!d_esc.pure_rl_fast_path);
        assert!(d_esc.escalated_session_updated);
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
}
