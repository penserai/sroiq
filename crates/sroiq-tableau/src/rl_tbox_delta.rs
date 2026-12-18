//! Incremental TBox / RBox updates for [`RlProgram`].
//!
//! Supports arbitrary OWL 2 RL schema additions and retractions
//! (`SubClassOf`, `EquivalentClasses`, `DisjointClasses`, `SubObjectPropertyOf`,
//! property chains, `InverseObjectProperties`, `ObjectPropertyDomain`,
//! `ObjectPropertyRange`, `TransitiveObjectProperty`, `SymmetricObjectProperty`,
//! `AsymmetricObjectProperty`, `IrreflexiveObjectProperty`,
//! `DisjointObjectProperties`, `FunctionalObjectProperty`,
//! `InverseFunctionalObjectProperty`, `HasKey`, and `ObjectHasValue` / `≤0` / `≤1`)
//! without re-ingesting or re-saturating unaffected ABox facts:
//!
//! 1. **Pure TBox/RBox additions (`removes` empty)**: absorbs only the new
//!    axioms, diffs `ΔR⁺ = R_new \ R_old`, scans only the predicates appearing
//!    in `ΔR⁺` rule bodies against the compact bitset/CSR store, and runs
//!    semi-naive saturation to fixpoint.
//! 2. **TBox/RBox removals & mixed batches (Rule-DRed)**: computes the exact
//!    over-deletion seed from `ΔR⁻ = R_old \ R_new` plus disappeared synthetic
//!    predicates, runs the forward D-step cone under `R_old` (protecting
//!    explicit ABox assertions), installs `R_new`, runs the 1-step B-step
//!    re-derivation under `R_new` (Rayon-parallel above 4,096 facts), seeds
//!    `ΔR⁺` on `M \ D`, and runs the F-step semi-naive loop under `R_new` to
//!    fixpoint.
//!
//! Guarantees exact materialized parity with constructing and saturating a
//! fresh [`RlProgram`] from scratch on the updated ontology.

use super::*;
use crate::reasoner::ReasonerError;

/// Deduplicated snapshot of all compiled TBox/RBox rules and clash constraints
/// on an [`RlProgram`], used to compute exact rule diffs `ΔR⁺` and `ΔR⁻`.
#[derive(Clone, Debug, Default)]
struct CompiledRuleSnapshot {
    subclass_pairs: FxSet<(ConceptName, ConceptName)>,
    subprop_pairs: FxSet<(RoleName, RoleName)>,
    intersection_rules: FxSet<(ConceptName, Vec<ConceptName>)>,
    domain_pairs: FxSet<(RoleName, ConceptName)>,
    range_pairs: FxSet<(RoleName, ConceptName)>,
    symmetric_roles: FxSet<RoleName>,
    inverse_pairs: FxSet<(RoleName, RoleName)>,
    binary_chain_rules: FxSet<BinaryChainRule>,
    forall_rules: FxSet<ForallRule>,
    exists_rules: FxSet<ExistsRule>,
    has_value_rhs: FxSet<(ConceptName, RoleName, IndividualName)>,
    has_value_lhs: FxSet<(ConceptName, RoleName, IndividualName)>,
    functional_roles: FxSet<RoleName>,
    inverse_functional_roles: FxSet<RoleName>,
    maxc1_rules: FxSet<MaxCardOneRule>,
    has_key_rules: FxSet<HasKeyRule>,
    // Clash constraints
    bottom_classes: FxSet<ConceptName>,
    disjoint_pairs: FxSet<(ConceptName, ConceptName)>,
    asymmetric_roles: FxSet<RoleName>,
    irreflexive_roles: FxSet<RoleName>,
    disjoint_role_pairs: FxSet<(RoleName, RoleName)>,
    max_cardinality_zero: FxSet<(ConceptName, RoleName, Option<ConceptName>)>,
    // Active synthetic predicates referenced anywhere in compiled rules
    active_synth_concepts: FxSet<ConceptName>,
    active_synth_roles: FxSet<RoleName>,
}

impl CompiledRuleSnapshot {
    fn capture(prog: &RlProgram) -> Self {
        let mut snap = Self::default();
        let record_c = |c: ConceptName, set: &mut FxSet<ConceptName>| {
            if is_synth_concept(c) {
                set.insert(c);
            }
        };
        let record_r = |r: RoleName, set: &mut FxSet<RoleName>| {
            if is_synth_role(r) {
                set.insert(r);
            }
        };

        for (&sub, sups) in &prog.subclass_supers {
            record_c(sub, &mut snap.active_synth_concepts);
            for &sup in sups {
                record_c(sup, &mut snap.active_synth_concepts);
                snap.subclass_pairs.insert((sub, sup));
            }
        }
        for (&sub, sups) in &prog.subprop_supers {
            record_r(sub, &mut snap.active_synth_roles);
            for &sup in sups {
                record_r(sup, &mut snap.active_synth_roles);
                snap.subprop_pairs.insert((sub, sup));
            }
        }
        for rule in &prog.intersection_rules {
            record_c(rule.head, &mut snap.active_synth_concepts);
            for &d in &rule.conjuncts {
                record_c(d, &mut snap.active_synth_concepts);
            }
            snap.intersection_rules
                .insert((rule.head, rule.conjuncts.clone()));
        }
        for (&r, doms) in &prog.domain {
            record_r(r, &mut snap.active_synth_roles);
            for &c in doms {
                record_c(c, &mut snap.active_synth_concepts);
                snap.domain_pairs.insert((r, c));
            }
        }
        for (&r, rngs) in &prog.range {
            record_r(r, &mut snap.active_synth_roles);
            for &c in rngs {
                record_c(c, &mut snap.active_synth_concepts);
                snap.range_pairs.insert((r, c));
            }
        }
        for &r in &prog.symmetric {
            record_r(r, &mut snap.active_synth_roles);
            snap.symmetric_roles.insert(r);
        }
        for (&p, qs) in &prog.inverse_partners {
            record_r(p, &mut snap.active_synth_roles);
            for &q in qs {
                record_r(q, &mut snap.active_synth_roles);
                snap.inverse_pairs.insert((p, q));
            }
        }
        for &rule in &prog.binary_chain_rules {
            record_r(rule.left, &mut snap.active_synth_roles);
            record_r(rule.right, &mut snap.active_synth_roles);
            record_r(rule.head, &mut snap.active_synth_roles);
            snap.binary_chain_rules.insert(rule);
        }
        for &rule in &prog.forall_rules {
            record_c(rule.class, &mut snap.active_synth_concepts);
            record_r(rule.role, &mut snap.active_synth_roles);
            record_c(rule.target, &mut snap.active_synth_concepts);
            snap.forall_rules.insert(rule);
        }
        for &rule in &prog.exists_rules {
            record_r(rule.role, &mut snap.active_synth_roles);
            if let Some(f) = rule.filler {
                record_c(f, &mut snap.active_synth_concepts);
            }
            record_c(rule.head, &mut snap.active_synth_concepts);
            snap.exists_rules.insert(rule);
        }
        for &hv in &prog.has_value_rhs {
            record_c(hv.0, &mut snap.active_synth_concepts);
            record_r(hv.1, &mut snap.active_synth_roles);
            snap.has_value_rhs.insert(hv);
        }
        for &hv in &prog.has_value_lhs {
            record_c(hv.0, &mut snap.active_synth_concepts);
            record_r(hv.1, &mut snap.active_synth_roles);
            snap.has_value_lhs.insert(hv);
        }
        for &r in &prog.functional_roles {
            record_r(r, &mut snap.active_synth_roles);
            snap.functional_roles.insert(r);
        }
        for &r in &prog.inverse_functional_roles {
            record_r(r, &mut snap.active_synth_roles);
            snap.inverse_functional_roles.insert(r);
        }
        for &rule in &prog.maxc1_rules {
            record_c(rule.class, &mut snap.active_synth_concepts);
            record_r(rule.role, &mut snap.active_synth_roles);
            if let Some(f) = rule.filler {
                record_c(f, &mut snap.active_synth_concepts);
            }
            snap.maxc1_rules.insert(rule);
        }
        for rule in &prog.has_key_rules {
            record_c(rule.class, &mut snap.active_synth_concepts);
            snap.has_key_rules.insert(rule.clone());
        }
        for &c in &prog.bottom_classes {
            record_c(c, &mut snap.active_synth_concepts);
            snap.bottom_classes.insert(c);
        }
        for &pair in &prog.disjoint_pairs {
            record_c(pair.0, &mut snap.active_synth_concepts);
            record_c(pair.1, &mut snap.active_synth_concepts);
            snap.disjoint_pairs.insert(pair);
        }
        for &r in &prog.asymmetric_roles {
            snap.asymmetric_roles.insert(r);
        }
        for &r in &prog.irreflexive_roles {
            snap.irreflexive_roles.insert(r);
        }
        for &pair in &prog.disjoint_role_pairs {
            snap.disjoint_role_pairs.insert(pair);
        }
        for &mc0 in &prog.max_cardinality_zero {
            record_c(mc0.0, &mut snap.active_synth_concepts);
            record_r(mc0.1, &mut snap.active_synth_roles);
            if let Some(d) = mc0.2 {
                record_c(d, &mut snap.active_synth_concepts);
            }
            snap.max_cardinality_zero.insert(mc0);
        }

        snap
    }

    fn has_new_clash_constraints_over(&self, old: &Self) -> bool {
        self.bottom_classes.iter().any(|c| !old.bottom_classes.contains(c))
            || self
                .disjoint_pairs
                .iter()
                .any(|p| !old.disjoint_pairs.contains(p))
            || self
                .asymmetric_roles
                .iter()
                .any(|r| !old.asymmetric_roles.contains(r))
            || self
                .irreflexive_roles
                .iter()
                .any(|r| !old.irreflexive_roles.contains(r))
            || self
                .disjoint_role_pairs
                .iter()
                .any(|p| !old.disjoint_role_pairs.contains(p))
            || self
                .max_cardinality_zero
                .iter()
                .any(|m| !old.max_cardinality_zero.contains(m))
    }

    fn has_new_equality_rules_over(&self, old: &Self) -> bool {
        self.functional_roles
            .iter()
            .any(|r| !old.functional_roles.contains(r))
            || self
                .inverse_functional_roles
                .iter()
                .any(|r| !old.inverse_functional_roles.contains(r))
            || self
                .maxc1_rules
                .iter()
                .any(|r| !old.maxc1_rules.contains(r))
            || self
                .has_key_rules
                .iter()
                .any(|r| !old.has_key_rules.contains(r))
    }
}

/// Lightweight backup of only the tiny TBox/RBox rule tables (never cloning
/// the bulk columnar `class_store` / CSR `role_store`) so cancellation during
/// incremental TBox updates rolls back atomically in `O(|TBox|)`.
#[derive(Clone)]
struct TBoxRuleStateBackup {
    next_synth_concept: u32,
    next_synth_role: u32,
    intersection_def: BTreeMap<ConceptName, Vec<ConceptName>>,
    domain: BTreeMap<RoleName, BTreeSet<ConceptName>>,
    range: BTreeMap<RoleName, BTreeSet<ConceptName>>,
    transitive: BTreeSet<RoleName>,
    symmetric: BTreeSet<RoleName>,
    inverse: BTreeSet<(RoleName, RoleName)>,
    bottom_classes: BTreeSet<ConceptName>,
    disjoint_pairs: BTreeSet<(ConceptName, ConceptName)>,
    one_way_intersections: BTreeMap<ConceptName, Vec<Vec<ConceptName>>>,
    raw_chain_rules: Vec<BinaryChainRule>,
    raw_forall_rules: Vec<ForallRule>,
    raw_exists_rules: Vec<ExistsRule>,
    asymmetric_roles: BTreeSet<RoleName>,
    irreflexive_roles: BTreeSet<RoleName>,
    disjoint_role_pairs: BTreeSet<(RoleName, RoleName)>,
    has_value_rhs: Vec<(ConceptName, RoleName, IndividualName)>,
    has_value_lhs: Vec<(ConceptName, RoleName, IndividualName)>,
    has_value_unsat: BTreeSet<ConceptName>,
    max_cardinality_zero: Vec<(ConceptName, RoleName, Option<ConceptName>)>,
    functional_roles: BTreeSet<RoleName>,
    inverse_functional_roles: BTreeSet<RoleName>,
    raw_maxc1_rules: Vec<MaxCardOneRule>,
    raw_has_key_rules: Vec<HasKeyRule>,
    subclass_seed: FxMap<ConceptName, FxSet<ConceptName>>,
    subprop_seed: FxMap<RoleName, FxSet<RoleName>>,
    source_tbox_axioms: FxMap<Axiom, usize>,
    synth_concept_keys: FxMap<SynthConceptKey, ConceptName>,
    synth_role_keys: FxMap<(RoleName, RoleName), RoleName>,
}

impl TBoxRuleStateBackup {
    fn capture(prog: &RlProgram) -> Self {
        Self {
            next_synth_concept: prog.next_synth_concept,
            next_synth_role: prog.next_synth_role,
            intersection_def: prog.intersection_def.clone(),
            domain: prog.domain.clone(),
            range: prog.range.clone(),
            transitive: prog.transitive.clone(),
            symmetric: prog.symmetric.clone(),
            inverse: prog.inverse.clone(),
            bottom_classes: prog.bottom_classes.clone(),
            disjoint_pairs: prog.disjoint_pairs.clone(),
            one_way_intersections: prog.one_way_intersections.clone(),
            raw_chain_rules: prog.raw_chain_rules.clone(),
            raw_forall_rules: prog.raw_forall_rules.clone(),
            raw_exists_rules: prog.raw_exists_rules.clone(),
            asymmetric_roles: prog.asymmetric_roles.clone(),
            irreflexive_roles: prog.irreflexive_roles.clone(),
            disjoint_role_pairs: prog.disjoint_role_pairs.clone(),
            has_value_rhs: prog.has_value_rhs.clone(),
            has_value_lhs: prog.has_value_lhs.clone(),
            has_value_unsat: prog.has_value_unsat.clone(),
            max_cardinality_zero: prog.max_cardinality_zero.clone(),
            functional_roles: prog.functional_roles.clone(),
            inverse_functional_roles: prog.inverse_functional_roles.clone(),
            raw_maxc1_rules: prog.raw_maxc1_rules.clone(),
            raw_has_key_rules: prog.raw_has_key_rules.clone(),
            subclass_seed: prog.subclass_seed.clone(),
            subprop_seed: prog.subprop_seed.clone(),
            source_tbox_axioms: prog.source_tbox_axioms.clone(),
            synth_concept_keys: prog.synth_concept_keys.clone(),
            synth_role_keys: prog.synth_role_keys.clone(),
        }
    }

    fn restore_into(self, prog: &mut RlProgram) {
        prog.next_synth_concept = self.next_synth_concept;
        prog.next_synth_role = self.next_synth_role;
        prog.intersection_def = self.intersection_def;
        prog.domain = self.domain;
        prog.range = self.range;
        prog.transitive = self.transitive;
        prog.symmetric = self.symmetric;
        prog.inverse = self.inverse;
        prog.bottom_classes = self.bottom_classes;
        prog.disjoint_pairs = self.disjoint_pairs;
        prog.one_way_intersections = self.one_way_intersections;
        prog.raw_chain_rules = self.raw_chain_rules;
        prog.raw_forall_rules = self.raw_forall_rules;
        prog.raw_exists_rules = self.raw_exists_rules;
        prog.asymmetric_roles = self.asymmetric_roles;
        prog.irreflexive_roles = self.irreflexive_roles;
        prog.disjoint_role_pairs = self.disjoint_role_pairs;
        prog.has_value_rhs = self.has_value_rhs;
        prog.has_value_lhs = self.has_value_lhs;
        prog.has_value_unsat = self.has_value_unsat;
        prog.max_cardinality_zero = self.max_cardinality_zero;
        prog.functional_roles = self.functional_roles;
        prog.inverse_functional_roles = self.inverse_functional_roles;
        prog.raw_maxc1_rules = self.raw_maxc1_rules;
        prog.raw_has_key_rules = self.raw_has_key_rules;
        prog.subclass_seed = self.subclass_seed;
        prog.subprop_seed = self.subprop_seed;
        prog.source_tbox_axioms = self.source_tbox_axioms;
        prog.synth_concept_keys = self.synth_concept_keys;
        prog.synth_role_keys = self.synth_role_keys;
        prog.compile_static_rules();
    }
}

fn grow_slots_for_concept(c: &Concept, concept_slots: &mut Vec<bool>, ind_slots: &mut Vec<bool>) {
    match c {
        Concept::Named(cn) if !is_synth_concept(*cn) => {
            let idx = cn.as_u32() as usize;
            if idx >= concept_slots.len() {
                concept_slots.resize(idx + 1, true);
            }
        }
        Concept::Nominal(ind) => {
            let idx = ind.as_u32() as usize;
            if idx >= ind_slots.len() {
                ind_slots.resize(idx + 1, true);
            }
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => {
            grow_slots_for_concept(inner, concept_slots, ind_slots);
        }
        Concept::And(parts) | Concept::Or(parts) => {
            for p in parts {
                grow_slots_for_concept(p, concept_slots, ind_slots);
            }
        }
        _ => {}
    }
}

fn grow_slots_for_axiom(ax: &Axiom, concept_slots: &mut Vec<bool>, ind_slots: &mut Vec<bool>) {
    match ax {
        Axiom::SubClassOf(a, b) => {
            grow_slots_for_concept(a, concept_slots, ind_slots);
            grow_slots_for_concept(b, concept_slots, ind_slots);
        }
        Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
            for c in parts {
                grow_slots_for_concept(c, concept_slots, ind_slots);
            }
        }
        Axiom::ObjectPropertyDomain(_, c)
        | Axiom::ObjectPropertyRange(_, c)
        | Axiom::HasKey(c, _, _) => {
            grow_slots_for_concept(c, concept_slots, ind_slots);
        }
        _ => {}
    }
}

impl RlProgram {
    /// Incrementally apply OWL 2 RL TBox and RBox additions and removals
    /// without re-ingesting or re-saturating unaffected ABox facts.
    ///
    /// Guarantees exact materialized parity with constructing and saturating a
    /// fresh [`RlProgram`] from scratch on the updated ontology.
    pub fn apply_tbox_delta(
        &mut self,
        adds: &[Axiom],
        removes: &[Axiom],
    ) -> Result<RlDeltaOutcome, ReasonerError> {
        self.apply_tbox_delta_with_cancel(adds, removes, None)
    }

    /// Cooperative-cancellation variant of [`Self::apply_tbox_delta`].
    ///
    /// If `cancel` fires, all TBox rule tables, live-store facts, and
    /// equivalence classes are rolled back atomically before returning
    /// [`ReasonerError::Cancelled`].
    pub fn apply_tbox_delta_with_cancel(
        &mut self,
        adds: &[Axiom],
        removes: &[Axiom],
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<RlDeltaOutcome, ReasonerError> {
        if check_cancel(cancel).is_err() {
            return Err(ReasonerError::Cancelled);
        }
        for ax in adds.iter().chain(removes.iter()) {
            if ax.is_abox() {
                return Err(ReasonerError::InvalidArgument(
                    "RlProgram::apply_tbox_delta accepts only non-ABox TBox/RBox axioms; use apply_delta for ABox assertions".to_owned(),
                ));
            }
            if !is_rl_axiom_supported(ax) {
                return Err(ReasonerError::InvalidArgument(
                    "axiom is outside the supported OWL 2 RL fragment".to_owned(),
                ));
            }
        }

        if !self.saturated {
            self.saturate_with_cancel(cancel)
                .map_err(|_| ReasonerError::Cancelled)?;
        }

        // Compute net multiset change over `source_tbox_axioms`.
        let mut tbox_net: FxMap<Axiom, isize> = FxMap::default();
        for ax in adds {
            *tbox_net.entry(ax.clone()).or_default() += 1;
        }
        for ax in removes {
            *tbox_net.entry(ax.clone()).or_default() -= 1;
        }

        let mut count_updates: Vec<(Axiom, usize, usize)> = Vec::new();
        let mut effective_adds: Vec<Axiom> = Vec::new();
        let mut effective_removes: Vec<Axiom> = Vec::new();

        // Keep deterministic order for newly added axioms by scanning `adds`.
        let mut seen_add: FxSet<Axiom> = FxSet::default();
        for ax in adds {
            if !seen_add.insert(ax.clone()) {
                continue;
            }
            let delta = tbox_net.get(ax).copied().unwrap_or(0);
            if delta == 0 {
                continue;
            }
            let old = self.source_tbox_axioms.get(ax).copied().unwrap_or(0);
            let new = old.saturating_add_signed(delta);
            if old != new {
                count_updates.push((ax.clone(), old, new));
                if old == 0 && new > 0 {
                    effective_adds.push(ax.clone());
                } else if old > 0 && new == 0 {
                    effective_removes.push(ax.clone());
                }
            }
        }
        for ax in removes {
            if seen_add.contains(ax) {
                continue;
            }
            if !seen_add.insert(ax.clone()) {
                continue;
            }
            let delta = tbox_net.get(ax).copied().unwrap_or(0);
            if delta == 0 {
                continue;
            }
            let old = self.source_tbox_axioms.get(ax).copied().unwrap_or(0);
            let new = old.saturating_add_signed(delta);
            if old != new {
                count_updates.push((ax.clone(), old, new));
                if old > 0 && new == 0 {
                    effective_removes.push(ax.clone());
                }
            }
        }

        let prev_inconsistent = self.inconsistent;
        if effective_adds.is_empty() && effective_removes.is_empty() {
            // Only pure duplicate-multiplicity changes (`count >= 1` stayed `>= 1`).
            for (ax, _, new) in count_updates {
                if new == 0 {
                    self.source_tbox_axioms.swap_remove(&ax);
                } else {
                    self.source_tbox_axioms.insert(ax, new);
                }
            }
            return Ok(RlDeltaOutcome {
                was_inconsistent: prev_inconsistent,
                now_inconsistent: prev_inconsistent,
                ..RlDeltaOutcome::default()
            });
        }

        // Grow vocabulary slots for any newly introduced non-synthetic concepts/individuals.
        for ax in &effective_adds {
            grow_slots_for_axiom(
                ax,
                &mut self.public_concept_slots,
                &mut self.named_individual_slots,
            );
        }

        // Fast Path 1: Pure TBox/RBox additions (`effective_removes` empty).
        if effective_removes.is_empty() {
            return self.apply_pure_tbox_additions(
                &count_updates,
                &effective_adds,
                prev_inconsistent,
                cancel,
            );
        }

        // Mixed or Removal Path: build post-delta rule tables sharing structural synthetic IDs.
        self.apply_tbox_removal_or_mixed(
            &count_updates,
            &effective_adds,
            &effective_removes,
            prev_inconsistent,
            cancel,
        )
    }

    /// Collect all 1-step consequences derivable by rules present in `target`
    /// that are NOT present in `baseline` (`ΔR = target \ baseline`), scanning
    /// ONLY the predicates mentioned in `ΔR`'s rule bodies against `self`'s live store.
    fn collect_rule_diff_consequences(
        &self,
        target: &CompiledRuleSnapshot,
        baseline: &CompiledRuleSnapshot,
        out_class: &mut Vec<(ConceptName, IndividualName)>,
        out_role: &mut Vec<(RoleName, IndividualName, IndividualName)>,
        out_eq: Option<&mut Vec<(IndividualName, IndividualName)>>,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        let mut steps = 0u64;
        let mut tick = || -> Result<(), crate::cancel::Cancelled> {
            steps += 1;
            if (steps & 255) == 0 {
                check_cancel(cancel)?;
            }
            Ok(())
        };

        // 1. `cax-sco`: (sub, sup) ∈ target.subclass_pairs \ baseline.subclass_pairs.
        for &(sub, sup) in &target.subclass_pairs {
            if baseline.subclass_pairs.contains(&(sub, sup)) {
                continue;
            }
            tick()?;
            if let Some(members) = self.class_store.concept_members(sub) {
                for raw in members.iter() {
                    out_class.push((sup, IndividualName::from_raw(raw)));
                }
            }
        }

        // 2. `prp-spo1`: (p, q) ∈ target.subprop_pairs \ baseline.subprop_pairs.
        for &(p, q) in &target.subprop_pairs {
            if baseline.subprop_pairs.contains(&(p, q)) {
                continue;
            }
            tick()?;
            if let Some(store) = self.role_store.role(p) {
                store.for_each_live_pair(|a, b| {
                    out_role.push((q, IndividualName::from_raw(a), IndividualName::from_raw(b)));
                });
            }
        }

        // 3. `cls-int1`: new/removed intersection rules.
        for (head, conjuncts) in &target.intersection_rules {
            if baseline
                .intersection_rules
                .contains(&(*head, conjuncts.clone()))
                || conjuncts.is_empty()
            {
                continue;
            }
            tick()?;
            // Pick the conjunct with the smallest cardinality to drive the scan.
            let mut best_c = conjuncts[0];
            let mut best_len = self
                .class_store
                .concept_members(best_c)
                .map_or(0, |bs| bs.len());
            for &d in &conjuncts[1..] {
                let len = self
                    .class_store
                    .concept_members(d)
                    .map_or(0, |bs| bs.len());
                if len < best_len {
                    best_len = len;
                    best_c = d;
                }
            }
            if best_len == 0 {
                continue;
            }
            if let Some(members) = self.class_store.concept_members(best_c) {
                for raw in members.iter() {
                    let ind = IndividualName::from_raw(raw);
                    if conjuncts
                        .iter()
                        .all(|&d| d == best_c || self.class_store.contains_live(d, ind))
                    {
                        out_class.push((*head, ind));
                    }
                }
            }
        }

        // 4. `prp-dom`: (r, c)
        for &(r, c) in &target.domain_pairs {
            if baseline.domain_pairs.contains(&(r, c)) {
                continue;
            }
            tick()?;
            if let Some(store) = self.role_store.role(r) {
                store.for_each_live_pair(|a, _| {
                    out_class.push((c, IndividualName::from_raw(a)));
                });
            }
        }

        // 5. `prp-rng`: (r, c)
        for &(r, c) in &target.range_pairs {
            if baseline.range_pairs.contains(&(r, c)) {
                continue;
            }
            tick()?;
            if let Some(store) = self.role_store.role(r) {
                store.for_each_live_pair(|_, b| {
                    out_class.push((c, IndividualName::from_raw(b)));
                });
            }
        }

        // 6. `prp-symp`: r
        for &r in &target.symmetric_roles {
            if baseline.symmetric_roles.contains(&r) {
                continue;
            }
            tick()?;
            if let Some(store) = self.role_store.role(r) {
                store.for_each_live_pair(|a, b| {
                    out_role.push((r, IndividualName::from_raw(b), IndividualName::from_raw(a)));
                });
            }
        }

        // 7. `prp-inv1/2`: (p, q)
        for &(p, q) in &target.inverse_pairs {
            if baseline.inverse_pairs.contains(&(p, q)) {
                continue;
            }
            tick()?;
            if let Some(store) = self.role_store.role(p) {
                store.for_each_live_pair(|a, b| {
                    out_role.push((q, IndividualName::from_raw(b), IndividualName::from_raw(a)));
                });
            }
        }

        // 8. `prp-trp` & `prp-spo2` binary role composition: left(x, y) ∧ right(y, z) -> head(x, z).
        for &rule in &target.binary_chain_rules {
            if baseline.binary_chain_rules.contains(&rule) {
                continue;
            }
            tick()?;
            let (Some(ls), Some(rs)) = (
                self.role_store.role(rule.left),
                self.role_store.role(rule.right),
            ) else {
                continue;
            };
            if ls.live_edge_count() <= rs.live_edge_count() {
                ls.for_each_live_pair(|x, y| {
                    rs.for_each_target(y, |z| {
                        out_role.push((
                            rule.head,
                            IndividualName::from_raw(x),
                            IndividualName::from_raw(z),
                        ));
                    });
                });
            } else {
                rs.for_each_live_pair(|y, z| {
                    ls.for_each_source(y, |x| {
                        out_role.push((
                            rule.head,
                            IndividualName::from_raw(x),
                            IndividualName::from_raw(z),
                        ));
                    });
                });
            }
        }

        // 9. `cls-avf`: class(x) ∧ role(x, y) -> target(y).
        for &rule in &target.forall_rules {
            if baseline.forall_rules.contains(&rule) {
                continue;
            }
            tick()?;
            let (Some(cls_bs), Some(rs)) = (
                self.class_store.concept_members(rule.class),
                self.role_store.role(rule.role),
            ) else {
                continue;
            };
            if cls_bs.len() <= rs.live_edge_count() {
                for x_raw in cls_bs.iter() {
                    rs.for_each_target(x_raw, |y_raw| {
                        out_class.push((rule.target, IndividualName::from_raw(y_raw)));
                    });
                }
            } else {
                rs.for_each_live_pair(|x_raw, y_raw| {
                    if self
                        .class_store
                        .contains_live(rule.class, IndividualName::from_raw(x_raw))
                    {
                        out_class.push((rule.target, IndividualName::from_raw(y_raw)));
                    }
                });
            }
        }

        // 10. `cls-svf1/2`: role(x, y) [∧ filler(y)] -> head(x).
        for &rule in &target.exists_rules {
            if baseline.exists_rules.contains(&rule) {
                continue;
            }
            tick()?;
            let Some(rs) = self.role_store.role(rule.role) else {
                continue;
            };
            match rule.filler {
                None => {
                    rs.for_each_live_pair(|x_raw, _| {
                        out_class.push((rule.head, IndividualName::from_raw(x_raw)));
                    });
                }
                Some(filler) => {
                    let Some(f_bs) = self.class_store.concept_members(filler) else {
                        continue;
                    };
                    if f_bs.len() <= rs.live_edge_count() {
                        for y_raw in f_bs.iter() {
                            rs.for_each_source(y_raw, |x_raw| {
                                out_class.push((rule.head, IndividualName::from_raw(x_raw)));
                            });
                        }
                    } else {
                        rs.for_each_live_pair(|x_raw, y_raw| {
                            if self
                                .class_store
                                .contains_live(filler, IndividualName::from_raw(y_raw))
                            {
                                out_class.push((rule.head, IndividualName::from_raw(x_raw)));
                            }
                        });
                    }
                }
            }
        }

        // 11. `cls-hv1`: C(x) -> R(x, rep(a)).
        for &(c, r, a) in &target.has_value_rhs {
            if baseline.has_value_rhs.contains(&(c, r, a)) {
                continue;
            }
            tick()?;
            let ra = self.rep(a);
            if let Some(members) = self.class_store.concept_members(c) {
                for x_raw in members.iter() {
                    out_role.push((r, IndividualName::from_raw(x_raw), ra));
                }
            }
        }

        // 12. `cls-hv2`: R(x, rep(a)) -> C(x).
        for &(c, r, a) in &target.has_value_lhs {
            if baseline.has_value_lhs.contains(&(c, r, a)) {
                continue;
            }
            tick()?;
            let ra = self.rep(a);
            if let Some(rs) = self.role_store.role(r) {
                rs.for_each_source(ra.as_u32(), |x_raw| {
                    out_class.push((c, IndividualName::from_raw(x_raw)));
                });
            }
        }

        // 13. Newly added equality-generating rules (only when `out_eq` is requested).
        if let Some(eq_out) = out_eq {
            // 13a. `prp-fp`: FunctionalObjectProperty(r)
            for &r in &target.functional_roles {
                if baseline.functional_roles.contains(&r) {
                    continue;
                }
                tick()?;
                if let Some(rs) = self.role_store.role(r) {
                    let mut first_by_subj: FxMap<u32, u32> = FxMap::default();
                    rs.for_each_live_pair(|x, y| {
                        if let Some(&y0) = first_by_subj.get(&x) {
                            if y0 != y {
                                eq_out.push((
                                    IndividualName::from_raw(y0),
                                    IndividualName::from_raw(y),
                                ));
                            }
                        } else {
                            first_by_subj.insert(x, y);
                        }
                    });
                }
            }

            // 13b. `prp-ifp`: InverseFunctionalObjectProperty(r)
            for &r in &target.inverse_functional_roles {
                if baseline.inverse_functional_roles.contains(&r) {
                    continue;
                }
                tick()?;
                if let Some(rs) = self.role_store.role(r) {
                    let mut first_by_obj: FxMap<u32, u32> = FxMap::default();
                    rs.for_each_live_pair(|x, y| {
                        if let Some(&x0) = first_by_obj.get(&y) {
                            if x0 != x {
                                eq_out.push((
                                    IndividualName::from_raw(x0),
                                    IndividualName::from_raw(x),
                                ));
                            }
                        } else {
                            first_by_obj.insert(y, x);
                        }
                    });
                }
            }

            // 13c. `cls-maxc1` / `cls-maxqc1`
            for &rule in &target.maxc1_rules {
                if baseline.maxc1_rules.contains(&rule) {
                    continue;
                }
                tick()?;
                let (Some(cls_bs), Some(rs)) = (
                    self.class_store.concept_members(rule.class),
                    self.role_store.role(rule.role),
                ) else {
                    continue;
                };
                for x_raw in cls_bs.iter() {
                    if rs.degree_fwd(x_raw) < 2 {
                        continue;
                    }
                    let mut first_y: Option<IndividualName> = None;
                    rs.for_each_target(x_raw, |y_raw| {
                        let y = IndividualName::from_raw(y_raw);
                        if rule
                            .filler
                            .is_none_or(|f| self.class_store.contains_live(f, y))
                        {
                            if let Some(y0) = first_y {
                                eq_out.push((y0, y));
                            } else {
                                first_y = Some(y);
                            }
                        }
                    });
                }
            }

            // 13d. `cls-key` (`HasKey`)
            for rule in &target.has_key_rules {
                if baseline.has_key_rules.contains(rule) {
                    continue;
                }
                tick()?;
                if let Some(cls_bs) = self.class_store.concept_members(rule.class) {
                    for x_raw in cls_bs.iter() {
                        self.trigger_has_key_for_individual(
                            rule,
                            IndividualName::from_raw(x_raw),
                            eq_out,
                        );
                    }
                }
            }
        }

        Ok(())
    }

    /// Monotonic pure-addition TBox/RBox fast path: scans ONLY predicates
    /// referenced by newly compiled rules `ΔR⁺ = R_new \ R_old`.
    fn apply_pure_tbox_additions(
        &mut self,
        count_updates: &[(Axiom, usize, usize)],
        effective_adds: &[Axiom],
        prev_inconsistent: bool,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<RlDeltaOutcome, ReasonerError> {
        let old_snap = CompiledRuleSnapshot::capture(self);
        let backup = cancel.map(|_| TBoxRuleStateBackup::capture(self));
        let equiv_snap = cancel.map(|_| self.equiv.clone());
        let pre_diff_clash_count = self.active_diff_clash_count;
        let mut undo_log: Option<Vec<DeltaUndoOp>> = cancel.map(|_| Vec::new());

        // Commit multiset updates and absorb newly added TBox/RBox axioms.
        for (ax, _, new) in count_updates {
            if *new == 0 {
                self.source_tbox_axioms.swap_remove(ax);
            } else {
                self.source_tbox_axioms.insert(ax.clone(), *new);
            }
        }
        for ax in effective_adds {
            self.absorb_tbox_axiom(ax);
        }
        self.compile_static_rules();

        let new_snap = CompiledRuleSnapshot::capture(self);

        let mut seed_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut seed_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut seed_eq: Vec<(IndividualName, IndividualName)> = Vec::new();

        if self
            .collect_rule_diff_consequences(
                &new_snap,
                &old_snap,
                &mut seed_class,
                &mut seed_role,
                Some(&mut seed_eq),
                cancel,
            )
            .is_err()
        {
            if let Some(b) = backup {
                b.restore_into(self);
            }
            return Err(ReasonerError::Cancelled);
        }

        let mut pending_class: VecDeque<(ConceptName, IndividualName)> =
            VecDeque::with_capacity(seed_class.len());
        let mut pending_role: VecDeque<(RoleName, IndividualName, IndividualName)> =
            VecDeque::with_capacity(seed_role.len());
        let mut inserted_class: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        let mut inserted_role: FxSet<(RoleName, IndividualName, IndividualName)> = FxSet::default();
        let mut pre_merge = PreMergeSnapshot::default();

        // Apply equality merges triggered directly by newly added equality rules first.
        seed_eq.sort_unstable();
        seed_eq.dedup();
        for (a, b) in seed_eq {
            self.merge_individuals(
                a,
                b,
                &mut pending_class,
                &mut pending_role,
                Some(&mut inserted_class),
                Some(&mut inserted_role),
                undo_log.as_mut(),
                Some(&mut pre_merge),
            );
        }

        // Seed newly derived class and role tuples.
        for (c, a) in seed_class {
            let ra = self.rep(a);
            if self.insert_class_live(c, ra) {
                if let Some(log) = undo_log.as_mut() {
                    log.push(DeltaUndoOp::AddedClass(c, ra));
                }
                pending_class.push_back((c, ra));
                inserted_class.insert((c, ra));
            }
        }
        for (r, a, b) in seed_role {
            let ra = self.rep(a);
            let rb = self.rep(b);
            if self.insert_role_live(r, ra, rb) {
                if let Some(log) = undo_log.as_mut() {
                    log.push(DeltaUndoOp::AddedRole(r, ra, rb));
                }
                pending_role.push_back((r, ra, rb));
                inserted_role.insert((r, ra, rb));
            }
        }

        // Run semi-naive saturation to fixpoint.
        if self
            .saturate_queues(
                &mut pending_class,
                &mut pending_role,
                Some(&mut inserted_class),
                Some(&mut inserted_role),
                undo_log.as_mut(),
                Some(&mut pre_merge),
                cancel,
            )
            .is_err()
        {
            self.rollback_pure_tbox_add(undo_log, equiv_snap, pre_diff_clash_count, backup, prev_inconsistent);
            return Err(ReasonerError::Cancelled);
        }

        // Update inconsistency flag.
        if !prev_inconsistent {
            if new_snap.has_new_clash_constraints_over(&old_snap) {
                self.recompute_inconsistent();
            } else {
                let net_added_class_canon: Vec<(ConceptName, IndividualName)> = inserted_class
                    .iter()
                    .map(|&(c, a)| (c, self.rep(a)))
                    .collect();
                let net_added_role_canon: Vec<(RoleName, IndividualName, IndividualName)> =
                    inserted_role
                        .iter()
                        .map(|&(r, a, b)| (r, self.rep(a), self.rep(b)))
                        .collect();
                if !net_added_class_canon.is_empty() || !net_added_role_canon.is_empty() {
                    self.inconsistent =
                        self.detect_clash_for_added(&net_added_class_canon, &net_added_role_canon);
                }
                if !self.inconsistent
                    && !pre_merge.classes.is_empty()
                    && self.has_different_individuals_clash()
                {
                    self.inconsistent = true;
                }
            }
        }

        // Refresh Stage 3 `ObjectHasValue` TBox closure when needed.
        if !self.inconsistent && !self.has_value_rhs.is_empty() {
            self.has_value_unsat.clear();
            if self.probe_has_value_tbox_closure(cancel).is_err() {
                self.rollback_pure_tbox_add(
                    undo_log,
                    equiv_snap,
                    pre_diff_clash_count,
                    backup,
                    prev_inconsistent,
                );
                return Err(ReasonerError::Cancelled);
            }
        }

        // Project exact public diffs across equivalence-class members.
        let (net_added_class, net_added_role) =
            self.project_monotonic_public_diffs(&inserted_class, &inserted_role, &pre_merge);

        RL_FBF_DELTA_COUNT.fetch_add(1, Ordering::Relaxed);
        self.role_store.maybe_compact_all();

        Ok(RlDeltaOutcome {
            overdeleted_class: 0,
            overdeleted_role: 0,
            rederived_class: 0,
            rederived_role: 0,
            net_added_class,
            net_removed_class: Vec::new(),
            net_added_role,
            net_removed_role: Vec::new(),
            was_inconsistent: prev_inconsistent,
            now_inconsistent: self.inconsistent,
        })
    }

    fn rollback_pure_tbox_add(
        &mut self,
        undo_log: Option<Vec<DeltaUndoOp>>,
        equiv_snap: Option<EquivTable>,
        pre_diff_clash_count: usize,
        backup: Option<TBoxRuleStateBackup>,
        prev_inconsistent: bool,
    ) {
        if let Some(log) = undo_log {
            for op in log.into_iter().rev() {
                match op {
                    DeltaUndoOp::AddedClass(c, a) => {
                        self.remove_class_live(c, a);
                    }
                    DeltaUndoOp::RemovedClass(c, a) => {
                        self.insert_class_live(c, a);
                    }
                    DeltaUndoOp::AddedRole(r, a, b) => {
                        self.remove_role_live(r, a, b);
                    }
                    DeltaUndoOp::RemovedRole(r, a, b) => {
                        self.insert_role_live(r, a, b);
                    }
                }
            }
        }
        if let Some(snap) = equiv_snap {
            self.equiv = snap;
        }
        self.active_diff_clash_count = pre_diff_clash_count;
        if let Some(b) = backup {
            b.restore_into(self);
        }
        self.inconsistent = prev_inconsistent;
    }

    #[allow(clippy::type_complexity)]
    fn project_monotonic_public_diffs(
        &self,
        inserted_class: &FxSet<(ConceptName, IndividualName)>,
        inserted_role: &FxSet<(RoleName, IndividualName, IndividualName)>,
        pre_merge: &PreMergeSnapshot,
    ) -> (
        Vec<(ConceptName, IndividualName)>,
        Vec<(RoleName, IndividualName, IndividualName)>,
    ) {
        let mut net_added_class_set: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        for (m, old_cls) in &pre_merge.classes {
            let new_rep = self.rep(*m);
            self.class_store.for_each_class_of(new_rep, |c| {
                if !is_synth_concept(c) && !old_cls.contains(&c) {
                    net_added_class_set.insert((c, *m));
                }
            });
        }
        for &(c, rep) in inserted_class {
            if is_synth_concept(c) {
                continue;
            }
            let cur_rep = self.rep(rep);
            if let Some(members) = self.equiv.members_slice(cur_rep) {
                for &m in members {
                    if !pre_merge.classes.contains_key(&m) {
                        net_added_class_set.insert((c, m));
                    }
                }
            } else if !pre_merge.classes.contains_key(&cur_rep) {
                net_added_class_set.insert((c, cur_rep));
            }
        }
        let mut net_added_class: Vec<_> = net_added_class_set.into_iter().collect();
        net_added_class.sort_unstable();

        let mut net_added_role_set: FxSet<(RoleName, IndividualName, IndividualName)> =
            FxSet::default();
        for &(r, a, b) in inserted_role {
            if is_synth_role(r) {
                continue;
            }
            let ra = self.rep(a);
            let rb = self.rep(b);
            let ma_slice = self
                .equiv
                .members_slice(ra)
                .unwrap_or(std::slice::from_ref(&ra));
            let mb_slice = self
                .equiv
                .members_slice(rb)
                .unwrap_or(std::slice::from_ref(&rb));
            for &ma in ma_slice {
                for &mb in mb_slice {
                    if !pre_merge.pre_roles.contains(&(r, ma, mb)) {
                        net_added_role_set.insert((r, ma, mb));
                    }
                }
            }
        }
        if !pre_merge.classes.is_empty() {
            let mut merged_reps: FxSet<IndividualName> = FxSet::default();
            for &m in pre_merge.classes.keys() {
                merged_reps.insert(self.rep(m));
            }
            for (r, store) in self.role_store.iter_roles() {
                if is_synth_role(r) || store.is_empty_live() {
                    continue;
                }
                for &rep in &merged_reps {
                    let members = self.equiv.members_slice(rep).unwrap_or(&[]);
                    store.for_each_target(rep.as_u32(), |b_raw| {
                        let rb = IndividualName::from_raw(b_raw);
                        let b_ms = self
                            .equiv
                            .members_slice(rb)
                            .unwrap_or(std::slice::from_ref(&rb));
                        for &ma in members {
                            for &mb in b_ms {
                                if !pre_merge.pre_roles.contains(&(r, ma, mb)) {
                                    net_added_role_set.insert((r, ma, mb));
                                }
                            }
                        }
                    });
                    store.for_each_source(rep.as_u32(), |a_raw| {
                        let ra = IndividualName::from_raw(a_raw);
                        let a_ms = self
                            .equiv
                            .members_slice(ra)
                            .unwrap_or(std::slice::from_ref(&ra));
                        for &mb in members {
                            for &ma in a_ms {
                                if !pre_merge.pre_roles.contains(&(r, ma, mb)) {
                                    net_added_role_set.insert((r, ma, mb));
                                }
                            }
                        }
                    });
                }
            }
        }
        let mut net_added_role: Vec<_> = net_added_role_set.into_iter().collect();
        net_added_role.sort_unstable();

        (net_added_class, net_added_role)
    }

    /// Build a TBox-only [`RlProgram`] from `source_tbox_axioms`, reusing
    /// `self`'s structural synthetic concept/role hash-consing tables so
    /// surviving complex axioms retain identical synthetic IDs.
    fn build_tbox_only_carrier(
        &self,
        post_tbox_axioms: &FxMap<Axiom, usize>,
        effective_adds: &[Axiom],
    ) -> RlProgram {
        let mut carrier = RlProgram {
            public_concept_slots: self.public_concept_slots.clone(),
            named_individual_slots: self.named_individual_slots.clone(),
            next_synth_concept: self.next_synth_concept,
            next_synth_role: self.next_synth_role,
            synth_concept_keys: self.synth_concept_keys.clone(),
            synth_role_keys: self.synth_role_keys.clone(),
            source_tbox_axioms: post_tbox_axioms.clone(),
            ..RlProgram::default()
        };
        let add_set: FxSet<&Axiom> = effective_adds.iter().collect();
        // Absorb surviving axioms first (all their synthetic IDs already exist in the cache),
        // then absorb newly added axioms in deterministic slice order.
        for (ax, &cnt) in post_tbox_axioms {
            if cnt > 0 && !add_set.contains(ax) {
                carrier.absorb_tbox_axiom(ax);
            }
        }
        for ax in effective_adds {
            if post_tbox_axioms.get(ax).copied().unwrap_or(0) > 0 {
                carrier.absorb_tbox_axiom(ax);
            }
        }
        carrier.compile_static_rules();
        carrier
    }

    /// Copy only TBox/RBox rule tables & compiled trigger indexes from `carrier`
    /// onto `self`, leaving `class_store`, `role_store`, `equiv`, and explicit
    /// `SameIndividual`/`DifferentIndividuals` stores completely untouched.
    fn install_tbox_rules_from(&mut self, carrier: RlProgram) {
        self.next_synth_concept = carrier.next_synth_concept;
        self.next_synth_role = carrier.next_synth_role;
        self.intersection_def = carrier.intersection_def;
        self.domain = carrier.domain;
        self.range = carrier.range;
        self.transitive = carrier.transitive;
        self.symmetric = carrier.symmetric;
        self.inverse = carrier.inverse;
        self.bottom_classes = carrier.bottom_classes;
        self.disjoint_pairs = carrier.disjoint_pairs;
        self.one_way_intersections = carrier.one_way_intersections;
        self.raw_chain_rules = carrier.raw_chain_rules;
        self.raw_forall_rules = carrier.raw_forall_rules;
        self.raw_exists_rules = carrier.raw_exists_rules;
        self.asymmetric_roles = carrier.asymmetric_roles;
        self.irreflexive_roles = carrier.irreflexive_roles;
        self.disjoint_role_pairs = carrier.disjoint_role_pairs;
        self.has_value_rhs = carrier.has_value_rhs;
        self.has_value_lhs = carrier.has_value_lhs;
        self.has_value_unsat.clear();
        self.max_cardinality_zero = carrier.max_cardinality_zero;
        self.functional_roles = carrier.functional_roles;
        self.inverse_functional_roles = carrier.inverse_functional_roles;
        self.raw_maxc1_rules = carrier.raw_maxc1_rules;
        self.raw_has_key_rules = carrier.raw_has_key_rules;
        self.subclass_seed = carrier.subclass_seed;
        self.subprop_seed = carrier.subprop_seed;
        self.source_tbox_axioms = carrier.source_tbox_axioms;
        self.synth_concept_keys = carrier.synth_concept_keys;
        self.synth_role_keys = carrier.synth_role_keys;
        // Recompile static trigger & reverse indexes (preserves existing `explicit_diff_axioms` clash index).
        self.compile_static_rules();
    }

    /// Rule-DRed TBox/RBox removal and mixed add+remove incremental update.
    fn apply_tbox_removal_or_mixed(
        &mut self,
        count_updates: &[(Axiom, usize, usize)],
        effective_adds: &[Axiom],
        _effective_removes: &[Axiom],
        prev_inconsistent: bool,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<RlDeltaOutcome, ReasonerError> {
        let old_snap = CompiledRuleSnapshot::capture(self);

        let mut post_tbox = self.source_tbox_axioms.clone();
        for (ax, _, new) in count_updates {
            if *new == 0 {
                post_tbox.swap_remove(ax);
            } else {
                post_tbox.insert(ax.clone(), *new);
            }
        }

        let carrier = self.build_tbox_only_carrier(&post_tbox, effective_adds);
        let new_snap = CompiledRuleSnapshot::capture(&carrier);

        // If an equality-generating rule was removed while merged individuals exist,
        // or a mixed batch both removes rules AND adds new equality-generating rules,
        // run atomic in-memory re-saturation from the explicit store (zero text parsing).
        let removed_eq_rule = old_snap.has_new_equality_rules_over(&new_snap);
        let added_eq_rule = new_snap.has_new_equality_rules_over(&old_snap);
        if (removed_eq_rule && !self.equiv.is_empty()) || added_eq_rule {
            return self.resaturate_after_tbox_swap(carrier, prev_inconsistent, cancel);
        }

        // Step 1 (D-step seed under R_old): collect 1-step consequences of every
        // rule in `ΔR⁻ = R_old \ R_new`, plus all live facts on disappeared
        // synthetic concepts/roles.
        let mut raw_del_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut raw_del_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        self.collect_rule_diff_consequences(
            &old_snap,
            &new_snap,
            &mut raw_del_class,
            &mut raw_del_role,
            None,
            cancel,
        )
        .map_err(|_| ReasonerError::Cancelled)?;

        // Also seed all live facts on synthetic predicates that disappeared from `new_snap`.
        for (c, members) in self.class_store.iter_concepts() {
            if is_synth_concept(c) && !new_snap.active_synth_concepts.contains(&c) {
                for raw in members.iter() {
                    raw_del_class.push((c, IndividualName::from_raw(raw)));
                }
            }
        }
        for (r, store) in self.role_store.iter_roles() {
            if is_synth_role(r) && !new_snap.active_synth_roles.contains(&r) {
                store.for_each_live_pair(|a, b| {
                    raw_del_role.push((r, IndividualName::from_raw(a), IndividualName::from_raw(b)));
                });
            }
        }

        // Step 2 (Forward D-step cone under R_old, protecting ONLY explicit ABox facts).
        let mut overdeleted_class: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        let mut overdeleted_role: FxSet<(RoleName, IndividualName, IndividualName)> =
            FxSet::default();
        let mut del_class_q: VecDeque<(ConceptName, IndividualName)> = VecDeque::new();
        let mut del_role_q: VecDeque<(RoleName, IndividualName, IndividualName)> = VecDeque::new();

        for (c, a) in raw_del_class {
            if self.class_store.contains_live(c, a)
                && !self.has_explicit_class_for_rep(c, a)
                && overdeleted_class.insert((c, a))
            {
                del_class_q.push_back((c, a));
            }
        }
        for (r, a, b) in raw_del_role {
            if self.role_store.contains_live(r, a, b)
                && !self.has_explicit_role_for_rep(r, a, b)
                && overdeleted_role.insert((r, a, b))
            {
                del_role_q.push_back((r, a, b));
            }
        }

        self.compute_tbox_overdeletion_cone(
            &mut del_class_q,
            &mut del_role_q,
            &mut overdeleted_class,
            &mut overdeleted_role,
            cancel,
        )
        .map_err(|_| ReasonerError::Cancelled)?;

        // Soundness guard for surviving equality-generating rules: if merged
        // individuals exist AND any over-deleted fact touches a surviving
        // equality-generating rule premise, those merges might lose support.
        if !self.equiv.is_empty()
            && self.has_equality_generating_rules()
            && self.overdeletion_touches_equality(&overdeleted_class, &overdeleted_role)
        {
            return self.resaturate_after_tbox_swap(carrier, prev_inconsistent, cancel);
        }

        if check_cancel(cancel).is_err() {
            return Err(ReasonerError::Cancelled);
        }

        let backup = cancel.map(|_| TBoxRuleStateBackup::capture(self));

        // Step 3: Strip `D` from live stores and install `R_new`.
        for &(c, a) in &overdeleted_class {
            self.remove_class_live(c, a);
        }
        for &(r, a, b) in &overdeleted_role {
            self.remove_role_live(r, a, b);
        }
        self.install_tbox_rules_from(carrier);

        // Step 4 (B-step under `R_new`): test every over-deleted fact for 1-step
        // re-derivation from surviving `M \ D` (Rayon-parallel for large cones).
        const PARALLEL_BSTEP_THRESHOLD: usize = 4096;
        let mut to_restore_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut to_restore_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();

        if overdeleted_class.len() + overdeleted_role.len() >= PARALLEL_BSTEP_THRESHOLD {
            let cls_slice: Vec<(ConceptName, IndividualName)> =
                overdeleted_class.iter().copied().collect();
            let role_slice: Vec<(RoleName, IndividualName, IndividualName)> =
                overdeleted_role.iter().copied().collect();
            let cls_res: Result<Vec<Option<(ConceptName, IndividualName)>>, crate::cancel::Cancelled> =
                cls_slice
                    .par_iter()
                    .enumerate()
                    .map(|(i, &(c, a))| {
                        if (i & 255) == 0 {
                            check_cancel(cancel)?;
                        }
                        Ok(self.can_rederive_class_one_step(c, a).then_some((c, a)))
                    })
                    .collect();
            type RoleRestoreRes = Result<
                Vec<Option<(RoleName, IndividualName, IndividualName)>>,
                crate::cancel::Cancelled,
            >;
            let role_res: RoleRestoreRes = if cls_res.is_ok() {
                role_slice
                    .par_iter()
                    .enumerate()
                    .map(|(i, &(r, a, b))| {
                        if (i & 255) == 0 {
                            check_cancel(cancel)?;
                        }
                        Ok(self
                            .can_rederive_role_one_step(r, a, b)
                            .then_some((r, a, b)))
                    })
                    .collect()
            } else {
                Err(crate::cancel::Cancelled)
            };
            match (cls_res, role_res) {
                (Ok(cv), Ok(rv)) => {
                    to_restore_class.extend(cv.into_iter().flatten());
                    to_restore_role.extend(rv.into_iter().flatten());
                }
                _ => {
                    self.rollback_tbox_dred(
                        backup,
                        &overdeleted_class,
                        &overdeleted_role,
                        &FxSet::default(),
                        &FxSet::default(),
                        prev_inconsistent,
                    );
                    return Err(ReasonerError::Cancelled);
                }
            }
        } else {
            let mut steps = 0u64;
            for &(c, a) in &overdeleted_class {
                if (steps & 255) == 0 && check_cancel(cancel).is_err() {
                    self.rollback_tbox_dred(
                        backup,
                        &overdeleted_class,
                        &overdeleted_role,
                        &FxSet::default(),
                        &FxSet::default(),
                        prev_inconsistent,
                    );
                    return Err(ReasonerError::Cancelled);
                }
                steps += 1;
                if self.can_rederive_class_one_step(c, a) {
                    to_restore_class.push((c, a));
                }
            }
            for &(r, a, b) in &overdeleted_role {
                if (steps & 255) == 0 && check_cancel(cancel).is_err() {
                    self.rollback_tbox_dred(
                        backup,
                        &overdeleted_class,
                        &overdeleted_role,
                        &FxSet::default(),
                        &FxSet::default(),
                        prev_inconsistent,
                    );
                    return Err(ReasonerError::Cancelled);
                }
                steps += 1;
                if self.can_rederive_role_one_step(r, a, b) {
                    to_restore_role.push((r, a, b));
                }
            }
        }

        let rederived_class = to_restore_class.len();
        let rederived_role = to_restore_role.len();

        // Step 5 (F-step under `R_new`): restore B-step facts, seed `ΔR⁺` over
        // surviving `M \ D`, and saturate forward to fixpoint.
        let mut seed_add_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut seed_add_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        if !effective_adds.is_empty()
            && self
                .collect_rule_diff_consequences(
                    &new_snap,
                    &old_snap,
                    &mut seed_add_class,
                    &mut seed_add_role,
                    None,
                    cancel,
                )
                .is_err()
        {
            self.rollback_tbox_dred(
                backup,
                &overdeleted_class,
                &overdeleted_role,
                &FxSet::default(),
                &FxSet::default(),
                prev_inconsistent,
            );
            return Err(ReasonerError::Cancelled);
        }

        let mut pending_class: VecDeque<(ConceptName, IndividualName)> =
            VecDeque::with_capacity(to_restore_class.len() + seed_add_class.len());
        let mut pending_role: VecDeque<(RoleName, IndividualName, IndividualName)> =
            VecDeque::with_capacity(to_restore_role.len() + seed_add_role.len());
        let mut inserted_class: FxSet<(ConceptName, IndividualName)> = FxSet::default();
        let mut inserted_role: FxSet<(RoleName, IndividualName, IndividualName)> = FxSet::default();

        for (c, a) in to_restore_class.into_iter().chain(seed_add_class) {
            let ra = self.rep(a);
            if self.insert_class_live(c, ra) {
                pending_class.push_back((c, ra));
                inserted_class.insert((c, ra));
            }
        }
        for (r, a, b) in to_restore_role.into_iter().chain(seed_add_role) {
            let ra = self.rep(a);
            let rb = self.rep(b);
            if self.insert_role_live(r, ra, rb) {
                pending_role.push_back((r, ra, rb));
                inserted_role.insert((r, ra, rb));
            }
        }

        if self
            .saturate_queues(
                &mut pending_class,
                &mut pending_role,
                Some(&mut inserted_class),
                Some(&mut inserted_role),
                None,
                None,
                cancel,
            )
            .is_err()
        {
            self.rollback_tbox_dred(
                backup,
                &overdeleted_class,
                &overdeleted_role,
                &inserted_class,
                &inserted_role,
                prev_inconsistent,
            );
            return Err(ReasonerError::Cancelled);
        }

        // Step 6: Compute exact public diffs.
        let mut net_added_class_all: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut net_added_class_public: Vec<(ConceptName, IndividualName)> = Vec::new();
        for &(c, a) in &inserted_class {
            if !overdeleted_class.contains(&(c, a)) {
                net_added_class_all.push((c, a));
                if !is_synth_concept(c) {
                    if let Some(members) = self.equiv.members_slice(a) {
                        for &m in members {
                            net_added_class_public.push((c, m));
                        }
                    } else {
                        net_added_class_public.push((c, a));
                    }
                }
            }
        }
        let mut net_removed_class_public: Vec<(ConceptName, IndividualName)> = Vec::new();
        for &(c, a) in &overdeleted_class {
            if !inserted_class.contains(&(c, a)) && !is_synth_concept(c) {
                if let Some(members) = self.equiv.members_slice(a) {
                    for &m in members {
                        net_removed_class_public.push((c, m));
                    }
                } else {
                    net_removed_class_public.push((c, a));
                }
            }
        }
        let mut net_added_role_all: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut net_added_role_public: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        for &(r, a, b) in &inserted_role {
            if !overdeleted_role.contains(&(r, a, b)) {
                net_added_role_all.push((r, a, b));
                if !is_synth_role(r) {
                    let ma = self
                        .equiv
                        .members_slice(a)
                        .unwrap_or(std::slice::from_ref(&a));
                    let mb = self
                        .equiv
                        .members_slice(b)
                        .unwrap_or(std::slice::from_ref(&b));
                    for &u in ma {
                        for &v in mb {
                            net_added_role_public.push((r, u, v));
                        }
                    }
                }
            }
        }
        let mut net_removed_role_public: Vec<(RoleName, IndividualName, IndividualName)> =
            Vec::new();
        for &(r, a, b) in &overdeleted_role {
            if !inserted_role.contains(&(r, a, b)) && !is_synth_role(r) {
                let ma = self
                    .equiv
                    .members_slice(a)
                    .unwrap_or(std::slice::from_ref(&a));
                let mb = self
                    .equiv
                    .members_slice(b)
                    .unwrap_or(std::slice::from_ref(&b));
                for &u in ma {
                    for &v in mb {
                        net_removed_role_public.push((r, u, v));
                    }
                }
            }
        }
        net_added_class_public.sort_unstable();
        net_removed_class_public.sort_unstable();
        net_added_role_public.sort_unstable();
        net_removed_role_public.sort_unstable();

        // Update inconsistency flag.
        let removed_clash_rule = old_snap.has_new_clash_constraints_over(&new_snap);
        let added_clash_rule = new_snap.has_new_clash_constraints_over(&old_snap);
        if prev_inconsistent {
            if removed_clash_rule || !overdeleted_class.is_empty() || !overdeleted_role.is_empty() {
                self.inconsistent = false;
                self.recompute_inconsistent();
            }
        } else if added_clash_rule {
            self.recompute_inconsistent();
        } else if !net_added_class_all.is_empty() || !net_added_role_all.is_empty() {
            self.inconsistent =
                self.detect_clash_for_added(&net_added_class_all, &net_added_role_all);
        }

        // Refresh Stage 3 `ObjectHasValue` TBox closure when needed.
        if !self.inconsistent && !self.has_value_rhs.is_empty() {
            self.has_value_unsat.clear();
            if self.probe_has_value_tbox_closure(cancel).is_err() {
                self.rollback_tbox_dred(
                    backup,
                    &overdeleted_class,
                    &overdeleted_role,
                    &inserted_class,
                    &inserted_role,
                    prev_inconsistent,
                );
                return Err(ReasonerError::Cancelled);
            }
        }

        RL_FBF_DELTA_COUNT.fetch_add(1, Ordering::Relaxed);
        self.role_store.maybe_compact_all();

        Ok(RlDeltaOutcome {
            overdeleted_class: overdeleted_class.len(),
            overdeleted_role: overdeleted_role.len(),
            rederived_class,
            rederived_role,
            net_added_class: net_added_class_public,
            net_removed_class: net_removed_class_public,
            net_added_role: net_added_role_public,
            net_removed_role: net_removed_role_public,
            was_inconsistent: prev_inconsistent,
            now_inconsistent: self.inconsistent,
        })
    }

    /// Forward D-step over-deletion cone under `R_old` for TBox rule retraction:
    /// protects ONLY explicit ABox assertions (`has_explicit_*_for_rep`), never
    /// 1-step `R_old` derivations (since rules in `R_old \ R_new` are being dropped).
    fn compute_tbox_overdeletion_cone(
        &self,
        del_class_q: &mut VecDeque<(ConceptName, IndividualName)>,
        del_role_q: &mut VecDeque<(RoleName, IndividualName, IndividualName)>,
        overdeleted_class: &mut FxSet<(ConceptName, IndividualName)>,
        overdeleted_role: &mut FxSet<(RoleName, IndividualName, IndividualName)>,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        let mut emit_class: Vec<(ConceptName, IndividualName)> = Vec::new();
        let mut emit_role: Vec<(RoleName, IndividualName, IndividualName)> = Vec::new();
        let mut steps = 0u64;

        while !del_class_q.is_empty() || !del_role_q.is_empty() {
            while let Some((c, a)) = del_class_q.pop_front() {
                if (steps & 255) == 0 {
                    check_cancel(cancel)?;
                }
                steps += 1;
                emit_class.clear();
                emit_role.clear();
                self.collect_class_overdelete_targets(c, a, &mut emit_class, &mut emit_role);

                for &(nc, na) in &emit_class {
                    if self.class_store.contains_live(nc, na)
                        && !overdeleted_class.contains(&(nc, na))
                        && !self.has_explicit_class_for_rep(nc, na)
                        && overdeleted_class.insert((nc, na))
                    {
                        del_class_q.push_back((nc, na));
                    }
                }
                for &(nr, na, nb) in &emit_role {
                    if self.role_store.contains_live(nr, na, nb)
                        && !overdeleted_role.contains(&(nr, na, nb))
                        && !self.has_explicit_role_for_rep(nr, na, nb)
                        && overdeleted_role.insert((nr, na, nb))
                    {
                        del_role_q.push_back((nr, na, nb));
                    }
                }
            }

            while let Some((r, a, b)) = del_role_q.pop_front() {
                if (steps & 255) == 0 {
                    check_cancel(cancel)?;
                }
                steps += 1;
                emit_class.clear();
                emit_role.clear();
                self.collect_role_forward_consequences(
                    r,
                    a,
                    b,
                    &mut emit_class,
                    &mut emit_role,
                    None,
                );

                for &(nc, na) in &emit_class {
                    if self.class_store.contains_live(nc, na)
                        && !overdeleted_class.contains(&(nc, na))
                        && !self.has_explicit_class_for_rep(nc, na)
                        && overdeleted_class.insert((nc, na))
                    {
                        del_class_q.push_back((nc, na));
                    }
                }
                for &(nr, na, nb) in &emit_role {
                    if self.role_store.contains_live(nr, na, nb)
                        && !overdeleted_role.contains(&(nr, na, nb))
                        && !self.has_explicit_role_for_rep(nr, na, nb)
                        && overdeleted_role.insert((nr, na, nb))
                    {
                        del_role_q.push_back((nr, na, nb));
                    }
                }
            }
        }
        Ok(())
    }

    fn rollback_tbox_dred(
        &mut self,
        backup: Option<TBoxRuleStateBackup>,
        overdeleted_class: &FxSet<(ConceptName, IndividualName)>,
        overdeleted_role: &FxSet<(RoleName, IndividualName, IndividualName)>,
        inserted_class: &FxSet<(ConceptName, IndividualName)>,
        inserted_role: &FxSet<(RoleName, IndividualName, IndividualName)>,
        prev_inconsistent: bool,
    ) {
        for &(c, a) in inserted_class {
            self.remove_class_live(c, a);
        }
        for &(r, a, b) in inserted_role {
            self.remove_role_live(r, a, b);
        }
        for &(c, a) in overdeleted_class {
            self.insert_class_live(c, a);
        }
        for &(r, a, b) in overdeleted_role {
            self.insert_role_live(r, a, b);
        }
        if let Some(b) = backup {
            b.restore_into(self);
        }
        self.inconsistent = prev_inconsistent;
    }

    /// Atomic candidate in-memory re-saturation fallback when an equality-generating
    /// TBox rule is removed while merged individuals exist (or added in a mixed
    /// removal batch). Reuses in-memory explicit bitsets/CSRs without text re-parsing.
    fn resaturate_after_tbox_swap(
        &mut self,
        carrier: RlProgram,
        prev_inconsistent: bool,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<RlDeltaOutcome, ReasonerError> {
        let before_c = self.class_membership_btree();
        let before_r = self.role_assertions_btree();

        let mut candidate = self.clone();
        candidate.install_tbox_rules_from(carrier);
        candidate.class_store.clear_live();
        candidate.role_store.reset_all_live_to_unseeded();
        candidate.equiv.clear();
        candidate.active_diff_clash_count = 0;
        candidate.inconsistent = false;
        candidate.saturated = false;

        candidate
            .saturate_live_only(cancel)
            .map_err(|_| ReasonerError::Cancelled)?;
        if !candidate.inconsistent && !candidate.has_value_rhs.is_empty() {
            candidate
                .probe_has_value_tbox_closure(cancel)
                .map_err(|_| ReasonerError::Cancelled)?;
        }

        let after_c = candidate.class_membership_btree();
        let after_r = candidate.role_assertions_btree();
        let net_added_class: Vec<_> = after_c.difference(&before_c).copied().collect();
        let net_removed_class: Vec<_> = before_c.difference(&after_c).copied().collect();

        let mut net_added_role = Vec::new();
        for (r, pairs) in &after_r {
            let old_p = before_r.get(r);
            for &(a, b) in pairs {
                if !old_p.is_some_and(|s| s.contains(&(a, b))) {
                    net_added_role.push((*r, a, b));
                }
            }
        }
        let mut net_removed_role = Vec::new();
        for (r, pairs) in &before_r {
            let new_p = after_r.get(r);
            for &(a, b) in pairs {
                if !new_p.is_some_and(|s| s.contains(&(a, b))) {
                    net_removed_role.push((*r, a, b));
                }
            }
        }

        let now_inconsistent = candidate.inconsistent;
        *self = candidate;
        RL_FBF_DELTA_COUNT.fetch_add(1, Ordering::Relaxed);

        Ok(RlDeltaOutcome {
            overdeleted_class: 0,
            overdeleted_role: 0,
            rederived_class: 0,
            rederived_role: 0,
            net_added_class,
            net_removed_class,
            net_added_role,
            net_removed_role,
            was_inconsistent: prev_inconsistent,
            now_inconsistent,
        })
    }
}
