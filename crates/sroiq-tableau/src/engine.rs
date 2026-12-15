//! Tableau engine — orchestrates the WorkingAbox, GroundIndex, and
//! ProofGraph during reasoning.
//!
//! The engine owns all mutable state. Phase 3 chunks add features
//! incrementally:
//!
//! - **Chunk 4 (this)**: [`Tableau::assert_ground`], the single chokepoint
//!   that records every derived fact alongside its proof. Honours
//!   first-derivation-wins (PLAN §1.4 / §4.6).
//! - **Chunk 5+**: existential / universal / cardinality rules — each
//!   adds a `fire_*` method that calls `assert_ground` for its outputs.
//! - **Chunk 9**: clash detection inline in `assert_ground`.
//! - **Chunk 10**: top-level `consistency_check` driver wiring matcher +
//!   work queue + rules together for the ALCH endpoint.
//!
//! Backjumping and the trail (PLAN §4.7) are Phase 4.

use crate::abox::WorkingAbox;
use crate::agenda::Agenda;
use crate::blocking::StableTypeCache;
use crate::ground::{GroundAtom, GroundIndex};
use crate::matcher::Firing;
use crate::proof::{ClashKind, Justification, ProofConclusion, ProofGraph, ProofNode};
use crate::symbolic_data::{SymbolicDataEdge, SymbolicDataEdgeIndex, SymbolicNetworkId};
use crate::trail::{BranchId, ForallTokenKey, Trail, TrailEntry};
use smallvec::SmallVec;
#[cfg(test)]
use sroiq_syntax::Polarity;
use sroiq_syntax::{
    Concept, DependencySet, FxMap, FxSet, IndividualName, NodeId, ProofNodeId, Role,
};
use std::sync::Arc;

/// One immutable all-different constraint introduced by a minimum-cardinality
/// expansion.
///
/// The previous representation materialised every pair in a `k`-member
/// witness set, retaining `k*(k-1)/2` copies of the same dependencies and
/// proof. Keeping the members once makes both retained state and branch
/// snapshots linear in `k`; the accompanying canonical-membership index on
/// [`Tableau`] provides exact lookups after identity merges.
#[derive(Debug, Clone)]
pub struct DistinctGroup {
    members: Arc<[NodeId]>,
    introduced_from: usize,
    deps: DependencySet,
    proof: ProofNodeId,
}

impl DistinctGroup {
    /// Complete witness set in deterministic reuse/allocation order.
    #[must_use]
    pub fn members(&self) -> &[NodeId] {
        &self.members
    }

    /// First member introduced by this firing. Earlier members were reused and
    /// retain their pre-existing pairwise inequality evidence.
    #[must_use]
    pub fn introduced_from(&self) -> usize {
        self.introduced_from
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
struct DistinctMembership {
    group_id: usize,
    introduced: bool,
}

/// Tableau reasoner state.
///
/// All mutation goes through methods on `Tableau` so invariants
/// (proof–index sync, deterministic ordering) are enforced in one place.
#[derive(Default, Debug, Clone)]
pub struct Tableau {
    pub abox: WorkingAbox,
    pub index: GroundIndex,
    pub proof: ProofGraph,
    /// True iff any backjump has *removed* an atom from this tableau
    /// since construction. Stays false on the linear (no-branching)
    /// saturation path that dominates classify pair-tests on Horn-shape
    /// fragments — `is_premise_still_valid` short-circuits on this
    /// flag because, without atom removal, every recorded premise is
    /// trivially still in the index. Saved ~6% of CPU on
    /// OWL2Bench-1univ-DL classify.
    pub had_atom_removal: bool,
    /// Phase 10 hardening — mutable interner for runtime normalization.
    pub interner: sroiq_syntax::Interner,
    /// Queue of pending matcher firings. **FIFO** (`Agenda::pop_front`)
    /// rather than LIFO so the saturation order is breadth-first: facts
    /// derived earliest produce shorter proof trees, which lines up with
    /// `first-derivation-wins` (PLAN §1.4) for explanation quality.
    pub(crate) work_queue: Agenda,
    /// Search depth used when stamping new proof nodes. Bumped by
    /// disjunctive branching in Phase 4.
    pub depth: u16,
    /// Proof IDs of every clash detected so far. The reasoner is
    /// inconsistent (in the current branch) iff this is non-empty. Phase
    /// 4 backjumping pops entries when a branch is abandoned.
    pub clashes: Vec<ProofNodeId>,

    /// Compile-time back-flow classification consulted by the blocking
    /// condition's diff gate (see [`crate::blocking::BlockingBackflow`]).
    /// Empty by default (raw test tableaux get pure subset blocking,
    /// which is sound for ontologies without back-firing constructs);
    /// [`crate::reasoner::AlchReasoner`] wires the compiled one in.
    pub blocking_backflow: std::sync::Arc<crate::blocking::BlockingBackflow>,

    /// Explicit pairwise-distinctness constraints, principally OWL
    /// `DifferentIndividuals` assertions. Minimum-cardinality witnesses use
    /// [`Self::distinct_groups`] instead so one `≥k` expansion does not retain
    /// O(k²) pair records.
    pub distinct_pairs: Vec<(NodeId, NodeId, DependencySet, ProofNodeId)>,

    /// Exact structural records retained by pairwise and compact-group
    /// distinctness state. This includes copied dependency entries, group
    /// members, and the duplicate membership-index entries needed for O(1)
    /// conflict checks. The reasoner folds this into its request-wide
    /// retained-work ceiling without rescanning every group at each poll.
    distinctness_record_count: usize,

    /// Compact all-different constraints from ≥-rule witness sets. Each
    /// group carries one copy of the introducing dependencies and proof and is
    /// trail-tracked via [`TrailEntry::DistinctGroupAdded`]. Member arrays are
    /// shared by cloned branch snapshots.
    distinct_groups: Vec<DistinctGroup>,

    /// Current canonical component -> tagged all-different group memberships.
    /// A group ID occurs once per member in the component; two matching IDs
    /// form a forbidden pair when at least one membership was introduced by
    /// that group. The common one/two-group case stays inline; merge updates
    /// are exactly reversible without cloning growing buckets through
    /// [`TrailEntry::DistinctMembershipsMerged`].
    distinct_group_memberships: FxMap<NodeId, SmallVec<[DistinctMembership; 2]>>,

    /// Exact branch dependencies supporting each canonical identity
    /// component. Ground facts alone cannot reconstruct this relation because
    /// forwarding is stored outside the ground index.
    identity_dependencies: FxMap<NodeId, DependencySet>,
    /// Persistent proof roots for identity components. Each merge links its
    /// cause and the prior component roots; no growing premise vector is
    /// copied across merges. Distinctness queries retain these identities.
    identity_proofs: FxMap<NodeId, ProofNodeId>,

    /// Phase 10 hardening — track which `(n, p, ∀P.D)` triples have
    /// already been evaluated. Prevents O(V * R) re-evaluation storms
    /// when multiple restrictions or facts land.
    pub data_forall_history: FxSet<(
        NodeId,
        sroiq_syntax::DataPropertyName,
        sroiq_syntax::ConceptName,
    )>,

    /// Phase 10 chunk 7B follow-up — set whenever a
    /// [`ClashKind::CheckerError`] clash fires. Monotone (never reset
    /// even on backjump), so the verdict path can downgrade
    /// Consistent / Inconsistent to `Consistency::Unknown` if any
    /// checker error was observed during saturation. Over-flags
    /// Unknown (sound-but-incomplete) when a checker-error clash was
    /// later unwound by CDBJ — that's the conservative choice for
    /// trustworthy verdicts.
    pub had_checker_error: bool,
    /// Concrete witnesses were selected from a range with alternatives.
    /// The selected value is model-only and cannot support deterministic
    /// completion reuse or an entailed data assertion.
    pub had_datatype_choice: bool,
    /// A datatype witness path reached a refutation without an exhaustive
    /// symbolic certificate. This is distinct from `had_datatype_choice`: a
    /// satisfying chosen value is a valid model, and an exact retained-network
    /// exhaustion is a valid refutation. Only an unresolved sampled
    /// refutation requires the public verdict to remain `Unknown`.
    pub had_incomplete_datatype_refutation: bool,
    /// A live universal path could not obtain bounded, source-complete
    /// evidence. Such a run must return Unknown instead of trusting an
    /// incomplete universal closure or publishing an unsupported proof.
    pub had_incomplete_role_provenance: bool,
    /// Phase 10 chunk 7B follow-up — registry consulted by
    /// [`Self::canonicalise`] to fold lexically-distinct but
    /// value-equal data literals (`"+18"` ≡ `"18"` for `xsd:integer`,
    /// `"1"` ≡ `"true"` for `xsd:boolean`, etc.) onto a single
    /// GroundIndex key. Defaults to the built-in checker set; the
    /// reasoner sets it from `CompiledOntology::registry` to support
    /// future user-supplied `Custom` checkers.
    pub checker_registry: sroiq_syntax::datatype::CheckerRegistry,
    /// Append-only log of state changes since the start of the run.
    /// `mark()` returns a checkpoint; `backjump_to(mark)` undoes every
    /// entry pushed since.
    pub trail: Trail,
    /// Sequential branch-id allocator. Each `BranchPoint` push
    /// allocates a fresh id from here.
    pub next_branch_id: u32,
    /// **Non-backtrackable** state for the NI-rule (PLAN §6). Maps
    /// `(nominal, role, max_count)` to the fresh nominal individuals
    /// minted for it. Pools survive branch backjumps so re-running the rule
    /// reuses the same names; independent reusable-query resets restore an
    /// explicit NI checkpoint and reclaim later pools.
    pub ni_state: NiRuleState,

    /// Incremental ∀-propagation token store (`ForallMode::Incremental`).
    /// `forall_tokens[node]` maps each automaton token reached at the
    /// CANONICAL `node` to its accumulated dependency set. Trailed via
    /// `TokenAdded`/`TokenDepsUpdated` (insertion-ordered + `shift_remove`
    /// undo ⇒ byte-identical to a fresh forward build after backjump).
    /// Empty (and inert) under the default `FullBfs` mode.
    pub(crate) forall_tokens: FxMap<NodeId, FxMap<ForallTokenKey, DependencySet>>,
    /// Exact number of entries across [`Self::forall_tokens`]. Keeping this
    /// counter alongside the trailed store lets the incremental propagator
    /// reject a product-graph expansion before allocating the entry, rather
    /// than discovering the breach at the saturation loop's amortised poll.
    forall_token_count: usize,
    /// Non-backtrackable high-water mark since the enclosing query/probe reset.
    /// This preserves exact telemetry when branch rollback removes tokens
    /// before the saturation loop's next amortised observation.
    peak_forall_token_count: usize,
    /// The ∀-target concept for each ∀-source proof, recorded at seed time
    /// so a later edge step can recover an existing token's target. Monotone
    /// (proof ids are append-only); cleared on `reset_to_seed_state` to bound
    /// growth across reused-template probes. Not trailed.
    pub forall_target: FxMap<ProofNodeId, Concept>,
    /// Original (unquotiented) role of each incremental universal source.
    /// Canonical DFA IDs alone lose equivalence/inverse-property evidence.
    pub forall_role: FxMap<ProofNodeId, Role>,

    /// Branch-independent exact type shapes used by existential and
    /// cardinality blocking. Entries are proof-filtered and bounded; the
    /// cache is therefore safe to retain across ordinary branch retries while
    /// stale nodes disappear through slotmap generation checks.
    pub type_cache: StableTypeCache,

    /// Reversible index connecting retained symbolic datatype variables to
    /// their canonical ABox subject/property edge. The index is updated at
    /// witness selection and migrated alongside object identity merges.
    pub symbolic_data: SymbolicDataEdgeIndex,
    /// Monotonic allocation for branch-local symbolic data networks. A
    /// `DataVarId` is local to its network, so this owner id is necessary to
    /// distinguish equal raw variable ids in nested witness branches. It is
    /// intentionally not trailed: a rolled-back network must never be
    /// mistaken for a later network that reuses its raw variable ids.
    next_symbolic_network_id: u32,
}

type NiTrigger = (IndividualName, Role, u32, Concept);

/// Independent-query checkpoint for the NI-rule's persistent name pools.
///
/// Ordinary branch backjumps deliberately ignore this checkpoint: NI names
/// must survive alternative retries. Reusable query/probe resets restore it
/// explicitly so pools from one completed probe cannot accumulate forever in
/// the worker-local reasoner used by later probes.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct NiRuleCheckpoint {
    introduced_len: usize,
    fresh_counter: u32,
    name_count: usize,
}

/// Failure returned before an NI-rule name pool is allocated.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum NiMintError {
    /// The projected persistent name count exceeds the caller's resource
    /// ceiling. `projected_count` includes the rejected pool.
    NameLimitExceeded { projected_count: usize },
    /// The synthetic `IndividualName` namespace cannot represent the
    /// requested sequential range without wrapping.
    IdentifierSpaceExhausted { projected_count: usize },
}

/// Compact sequential synthetic-name pool for one NI trigger.
///
/// Storing `(start, len)` keeps persistent NI metadata O(triggers), not
/// O(cardinality). Callers materialise names lazily only after their complete
/// node batch has passed the request resource guard.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct NiNameRange {
    start: u32,
    len: u32,
}

impl NiNameRange {
    #[must_use]
    pub fn len(self) -> usize {
        self.len as usize
    }

    #[must_use]
    pub fn is_empty(self) -> bool {
        self.len == 0
    }

    pub fn iter(self) -> impl ExactSizeIterator<Item = IndividualName> {
        (0..self.len).map(move |offset| IndividualName::from_raw(self.start + offset))
    }
}

/// Persistent state for the NI-rule.
///
/// Keyed on the rule trigger `(o, R, n, C)` — when nominal `o` carries
/// `≤n R.C`, the rule mints `n` fresh nominals once and reuses them on
/// every subsequent firing. The introduced table is *not* recorded on
/// the trail: per PLAN §6 the rule's correctness depends on these fresh
/// nominals persisting across backjumps. Only the merge-into-fresh
/// choice is backtrackable.
#[derive(Default, Debug, Clone)]
pub struct NiRuleState {
    introduced: FxMap<NiTrigger, NiNameRange>,
    insertion_order: Vec<NiTrigger>,
    /// Counter for synthesising fresh nominal IRIs. Sequential.
    fresh_counter: u32,
    name_count: usize,
}

impl NiRuleState {
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of NI trigger pools retained in the current independent query.
    #[must_use]
    pub fn pool_count(&self) -> usize {
        self.introduced.len()
    }

    /// Number of synthetic individual names retained by all current pools.
    #[must_use]
    pub fn name_count(&self) -> usize {
        self.name_count
    }

    /// Capture the current pool frontier for an independent query/probe
    /// reset. This does not affect ordinary tableau branch backjumps.
    #[must_use]
    pub fn checkpoint(&self) -> NiRuleCheckpoint {
        NiRuleCheckpoint {
            introduced_len: self.insertion_order.len(),
            fresh_counter: self.fresh_counter,
            name_count: self.name_count,
        }
    }

    /// Restore an independent query/probe frontier while preserving all
    /// pools that existed at the checkpoint.
    pub fn reset_to(&mut self, checkpoint: NiRuleCheckpoint) {
        assert!(checkpoint.introduced_len <= self.insertion_order.len());
        for key in self.insertion_order.drain(checkpoint.introduced_len..) {
            let removed = self
                .introduced
                .shift_remove(&key)
                .expect("NI insertion log must match the pool map");
            debug_assert!(self.name_count >= removed.len());
        }
        self.fresh_counter = checkpoint.fresh_counter;
        self.name_count = checkpoint.name_count;
        debug_assert_eq!(
            self.name_count,
            self.introduced
                .values()
                .map(|names| names.len())
                .sum::<usize>()
        );
    }

    /// Return a previously minted pool without copying its names.
    #[must_use]
    pub fn get(
        &self,
        o: IndividualName,
        role: Role,
        n: u32,
        target: &Concept,
    ) -> Option<NiNameRange> {
        self.introduced.get(&(o, role, n, target.clone())).copied()
    }

    /// Get-or-mint the fresh nominals for `(o, role, n, target)`. If a previous
    /// firing already minted them, the same compact range is returned — that's
    /// the persistence guarantee PLAN §6 calls out. New pools are checked in
    /// full before mutating the state; no cardinality-sized vector is stored.
    ///
    /// Synthetic IRIs use `IndividualName::from_raw(starting_id + i)`
    /// where `starting_id` is a base supplied by the caller (typically
    /// the loader's individual count). Allocation is sequential.
    pub fn get_or_mint(
        &mut self,
        o: IndividualName,
        role: Role,
        n: u32,
        target: &Concept,
        base: u32,
        max_names: usize,
    ) -> Result<NiNameRange, NiMintError> {
        let key = (o, role, n, target.clone());
        if let Some(names) = self.introduced.get(&key) {
            return Ok(*names);
        }

        let requested = n as usize;
        let projected_count =
            self.name_count
                .checked_add(requested)
                .ok_or(NiMintError::NameLimitExceeded {
                    projected_count: usize::MAX,
                })?;
        if projected_count > max_names {
            return Err(NiMintError::NameLimitExceeded { projected_count });
        }

        let next_counter = self
            .fresh_counter
            .checked_add(n)
            .ok_or(NiMintError::IdentifierSpaceExhausted { projected_count })?;
        if n > 0 {
            base.checked_add(next_counter - 1)
                .ok_or(NiMintError::IdentifierSpaceExhausted { projected_count })?;
        }

        let start = base
            .checked_add(self.fresh_counter)
            .ok_or(NiMintError::IdentifierSpaceExhausted { projected_count })?;
        let names = NiNameRange { start, len: n };
        self.fresh_counter = next_counter;
        self.name_count = projected_count;
        self.insertion_order.push(key.clone());
        self.introduced.insert(key, names);
        Ok(names)
    }
}

/// Outcome of a single [`Tableau::assert_ground`] call.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum AssertOutcome {
    /// Fact was new; a proof node was allocated.
    Inserted(ProofNodeId),
    /// Fact was already present; original proof returned.
    AlreadyPresent(ProofNodeId),
    /// Fact would assert reflexive equality `n ≈ n`; no-op.
    ReflexiveEquality,
}

impl AssertOutcome {
    pub fn proof_id(self) -> Option<ProofNodeId> {
        match self {
            Self::Inserted(id) | Self::AlreadyPresent(id) => Some(id),
            Self::ReflexiveEquality => None,
        }
    }

    pub fn is_inserted(self) -> bool {
        matches!(self, Self::Inserted(_))
    }
}

impl Tableau {
    pub fn enqueue_firing(&mut self, firing: Firing) {
        self.work_queue.push_back(firing);
    }

    /// Number of matcher firings waiting for saturation.
    #[must_use]
    pub fn pending_firing_count(&self) -> usize {
        self.work_queue.len()
    }

    /// Whether saturation has no matcher firing ready to dispatch.
    #[must_use]
    pub fn has_pending_firings(&self) -> bool {
        !self.work_queue.is_empty()
    }

    pub fn new() -> Self {
        Self::default()
    }

    /// Read-only compact all-different constraints currently live in this
    /// tableau. Mutation stays internal so the canonical membership index and
    /// trail cannot diverge from the groups.
    #[must_use]
    pub fn distinct_groups(&self) -> &[DistinctGroup] {
        &self.distinct_groups
    }

    /// Structural records retained by live distinctness constraints.
    #[must_use]
    pub(crate) fn distinctness_record_count(&self) -> usize {
        self.distinctness_record_count
    }

    /// Records added by one compact all-different group: one group record,
    /// one member in the shared member array, one membership-index entry per
    /// member, and one copied dependency entry per supporting branch.
    #[must_use]
    pub(crate) fn distinct_group_record_count(member_count: usize, deps_count: usize) -> usize {
        1usize
            .saturating_add(member_count.saturating_mul(2))
            .saturating_add(deps_count)
    }

    /// Number of live incremental universal-propagation tokens.
    #[must_use]
    pub fn forall_token_count(&self) -> usize {
        self.forall_token_count
    }

    #[must_use]
    pub(crate) fn peak_forall_token_count(&self) -> usize {
        self.peak_forall_token_count
    }

    pub(crate) fn reset_forall_token_peak(&mut self) {
        self.peak_forall_token_count = self.forall_token_count;
    }

    /// Reserve one token entry before inserting it into the product-graph
    /// store. Returns the projected count when the configured ceiling would
    /// be crossed, leaving the tableau unchanged.
    pub(crate) fn reserve_forall_token(&mut self, limit: usize) -> Result<(), usize> {
        let Some(projected) = self.forall_token_count.checked_add(1) else {
            return Err(usize::MAX);
        };
        if projected > limit {
            return Err(projected);
        }
        self.forall_token_count = projected;
        self.peak_forall_token_count = self.peak_forall_token_count.max(projected);
        Ok(())
    }

    /// Read-only view of the symbolic data-edge bindings currently live in
    /// this tableau. Each edge is keyed by canonical subject/property and
    /// carries the network identity and `DataVarId` retained by its witness
    /// branch.
    #[must_use]
    pub fn symbolic_data_edges(&self) -> &SymbolicDataEdgeIndex {
        &self.symbolic_data
    }

    /// Allocate a fresh owner id for one retained symbolic data network.
    ///
    /// The id remains distinct across ordinary branch rollback. Proofs and
    /// symbolic edges are append-only provenance during a completion, so
    /// reusing it could conflate a stale `DataVarId` with a later network.
    pub fn allocate_symbolic_network_id(&mut self) -> SymbolicNetworkId {
        let id = SymbolicNetworkId::from_raw(self.next_symbolic_network_id);
        self.next_symbolic_network_id = self
            .next_symbolic_network_id
            .checked_add(1)
            .expect("symbolic network id overflow");
        id
    }

    /// Register one symbolic data edge for the current branch. Subjects are
    /// canonicalised at insertion so callers can safely pass a node that may
    /// already have been merged. The inverse is recorded on the tableau
    /// trail, making branch retries and reset-to-seed operations atomic.
    pub fn add_symbolic_data_edge(
        &mut self,
        subject: NodeId,
        property: sroiq_syntax::DataPropertyName,
        network: SymbolicNetworkId,
        variable: sroiq_syntax::datatype::DataVarId,
        reason: Option<ProofNodeId>,
    ) -> bool {
        let edge = SymbolicDataEdge {
            subject: self.abox.canonical(subject),
            property,
            network,
            variable,
            reason,
        };
        let (inserted, created_bucket) = self
            .symbolic_data
            .insert_untrailed_with_receipt(edge.clone());
        if inserted {
            self.trail.push(TrailEntry::SymbolicDataEdgeAdded {
                edge,
                created_bucket,
            });
            true
        } else {
            false
        }
    }

    /// **The chokepoint.** Records `atom` with its proof attribution and
    /// dependency set. Returns whether the fact was newly recorded.
    ///
    /// Implements first-derivation-wins (PLAN §1.4): if the atom is
    /// already in the [`GroundIndex`], the original proof stands and
    /// this call is a no-op.
    ///
    /// Equality atoms are routed through here as a courtesy — a `n ≈ n`
    /// fact is silently skipped (reflexivity); a non-trivial `a ≈ b`
    /// returns [`AssertOutcome::ReflexiveEquality`] today (chunk 5+ will
    /// trigger a merge instead). The merge orchestration lands with the
    /// ≤-rule.
    pub fn assert_ground(
        &mut self,
        atom: GroundAtom,
        deps: DependencySet,
        justification: Justification,
    ) -> AssertOutcome {
        // Equality drives a merge. Phase 13/15 — non-reflexive
        // equalities now trigger a merge so `SameIndividual(a, b)` is
        // enforced (the clausifier emits a unit clause with
        // `head=[Equal(a, b)]`; firing the head lands here).
        // Reflexive `Equal(n, n)` short-circuits — no merge needed.
        if let GroundAtom::Equal { a, b } = atom {
            let canon_a = self.abox.canonical(a);
            let canon_b = self.abox.canonical(b);
            if canon_a == canon_b {
                return AssertOutcome::ReflexiveEquality;
            }
            // Canonical endpoints can themselves exist only because earlier
            // branch-local merges identified other nodes with them. Include
            // those live component dependencies before checking inequality or
            // migrating facts; otherwise a later equality can make an earlier
            // choice look unconditional to CDBJ.
            let deps = deps
                .union(self.identity_dependencies_for(canon_a))
                .union(self.identity_dependencies_for(canon_b));
            // Deterministic survivor selection: a NOMINAL node always
            // survives a blockable partner (HermiT's convention — the
            // reverse leaves a blockable node wearing a nominal label,
            // which the NI-rule then "converts" forever: the fresh
            // nominal's individual entry forwards to the still-blockable
            // survivor and the candidate never leaves the pool).
            // Same-kind pairs keep the Phase 13/11 lower-raw-NodeId
            // convention.
            use slotmap::Key as _;
            let a_nominal = self.abox.get(canon_a).is_some_and(|n| n.is_nominal());
            let b_nominal = self.abox.get(canon_b).is_some_and(|n| n.is_nominal());
            let (surviving, absorbed) = match (a_nominal, b_nominal) {
                (true, false) => (canon_a, canon_b),
                (false, true) => (canon_b, canon_a),
                _ => {
                    if canon_a.data().as_ffi() <= canon_b.data().as_ffi() {
                        (canon_a, canon_b)
                    } else {
                        (canon_b, canon_a)
                    }
                }
            };
            // ≠-check: equating two nodes the ≥-rule introduced as
            // pairwise distinct is a clash, not a merge.
            if let Some((ddeps, witnesses)) = self.distinct_evidence(absorbed, surviving) {
                let clash_deps = deps.union(&ddeps);
                self.record_clash(
                    ClashKind::DistinctNominalsMerged,
                    witnesses.into_iter().collect(),
                    clash_deps,
                    justification,
                );
                return AssertOutcome::ReflexiveEquality;
            }
            let cause = self.proof.add(ProofNode {
                conclusion: self.atom_to_conclusion(&atom),
                justification,
                deps: deps.clone(),
                depth: self.depth,
            });
            self.merge_with_proof(absorbed, surviving, deps, Some(cause));
            return AssertOutcome::ReflexiveEquality;
        }

        // Canonicalise endpoints so we always store facts on canonical
        // node IDs. Forwarding chains in WorkingAbox stay invisible to
        // GroundIndex consumers.
        let canonical_atom = self.canonicalise(atom);

        if let Some(existing) = self.lookup_proof(&canonical_atom) {
            return AssertOutcome::AlreadyPresent(existing);
        }

        let conclusion = self.atom_to_conclusion(&canonical_atom);
        let proof_id = self.proof.add(ProofNode {
            conclusion,
            justification,
            deps: deps.clone(),
            depth: self.depth,
        });

        let inserted = self.index.insert(canonical_atom, proof_id);
        debug_assert!(
            inserted,
            "assert_ground race: GroundIndex already contained the atom we just allocated a proof for"
        );
        // Trail: every successful insert into GroundIndex.
        // GroundAtom is `Copy` since 2026-05-06 — these are register
        // moves, not heap clones.
        self.trail.push(TrailEntry::AtomAdded(canonical_atom));

        // Clash detection (Phase 3 chunk 9). After inserting the new
        // fact, check whether its negation already holds; if so, record
        // a Clash proof node citing both witnesses. The clash depends
        // on BOTH atoms' branch decisions — taking only the new atom's
        // deps caused CDBJ to backjump too far and prune satisfiable
        // branches (the VegetarianPizza spurious-unsat regression).
        if let Some(kind) = self.detect_clash(&canonical_atom) {
            let opposite = self.lookup_opposite_proof(&canonical_atom);
            let mut witnesses: SmallVec<[ProofNodeId; 2]> = SmallVec::new();
            witnesses.push(proof_id);
            let clash_deps = if let Some(p) = opposite {
                witnesses.push(p);
                deps.union(&self.proof.deps_of(p))
            } else {
                deps
            };
            self.record_clash(kind, witnesses, clash_deps, Justification::Reflexivity);
        }

        AssertOutcome::Inserted(proof_id)
    }

    /// Has any clash been recorded in the current branch?
    pub fn is_inconsistent(&self) -> bool {
        !self.clashes.is_empty()
    }

    /// Centralised clash recording. Allocates a Clash proof node, pushes
    /// it onto the `clashes` vec, and records a `ClashRecorded` trail
    /// entry so backjump can roll it back.
    ///
    /// Used by [`assert_ground`]'s polarity-clash detector, the
    /// empty-head clash path in the reasoner, and the trivial ≤₀ rule.
    pub fn record_clash(
        &mut self,
        kind: ClashKind,
        witnesses: SmallVec<[ProofNodeId; 2]>,
        deps: DependencySet,
        justification: Justification,
    ) -> ProofNodeId {
        tracing::debug!(
            target: "sroiq::cdbj",
            ?kind,
            ?witnesses,
            ?deps,
            ?justification,
            "clash recorded"
        );
        if matches!(kind, ClashKind::CheckerError(_)) {
            self.had_checker_error = true;
        }
        let clash_id = self.proof.add(ProofNode {
            conclusion: ProofConclusion::Clash { kind, witnesses },
            justification,
            deps,
            depth: self.depth,
        });
        self.clashes.push(clash_id);
        self.trail.push(TrailEntry::ClashRecorded(clash_id));
        clash_id
    }

    /// Detect a polarity clash with `atom`'s opposite already in the
    /// index. Returns the clash kind if so.
    /// Merge-migration clash check: if asserting `atom` on the
    /// survivor contradicts an existing opposite-polarity label, record
    /// the clash with both labels' deps. Mirrors what `assert_ground`
    /// does for ordinary assertions.
    fn detect_and_record_migration_clash(&mut self, atom: &GroundAtom, proof: ProofNodeId) {
        let Some(kind) = self.detect_clash(atom) else {
            return;
        };
        let opposite = self.lookup_opposite_proof(atom);
        let mut deps = self.proof.deps_of(proof);
        let mut premises: smallvec::SmallVec<[ProofNodeId; 2]> = smallvec::smallvec![proof];
        if let Some(opp) = opposite {
            deps = deps.union(&self.proof.deps_of(opp));
            premises.push(opp);
        }
        self.record_clash(kind, premises, deps, Justification::Reflexivity);
    }

    fn detect_clash(&self, atom: &GroundAtom) -> Option<ClashKind> {
        match *atom {
            GroundAtom::Concept { c, polarity, n } => {
                let opposite = polarity.flip();
                if self.index.contains_concept(n, c, opposite) {
                    return Some(ClashKind::ConceptPolarity);
                }
            }
            GroundAtom::Nominal { o, polarity, n } => {
                let opposite = polarity.flip();
                if self.index.contains_nominal(n, o, opposite) {
                    return Some(ClashKind::NominalPolarity);
                }
            }
            GroundAtom::SelfRole { r, polarity, n } => {
                let opposite = polarity.flip();
                if self.index.contains_self(n, r, opposite) {
                    return Some(ClashKind::SelfPolarity);
                }
            }
            GroundAtom::Role { .. }
            | GroundAtom::Equal { .. }
            | GroundAtom::DataProperty { .. } => {}
        }
        None
    }

    fn lookup_opposite_proof(&self, atom: &GroundAtom) -> Option<ProofNodeId> {
        match *atom {
            GroundAtom::Concept { c, polarity, n } => {
                self.index.concept_proof(n, c, polarity.flip())
            }
            GroundAtom::Nominal { o, polarity, n } => {
                self.index.nominal_proof(n, o, polarity.flip())
            }
            GroundAtom::SelfRole { r, polarity, n } => self.index.self_proof(n, r, polarity.flip()),
            _ => None,
        }
    }

    fn canonicalise(&mut self, atom: GroundAtom) -> GroundAtom {
        match atom {
            GroundAtom::Concept { c, polarity, n } => GroundAtom::Concept {
                c,
                polarity,
                n: self.abox.canonical(n),
            },
            GroundAtom::Role { r, from, to } => GroundAtom::Role {
                r,
                from: self.abox.canonical(from),
                to: self.abox.canonical(to),
            },
            GroundAtom::SelfRole { r, polarity, n } => GroundAtom::SelfRole {
                r,
                polarity,
                n: self.abox.canonical(n),
            },
            GroundAtom::Nominal { o, polarity, n } => GroundAtom::Nominal {
                o,
                polarity,
                n: self.abox.canonical(n),
            },
            GroundAtom::Equal { a, b } => GroundAtom::Equal {
                a: self.abox.canonical(a),
                b: self.abox.canonical(b),
            },
            GroundAtom::DataProperty { p, from, to } => {
                let from = self.abox.canonical(from);
                // Phase 10 hardening — runtime normalization. Resolve the
                // literal, canonicalise its lexical form via the registry,
                // and re-intern to get the canonical ID.
                let l = self
                    .interner
                    .resolve_literal(to)
                    .expect("dangling literal ID in canonicalise");
                let canon = self.checker_registry.canonicalize_value(l);
                let canon_id = self.interner.intern_literal(canon);
                GroundAtom::DataProperty {
                    p,
                    from,
                    to: canon_id,
                }
            }
        }
    }

    fn lookup_proof(&self, atom: &GroundAtom) -> Option<ProofNodeId> {
        match *atom {
            GroundAtom::Concept { c, polarity, n } => self.index.concept_proof(n, c, polarity),
            GroundAtom::Role { r, from, to } => self.index.edge_proof(from, to, r),
            GroundAtom::SelfRole { r, polarity, n } => self.index.self_proof(n, r, polarity),
            GroundAtom::Nominal { o, polarity, n } => self.index.nominal_proof(n, o, polarity),
            GroundAtom::DataProperty { p, from, to } => self.index.data_proof(from, p, to),
            GroundAtom::Equal { .. } => None,
        }
    }

    fn atom_to_conclusion(&self, atom: &GroundAtom) -> ProofConclusion {
        match *atom {
            GroundAtom::Concept { c, polarity, n } => ProofConclusion::Concept { n, c, polarity },
            GroundAtom::Role { r, from, to } => ProofConclusion::Edge { from, to, role: r },
            GroundAtom::SelfRole { r, polarity, n } => ProofConclusion::SelfRole { n, r, polarity },
            GroundAtom::Nominal { o, polarity, n } => ProofConclusion::Nominal { n, o, polarity },
            GroundAtom::DataProperty { p, from, to } => {
                ProofConclusion::DataProperty { from, p, to }
            }
            GroundAtom::Equal { a, b } => ProofConclusion::Equality { a, b },
        }
    }

    /// Drain pending firings, returning ownership to the caller. Chunk
    /// 10's main loop calls this once per saturation iteration.
    pub fn drain_work(&mut self) -> Vec<Firing> {
        self.work_queue.drain_all()
    }

    // ------------------------------------------------ trail-aware mutators

    /// Allocate a fresh blockable node and record the creation on the
    /// trail.
    pub fn create_blockable_node(&mut self) -> NodeId {
        let id = self.abox.create_blockable_node();
        self.trail.push(TrailEntry::NodeCreated(id));
        id
    }

    /// Allocate a tree successor whose lifetime is tied to this branch.
    pub fn create_blockable_child(&mut self, parent: NodeId) -> NodeId {
        let id = self.abox.create_blockable_child(parent);
        self.trail.push(TrailEntry::NodeCreated(id));
        id
    }

    /// Look up or allocate the nominal node for `name`. If a fresh node
    /// is created, the trail records it.
    pub fn create_or_lookup_nominal(&mut self, name: sroiq_syntax::IndividualName) -> NodeId {
        let pre_count = self.abox.raw_node_count();
        let id = self.abox.create_or_lookup_nominal(name);
        // Detect "newly allocated" by raw count change. (Idempotent
        // lookups don't allocate; only first-time interns do.)
        if self.abox.raw_node_count() > pre_count {
            self.trail.push(TrailEntry::NodeCreated(id));
        }
        id
    }

    /// Add an edge in the [`WorkingAbox`] and record it on the trail.
    /// Returns `true` if the edge was newly added.
    pub fn add_edge(&mut self, from: NodeId, role: sroiq_syntax::Role, to: NodeId) -> bool {
        let cf = self.abox.canonical(from);
        let ct = self.abox.canonical(to);
        let inserted = self.abox.add_edge_unchecked(cf, role, ct);
        if inserted {
            self.trail.push(TrailEntry::EdgeAdded {
                from: cf,
                role,
                to: ct,
            });
        }
        inserted
    }

    // ---------------------------------------------------------- backjump

    /// Current trail position. Pass to [`backjump_to`] to roll back to
    /// here.
    pub fn mark(&self) -> usize {
        self.trail.mark()
    }

    /// Push a `BranchPoint` sentinel and return the allocated `BranchId`
    /// plus the trail mark **after** the push.
    ///
    /// Backjumping to the returned mark undoes every disjunct-attempt
    /// effect while keeping the BranchPoint sentinel — so the next
    /// disjunct can be tried under the same branch id. To pop the
    /// BranchPoint itself (after exhausting all disjuncts), backjump to
    /// `mark - 1`.
    pub fn push_branch(&mut self) -> (BranchId, usize) {
        let id = BranchId::from_raw(self.next_branch_id);
        self.next_branch_id = self
            .next_branch_id
            .checked_add(1)
            .expect("branch id overflow");
        self.trail.push(TrailEntry::BranchPoint(id));
        (id, self.trail.mark())
    }

    /// Roll back every state change recorded since `mark`.
    ///
    /// Trail entries are applied in reverse insertion order. The
    /// [`ProofGraph`] is **not** modified — proof nodes are append-only
    /// per PLAN §1.4; backjumping just stops citing them.
    pub fn backjump_to(&mut self, mark: usize) {
        // Pop one at a time and undo. The previous implementation
        // `.drain_back_to(mark).collect::<Vec<_>>()` allocated a fresh
        // Vec on every call to satisfy the borrow checker (couldn't
        // hold the drain iterator while calling undo_trail_entry, which
        // takes `&mut self`). Splitting the trail's pop-until off into
        // its own method lets us avoid that intermediate Vec — saves
        // an allocation per `reset_to_seed_state` on the classify
        // pair-test hot path.
        while let Some(entry) = self.trail.pop_until(mark) {
            self.undo_trail_entry(entry);
        }
    }

    /// Reclaim proof nodes added since `proof_checkpoint` and drop the
    /// `forall_target` entries keyed on them. Bounds proof-DAG growth across
    /// the reused-reasoner classify loop — without it the DAG accumulates
    /// every probe's proofs (the GALEN 13 GB blowup). `forall_target` is the
    /// one `ProofNodeId`-keyed structure NOT reclaimed by the trail (it is
    /// monotone, not trail-tracked); cleaning exactly the reclaimed ids keeps a
    /// completion's surviving ∀-targets intact for completion-reuse.
    ///
    /// MUST be called AFTER [`Self::backjump_to`] for the same boundary, so the
    /// atoms that cited these proofs are already gone.
    pub fn reclaim_proofs_to(&mut self, proof_checkpoint: usize) {
        let removed = self.proof.reclaim_to(proof_checkpoint);
        if removed.is_empty() || (self.forall_target.is_empty() && self.forall_role.is_empty()) {
            return;
        }
        if proof_checkpoint == 0 {
            self.forall_target.clear();
            self.forall_role.clear();
            return;
        }
        // `IndexMap::retain` preserves exact insertion order in O(len) time,
        // avoiding the O(removed * len) quadratic blowup of calling
        // `shift_remove` per reclaimed proof node.
        let proof = &self.proof;
        self.forall_target.retain(|id, _| proof.get(*id).is_some());
        self.forall_role.retain(|id, _| proof.get(*id).is_some());
    }

    /// Move every ∀-propagation token from `absorbed` onto `surviving`
    /// (incremental ∀-propagation). Dedups by token key, unioning deps on a
    /// collision, and trails each move via `TokenMigrated` so a backjump that
    /// restores `forwarding[absorbed]` also restores its tokens. No-op when
    /// `absorbed` has no tokens (always, under `FullBfs`).
    fn migrate_tokens(&mut self, absorbed: NodeId, surviving: NodeId) {
        let Some(abs_tokens) = self.forall_tokens.shift_remove(&absorbed) else {
            return;
        };
        for (key, abs_deps) in abs_tokens {
            let surviving_prev = self
                .forall_tokens
                .get(&surviving)
                .and_then(|m| m.get(&key))
                .cloned();
            let merged = match &surviving_prev {
                Some(prev) => {
                    self.forall_token_count = self
                        .forall_token_count
                        .checked_sub(1)
                        .expect("forall token accounting underflow on merge");
                    prev.union(&abs_deps)
                }
                None => abs_deps.clone(),
            };
            self.forall_tokens
                .entry(surviving)
                .or_default()
                .insert(key, merged);
            self.trail.push(TrailEntry::TokenMigrated {
                absorbed,
                surviving,
                key,
                abs_deps,
                surviving_prev,
            });
        }
    }

    fn undo_trail_entry(&mut self, entry: TrailEntry) {
        match entry {
            TrailEntry::AtomAdded(atom) => self.undo_atom_add(&atom),
            TrailEntry::EqualityAdded { .. } => {
                // Equality events have no GroundIndex entry. Forwarding and
                // migrated facts are undone by their own trail entries.
            }
            TrailEntry::AtomRemoved { atom, proof } => {
                self.redo_atom_add(&atom, proof);
            }
            TrailEntry::EdgeAdded { from, role, to } => {
                self.abox.remove_edge_unchecked(from, role, to);
            }
            TrailEntry::EdgeRemoved { from, role, to } => {
                self.abox.add_edge_unchecked(from, role, to);
            }
            TrailEntry::NodeCreated(node) => {
                self.abox.remove_node_unchecked(node);
            }
            TrailEntry::ForwardingSet { absorbed, prev } => match prev {
                Some(p) => self.abox.set_forwarding_unchecked(absorbed, p),
                None => self.abox.clear_forwarding_unchecked(absorbed),
            },
            TrailEntry::IdentityDependenciesMerged {
                absorbed,
                surviving,
                absorbed_prev,
                surviving_prev,
                absorbed_proof,
                surviving_proof,
            } => {
                for (node, previous) in [(absorbed, absorbed_proof), (surviving, surviving_proof)] {
                    if let Some(proof) = previous {
                        self.identity_proofs.insert(node, proof);
                    } else {
                        self.identity_proofs.shift_remove(&node);
                    }
                }
                match absorbed_prev {
                    Some(previous) => {
                        self.identity_dependencies.insert(absorbed, previous);
                    }
                    None => {
                        self.identity_dependencies.shift_remove(&absorbed);
                    }
                }
                match surviving_prev {
                    Some(previous) => {
                        self.identity_dependencies.insert(surviving, previous);
                    }
                    None => {
                        self.identity_dependencies.shift_remove(&surviving);
                    }
                }
            }
            TrailEntry::DistinctPairAdded => {
                let (_, _, deps, _) = self
                    .distinct_pairs
                    .pop()
                    .expect("distinct-pair trail/index out of sync");
                self.distinctness_record_count = self
                    .distinctness_record_count
                    .checked_sub(1usize.saturating_add(deps.len()))
                    .expect("distinct-pair retained accounting underflow");
            }
            TrailEntry::DistinctGroupAdded => {
                let group_id = self
                    .distinct_groups
                    .len()
                    .checked_sub(1)
                    .expect("distinct-group trail/index out of sync");
                let group = self
                    .distinct_groups
                    .pop()
                    .expect("distinct-group trail/index out of sync");
                self.distinctness_record_count = self
                    .distinctness_record_count
                    .checked_sub(Self::distinct_group_record_count(
                        group.members.len(),
                        group.deps.len(),
                    ))
                    .expect("distinct-group retained accounting underflow");
                for (index, &member) in group.members.iter().enumerate() {
                    let canonical = self.abox.canonical(member);
                    let expected = DistinctMembership {
                        group_id,
                        introduced: index >= group.introduced_from,
                    };
                    let remove_bucket = {
                        let memberships = self
                            .distinct_group_memberships
                            .get_mut(&canonical)
                            .expect("missing distinct-group membership during undo");
                        let position = memberships
                            .iter()
                            .rposition(|&candidate| candidate == expected)
                            .expect("missing distinct-group id during undo");
                        memberships.remove(position);
                        memberships.is_empty()
                    };
                    if remove_bucket {
                        self.distinct_group_memberships.shift_remove(&canonical);
                    }
                }
            }
            TrailEntry::DistinctMembershipsMerged {
                absorbed,
                surviving,
                surviving_previous_len,
                surviving_existed,
            } => {
                let absorbed_memberships = {
                    let memberships = self
                        .distinct_group_memberships
                        .get_mut(&surviving)
                        .expect("missing merged distinct-group memberships during undo");
                    memberships
                        .drain(surviving_previous_len..)
                        .collect::<SmallVec<[DistinctMembership; 2]>>()
                };
                if !surviving_existed {
                    let removed = self.distinct_group_memberships.shift_remove(&surviving);
                    debug_assert!(removed.is_some_and(|memberships| memberships.is_empty()));
                }
                self.distinct_group_memberships
                    .insert(absorbed, absorbed_memberships);
            }
            TrailEntry::ClashRecorded(clash_id) => {
                if let Some(top) = self.clashes.last().copied()
                    && top == clash_id
                {
                    self.clashes.pop();
                } else {
                    // Defensive: scan and remove. Should be rare.
                    self.clashes.retain(|&id| id != clash_id);
                }
            }
            TrailEntry::DataForallHistoryAdded {
                node,
                property,
                forall_concept,
            } => {
                self.data_forall_history
                    .swap_remove(&(node, property, forall_concept));
            }
            TrailEntry::TokenAdded { node, key } => {
                // shift_remove (NOT swap_remove): the per-node token map is
                // iterated by the edge step, so removal must preserve the
                // insertion order of survivors ⇒ a backjump+re-derive yields a
                // store byte-identical to a fresh forward build.
                if let Some(tokens) = self.forall_tokens.get_mut(&node) {
                    if tokens.shift_remove(&key).is_some() {
                        self.forall_token_count = self
                            .forall_token_count
                            .checked_sub(1)
                            .expect("forall token accounting underflow on backjump");
                    }
                    if tokens.is_empty() {
                        self.forall_tokens.shift_remove(&node);
                    }
                }
            }
            TrailEntry::TokenDepsUpdated { node, key, prev } => {
                if let Some(slot) = self
                    .forall_tokens
                    .get_mut(&node)
                    .and_then(|tokens| tokens.get_mut(&key))
                {
                    *slot = prev;
                }
            }
            TrailEntry::TokenMigrated {
                absorbed,
                surviving,
                key,
                abs_deps,
                surviving_prev,
            } => {
                let restored_deduplicated_entry = surviving_prev.is_some();
                // Reverse the migration on `surviving`...
                if let Some(tokens) = self.forall_tokens.get_mut(&surviving) {
                    match surviving_prev {
                        Some(prev) => {
                            if let Some(slot) = tokens.get_mut(&key) {
                                *slot = prev;
                            }
                        }
                        None => {
                            tokens.shift_remove(&key);
                            if tokens.is_empty() {
                                self.forall_tokens.shift_remove(&surviving);
                            }
                        }
                    }
                }
                // ...and restore it on `absorbed`.
                self.forall_tokens
                    .entry(absorbed)
                    .or_default()
                    .insert(key, abs_deps);
                if restored_deduplicated_entry {
                    self.forall_token_count = self
                        .forall_token_count
                        .checked_add(1)
                        .expect("forall token accounting overflow on merge undo");
                }
            }
            TrailEntry::SymbolicDataEdgeAdded {
                edge,
                created_bucket,
            } => {
                self.symbolic_data.undo_insert(&edge, created_bucket);
            }
            TrailEntry::SymbolicDataEdgesMigrated(migration) => {
                self.symbolic_data.undo_migration(&migration);
            }
            TrailEntry::BranchPoint(_) => {
                // Sentinel; nothing to undo on its own.
            }
        }
    }

    fn undo_atom_add(&mut self, atom: &GroundAtom) {
        // Remember that some atom has been removed from the index;
        // `is_premise_still_valid` reads this to decide whether to do
        // the per-premise existence check.
        self.had_atom_removal = true;
        match *atom {
            GroundAtom::Concept { c, polarity, n } => {
                self.index.remove_concept(n, c, polarity);
            }
            GroundAtom::Role { r, from, to } => {
                self.index.remove_edge_proof(from, to, r);
            }
            GroundAtom::SelfRole { r, polarity, n } => {
                self.index.remove_self(n, r, polarity);
            }
            GroundAtom::Nominal { o, polarity, n } => {
                self.index.remove_nominal(n, o, polarity);
            }
            GroundAtom::DataProperty { p, from, to } => {
                self.index.remove_data_proof(from, p, to);
            }
            GroundAtom::Equal { .. } => {
                // No GroundIndex entry to undo for equality atoms.
            }
        }
    }

    fn redo_atom_add(&mut self, atom: &GroundAtom, proof: ProofNodeId) {
        match *atom {
            GroundAtom::Concept { c, polarity, n } => {
                self.index.insert_concept(n, c, polarity, proof);
            }
            GroundAtom::Role { r, from, to } => {
                self.index.insert_edge_proof(from, to, r, proof);
            }
            GroundAtom::SelfRole { r, polarity, n } => {
                self.index.insert_self(n, r, polarity, proof);
            }
            GroundAtom::Nominal { o, polarity, n } => {
                self.index.insert_nominal(n, o, polarity, proof);
            }
            GroundAtom::DataProperty { p, from, to } => {
                self.index.insert_data_proof(from, p, to, proof);
            }
            GroundAtom::Equal { .. } => {}
        }
    }

    // ----------------------------------------------------------- merge

    /// Merge `absorbed` into `surviving`. **The recommended merge entry
    /// point** — orchestrates all four sides of the operation:
    ///
    /// 1. Migrate every concept / self / nominal label from `absorbed`
    ///    to `surviving`. Honours first-derivation-wins on collisions
    ///    (the survivor's existing proof stands).
    /// 2. Migrate edge proofs incident to `absorbed`, canonicalising the
    ///    other endpoint.
    /// 3. Update `WorkingAbox`'s forwarding map and rewrite
    ///    `EdgeIndex` (via [`WorkingAbox::forward`]).
    ///
    /// Currently destructive on the [`GroundIndex`] — Phase 4's trail
    /// will redesign for non-destructive O(1) backjump (see PLAN §4.7).
    /// Self-merges are no-ops; canonicalising both arguments first
    /// short-circuits when the two nodes already share a representative.
    /// Record "`a` and `b` may never be merged" (the SROIQ ≠-relation).
    /// `deps`/`proof` cite the asserting evidence for CDBJ-correct clash blame.
    pub fn add_distinct_pair(
        &mut self,
        a: NodeId,
        b: NodeId,
        deps: DependencySet,
        proof: ProofNodeId,
    ) {
        self.distinctness_record_count = self
            .distinctness_record_count
            .saturating_add(1usize.saturating_add(deps.len()));
        self.distinct_pairs.push((a, b, deps, proof));
        self.trail.push(TrailEntry::DistinctPairAdded);
    }

    /// Record one compact all-different constraint. The caller supplies the
    /// complete witness set for one minimum-cardinality firing and the index
    /// of its first newly introduced witness. Pairs of reused witnesses keep
    /// their earlier evidence; every pair involving an introduced witness is
    /// covered without materialising pair records. Cancellation is polled
    /// while canonicalising and indexing members; a partial membership suffix
    /// is removed before returning `Cancelled`.
    pub(crate) fn add_distinct_group(
        &mut self,
        members: Vec<NodeId>,
        introduced_from: usize,
        deps: DependencySet,
        proof: ProofNodeId,
        cancel_token: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        if members.len() < 2 || introduced_from >= members.len() {
            return Ok(());
        }
        let mut canonical_members = Vec::with_capacity(members.len());
        for member in members {
            if cancel_token.is_some_and(crate::CancellationToken::is_cancelled) {
                return Err(crate::cancel::Cancelled);
            }
            canonical_members.push(self.abox.canonical(member));
        }
        let members = canonical_members;
        debug_assert!({
            let mut seen = FxSet::default();
            members.iter().all(|member| seen.insert(*member))
        });

        let group_id = self.distinct_groups.len();
        for (index, &member) in members.iter().enumerate() {
            if cancel_token.is_some_and(crate::CancellationToken::is_cancelled) {
                for &inserted in members[..index].iter().rev() {
                    let remove_bucket = self
                        .distinct_group_memberships
                        .get_mut(&inserted)
                        .is_some_and(|memberships| {
                            memberships.pop();
                            memberships.is_empty()
                        });
                    if remove_bucket {
                        self.distinct_group_memberships.shift_remove(&inserted);
                    }
                }
                return Err(crate::cancel::Cancelled);
            }
            self.distinct_group_memberships
                .entry(member)
                .or_default()
                .push(DistinctMembership {
                    group_id,
                    introduced: index >= introduced_from,
                });
        }
        self.distinctness_record_count = self
            .distinctness_record_count
            .saturating_add(Self::distinct_group_record_count(members.len(), deps.len()));
        self.distinct_groups.push(DistinctGroup {
            members: members.into(),
            introduced_from,
            deps,
            proof,
        });
        self.trail.push(TrailEntry::DistinctGroupAdded);
        Ok(())
    }

    /// Move compact-group memberships with an identity merge. Appending the
    /// absorbed bucket lets the trail retain only the survivor's old length:
    /// undo splits the suffix back out instead of cloning a growing component
    /// on every merge. Duplicate IDs are deliberately retained when a
    /// forbidden merge collapses two members of one group.
    fn merge_distinct_group_memberships(&mut self, absorbed: NodeId, surviving: NodeId) {
        let Some(absorbed_memberships) = self.distinct_group_memberships.shift_remove(&absorbed)
        else {
            return;
        };

        let surviving_existed = self.distinct_group_memberships.contains_key(&surviving);
        let surviving_memberships = self
            .distinct_group_memberships
            .entry(surviving)
            .or_default();
        let surviving_previous_len = surviving_memberships.len();
        surviving_memberships.extend(absorbed_memberships);
        self.trail.push(TrailEntry::DistinctMembershipsMerged {
            absorbed,
            surviving,
            surviving_previous_len,
            surviving_existed,
        });
    }

    /// Does equating `x` and `y` (canonical) violate a recorded
    /// distinctness constraint? Returns the constraint's deps + proof.
    /// Explicit pairs are canonicalised on read. Compact ≥-rule groups use
    /// the reversible canonical-membership index, so a common all-different
    /// lookup is an intersection of two short inline group-ID lists instead
    /// of a scan over O(k²) materialised pairs.
    pub fn distinct_violation(&self, x: NodeId, y: NodeId) -> Option<(DependencySet, ProofNodeId)> {
        let cx = self.abox.canonical(x);
        let cy = self.abox.canonical(y);
        for (a, b, deps, proof) in &self.distinct_pairs {
            let ca = self.abox.canonical(*a);
            let cb = self.abox.canonical(*b);
            if (ca == cx && cb == cy) || (ca == cy && cb == cx) {
                return Some((
                    deps.union(self.identity_dependencies_for(cx))
                        .union(self.identity_dependencies_for(cy)),
                    *proof,
                ));
            }
        }

        let left = self.distinct_group_memberships.get(&cx)?;
        let group_id = if cx == cy {
            left.iter().enumerate().find_map(|(index, candidate)| {
                left[index + 1..]
                    .iter()
                    .find(|other| {
                        candidate.group_id == other.group_id
                            && (candidate.introduced || other.introduced)
                    })
                    .map(|_| candidate.group_id)
            })?
        } else {
            let right = self.distinct_group_memberships.get(&cy)?;
            let (shorter, longer) = if left.len() <= right.len() {
                (left, right)
            } else {
                (right, left)
            };
            shorter.iter().find_map(|candidate| {
                longer
                    .iter()
                    .find(|other| {
                        candidate.group_id == other.group_id
                            && (candidate.introduced || other.introduced)
                    })
                    .map(|_| candidate.group_id)
            })?
        };
        let group = &self.distinct_groups[group_id];
        Some((
            group
                .deps
                .union(self.identity_dependencies_for(cx))
                .union(self.identity_dependencies_for(cy)),
            group.proof,
        ))
    }

    /// Evidence for an inequality between current representatives, including
    /// the equalities that map its original endpoints to those representatives.
    /// Dropping these identities can make a branch-dependent counting clash
    /// appear unconditional, even when every counted edge has an older proof.
    pub(crate) fn distinct_evidence(
        &self,
        x: NodeId,
        y: NodeId,
    ) -> Option<(DependencySet, SmallVec<[ProofNodeId; 4]>)> {
        let (deps, original) = self.distinct_violation(x, y)?;
        let mut premises = smallvec::smallvec![original];
        for node in [self.abox.canonical(x), self.abox.canonical(y)] {
            if let Some(&proof) = self.identity_proofs.get(&node)
                && !premises.contains(&proof)
            {
                premises.push(proof);
            }
        }
        Some((deps, premises))
    }

    pub fn merge(&mut self, absorbed: NodeId, surviving: NodeId) {
        self.merge_with_cause(absorbed, surviving, DependencySet::empty());
    }

    /// [`Self::merge`] with the CAUSE's dependency set threaded through.
    ///
    /// `cause_deps` describes why the merge happened (the deps of the
    /// `Equal` assertion or ≤-trigger that forced it). Every label/edge
    /// re-homed onto the survivor gets a fresh
    /// [`Justification::MergeMigration`] proof node whose deps union
    /// the original fact's deps with `cause_deps` — so a clash arising
    /// from a migrated fact blames the branch whose merge choice
    /// produced it, and CDBJ can retry the alternative. With empty
    /// `cause_deps` the original proofs are reused unchanged (the
    /// pre-existing fast path for unconditional merges).
    pub fn merge_with_cause(
        &mut self,
        absorbed: NodeId,
        surviving: NodeId,
        cause_deps: DependencySet,
    ) {
        self.merge_with_proof(absorbed, surviving, cause_deps, None);
    }

    fn merge_with_proof(
        &mut self,
        absorbed: NodeId,
        surviving: NodeId,
        cause_deps: DependencySet,
        cause: Option<ProofNodeId>,
    ) {
        let absorbed = self.abox.canonical(absorbed);
        let surviving = self.abox.canonical(surviving);
        if absorbed == surviving {
            return;
        }
        let absorbed_identity_deps = self.identity_dependencies.shift_remove(&absorbed);
        let surviving_identity_deps = self.identity_dependencies.get(&surviving).cloned();
        let cause_deps = cause_deps
            .union(
                absorbed_identity_deps
                    .as_ref()
                    .unwrap_or(&DependencySet::empty()),
            )
            .union(
                surviving_identity_deps
                    .as_ref()
                    .unwrap_or(&DependencySet::empty()),
            );
        let absorbed_proof = self.identity_proofs.shift_remove(&absorbed);
        let surviving_proof = self.identity_proofs.get(&surviving).copied();
        let cause = cause.map(|cause| {
            let mut premises = smallvec::smallvec![cause];
            for proof in [absorbed_proof, surviving_proof].into_iter().flatten() {
                if !premises.contains(&proof) {
                    premises.push(proof);
                }
            }
            if premises.len() == 1 {
                cause
            } else {
                self.proof.add(ProofNode {
                    conclusion: ProofConclusion::Equality {
                        a: absorbed,
                        b: surviving,
                    },
                    justification: Justification::IdentityMerge { premises },
                    deps: cause_deps.clone(),
                    depth: self.depth,
                })
            }
        });
        if let Some(proof) = cause {
            self.identity_proofs.insert(surviving, proof);
        }
        if !cause_deps.is_empty() {
            self.identity_dependencies
                .insert(surviving, cause_deps.clone());
        }
        self.trail.push(TrailEntry::IdentityDependenciesMerged {
            absorbed,
            surviving,
            absorbed_prev: absorbed_identity_deps,
            surviving_prev: surviving_identity_deps,
            absorbed_proof,
            surviving_proof,
        });

        // HermiT's merge-prune step: drop `absorbed`'s blockable tree
        // descendants before anything migrates. The subtree existed to
        // satisfy `absorbed`'s ∃/≥-constraints; those trigger labels
        // migrate to `surviving` below and re-fire there (the walker
        // routes migrated atoms through `try_fire_rule`), regrowing
        // whatever is still needed. Leaving the orphaned subtree alive
        // instead yields the classic yo-yo divergence: an NI-converted
        // chain node keeps a dangling child that re-points at the
        // nominal, gets converted, leaves another child, … unbounded.
        // All removals are trail-recorded, so backjumps restore the
        // subtree byte-exactly.
        self.prune_blockable_descendants(absorbed, surviving);

        // Incremental ∀-propagation: move `absorbed`'s automaton tokens onto
        // `surviving` BEFORE the survivor-edge re-walk (driven by the synthetic
        // `Equal` → `propagate_atoms_added_since`), so they re-step over
        // `surviving`'s full post-rewrite edge set. No-op (and inert) under
        // `FullBfs` since `forall_tokens` is empty then.
        self.migrate_tokens(absorbed, surviving);

        // Keep retained datatype witnesses attached to the identity
        // component that now owns their object subject. This happens before
        // forwarding is installed so the index sees the canonical pre-merge
        // endpoints; the exact migration payload is trailed and restored
        // before the identity merge is undone.
        let symbolic_migration = self
            .symbolic_data
            .migrate_subject_untrailed(absorbed, surviving);
        if !symbolic_migration.is_empty() {
            self.trail
                .push(TrailEntry::SymbolicDataEdgesMigrated(symbolic_migration));
        }

        // Snapshot labels and edge proofs incident to `absorbed`.
        let concept_labels = self.index.concept_labels_for(absorbed);
        let self_labels = self.index.self_labels_for(absorbed);
        let nominal_labels = self.index.nominal_labels_for(absorbed);
        let edge_proofs = self.index.edge_proofs_incident_to(absorbed);
        let data_proofs = self.index.data_proofs_for(absorbed);

        // Drop them from absorbed and trail-record each as AtomRemoved
        // so backjump can restore the original state.
        for (c, p, proof) in &concept_labels {
            self.index.remove_concept(absorbed, *c, *p);
            self.trail.push(TrailEntry::AtomRemoved {
                atom: GroundAtom::Concept {
                    c: *c,
                    polarity: *p,
                    n: absorbed,
                },
                proof: *proof,
            });
        }
        for (r, p, proof) in &self_labels {
            self.index.remove_self(absorbed, *r, *p);
            self.trail.push(TrailEntry::AtomRemoved {
                atom: GroundAtom::SelfRole {
                    r: *r,
                    polarity: *p,
                    n: absorbed,
                },
                proof: *proof,
            });
        }
        for (o, p, proof) in &nominal_labels {
            self.index.remove_nominal(absorbed, *o, *p);
            self.trail.push(TrailEntry::AtomRemoved {
                atom: GroundAtom::Nominal {
                    o: *o,
                    polarity: *p,
                    n: absorbed,
                },
                proof: *proof,
            });
        }
        for (from, to, r, proof) in &edge_proofs {
            self.index.remove_edge_proof(*from, *to, *r);
            self.trail.push(TrailEntry::AtomRemoved {
                atom: GroundAtom::Role {
                    r: *r,
                    from: *from,
                    to: *to,
                },
                proof: *proof,
            });
        }

        for &(p, to, proof) in &data_proofs {
            self.index.remove_data_proof(absorbed, p, to);
            self.trail.push(TrailEntry::AtomRemoved {
                atom: GroundAtom::DataProperty {
                    p,
                    from: absorbed,
                    to,
                },
                proof,
            });
        }

        // Snapshot the EdgeIndex changes that `forward` will apply, so
        // we can record them on the trail too.
        let outgoing_edges: Vec<(sroiq_syntax::Role, NodeId)> =
            self.abox.outgoing(absorbed).collect();
        let incoming_edges: Vec<(NodeId, sroiq_syntax::Role)> =
            self.abox.edges().incoming(absorbed).collect();

        // Keep the all-different lookup index keyed by current identity
        // representatives. This is trailed before forwarding so rollback
        // first restores the canonical representatives, then their exact
        // membership buckets.
        self.merge_distinct_group_memberships(absorbed, surviving);

        // Set forwarding pointer + rewrite EdgeIndex via the low-level
        // primitive. We bypass `WorkingAbox::forward` and do the work
        // here so we can interleave trail entries. `absorbed` is
        // canonical at this point (canonicalised above), so no prior
        // forwarding entry exists for it.
        self.abox.set_forwarding_unchecked(absorbed, surviving);
        self.trail.push(TrailEntry::ForwardingSet {
            absorbed,
            prev: None,
        });

        // Rewrite outgoing edges absorbed → surviving.
        for (role, to) in outgoing_edges {
            let canon_to = self.abox.canonical(to);
            self.abox.remove_edge_unchecked(absorbed, role, to);
            self.trail.push(TrailEntry::EdgeRemoved {
                from: absorbed,
                role,
                to,
            });
            if self.abox.add_edge_unchecked(surviving, role, canon_to) {
                self.trail.push(TrailEntry::EdgeAdded {
                    from: surviving,
                    role,
                    to: canon_to,
                });
            }
        }
        for (from, role) in incoming_edges {
            let canon_from = self.abox.canonical(from);
            self.abox.remove_edge_unchecked(from, role, absorbed);
            self.trail.push(TrailEntry::EdgeRemoved {
                from,
                role,
                to: absorbed,
            });
            if self.abox.add_edge_unchecked(canon_from, role, surviving) {
                self.trail.push(TrailEntry::EdgeAdded {
                    from: canon_from,
                    role,
                    to: surviving,
                });
            }
        }

        // Re-insert labels at surviving. insert_* is
        // first-derivation-wins, so collisions retain the survivor's
        // existing proof.
        for (c, p, proof) in concept_labels {
            let atom = GroundAtom::Concept {
                c,
                polarity: p,
                n: surviving,
            };
            let proof = self.migration_proof(&atom, proof, &cause_deps, cause);
            // Migration bypasses assert_ground, so run clash detection
            // here: a survivor holding `¬A` absorbing a node holding
            // `A` previously produced a non-clashing node carrying
            // both (EVALUATION_2026-06.md §2.4 engine-level note).
            self.detect_and_record_migration_clash(&atom, proof);
            if self.index.insert_concept(surviving, c, p, proof) {
                self.trail.push(TrailEntry::AtomAdded(atom));
            }
        }
        for (r, p, proof) in self_labels {
            let atom = GroundAtom::SelfRole {
                r,
                polarity: p,
                n: surviving,
            };
            let proof = self.migration_proof(&atom, proof, &cause_deps, cause);
            self.detect_and_record_migration_clash(&atom, proof);
            if self.index.insert_self(surviving, r, p, proof) {
                self.trail.push(TrailEntry::AtomAdded(atom));
            }
        }
        for (o, p, proof) in nominal_labels {
            let atom = GroundAtom::Nominal {
                o,
                polarity: p,
                n: surviving,
            };
            let proof = self.migration_proof(&atom, proof, &cause_deps, cause);
            self.detect_and_record_migration_clash(&atom, proof);
            if self.index.insert_nominal(surviving, o, p, proof) {
                self.trail.push(TrailEntry::AtomAdded(atom));
            }
        }
        for (from, to, r, proof) in edge_proofs {
            let new_from = if from == absorbed { surviving } else { from };
            let new_to = if to == absorbed { surviving } else { to };
            let atom = GroundAtom::Role {
                r,
                from: new_from,
                to: new_to,
            };
            let proof = self.migration_proof(&atom, proof, &cause_deps, cause);
            if self.index.insert_edge_proof(new_from, new_to, r, proof) {
                self.trail.push(TrailEntry::AtomAdded(atom));
            }
        }

        for (p, to, proof) in data_proofs {
            let atom = GroundAtom::DataProperty {
                p,
                from: surviving,
                to,
            };
            let proof = self.migration_proof(&atom, proof, &cause_deps, cause);
            if self.index.insert_data_proof(surviving, p, to, proof) {
                self.trail.push(TrailEntry::AtomAdded(atom));
            }
        }

        // Phase 13/15 — emit a synthetic `Equal` trail entry so the
        // trail walker can route it through `fire_matcher_for`. The
        // matcher's Equal subscription (InterestIndex.by_equal) lets
        // Equal-bodied clauses (DifferentIndividuals(a, b) → clash if
        // canonical(a) == canonical(b)) fire reactively post-merge.
        // Without this, DifferentIndividuals clashes are silent on
        // the SROIQ tableau path.
        self.trail.push(TrailEntry::EqualityAdded {
            a: absorbed,
            b: surviving,
            proof: cause,
        });
    }

    /// Allocate a [`Justification::MergeMigration`] proof for a fact
    /// re-homed during a merge: deps = original deps ∪ merge-cause deps.
    /// Asserted equalities retain a proof edge even with empty dependencies,
    /// so explanations preserve the axioms that established the identity.
    /// Low-level merges without a cause proof can reuse unconditional facts.
    fn migration_proof(
        &mut self,
        atom: &GroundAtom,
        original: ProofNodeId,
        cause_deps: &DependencySet,
        cause: Option<ProofNodeId>,
    ) -> ProofNodeId {
        if cause_deps.is_empty() && cause.is_none() {
            return original;
        }
        let deps = self.proof.deps_of(original).union(cause_deps);
        self.proof.add(ProofNode {
            conclusion: self.atom_to_conclusion(atom),
            justification: Justification::MergeMigration { original, cause },
            deps,
            depth: self.depth,
        })
    }

    /// Equality-choice branches that formed the current identity component.
    /// Consumers outside GroundIndex need these after subjects are identified.
    pub(crate) fn identity_dependencies_for(&self, node: NodeId) -> &DependencySet {
        static EMPTY: std::sync::LazyLock<DependencySet> =
            std::sync::LazyLock::new(DependencySet::empty);
        self.identity_dependencies
            .get(&self.abox.canonical(node))
            .unwrap_or(&EMPTY)
    }

    /// Remove `absorbed`'s blockable tree descendants from the live
    /// state (labels, edge proofs, stored edges) — the prune half of
    /// HermiT's merge operation. Node records stay in the slotmap as
    /// inert husks (no labels → never a blocker, never matched); every
    /// removal is trail-recorded so backjumps restore the subtree.
    /// Skips forwarded nodes (their facts live on at their survivor)
    /// and never touches `surviving` or non-blockable nodes.
    fn prune_blockable_descendants(&mut self, absorbed: NodeId, surviving: NodeId) {
        let mut stack: Vec<NodeId> = Vec::new();
        let mut seen: FxSet<NodeId> = FxSet::default();
        let frontier_of = |this: &Self, parent: NodeId| -> Vec<NodeId> {
            this.abox
                .outgoing(parent)
                .map(|(_, to)| to)
                .filter(|&to| {
                    let cc = this.abox.canonical(to);
                    cc == to
                        && cc != surviving
                        && cc != parent
                        && this.abox.get(cc).is_some_and(|n| {
                            n.is_blockable()
                                && n.tree_parent.map(|p| this.abox.canonical(p)) == Some(parent)
                        })
                })
                .collect()
        };
        for c in frontier_of(self, absorbed) {
            if seen.insert(c) {
                stack.push(c);
            }
        }
        while let Some(d) = stack.pop() {
            for c in frontier_of(self, d) {
                if seen.insert(c) {
                    stack.push(c);
                }
            }
            self.prune_node(d);
        }
    }

    /// Drop every fact and stored edge incident to `d` (trail-recorded).
    fn prune_node(&mut self, d: NodeId) {
        // Queued matcher firings may reference the pruned facts;
        // `is_premise_still_valid` must re-check them from here on.
        self.had_atom_removal = true;
        for (c, p, proof) in self.index.concept_labels_for(d) {
            self.index.remove_concept(d, c, p);
            self.trail.push(TrailEntry::AtomRemoved {
                atom: GroundAtom::Concept {
                    c,
                    polarity: p,
                    n: d,
                },
                proof,
            });
        }
        for (r, p, proof) in self.index.self_labels_for(d) {
            self.index.remove_self(d, r, p);
            self.trail.push(TrailEntry::AtomRemoved {
                atom: GroundAtom::SelfRole {
                    r,
                    polarity: p,
                    n: d,
                },
                proof,
            });
        }
        for (o, p, proof) in self.index.nominal_labels_for(d) {
            self.index.remove_nominal(d, o, p);
            self.trail.push(TrailEntry::AtomRemoved {
                atom: GroundAtom::Nominal {
                    o,
                    polarity: p,
                    n: d,
                },
                proof,
            });
        }
        for (from, to, r, proof) in self.index.edge_proofs_incident_to(d) {
            self.index.remove_edge_proof(from, to, r);
            self.trail.push(TrailEntry::AtomRemoved {
                atom: GroundAtom::Role { r, from, to },
                proof,
            });
        }
        let outgoing: Vec<(Role, NodeId)> = self.abox.outgoing(d).collect();
        for (role, to) in outgoing {
            self.abox.remove_edge_unchecked(d, role, to);
            self.trail
                .push(TrailEntry::EdgeRemoved { from: d, role, to });
        }
        let incoming: Vec<(NodeId, Role)> = self.abox.edges().incoming(d).collect();
        for (from, role) in incoming {
            self.abox.remove_edge_unchecked(from, role, d);
            self.trail
                .push(TrailEntry::EdgeRemoved { from, role, to: d });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slotmap::Key;
    use sroiq_rbox::StateId;
    use sroiq_syntax::{AxiomId, ConceptName, RoleName};

    fn cn(id: u32) -> ConceptName {
        ConceptName::from_raw(id)
    }
    fn rn(id: u32) -> RoleName {
        RoleName::from_raw(id)
    }
    fn aid(id: u32) -> AxiomId {
        AxiomId::from_raw(id)
    }

    #[test]
    fn ni_pool_checkpoint_reclaims_later_names_and_reuses_the_range() {
        let mut state = NiRuleState::new();
        let first_target = Concept::Named(cn(0));
        let first = state
            .get_or_mint(
                IndividualName::from_raw(0),
                Role::Atomic(rn(0)),
                2,
                &first_target,
                1_000,
                8,
            )
            .unwrap();
        let checkpoint = state.checkpoint();
        let second_target = Concept::Named(cn(1));
        let second = state
            .get_or_mint(
                IndividualName::from_raw(0),
                Role::Atomic(rn(0)),
                2,
                &second_target,
                1_000,
                8,
            )
            .unwrap();
        assert_eq!(state.pool_count(), 2);
        assert_eq!(state.name_count(), 4);

        state.reset_to(checkpoint);
        assert_eq!(state.pool_count(), 1);
        assert_eq!(state.name_count(), 2);
        assert!(
            state
                .get(
                    IndividualName::from_raw(0),
                    Role::Atomic(rn(0)),
                    2,
                    &second_target
                )
                .is_none()
        );

        let replacement = state
            .get_or_mint(
                IndividualName::from_raw(0),
                Role::Atomic(rn(1)),
                2,
                &second_target,
                1_000,
                8,
            )
            .unwrap();
        assert_eq!(replacement, second);
        assert_eq!(
            first.iter().collect::<Vec<_>>(),
            vec![
                IndividualName::from_raw(1_000),
                IndividualName::from_raw(1_001)
            ]
        );
    }

    #[test]
    fn ni_pool_survives_ordinary_tableau_backjump() {
        let mut tableau = Tableau::new();
        let mark = tableau.mark();
        let target = Concept::Named(cn(0));
        let names = tableau
            .ni_state
            .get_or_mint(
                IndividualName::from_raw(0),
                Role::Atomic(rn(0)),
                1,
                &target,
                1_000,
                8,
            )
            .unwrap();
        let node = tableau.create_or_lookup_nominal(names.iter().next().unwrap());
        assert!(tableau.abox.get(node).is_some());

        tableau.backjump_to(mark);

        assert!(tableau.abox.get(node).is_none());
        assert_eq!(tableau.ni_state.pool_count(), 1);
        assert_eq!(tableau.ni_state.name_count(), 1);
        assert_eq!(
            tableau
                .ni_state
                .get(IndividualName::from_raw(0), Role::Atomic(rn(0)), 1, &target)
                .unwrap(),
            names
        );
    }

    #[test]
    fn ni_pool_identifier_overflow_is_rejected_before_allocation() {
        let mut state = NiRuleState::new();
        let error = state
            .get_or_mint(
                IndividualName::from_raw(0),
                Role::Atomic(rn(0)),
                u32::MAX,
                &Concept::Named(cn(0)),
                2,
                usize::MAX,
            )
            .unwrap_err();
        assert_eq!(
            error,
            NiMintError::IdentifierSpaceExhausted {
                projected_count: u32::MAX as usize
            }
        );
        assert_eq!(state.pool_count(), 0);
        assert_eq!(state.name_count(), 0);
        assert_eq!(state.fresh_counter, 0);
    }

    #[test]
    fn forall_token_count_tracks_merge_collisions_and_backjumps() {
        let mut t = Tableau::new();
        let first = t.create_blockable_node();
        let second = t.create_blockable_node();
        let key = (
            ProofNodeId::null(),
            Role::Atomic(rn(0)),
            StateId::from_raw(0),
        );
        for node in [first, second] {
            t.reserve_forall_token(2).unwrap();
            t.forall_tokens
                .entry(node)
                .or_default()
                .insert(key, DependencySet::empty());
            t.trail.push(TrailEntry::TokenAdded { node, key });
        }
        assert_eq!(t.forall_token_count(), 2);
        assert_eq!(t.peak_forall_token_count(), 2);
        assert_eq!(t.reserve_forall_token(2), Err(3));

        let pre_merge = t.mark();
        t.merge(first, second);
        assert_eq!(
            t.forall_token_count(),
            1,
            "deduplicating equal token keys must release one live entry"
        );

        t.backjump_to(pre_merge);
        assert_eq!(t.forall_token_count(), 2);
        assert_eq!(t.forall_tokens.get(&first).map(FxMap::len), Some(1));
        assert_eq!(t.forall_tokens.get(&second).map(FxMap::len), Some(1));

        t.backjump_to(0);
        assert_eq!(t.forall_token_count(), 0);
        assert_eq!(t.peak_forall_token_count(), 2);
        assert!(t.forall_tokens.is_empty());
    }

    #[test]
    fn assert_concept_creates_proof_and_indexes_fact() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let outcome = t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        match outcome {
            AssertOutcome::Inserted(proof) => {
                assert!(t.proof.get(proof).is_some());
                assert_eq!(
                    t.index.concept_proof(alice, cn(0), Polarity::Pos),
                    Some(proof)
                );
            }
            other => panic!("expected Inserted, got {other:?}"),
        }
    }

    #[test]
    fn re_asserting_same_fact_returns_original_proof() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let first = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n: alice,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        let second = t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::singleton(7), // even with different deps
            Justification::Asserted { axiom: aid(1) }, // and a different axiom
        );
        match second {
            AssertOutcome::AlreadyPresent(p) => assert_eq!(p, first),
            other => panic!("expected AlreadyPresent, got {other:?}"),
        }
        // Proof graph still has only one node.
        assert_eq!(t.proof.len(), 1);
    }

    #[test]
    fn assert_canonicalises_endpoints() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let bob = t.abox.create_blockable_node();
        // Forward alice into bob, then assert with the absorbed id; the
        // proof should land on bob.
        t.abox.forward(alice, bob);
        let outcome = t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        let proof = outcome.proof_id().unwrap();
        // Lookup via bob (the canonical) finds the proof.
        assert_eq!(
            t.index.concept_proof(bob, cn(0), Polarity::Pos),
            Some(proof)
        );
        // The proof's conclusion records bob, not alice.
        match &t.proof.get(proof).unwrap().conclusion {
            ProofConclusion::Concept { n, .. } => assert_eq!(*n, bob),
            other => panic!("unexpected conclusion: {other:?}"),
        }
    }

    #[test]
    fn role_edge_assertion_round_trips() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let bob = t.abox.create_blockable_node();
        let outcome = t.assert_ground(
            GroundAtom::Role {
                r: Role::Atomic(rn(0)),
                from: alice,
                to: bob,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        let proof = outcome.proof_id().unwrap();
        assert_eq!(
            t.index.edge_proof(alice, bob, Role::Atomic(rn(0))),
            Some(proof)
        );
    }

    #[test]
    fn reflexive_equality_is_silent_no_op() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        let outcome = t.assert_ground(
            GroundAtom::Equal { a: alice, b: alice },
            DependencySet::empty(),
            Justification::Reflexivity,
        );
        assert_eq!(outcome, AssertOutcome::ReflexiveEquality);
        assert_eq!(t.proof.len(), 0);
    }

    #[test]
    fn proof_node_records_dependency_set_and_depth() {
        let mut t = Tableau::new();
        t.depth = 5;
        let alice = t.abox.create_blockable_node();
        let proof = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n: alice,
                },
                DependencySet::from_branches([2, 4]),
                Justification::Asserted { axiom: aid(3) },
            )
            .proof_id()
            .unwrap();
        let node = t.proof.get(proof).unwrap();
        assert_eq!(node.depth, 5);
        assert_eq!(node.deps.iter().collect::<Vec<_>>(), vec![2, 4]);
    }

    #[test]
    fn polarity_clash_recorded_on_assert() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        // Assert +A(alice) then ¬A(alice).
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        assert!(!t.is_inconsistent());
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Neg,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(1) },
        );
        assert!(t.is_inconsistent());
        assert_eq!(t.clashes.len(), 1);
        // Inspect the clash node.
        let clash_node = t.proof.get(t.clashes[0]).unwrap();
        match &clash_node.conclusion {
            ProofConclusion::Clash { kind, witnesses } => {
                assert_eq!(*kind, ClashKind::ConceptPolarity);
                // Both witnesses present (the new ¬A and the existing +A).
                assert_eq!(witnesses.len(), 2);
            }
            other => panic!("expected Clash, got {other:?}"),
        }
    }

    #[test]
    fn no_clash_when_only_one_polarity_present() {
        let mut t = Tableau::new();
        let alice = t.abox.create_blockable_node();
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        assert!(!t.is_inconsistent());
    }

    #[test]
    fn nominal_polarity_clash_detected() {
        use sroiq_syntax::IndividualName;
        let mut t = Tableau::new();
        let n = t.abox.create_blockable_node();
        let o = IndividualName::from_raw(0);
        t.assert_ground(
            GroundAtom::Nominal {
                o,
                polarity: Polarity::Pos,
                n,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        t.assert_ground(
            GroundAtom::Nominal {
                o,
                polarity: Polarity::Neg,
                n,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(1) },
        );
        assert!(t.is_inconsistent());
        match &t.proof.get(t.clashes[0]).unwrap().conclusion {
            ProofConclusion::Clash { kind, .. } => {
                assert_eq!(*kind, ClashKind::NominalPolarity);
            }
            _ => panic!(),
        }
    }

    #[test]
    fn self_polarity_clash_detected() {
        let mut t = Tableau::new();
        let n = t.abox.create_blockable_node();
        let r = Role::Atomic(rn(0));
        t.assert_ground(
            GroundAtom::SelfRole {
                r,
                polarity: Polarity::Pos,
                n,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        t.assert_ground(
            GroundAtom::SelfRole {
                r,
                polarity: Polarity::Neg,
                n,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(1) },
        );
        assert!(t.is_inconsistent());
        match &t.proof.get(t.clashes[0]).unwrap().conclusion {
            ProofConclusion::Clash { kind, .. } => {
                assert_eq!(*kind, ClashKind::SelfPolarity);
            }
            _ => panic!(),
        }
    }

    #[test]
    fn merge_migrates_concept_labels_to_survivor() {
        let mut t = Tableau::new();
        let absorbed = t.abox.create_blockable_node();
        let surviving = t.abox.create_blockable_node();
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: absorbed,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        // Before merge: label is at `absorbed`.
        assert!(t.index.contains_concept(absorbed, cn(0), Polarity::Pos));
        assert!(!t.index.contains_concept(surviving, cn(0), Polarity::Pos));

        t.merge(absorbed, surviving);

        // After merge: the label moved to `surviving`.
        assert!(!t.index.contains_concept(absorbed, cn(0), Polarity::Pos));
        assert!(t.index.contains_concept(surviving, cn(0), Polarity::Pos));
    }

    #[test]
    fn merge_migrates_symbolic_data_edges_and_backjumps() {
        use sroiq_syntax::DataPropertyName;
        use sroiq_syntax::datatype::DataVarId;

        let mut t = Tableau::new();
        let absorbed = t.abox.create_blockable_node();
        let surviving = t.abox.create_blockable_node();
        let property = DataPropertyName::from_raw(7);
        let network = t.allocate_symbolic_network_id();
        let before_edge = t.mark();
        assert!(t.add_symbolic_data_edge(
            absorbed,
            property,
            network,
            DataVarId::from_raw(11),
            None,
        ));
        let before_merge = t.mark();

        t.merge(absorbed, surviving);
        assert!(t.symbolic_data_edges().contains(
            surviving,
            property,
            network,
            DataVarId::from_raw(11)
        ));
        assert!(!t.symbolic_data_edges().contains(
            absorbed,
            property,
            network,
            DataVarId::from_raw(11)
        ));

        // Undo only the merge: the edge returns to the original identity
        // component, alongside the forwarding and GroundIndex state.
        t.backjump_to(before_merge);
        assert!(t.symbolic_data_edges().contains(
            absorbed,
            property,
            network,
            DataVarId::from_raw(11)
        ));
        assert!(!t.symbolic_data_edges().contains(
            surviving,
            property,
            network,
            DataVarId::from_raw(11)
        ));

        // Undo the branch-local insertion as well; no empty bucket leaks
        // into the observable index after a complete retry.
        t.backjump_to(before_edge);
        assert!(t.symbolic_data_edges().is_empty());
    }

    #[test]
    fn symbolic_network_ids_stay_distinct_after_branch_rollback() {
        use sroiq_syntax::DataPropertyName;
        use sroiq_syntax::datatype::DataVarId;

        let mut t = Tableau::new();
        let subject = t.abox.create_blockable_node();
        let property = DataPropertyName::from_raw(8);
        let first_network = t.allocate_symbolic_network_id();
        let mark = t.mark();
        assert!(t.add_symbolic_data_edge(
            subject,
            property,
            first_network,
            DataVarId::from_raw(0),
            None,
        ));
        t.backjump_to(mark);

        let second_network = t.allocate_symbolic_network_id();
        assert_ne!(first_network, second_network);
        assert!(t.add_symbolic_data_edge(
            subject,
            property,
            second_network,
            DataVarId::from_raw(0),
            None,
        ));
        assert!(t.symbolic_data_edges().contains(
            subject,
            property,
            second_network,
            DataVarId::from_raw(0),
        ));
    }

    #[test]
    fn merge_first_derivation_wins_on_label_collision() {
        let mut t = Tableau::new();
        let absorbed = t.abox.create_blockable_node();
        let surviving = t.abox.create_blockable_node();
        // Both nodes carry +A; survivor's proof should remain authoritative.
        let surviving_proof = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n: surviving,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        let _absorbed_proof = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n: absorbed,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(1) },
            )
            .proof_id()
            .unwrap();

        t.merge(absorbed, surviving);
        assert_eq!(
            t.index.concept_proof(surviving, cn(0), Polarity::Pos),
            Some(surviving_proof),
            "first-derivation-wins: surviving's pre-existing proof must stand"
        );
    }

    #[test]
    fn merge_migrates_edge_proofs() {
        let mut t = Tableau::new();
        let absorbed = t.abox.create_blockable_node();
        let surviving = t.abox.create_blockable_node();
        let other = t.abox.create_blockable_node();
        let r = Role::Atomic(rn(0));
        // Edge absorbed --r--> other.
        t.abox.add_edge(absorbed, r, other);
        t.assert_ground(
            GroundAtom::Role {
                r,
                from: absorbed,
                to: other,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        assert!(t.index.contains_edge(absorbed, other, r));

        t.merge(absorbed, surviving);

        // Edge proof migrated to surviving.
        assert!(t.index.contains_edge(surviving, other, r));
        assert!(!t.index.contains_edge(absorbed, other, r));
    }

    #[test]
    fn merge_self_merge_is_noop() {
        let mut t = Tableau::new();
        let n = t.abox.create_blockable_node();
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        // No panic, no change to index.
        t.merge(n, n);
        assert!(t.index.contains_concept(n, cn(0), Polarity::Pos));
    }

    #[test]
    fn compact_distinctness_index_tracks_merges_and_backjumps() {
        let mut t = Tableau::new();
        let first = t.create_blockable_node();
        let second = t.create_blockable_node();
        let third = t.create_blockable_node();
        let alias = t.create_blockable_node();
        let reused_proof = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n: second,
                },
                DependencySet::singleton(7),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        let distinct_mark = t.mark();
        t.add_distinct_pair(second, third, DependencySet::singleton(7), reused_proof);
        let group_proof = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(1),
                    polarity: Polarity::Pos,
                    n: first,
                },
                DependencySet::singleton(9),
                Justification::Asserted { axiom: aid(1) },
            )
            .proof_id()
            .unwrap();
        t.add_distinct_group(
            vec![second, third, first],
            2,
            DependencySet::singleton(9),
            group_proof,
            None,
        )
        .unwrap();
        assert_eq!(t.distinctness_record_count(), 10);
        let branch_snapshot = t.clone();
        assert_eq!(branch_snapshot.distinctness_record_count(), 10);
        assert!(Arc::ptr_eq(
            &t.distinct_groups[0].members,
            &branch_snapshot.distinct_groups[0].members
        ));
        let (deps, source) = t.distinct_violation(second, third).unwrap();
        assert_eq!(source, reused_proof);
        assert!(deps.contains(7));
        assert!(!deps.contains(9));
        let group_mark = t.mark();

        // Moving one member to an outside representative preserves indexed
        // inequality evidence and adds the identity decision's dependency.
        t.merge_with_cause(first, alias, DependencySet::singleton(43));
        let (deps, source) = t.distinct_violation(alias, second).unwrap();
        assert_eq!(source, group_proof);
        assert!(deps.contains(9));
        assert!(deps.contains(43));

        t.backjump_to(group_mark);
        assert_eq!(t.abox.canonical(first), first);
        assert!(t.distinct_violation(alias, second).is_none());
        let (deps, _) = t.distinct_violation(first, second).unwrap();
        assert!(deps.contains(9));
        assert!(!deps.contains(43));

        // The low-level merge API can deliberately bypass the reasoner's
        // pre-merge guard. Duplicate group IDs in one canonical bucket still
        // make that invalid collapsed state observable, and undo restores the
        // two exact membership buckets.
        t.merge_with_cause(first, second, DependencySet::singleton(44));
        let (deps, source) = t.distinct_violation(first, second).unwrap();
        assert_eq!(source, group_proof);
        assert!(deps.contains(44));
        t.backjump_to(group_mark);
        assert_ne!(t.abox.canonical(first), t.abox.canonical(second));
        assert!(t.distinct_violation(first, second).is_some());

        t.backjump_to(distinct_mark);
        assert_eq!(t.distinctness_record_count(), 0);
        assert!(t.distinct_pairs.is_empty());
        assert!(t.distinct_groups.is_empty());
    }

    #[test]
    fn compact_distinctness_nested_merge_undo_restores_every_bucket() {
        let mut t = Tableau::new();
        let members: Vec<_> = (0..16).map(|_| t.create_blockable_node()).collect();
        let proof = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n: members[0],
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        t.add_distinct_group(members.clone(), 0, DependencySet::empty(), proof, None)
            .unwrap();
        let group_mark = t.mark();

        let mut representative = members[0];
        for &next in &members[1..] {
            t.merge(representative, next);
            representative = next;
        }
        assert!(
            t.distinct_violation(members[0], members[members.len() - 1])
                .is_some()
        );
        assert_eq!(
            t.trail
                .entries()
                .iter()
                .filter(|entry| matches!(entry, TrailEntry::DistinctMembershipsMerged { .. }))
                .count(),
            members.len() - 1
        );

        t.backjump_to(group_mark);
        for &member in &members {
            assert_eq!(t.abox.canonical(member), member);
        }
        for (index, &left) in members.iter().enumerate() {
            for &right in &members[index + 1..] {
                assert!(t.distinct_violation(left, right).is_some());
            }
        }
    }

    #[test]
    fn cancelled_distinct_group_discards_partial_membership_indexing() {
        let mut t = Tableau::new();
        let members: Vec<_> = (0..16).map(|_| t.create_blockable_node()).collect();
        let proof = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n: members[0],
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        let mark = t.mark();
        // Sixteen canonicalisation polls and two membership insertions pass;
        // the next poll cancels while the membership map is partially built.
        let token = crate::CancellationToken::after_checks(18);

        assert_eq!(
            t.add_distinct_group(
                members.clone(),
                0,
                DependencySet::empty(),
                proof,
                Some(&token),
            ),
            Err(crate::cancel::Cancelled)
        );
        assert_eq!(t.mark(), mark);
        assert!(t.distinct_groups.is_empty());
        assert!(
            members
                .iter()
                .all(|member| !t.distinct_group_memberships.contains_key(member))
        );
    }

    #[test]
    fn backjump_undoes_atom_assertions() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let mark = t.mark();

        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(1),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(1) },
        );
        assert!(t.index.contains_concept(alice, cn(0), Polarity::Pos));
        assert!(t.index.contains_concept(alice, cn(1), Polarity::Pos));

        t.backjump_to(mark);

        assert!(!t.index.contains_concept(alice, cn(0), Polarity::Pos));
        assert!(!t.index.contains_concept(alice, cn(1), Polarity::Pos));
    }

    #[test]
    fn backjump_undoes_clash_records() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        // Take mark BEFORE asserting so we can roll back the +A. But we
        // also want the ¬A in scope so it produces a clash; assert it
        // first, then mark, then assert +A which clashes.
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Neg,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        let mark = t.mark();
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(1) },
        );
        assert!(t.is_inconsistent());

        t.backjump_to(mark);
        // Clash undone; +A removed; ¬A still present.
        assert!(!t.is_inconsistent());
        assert!(!t.index.contains_concept(alice, cn(0), Polarity::Pos));
        assert!(t.index.contains_concept(alice, cn(0), Polarity::Neg));
    }

    #[test]
    fn backjump_undoes_edge_additions() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let bob = t.create_blockable_node();
        let mark = t.mark();
        t.add_edge(alice, Role::Atomic(rn(0)), bob);
        assert_eq!(t.abox.successors(alice, Role::Atomic(rn(0))).count(), 1);

        t.backjump_to(mark);
        assert_eq!(t.abox.successors(alice, Role::Atomic(rn(0))).count(), 0);
    }

    #[test]
    fn backjump_undoes_node_creation() {
        let mut t = Tableau::new();
        let pre_count = t.abox.raw_node_count();
        let mark = t.mark();
        let _ = t.create_blockable_node();
        let _ = t.create_blockable_node();
        assert_eq!(t.abox.raw_node_count(), pre_count + 2);

        t.backjump_to(mark);
        // Nodes removed from slotmap.
        assert_eq!(t.abox.raw_node_count(), pre_count);
    }

    #[test]
    fn data_merge_migration_preserves_dependencies_and_backjumps() {
        for duplicate in [false, true] {
            let mut t = Tableau::new();
            let absorbed = t.create_blockable_node();
            let surviving = t.create_blockable_node();
            let p = sroiq_syntax::DataPropertyName::from_raw(0);
            let to = t
                .interner
                .intern_literal(sroiq_syntax::datatype::Literal::int_literal("0"));
            let original = t
                .assert_ground(
                    GroundAtom::DataProperty {
                        p,
                        from: absorbed,
                        to,
                    },
                    DependencySet::singleton(2),
                    Justification::Asserted { axiom: aid(0) },
                )
                .proof_id()
                .unwrap();
            let existing = duplicate.then(|| {
                t.assert_ground(
                    GroundAtom::DataProperty {
                        p,
                        from: surviving,
                        to,
                    },
                    DependencySet::singleton(3),
                    Justification::Asserted { axiom: aid(1) },
                )
                .proof_id()
                .unwrap()
            });
            let mark = t.mark();
            t.merge_with_cause(absorbed, surviving, DependencySet::singleton(5));
            assert!(t.index.data_proof(absorbed, p, to).is_none());
            let migrated = t.index.data_proof(surviving, p, to).unwrap();
            if let Some(existing) = existing {
                assert_eq!(migrated, existing);
            } else {
                assert_eq!(
                    t.proof.deps_of(migrated),
                    DependencySet::singleton(2).union(&DependencySet::singleton(5))
                );
            }
            t.backjump_to(mark);
            assert_eq!(t.index.data_proof(absorbed, p, to), Some(original));
            assert_eq!(t.index.data_proof(surviving, p, to), existing);
            assert_eq!(t.abox.canonical(absorbed), absorbed);
        }
    }

    #[test]
    fn identity_dependencies_compose_and_restore_across_nested_merges() {
        let mut t = Tableau::new();
        let first = t.create_blockable_node();
        let second = t.create_blockable_node();
        let third = t.create_blockable_node();
        let outer_mark = t.mark();

        t.merge_with_cause(first, second, DependencySet::singleton(1));
        assert_eq!(
            t.identity_dependencies_for(second),
            &DependencySet::singleton(1)
        );
        let inner_mark = t.mark();

        t.merge_with_cause(second, third, DependencySet::singleton(2));
        assert_eq!(
            t.identity_dependencies_for(third),
            &DependencySet::singleton(1).union(&DependencySet::singleton(2))
        );
        assert_eq!(t.abox.canonical(first), third);

        t.backjump_to(inner_mark);
        assert_eq!(t.abox.canonical(first), second);
        assert_eq!(
            t.identity_dependencies_for(second),
            &DependencySet::singleton(1)
        );
        assert!(t.identity_dependencies.get(&third).is_none());

        t.backjump_to(outer_mark);
        assert_eq!(t.abox.canonical(first), first);
        assert!(t.identity_dependencies.is_empty());
    }

    #[test]
    fn backjump_undoes_merge_label_migration() {
        let mut t = Tableau::new();
        let absorbed = t.create_blockable_node();
        let surviving = t.create_blockable_node();
        let proof = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n: absorbed,
                },
                DependencySet::empty(),
                Justification::Asserted { axiom: aid(0) },
            )
            .proof_id()
            .unwrap();
        let mark = t.mark();

        t.merge(absorbed, surviving);
        // Post-merge: label migrated.
        assert!(t.index.contains_concept(surviving, cn(0), Polarity::Pos));
        assert!(!t.index.contains_concept(absorbed, cn(0), Polarity::Pos));
        assert_eq!(t.abox.canonical(absorbed), surviving);

        t.backjump_to(mark);
        // Merge undone: label back at absorbed, forwarding cleared.
        assert!(t.index.contains_concept(absorbed, cn(0), Polarity::Pos));
        assert!(!t.index.contains_concept(surviving, cn(0), Polarity::Pos));
        assert_eq!(t.abox.canonical(absorbed), absorbed);
        assert_eq!(
            t.index.concept_proof(absorbed, cn(0), Polarity::Pos),
            Some(proof),
            "original proof restored"
        );
    }

    #[test]
    fn branch_point_pushes_sentinel_with_unique_id() {
        let mut t = Tableau::new();
        let (id1, _) = t.push_branch();
        let (id2, _) = t.push_branch();
        assert_ne!(id1, id2);
        assert_eq!(id1.as_u32(), 0);
        assert_eq!(id2.as_u32(), 1);
    }

    #[test]
    fn nested_backjumps_stack_correctly() {
        let mut t = Tableau::new();
        let alice = t.create_blockable_node();
        let outer_mark = t.mark();

        t.assert_ground(
            GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(0) },
        );
        let inner_mark = t.mark();
        t.assert_ground(
            GroundAtom::Concept {
                c: cn(1),
                polarity: Polarity::Pos,
                n: alice,
            },
            DependencySet::empty(),
            Justification::Asserted { axiom: aid(1) },
        );

        t.backjump_to(inner_mark);
        assert!(t.index.contains_concept(alice, cn(0), Polarity::Pos));
        assert!(!t.index.contains_concept(alice, cn(1), Polarity::Pos));

        t.backjump_to(outer_mark);
        assert!(!t.index.contains_concept(alice, cn(0), Polarity::Pos));
        assert!(!t.index.contains_concept(alice, cn(1), Polarity::Pos));
    }

    #[test]
    fn data_forall_history_unwinds_on_backjump() {
        // Phase 10 hardening — the firing cache must be trail-integrated
        // so an entry inserted in branch A is removed when CDBJ unwinds
        // past it, letting branch B's alternative value set drive a
        // fresh evaluation.
        use crate::trail::TrailEntry;
        use sroiq_syntax::DataPropertyName;

        let mut t = Tableau::new();
        let n = t.create_blockable_node();
        let p = DataPropertyName::from_raw(0);
        let q_concept = cn(0);

        let mark = t.mark();
        t.data_forall_history.insert((n, p, q_concept));
        t.trail.push(TrailEntry::DataForallHistoryAdded {
            node: n,
            property: p,
            forall_concept: q_concept,
        });
        assert!(t.data_forall_history.contains(&(n, p, q_concept)));

        t.backjump_to(mark);
        assert!(
            !t.data_forall_history.contains(&(n, p, q_concept)),
            "backjump must remove the firing-cache entry"
        );
    }

    #[test]
    fn drain_work_consumes_queue() {
        let t = Tableau::new();
        let mut t = t;
        // Manually push (chunk 10's loop will populate this from
        // matcher firings; for now exercise the API).
        t.enqueue_firing(Firing::Clause {
            clause_id: sroiq_syntax::ClauseId::from_raw(0),
            substitution: crate::matcher::Substitution::EMPTY,
            premises: smallvec::SmallVec::new(),
        });
        assert_eq!(t.pending_firing_count(), 1);
        assert!(t.has_pending_firings());
        let drained = t.drain_work();
        assert_eq!(drained.len(), 1);
        assert_eq!(t.pending_firing_count(), 0);
        assert!(!t.has_pending_firings());
    }

    #[test]
    fn reclaim_proofs_to_drops_reclaimed_forall_metadata_and_preserves_prefix_order() {
        let mut t = Tableau::new();
        let n = t.create_blockable_node();
        let p0 = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    n,
                },
                DependencySet::empty(),
                Justification::Asserted {
                    axiom: AxiomId::from_raw(0),
                },
            )
            .proof_id()
            .unwrap();
        let p1 = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(1),
                    polarity: Polarity::Pos,
                    n,
                },
                DependencySet::empty(),
                Justification::Asserted {
                    axiom: AxiomId::from_raw(1),
                },
            )
            .proof_id()
            .unwrap();
        t.forall_target.insert(p0, sroiq_syntax::Concept::named(cn(10)));
        t.forall_target.insert(p1, sroiq_syntax::Concept::named(cn(11)));
        t.forall_role.insert(p0, Role::Atomic(RoleName::from_raw(0)));
        t.forall_role.insert(p1, Role::Atomic(RoleName::from_raw(1)));

        let cp = t.proof.checkpoint();
        let p2 = t
            .assert_ground(
                GroundAtom::Concept {
                    c: cn(2),
                    polarity: Polarity::Pos,
                    n,
                },
                DependencySet::empty(),
                Justification::Asserted {
                    axiom: AxiomId::from_raw(2),
                },
            )
            .proof_id()
            .unwrap();
        t.forall_target.insert(p2, sroiq_syntax::Concept::named(cn(12)));
        t.forall_role.insert(p2, Role::Atomic(RoleName::from_raw(2)));

        // Partial reclaim drops p2 while preserving p0, p1 in exact insertion order.
        t.reclaim_proofs_to(cp);
        let keys: Vec<_> = t.forall_target.keys().copied().collect();
        assert_eq!(keys, vec![p0, p1]);
        let role_keys: Vec<_> = t.forall_role.keys().copied().collect();
        assert_eq!(role_keys, vec![p0, p1]);

        // Full reclaim (checkpoint 0) clears both maps in O(1).
        t.reclaim_proofs_to(0);
        assert!(t.forall_target.is_empty());
        assert!(t.forall_role.is_empty());
    }
}
