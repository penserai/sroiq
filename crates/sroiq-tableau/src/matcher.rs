//! DL-clause matching engine (PLAN §4.5).
//!
//! When a ground atom is asserted into the [`GroundIndex`], the matcher
//! returns every (clause, substitution) pair whose body now fires. The
//! engine then takes those firings and asserts each clause's head atoms
//! through `assert_ground` (chunk 4).
//!
//! ## Pipeline
//!
//! 1. **[`InterestIndex::build`]** — once per clause set: a forward
//!    lookup from atom shape to subscribed clauses.
//! 2. **[`build_plan`]** — once per clause: evaluation order for each
//!    possible firing slot, using a greedy free-variable heuristic.
//! 3. **[`Matcher::on_atom_added`]** — per asserted atom: lookup
//!    interested clauses, bind from the firing atom, recurse over the
//!    rest of the body, emit [`Firing`]s.
//!
//! ## Hot path
//!
//! `on_atom_added` is the workhorse — every fact assertion eventually
//! routes through it. Optimised for body length 1–2 (the common case
//! after structural transformation); longer bodies fall through to the
//! recursive joiner.

use crate::abox::WorkingAbox;
use crate::ground::{GroundAtom, GroundIndex};
use slotmap::{Key, KeyData};
use smallvec::SmallVec;
use sroiq_syntax::{
    Atom, AxiomId, ClauseId, ConceptName, DlClause, FxMap, IndividualName, LiteralId, NodeId,
    Polarity, ProofNodeId, Role, Term, VarId,
};

/// Inline capacity for clause variable bindings.
pub const MAX_VARS_PER_CLAUSE: usize = sroiq_syntax::MAX_DL_SAFE_RULE_VARS;

// ----------------------------------------------------------- Substitution

/// Variable bindings for an in-progress join, indexed by [`VarId`].
///
/// `Copy` because the fixed-size inline arrays are small; allocation-free
/// cloning matters for the recursive join in [`Matcher::complete_match`].
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
struct PackedBinding {
    variable: VarId,
    kind: u8,
    value: u64,
}

#[derive(Clone, Eq, PartialEq, Hash, Debug)]
pub struct Substitution {
    /// Sparse bindings. Normalized DL clauses overwhelmingly bind one or two
    /// variables, so two inline records keep the common queued-firing payload
    /// allocation-free without paying for all eight supported rule variables.
    bindings: SmallVec<[PackedBinding; 2]>,
}

impl Substitution {
    pub const EMPTY: Self = Self {
        bindings: SmallVec::new_const(),
    };

    #[inline]
    pub fn get_node(&self, v: VarId) -> Option<NodeId> {
        let idx = v as usize;
        if idx >= MAX_VARS_PER_CLAUSE {
            return None;
        }
        self.bindings
            .iter()
            .find(|binding| binding.variable == v && binding.kind == 1)
            .map(|binding| NodeId::from(KeyData::from_ffi(binding.value)))
    }

    #[inline]
    pub fn get_literal(&self, v: VarId) -> Option<LiteralId> {
        let idx = v as usize;
        if idx >= MAX_VARS_PER_CLAUSE {
            return None;
        }
        self.bindings
            .iter()
            .find(|binding| binding.variable == v && binding.kind == 2)
            .map(|binding| LiteralId::from_raw(binding.value as u32))
    }

    /// Extend with `v ↦ n`. Returns `None` if `v` is already bound to a
    /// different node or a literal, signalling a join failure.
    #[inline]
    pub fn extend_node(&self, v: VarId, n: NodeId) -> Option<Self> {
        let idx = v as usize;
        if idx >= MAX_VARS_PER_CLAUSE {
            return None;
        }
        if let Some(existing) = self.bindings.iter().find(|binding| binding.variable == v) {
            return (existing.kind == 1 && existing.value == n.data().as_ffi())
                .then(|| self.clone());
        }
        let mut extended = self.clone();
        extended.bindings.push(PackedBinding {
            variable: v,
            kind: 1,
            value: n.data().as_ffi(),
        });
        Some(extended)
    }

    /// Extend with `v ↦ l`. Returns `None` if `v` is already bound to a
    /// different literal or a node, signalling a join failure.
    #[inline]
    pub fn extend_literal(&self, v: VarId, l: LiteralId) -> Option<Self> {
        let idx = v as usize;
        if idx >= MAX_VARS_PER_CLAUSE {
            return None;
        }
        if let Some(existing) = self.bindings.iter().find(|binding| binding.variable == v) {
            return (existing.kind == 2 && existing.value == u64::from(l.as_u32()))
                .then(|| self.clone());
        }
        let mut extended = self.clone();
        extended.bindings.push(PackedBinding {
            variable: v,
            kind: 2,
            value: u64::from(l.as_u32()),
        });
        Some(extended)
    }

    /// Resolve a [`Term`] to a node under this substitution.
    #[inline]
    pub fn resolve_node(&self, t: Term, abox: &WorkingAbox) -> Option<NodeId> {
        match t {
            Term::Var(v) => self.get_node(v),
            Term::Ind(i) => abox.node_for_individual(i),
            Term::Literal(_) => None,
        }
    }

    /// Resolve a [`Term`] to a literal ID under this substitution.
    #[inline]
    pub fn resolve_literal(&self, t: Term) -> Option<LiteralId> {
        match t {
            Term::Var(v) => self.get_literal(v),
            Term::Literal(l) => Some(l),
            Term::Ind(_) => None,
        }
    }
}

impl Default for Substitution {
    fn default() -> Self {
        Self::EMPTY
    }
}

// ------------------------------------------------------------- ClausePlan

/// Trigger plan for one body slot of a clause: the slot fires when an
/// atom matching `body[firing]` is asserted, then the engine joins
/// against the remaining body atoms in `eval_order`.
#[derive(Clone, Debug)]
pub struct Trigger {
    pub firing: u8,
    pub eval_order: SmallVec<[u8; 3]>,
    /// Whether any atom in the clause body mentions a named individual (`Term::Ind`).
    /// Skipping the per-firing named-term premise scan when `false` removes an
    /// inner loop over `clause.body` on every pure-TBox match.
    pub has_body_ind: bool,
}

/// Pre-computed join plan for a clause: one [`Trigger`] per body atom.
#[derive(Clone, Debug)]
pub struct ClausePlan {
    pub clause_id: ClauseId,
    pub triggers: SmallVec<[Trigger; 4]>,
}

/// Build the per-trigger evaluation order using a greedy "minimise free
/// variables" heuristic (PLAN §4.3): pick the next atom that introduces
/// the fewest unbound variables, ties broken by source-order index.
pub fn build_plan(clause: &DlClause) -> ClausePlan {
    let n = clause.body.len();
    let has_body_ind = clause.body.iter().any(|atom| match atom {
        Atom::Concept { x, .. } | Atom::SelfRole { x, .. } | Atom::Nominal { x, .. } => {
            matches!(x, Term::Ind(_))
        }
        Atom::Role { x, y, .. } | Atom::Equal { x, y } | Atom::DataProperty { x, y, .. } => {
            matches!(x, Term::Ind(_)) || matches!(y, Term::Ind(_))
        }
    });
    let mut triggers: SmallVec<[Trigger; 4]> = SmallVec::with_capacity(n);

    for firing in 0..n {
        let mut bound = vars_of(&clause.body[firing]);
        let mut remaining: Vec<u8> = (0..n as u8).filter(|&i| i != firing as u8).collect();
        let mut order: SmallVec<[u8; 3]> = SmallVec::new();

        while !remaining.is_empty() {
            let pick_idx = remaining
                .iter()
                .enumerate()
                .min_by_key(|&(_, &atom_idx)| {
                    let atom_vars = vars_of(&clause.body[atom_idx as usize]);
                    let free = atom_vars.difference(&bound).count();
                    (free, atom_idx)
                })
                .map(|(i, _)| i)
                .expect("non-empty remaining set");
            let chosen = remaining.swap_remove(pick_idx);
            for v in vars_of(&clause.body[chosen as usize]) {
                bound.insert(v);
            }
            order.push(chosen);
        }

        triggers.push(Trigger {
            firing: firing as u8,
            eval_order: order,
            has_body_ind,
        });
    }

    ClausePlan {
        clause_id: clause.id,
        triggers,
    }
}

fn vars_of(atom: &Atom) -> std::collections::BTreeSet<VarId> {
    let mut s = std::collections::BTreeSet::new();
    let push = |t: &Term, s: &mut std::collections::BTreeSet<VarId>| {
        if let Term::Var(v) = t {
            s.insert(*v);
        }
    };
    match atom {
        Atom::Concept { x, .. } | Atom::SelfRole { x, .. } | Atom::Nominal { x, .. } => {
            push(x, &mut s);
        }
        Atom::Role { x, y, .. } => {
            push(x, &mut s);
            push(y, &mut s);
        }
        Atom::Equal { x, y } => {
            push(x, &mut s);
            push(y, &mut s);
        }
        Atom::DataProperty { x, y, .. } => {
            push(x, &mut s);
            push(y, &mut s);
        }
    }
    s
}

// ---------------------------------------------------------- InterestIndex

/// `(ClauseId, body-slot)` tuples — one per subscription. Each clause body
/// atom can subscribe to one shape; multiple clauses can subscribe to the
/// same shape.
pub type Subscriptions = SmallVec<[(ClauseId, u8); 4]>;

/// Inverted lookup from atom shape to clauses subscribed to that shape.
#[derive(Default, Debug, Clone)]
pub struct InterestIndex {
    pub by_concept: FxMap<(ConceptName, Polarity), Subscriptions>,
    pub by_role: FxMap<Role, Subscriptions>,
    pub by_self: FxMap<(Role, Polarity), Subscriptions>,
    pub by_nominal: FxMap<(IndividualName, Polarity), Subscriptions>,
    pub by_data: FxMap<sroiq_syntax::DataPropertyName, Subscriptions>,
    /// Phase 13/15 — clauses with `Equal(x, y)` body atoms. Equal
    /// has no shape variation (no role/concept/polarity to key on),
    /// so all subscribers share one bucket. The trail walker fires
    /// these on the synthetic `Equal(absorbed, surviving)` atom that
    /// `Tableau::merge` emits — closes the SameIndividual /
    /// DifferentIndividuals enforcement gap.
    pub by_equal: Subscriptions,
}

impl InterestIndex {
    pub fn build(clauses: &[DlClause]) -> Self {
        let mut idx = Self::default();
        for clause in clauses {
            for (slot, atom) in clause.body.iter().enumerate() {
                idx.index_atom(atom, slot as u8, clause.id);
            }
        }
        idx
    }

    /// Add subscriptions for `new_clauses` to the existing index in
    /// place. New clauses MUST carry [`ClauseId`]s that don't collide
    /// with any clause already indexed — the caller (typically
    /// [`crate::reasoner::CompiledOntology::extend_with_augmentation`])
    /// is responsible for the remap.
    ///
    /// Subscriptions are appended to existing buckets; the same
    /// `(ConceptName, Polarity)` shape may have entries from both
    /// base and extension clauses, in clause-id order.
    ///
    /// O(|new_clauses| × avg-body-len) — independent of the base
    /// index size. This is the Phase 12.5 incremental matcher hook.
    pub fn extend(&mut self, new_clauses: &[DlClause]) {
        for clause in new_clauses {
            for (slot, atom) in clause.body.iter().enumerate() {
                self.index_atom(atom, slot as u8, clause.id);
            }
        }
    }

    /// Index one body atom under `(clause_id, slot)`. Shared between
    /// [`Self::build`] and [`Self::extend`] so the per-atom dispatch
    /// stays in lockstep across the from-scratch and incremental
    /// paths. Equality body atoms are intentionally skipped — the
    /// engine validates them post-substitution.
    #[inline]
    fn index_atom(&mut self, atom: &Atom, slot: u8, clause_id: ClauseId) {
        match atom {
            Atom::Concept { c, polarity, .. } => {
                self.by_concept
                    .entry((*c, *polarity))
                    .or_default()
                    .push((clause_id, slot));
            }
            Atom::Role { r, .. } => {
                self.by_role.entry(*r).or_default().push((clause_id, slot));
            }
            Atom::SelfRole { r, polarity, .. } => {
                self.by_self
                    .entry((*r, *polarity))
                    .or_default()
                    .push((clause_id, slot));
            }
            Atom::Nominal { o, polarity, .. } => {
                self.by_nominal
                    .entry((*o, *polarity))
                    .or_default()
                    .push((clause_id, slot));
            }
            Atom::DataProperty { p, .. } => {
                self.by_data.entry(*p).or_default().push((clause_id, slot));
            }
            // Phase 13/15 — Equal body atoms subscribe to the
            // dedicated `by_equal` bucket. The matcher fires every
            // subscribed clause on the synthetic Equal atom that
            // `Tableau::merge` emits; the existing eval-during-join
            // path (`canonical(a) == canonical(b)`) decides whether
            // each clause body is satisfied after the merge.
            Atom::Equal { .. } => {
                self.by_equal.push((clause_id, slot));
            }
        }
    }

    pub fn matches_for(&self, atom: &GroundAtom) -> &[(ClauseId, u8)] {
        match atom {
            GroundAtom::Concept { c, polarity, .. } => self
                .by_concept
                .get(&(*c, *polarity))
                .map_or(&[], |v| v.as_slice()),
            GroundAtom::Role { r, .. } => self.by_role.get(r).map_or(&[], |v| v.as_slice()),
            GroundAtom::SelfRole { r, polarity, .. } => self
                .by_self
                .get(&(*r, *polarity))
                .map_or(&[], |v| v.as_slice()),
            GroundAtom::Nominal { o, polarity, .. } => self
                .by_nominal
                .get(&(*o, *polarity))
                .map_or(&[], |v| v.as_slice()),
            GroundAtom::DataProperty { p, .. } => {
                self.by_data.get(p).map_or(&[][..], |v| v.as_slice())
            }
            GroundAtom::Equal { .. } => self.by_equal.as_slice(),
        }
    }
}

// -------------------------------------------------------------- Matcher

/// A unit of pending work on the saturation queue.
///
/// Two flavours:
///
/// - [`Self::Clause`] — the historical work item: a successful
///   join of a `DlClause`'s body atoms. Picked up by
///   [`crate::reasoner::AlchReasoner::apply_firing`], which
///   instantiates each head atom and calls `assert_ground`.
/// - [`Self::AbsorptionPropagation`] — Phase 13 int.3 binary
///   slice's synthetic firing. Asserts `sup` on `n` because the
///   absorbed direct edge `sub ⊑ sup` applies and the
///   corresponding Horn clause has been skipped at clausify time.
///   The variant exists so `propagate_binary_closure` can ENQUEUE
///   one-step propagations on `work_queue` instead of asserting
///   inline; the saturation loop then processes each propagation
///   in its own `apply_firing` iteration, matching the per-step
///   cadence the absorbed Horn clauses would have had. (See
///   PLAN.md §13 — int.3 binary slice debug-session findings.)
///
/// Kept as a single enum (rather than a polymorphic queue of
/// boxed work items) so the work-queue stays cache-friendly and
/// the saturation loop's dispatch is a single `match` away.
#[derive(Clone, Debug)]
pub enum Firing {
    /// Historical clause-join firing.
    Clause {
        clause_id: ClauseId,
        substitution: Substitution,
        premises: SmallVec<[ProofNodeId; 4]>,
    },
    /// Phase 13 int.3 binary slice — synthetic propagation step.
    ///
    /// **Status (2026-05-04):** variant defined, payload pinned;
    /// `apply_firing`'s match arm is a `todo!()` until the next
    /// session implements the assert-and-fire-matcher logic. The
    /// variant is unreachable in the current default-OFF state of
    /// the binary-absorption hook (`propagate_binary_closure` still
    /// asserts inline), so this is API scaffolding only.
    AbsorptionPropagation {
        /// Node to assert `sup` on.
        n: NodeId,
        /// The asserted concept that triggered this propagation
        /// (parent edge's `sub`).
        sub: ConceptName,
        /// The propagated super to assert.
        sup: ConceptName,
        /// Source axiom that introduced the direct edge `sub ⊑ sup`.
        source_axiom: AxiomId,
        /// Proof of the parent atom whose assertion fired this
        /// propagation. Used to inherit dependencies and to thread
        /// proof-DAG attribution through `Justification::AbsorptionPropagation`.
        parent_proof: ProofNodeId,
    },
    /// Object-witness expansion deferred while a fresh node acquires all
    /// variable-headed empty-body (`top -> C`) obligations. Expanding an
    /// existential from a partial global type can create successors faster
    /// than pairwise blocking can recognize the eventual repeating type.
    RuleExpansion {
        atom: GroundAtom,
        proof: ProofNodeId,
    },
}

impl Firing {
    /// Retained-work records owned by this agenda item. Clause premises are
    /// heap-backed support state and must not disappear behind a unit firing
    /// count when enforcing request memory ceilings.
    #[must_use]
    pub fn retained_record_count(&self) -> usize {
        match self {
            Self::Clause { premises, .. } => 1_usize.saturating_add(premises.len()),
            Self::AbsorptionPropagation { .. } | Self::RuleExpansion { .. } => 1,
        }
    }

    /// Estimated bytes retained by one immutable agenda payload. This counts
    /// the `Firing` value itself plus any heap capacity owned by a spilled
    /// premise vector. Allocator and `Arc` headers are intentionally excluded.
    #[must_use]
    pub(crate) fn retained_payload_bytes(&self) -> usize {
        let premise_bytes = match self {
            Self::Clause { premises, .. } if premises.spilled() => premises
                .capacity()
                .saturating_mul(std::mem::size_of::<ProofNodeId>()),
            _ => 0,
        };
        std::mem::size_of::<Self>().saturating_add(premise_bytes)
    }

    /// Convenience constructor for the historical clause-join shape.
    /// Most call sites (matcher, manual unit tests) build `Clause`
    /// firings; calling `Firing::clause(...)` is a touch shorter
    /// than spelling out the variant + braces.
    #[must_use]
    pub fn clause(
        clause_id: ClauseId,
        substitution: Substitution,
        premises: SmallVec<[ProofNodeId; 4]>,
    ) -> Self {
        Self::Clause {
            clause_id,
            substitution,
            premises,
        }
    }
}

/// Read-only view of the matcher's inputs.
///
/// Lifetimes link the matcher to the `Tableau`'s state; nothing here
/// is mutated. A single instance can fire once per atom assertion or be
/// reused across many.
#[derive(Debug)]
pub struct Matcher<'a> {
    pub abox: &'a WorkingAbox,
    pub index: &'a GroundIndex,
    pub clauses: &'a [DlClause],
    pub plans: &'a [ClausePlan],
    pub interest: &'a InterestIndex,
}

impl<'a> Matcher<'a> {
    /// Public entry: call when an atom has been newly asserted.
    ///
    /// `out` is generic over [`Extend<Firing>`] so callers can route the
    /// output directly into the tableau's `work_queue`
    /// (the tableau agenda) without an intermediate `Vec<Firing>`
    /// allocation. The pre-2026-05-09 caller
    /// [`crate::reasoner::AlchReasoner::fire_matcher_only`] used to
    /// allocate a fresh `Vec<Firing>`, drive `on_atom_added` with it,
    /// then `work_queue.extend(firings)`; the per-call Vec was free
    /// when no firings landed (capacity-0 alloc) but allocated when
    /// the matcher emitted any firing — a hot-path-per-fact alloc on
    /// the SROIQ tableau saturation.
    pub fn on_atom_added<E: Extend<Firing>>(
        &self,
        atom: &GroundAtom,
        atom_proof: ProofNodeId,
        out: &mut E,
    ) {
        let _ = self.try_on_atom_added(atom, atom_proof, &mut |firing| {
            out.extend(std::iter::once(firing));
            true
        });
    }

    /// Fallible matcher entry used by resource-bounded callers. Returning
    /// `false` from `emit` stops the join immediately, before another firing
    /// or recursive fanout branch is materialised.
    pub fn try_on_atom_added(
        &self,
        atom: &GroundAtom,
        atom_proof: ProofNodeId,
        emit: &mut impl FnMut(Firing) -> bool,
    ) -> bool {
        // Iterate the InterestIndex slice directly. The previous code
        // `.to_vec()`-d into an owned `Vec<(ClauseId, u8)>` per call —
        // an allocation per concept-fact insert. The loop body only
        // takes `&self` (`complete_match`), so the borrow stays valid
        // across the whole loop.
        for &(clause_id, slot) in self.interest.matches_for(atom) {
            let plan_idx = clause_id.as_u32() as usize;
            if plan_idx >= self.plans.len() {
                continue;
            }
            let plan = &self.plans[plan_idx];
            let trigger = match plan.triggers.get(slot as usize) {
                Some(t) => t,
                None => continue,
            };
            let clause = &self.clauses[plan_idx];

            let firing_atom = &clause.body[trigger.firing as usize];
            let Some(initial_sigma) = self.bind_from_firing(firing_atom, atom) else {
                continue;
            };

            let mut initial_premises: SmallVec<[ProofNodeId; 4]> = SmallVec::new();
            initial_premises.push(atom_proof);
            if !self.complete_match(clause, trigger, 0, initial_sigma, initial_premises, emit) {
                return false;
            }
        }
        true
    }

    /// Bind a firing atom to a ground atom. Returns `None` if the shapes
    /// disagree or any term mismatches an existing binding.
    fn bind_from_firing(
        &self,
        firing_atom: &Atom,
        ground_atom: &GroundAtom,
    ) -> Option<Substitution> {
        let mut sigma = Substitution::EMPTY;
        match (firing_atom, ground_atom) {
            (
                Atom::Concept {
                    c: c1,
                    polarity: p1,
                    x,
                },
                GroundAtom::Concept {
                    c: c2,
                    polarity: p2,
                    n,
                },
            ) if c1 == c2 && p1 == p2 => {
                sigma = self.bind_node_term(*x, *n, sigma)?;
            }
            (Atom::Role { r: r1, x, y }, GroundAtom::Role { r: r2, from, to }) if r1 == r2 => {
                sigma = self.bind_node_term(*x, *from, sigma)?;
                sigma = self.bind_node_term(*y, *to, sigma)?;
            }
            (
                Atom::SelfRole {
                    r: r1,
                    polarity: p1,
                    x,
                },
                GroundAtom::SelfRole {
                    r: r2,
                    polarity: p2,
                    n,
                },
            ) if r1 == r2 && p1 == p2 => {
                sigma = self.bind_node_term(*x, *n, sigma)?;
            }
            (
                Atom::Nominal {
                    o: o1,
                    polarity: p1,
                    x,
                },
                GroundAtom::Nominal {
                    o: o2,
                    polarity: p2,
                    n,
                },
            ) if o1 == o2 && p1 == p2 => {
                sigma = self.bind_node_term(*x, *n, sigma)?;
            }
            (Atom::DataProperty { p: p1, x, y }, GroundAtom::DataProperty { p: p2, from, to })
                if p1 == p2 =>
            {
                sigma = self.bind_node_term(*x, *from, sigma)?;
                sigma = self.bind_literal_term(*y, *to, sigma)?;
            }
            // Phase 13/15 — Equal-shape trigger. Equal is symmetric;
            // try the direct binding first, fall back to the swapped
            // ordering. The eval-during-join path
            // (`canonical(a) == canonical(b)`) is what ultimately
            // verifies satisfaction post-substitution.
            (Atom::Equal { x: x1, y: y1 }, GroundAtom::Equal { a, b }) => {
                if let Some(s) = self
                    .bind_node_term(*x1, *a, sigma.clone())
                    .and_then(|s| self.bind_node_term(*y1, *b, s))
                {
                    sigma = s;
                } else {
                    sigma = self
                        .bind_node_term(*x1, *b, sigma)
                        .and_then(|s| self.bind_node_term(*y1, *a, s))?;
                }
            }
            _ => return None,
        }
        Some(sigma)
    }

    /// Bind one term position to a node.
    fn bind_node_term(&self, t: Term, n: NodeId, sigma: Substitution) -> Option<Substitution> {
        match t {
            Term::Var(v) => sigma.extend_node(v, n),
            Term::Ind(i) => {
                let canon = self.abox.canonical(n);
                // Canonicalise `expected` too — the nominal NodeId
                // may have been merged into another node since
                // `seed_nominals` allocated it (Phase 13/15: merges
                // emit synthetic Equal atoms, which fire Equal-bodied
                // clauses with `Term::Ind` arguments referring to the
                // pre-merge nominal IDs).
                let expected = self.abox.canonical(self.abox.node_for_individual(i)?);
                if expected == canon { Some(sigma) } else { None }
            }
            Term::Literal(_) => None,
        }
    }

    /// Bind one term position to a literal ID.
    fn bind_literal_term(
        &self,
        t: Term,
        l: LiteralId,
        sigma: Substitution,
    ) -> Option<Substitution> {
        match t {
            Term::Var(v) => sigma.extend_literal(v, l),
            Term::Literal(expected) => {
                if expected == l {
                    Some(sigma)
                } else {
                    None
                }
            }
            Term::Ind(_) => None,
        }
    }

    /// Recursive join: at each step pick the next body atom from the
    /// trigger's eval order, enumerate matches under the current
    /// substitution, recurse.
    ///
    /// `out` is generic over [`Extend<Firing>`] for the same reason
    /// [`Self::on_atom_added`] is — the saturation hot path routes
    /// firings straight into the tableau work queue
    /// without an intermediate `Vec<Firing>` collect.
    fn complete_match(
        &self,
        clause: &DlClause,
        trigger: &Trigger,
        step: usize,
        sigma: Substitution,
        premises: SmallVec<[ProofNodeId; 4]>,
        emit: &mut impl FnMut(Firing) -> bool,
    ) -> bool {
        if step == trigger.eval_order.len() {
            let mut premises = premises;
            // Resolving a named term through an equality merge is a premise
            // of the grounded firing, even when its matched fact already
            // existed on the survivor. Retain that identity proof so a clash
            // blames the merge and queued work becomes stale after rollback.
            if trigger.has_body_ind {
                for atom in &clause.body {
                    let (first, second) = match atom {
                        Atom::Concept { x, .. }
                        | Atom::SelfRole { x, .. }
                        | Atom::Nominal { x, .. } => (*x, None),
                        Atom::Role { x, y, .. }
                        | Atom::Equal { x, y }
                        | Atom::DataProperty { x, y, .. } => (*x, Some(*y)),
                    };
                    for term in std::iter::once(first).chain(second) {
                        if let Term::Ind(individual) = term
                            && let Some(node) = self.abox.node_for_individual(individual)
                            && let Some(proof) =
                                self.index.nominal_proof(node, individual, Polarity::Pos)
                            && !premises.contains(&proof)
                        {
                            premises.push(proof);
                        }
                    }
                }
            }
            return emit(Firing::Clause {
                clause_id: clause.id,
                substitution: sigma,
                premises,
            });
        }
        let atom_idx = trigger.eval_order[step] as usize;
        let atom = &clause.body[atom_idx];

        let mut next: SmallVec<[(Substitution, ProofNodeId); 2]> = SmallVec::new();
        self.enumerate_atom(atom, sigma, |s, p| next.push((s, p)));

        if next.len() == 1 {
            let (sigma_ext, proof_ext) = next.pop().expect("len == 1");
            let mut new_premises = premises;
            new_premises.push(proof_ext);
            return self.complete_match(clause, trigger, step + 1, sigma_ext, new_premises, emit);
        }
        for (sigma_ext, proof_ext) in next {
            let mut new_premises = premises.clone();
            new_premises.push(proof_ext);
            if !self.complete_match(clause, trigger, step + 1, sigma_ext, new_premises, emit) {
                return false;
            }
        }
        true
    }

    /// Yield every `(extended_substitution, premise_proof)` pair for
    /// `atom` under `sigma`. Bindings come from the [`GroundIndex`] for
    /// concept/self/nominal atoms, from [`WorkingAbox`] for role atoms.
    ///
    /// Every NodeId observed via `sigma.resolve` is canonicalised through
    /// the forwarding map before lookup so post-merge lookups still find
    /// labels migrated to the survivor (defence in depth alongside the
    /// migration in [`Tableau::merge`](crate::engine::Tableau::merge)).
    fn enumerate_atom(
        &self,
        atom: &Atom,
        sigma: Substitution,
        mut yield_: impl FnMut(Substitution, ProofNodeId),
    ) {
        match atom {
            Atom::Concept { c, polarity, x } => match sigma.resolve_node(*x, self.abox) {
                Some(n) => {
                    let n = self.abox.canonical(n);
                    if let Some(proof) = self.index.concept_proof(n, *c, *polarity) {
                        yield_(sigma, proof);
                    }
                }
                None => {
                    let Term::Var(v) = *x else { return };
                    for n in self.index.nodes_with_concept(*c, *polarity) {
                        let n = self.abox.canonical(n);
                        if let Some(sigma_ext) = sigma.extend_node(v, n)
                            && let Some(proof) = self.index.concept_proof(n, *c, *polarity)
                        {
                            yield_(sigma_ext, proof);
                        }
                    }
                }
            },
            Atom::Role { r, x, y } => {
                let xn = sigma.resolve_node(*x, self.abox);
                let yn = sigma.resolve_node(*y, self.abox);
                match (xn, yn) {
                    (Some(from), Some(to)) => {
                        let from = self.abox.canonical(from);
                        let to = self.abox.canonical(to);
                        if let Some(proof) = self.index.edge_proof(from, to, *r) {
                            yield_(sigma, proof);
                        }
                    }
                    (Some(from), None) => {
                        let Term::Var(vy) = *y else { return };
                        let from = self.abox.canonical(from);
                        for to in self.abox.successors(from, *r) {
                            let to = self.abox.canonical(to);
                            if let Some(sigma_ext) = sigma.extend_node(vy, to)
                                && let Some(proof) = self.index.edge_proof(from, to, *r)
                            {
                                yield_(sigma_ext, proof);
                            }
                        }
                    }
                    (None, Some(to)) => {
                        let Term::Var(vx) = *x else { return };
                        let to = self.abox.canonical(to);
                        for from in self.abox.predecessors(to, *r) {
                            let from = self.abox.canonical(from);
                            if let Some(sigma_ext) = sigma.extend_node(vx, from)
                                && let Some(proof) = self.index.edge_proof(from, to, *r)
                            {
                                yield_(sigma_ext, proof);
                            }
                        }
                    }
                    (None, None) => {
                        let (Term::Var(vx), Term::Var(vy)) = (*x, *y) else {
                            return;
                        };
                        // The planner avoids reaching here in ALCH; full
                        // edge enumeration arrives with Phase 4 if needed.
                        let _ = (vx, vy);
                    }
                }
            }
            Atom::SelfRole { r, polarity, x } => match sigma.resolve_node(*x, self.abox) {
                Some(n) => {
                    let n = self.abox.canonical(n);
                    if let Some(proof) = self.index.self_proof(n, *r, *polarity) {
                        yield_(sigma, proof);
                    }
                }
                None => {
                    let Term::Var(v) = *x else { return };
                    for n in self.index.nodes_with_self(*r, *polarity) {
                        let n = self.abox.canonical(n);
                        if let Some(sigma_ext) = sigma.extend_node(v, n)
                            && let Some(proof) = self.index.self_proof(n, *r, *polarity)
                        {
                            yield_(sigma_ext, proof);
                        }
                    }
                }
            },
            Atom::Nominal { o, polarity, x } => match sigma.resolve_node(*x, self.abox) {
                Some(n) => {
                    let n = self.abox.canonical(n);
                    if let Some(proof) = self.index.nominal_proof(n, *o, *polarity) {
                        yield_(sigma, proof);
                    }
                }
                None => {
                    let Term::Var(v) = *x else { return };
                    for n in self.index.nodes_with_nominal(*o, *polarity) {
                        let n = self.abox.canonical(n);
                        if let Some(sigma_ext) = sigma.extend_node(v, n)
                            && let Some(proof) = self.index.nominal_proof(n, *o, *polarity)
                        {
                            yield_(sigma_ext, proof);
                        }
                    }
                }
            },
            Atom::DataProperty { p, x, y } => {
                let xn = sigma.resolve_node(*x, self.abox);
                let yn = sigma.resolve_literal(*y);

                match (xn, yn) {
                    (Some(from), Some(to)) => {
                        let from = self.abox.canonical(from);
                        if let Some(proof) = self.index.data_proof(from, *p, to) {
                            yield_(sigma, proof);
                        }
                    }
                    (Some(from), None) => {
                        let Term::Var(vy) = *y else { return };
                        let from = self.abox.canonical(from);
                        for (val, proof) in self.index.data_values_for(from, *p) {
                            if let Some(sigma_ext) = sigma.extend_literal(vy, *val) {
                                yield_(sigma_ext, proof);
                            }
                        }
                    }
                    (None, _) => {
                        // Iterating over all nodes for a data property is expensive
                        // and typically not needed for Horn-SROIQ.
                    }
                }
            }
            Atom::Equal { x, y } => {
                let xn = sigma.resolve_node(*x, self.abox);
                let yn = sigma.resolve_node(*y, self.abox);
                if let (Some(a), Some(b)) = (xn, yn)
                    && self.abox.canonical(a) == self.abox.canonical(b)
                {
                    // Reflexivity proof — represented by a sentinel
                    // ProofNodeId that the engine will translate to a
                    // proper Justification::Reflexivity (chunk 4).
                    // For now, slotmap::Key::null() stands in.
                    yield_(sigma, slotmap::Key::null());
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slotmap::SlotMap;
    use sroiq_syntax::{AxiomId, ConceptName, DlClause, RoleName};

    fn cn(id: u32) -> ConceptName {
        ConceptName::from_raw(id)
    }
    fn rn(id: u32) -> RoleName {
        RoleName::from_raw(id)
    }
    fn r(id: u32) -> Role {
        Role::Atomic(rn(id))
    }
    fn cid(id: u32) -> ClauseId {
        ClauseId::from_raw(id)
    }
    /// Test helper: destructure a `Firing::Clause` for field access.
    /// All tests in this module exercise the matcher's clause-firing
    /// path; the `AbsorptionPropagation` variant is constructed by
    /// `propagate_binary_closure` in `reasoner.rs`, never by the
    /// matcher.
    fn unwrap_clause(f: &Firing) -> (ClauseId, &Substitution, &SmallVec<[ProofNodeId; 4]>) {
        match f {
            Firing::Clause {
                clause_id,
                substitution,
                premises,
            } => (*clause_id, substitution, premises),
            other => panic!("expected Firing::Clause, got {other:?}"),
        }
    }

    fn aid(id: u32) -> AxiomId {
        AxiomId::from_raw(id)
    }

    fn proofs() -> SlotMap<ProofNodeId, ()> {
        SlotMap::with_key()
    }

    // --------------------------------------------------- Substitution tests

    #[test]
    fn empty_substitution_has_no_bindings() {
        let s = Substitution::EMPTY;
        for v in 0..MAX_VARS_PER_CLAUSE {
            assert_eq!(s.get_node(v as u8), None);
            assert_eq!(s.get_literal(v as u8), None);
        }
    }

    #[test]
    fn substitution_storage_stays_compact_for_large_agendas() {
        assert!(
            std::mem::size_of::<Substitution>() <= 48,
            "tagged substitution unexpectedly widened to {} bytes",
            std::mem::size_of::<Substitution>()
        );
        assert!(
            std::mem::size_of::<Firing>() <= 104,
            "agenda firing unexpectedly widened to {} bytes",
            std::mem::size_of::<Firing>()
        );
    }

    #[test]
    fn extend_binds_new_variable() {
        let abox = WorkingAbox::new();
        let _ = abox; // referenced by closure type below
        let mut wa = WorkingAbox::new();
        let n = wa.create_blockable_node();
        let s = Substitution::EMPTY.extend_node(0, n).unwrap();
        assert_eq!(s.get_node(0), Some(n));
    }

    #[test]
    fn extend_rejects_conflicting_binding() {
        let mut wa = WorkingAbox::new();
        let a = wa.create_blockable_node();
        let b = wa.create_blockable_node();
        let s = Substitution::EMPTY.extend_node(0, a).unwrap();
        // Extending with the same variable to a different node fails.
        assert_eq!(s.extend_node(0, b), None);
        // Same node is idempotent.
        assert_eq!(s.extend_node(0, a), Some(s));
    }

    // ------------------------------------------------------ ClausePlan tests

    fn make_clause(id: u32, body: Vec<Atom>, head: Vec<Atom>, num_vars: u8) -> DlClause {
        DlClause {
            id: cid(id),
            source_axiom: aid(0),
            body: body.into_iter().collect(),
            head: head.into_iter().collect(),
            num_vars,
        }
    }

    #[test]
    fn unary_clause_plan_has_one_trigger_with_empty_eval_order() {
        // A(x) → B(x)
        let clause = make_clause(
            0,
            vec![Atom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![Atom::Concept {
                c: cn(1),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            1,
        );
        let plan = build_plan(&clause);
        assert_eq!(plan.triggers.len(), 1);
        assert_eq!(plan.triggers[0].firing, 0);
        assert!(plan.triggers[0].eval_order.is_empty());
    }

    #[test]
    fn binary_clause_plan_orders_bound_atoms_first() {
        // A(x), R(x, y) → B(y)
        let clause = make_clause(
            0,
            vec![
                Atom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    x: Term::Var(0),
                },
                Atom::Role {
                    r: r(0),
                    x: Term::Var(0),
                    y: Term::Var(1),
                },
            ],
            vec![Atom::Concept {
                c: cn(1),
                polarity: Polarity::Pos,
                x: Term::Var(1),
            }],
            2,
        );
        let plan = build_plan(&clause);
        assert_eq!(plan.triggers.len(), 2);
        // Trigger 0 fires on A(x). After binding x, R(x, y) has 1 free
        // var; pick it.
        assert_eq!(plan.triggers[0].firing, 0);
        assert_eq!(plan.triggers[0].eval_order.as_slice(), &[1u8]);
        // Trigger 1 fires on R(x, y). After binding x and y, A(x) is
        // fully bound.
        assert_eq!(plan.triggers[1].firing, 1);
        assert_eq!(plan.triggers[1].eval_order.as_slice(), &[0u8]);
    }

    // ------------------------------------------------- InterestIndex tests

    #[test]
    fn interest_index_groups_by_atom_shape() {
        let clause = make_clause(
            0,
            vec![
                Atom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    x: Term::Var(0),
                },
                Atom::Role {
                    r: r(0),
                    x: Term::Var(0),
                    y: Term::Var(1),
                },
            ],
            vec![],
            2,
        );
        let idx = InterestIndex::build(std::slice::from_ref(&clause));
        assert_eq!(
            idx.by_concept[&(cn(0), Polarity::Pos)].as_slice(),
            &[(cid(0), 0)]
        );
        assert_eq!(idx.by_role[&r(0)].as_slice(), &[(cid(0), 1)]);
    }

    // ------------------------------------------- InterestIndex::extend tests

    /// Phase 12.5 acceptance: extending the index with a clause whose
    /// body shape collides with a base clause appends to the existing
    /// bucket — base subscription untouched, extension subscription
    /// added in clause-id order.
    #[test]
    fn extend_appends_to_existing_buckets() {
        let c1 = make_clause(
            0,
            vec![Atom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let c2 = make_clause(
            1,
            vec![Atom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let mut idx = InterestIndex::build(std::slice::from_ref(&c1));
        idx.extend(std::slice::from_ref(&c2));

        let bucket = idx.by_concept[&(cn(0), Polarity::Pos)].as_slice();
        assert_eq!(bucket, &[(cid(0), 0), (cid(1), 0)]);
    }

    /// Extending with a never-before-seen shape allocates a fresh
    /// bucket; existing shapes remain untouched.
    #[test]
    fn extend_creates_new_buckets() {
        let c1 = make_clause(
            0,
            vec![Atom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let c2 = make_clause(
            1,
            vec![Atom::Concept {
                c: cn(1),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let mut idx = InterestIndex::build(std::slice::from_ref(&c1));
        idx.extend(std::slice::from_ref(&c2));

        assert_eq!(
            idx.by_concept[&(cn(0), Polarity::Pos)].as_slice(),
            &[(cid(0), 0)],
        );
        assert_eq!(
            idx.by_concept[&(cn(1), Polarity::Pos)].as_slice(),
            &[(cid(1), 0)],
        );
    }

    /// Determinism gate: incremental extension produces the same
    /// `matches_for` output as a from-scratch rebuild over the union
    /// of base and extension clauses, for every shape mentioned in
    /// any clause body.
    #[test]
    fn extend_matches_build_for_full_clause_set() {
        // c1: A(x). c2: R(x, y). c3: ¬A(x), R(x, y) — collides with
        // both c1's concept shape (different polarity) and c2's role
        // shape, exercising the bucket-append path.
        let c1 = make_clause(
            0,
            vec![Atom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let c2 = make_clause(
            1,
            vec![Atom::Role {
                r: r(0),
                x: Term::Var(0),
                y: Term::Var(1),
            }],
            vec![],
            2,
        );
        let c3 = make_clause(
            2,
            vec![
                Atom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    x: Term::Var(0),
                },
                Atom::Role {
                    r: r(0),
                    x: Term::Var(0),
                    y: Term::Var(1),
                },
            ],
            vec![],
            2,
        );
        let all = vec![c1.clone(), c2.clone(), c3.clone()];
        let from_build = InterestIndex::build(&all);

        let mut from_extend = InterestIndex::build(std::slice::from_ref(&c1));
        from_extend.extend(&[c2.clone(), c3.clone()]);

        // Every shape from every clause body must match identically
        // between the two indices.
        let mut wa = WorkingAbox::new();
        let n = wa.create_blockable_node();
        let mut probes: Vec<GroundAtom> = Vec::new();
        probes.push(GroundAtom::Concept {
            c: cn(0),
            polarity: Polarity::Pos,
            n,
        });
        probes.push(GroundAtom::Role {
            r: r(0),
            from: n,
            to: n,
        });
        for probe in &probes {
            assert_eq!(
                from_build.matches_for(probe),
                from_extend.matches_for(probe),
                "extend diverges from build for {probe:?}",
            );
        }
    }

    /// Extending with `[]` is a no-op: every query returns the same
    /// subscriptions as the pre-extend index.
    #[test]
    fn extend_handles_empty_clauses() {
        let c1 = make_clause(
            0,
            vec![Atom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let baseline = InterestIndex::build(std::slice::from_ref(&c1));
        let mut extended = InterestIndex::build(std::slice::from_ref(&c1));
        extended.extend(&[]);

        let mut wa = WorkingAbox::new();
        let n = wa.create_blockable_node();
        let probe = GroundAtom::Concept {
            c: cn(0),
            polarity: Polarity::Pos,
            n,
        };
        assert_eq!(baseline.matches_for(&probe), extended.matches_for(&probe));
        assert_eq!(baseline.by_concept.len(), extended.by_concept.len());
        assert_eq!(baseline.by_role.len(), extended.by_role.len());
        assert_eq!(baseline.by_self.len(), extended.by_self.len());
        assert_eq!(baseline.by_nominal.len(), extended.by_nominal.len());
    }

    /// All four indexable atom flavours (Concept, Role, SelfRole,
    /// Nominal) round-trip through `extend`. Equality body atoms are
    /// explicitly skipped — never indexed, even though they appear in
    /// the body. We assert that here to lock in the behaviour.
    #[test]
    fn extend_handles_role_self_nominal_atoms() {
        let alice = IndividualName::from_raw(0);
        let c_concept = make_clause(
            0,
            vec![Atom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let c_role = make_clause(
            1,
            vec![Atom::Role {
                r: r(0),
                x: Term::Var(0),
                y: Term::Var(1),
            }],
            vec![],
            2,
        );
        let c_self = make_clause(
            2,
            vec![Atom::SelfRole {
                r: r(1),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let c_nominal = make_clause(
            3,
            vec![Atom::Nominal {
                o: alice,
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let c_equal = make_clause(
            4,
            vec![Atom::Equal {
                x: Term::Var(0),
                y: Term::Var(1),
            }],
            vec![],
            2,
        );

        let mut idx = InterestIndex::default();
        idx.extend(&[
            c_concept.clone(),
            c_role.clone(),
            c_self.clone(),
            c_nominal.clone(),
            c_equal.clone(),
        ]);

        assert_eq!(
            idx.by_concept[&(cn(0), Polarity::Pos)].as_slice(),
            &[(cid(0), 0)],
        );
        assert_eq!(idx.by_role[&r(0)].as_slice(), &[(cid(1), 0)]);
        assert_eq!(
            idx.by_self[&(r(1), Polarity::Pos)].as_slice(),
            &[(cid(2), 0)],
        );
        assert_eq!(
            idx.by_nominal[&(alice, Polarity::Pos)].as_slice(),
            &[(cid(3), 0)],
        );
        // Equality body atoms aren't indexed — no bucket added for
        // c_equal anywhere. Confirm by counting: the four indexable
        // clauses each added one bucket; nothing else.
        assert_eq!(idx.by_concept.len(), 1);
        assert_eq!(idx.by_role.len(), 1);
        assert_eq!(idx.by_self.len(), 1);
        assert_eq!(idx.by_nominal.len(), 1);
    }

    // -------------------------------------------------------- Matcher tests

    /// Helper that wires a tiny matcher fixture: a single clause, a fresh
    /// ABox + GroundIndex, and a bound on the matcher's lifetime.
    struct Fixture {
        clauses: Vec<DlClause>,
        plans: Vec<ClausePlan>,
        interest: InterestIndex,
        abox: WorkingAbox,
        index: GroundIndex,
        proofs: SlotMap<ProofNodeId, ()>,
    }

    impl Fixture {
        fn new(clauses: Vec<DlClause>) -> Self {
            let plans: Vec<ClausePlan> = clauses.iter().map(build_plan).collect();
            let interest = InterestIndex::build(&clauses);
            Self {
                clauses,
                plans,
                interest,
                abox: WorkingAbox::new(),
                index: GroundIndex::new(),
                proofs: proofs(),
            }
        }

        fn matcher(&self) -> Matcher<'_> {
            Matcher {
                abox: &self.abox,
                index: &self.index,
                clauses: &self.clauses,
                plans: &self.plans,
                interest: &self.interest,
            }
        }

        fn fresh_proof(&mut self) -> ProofNodeId {
            self.proofs.insert(())
        }
    }

    #[test]
    fn unary_clause_fires_when_body_atom_added() {
        let clause = make_clause(
            0,
            vec![Atom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            vec![Atom::Concept {
                c: cn(1),
                polarity: Polarity::Pos,
                x: Term::Var(0),
            }],
            1,
        );
        let mut fx = Fixture::new(vec![clause]);
        let alice = fx.abox.create_blockable_node();
        let proof = fx.fresh_proof();
        fx.index.insert_concept(alice, cn(0), Polarity::Pos, proof);

        let mut firings = Vec::new();
        fx.matcher().on_atom_added(
            &GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: alice,
            },
            proof,
            &mut firings,
        );
        assert_eq!(firings.len(), 1);
        let (cid_v, sub_v, prem_v) = unwrap_clause(&firings[0]);
        assert_eq!(cid_v, cid(0));
        assert_eq!(sub_v.get_node(0), Some(alice));
        assert_eq!(prem_v.as_slice(), &[proof]);
    }

    #[test]
    fn binary_clause_fires_after_both_atoms_present() {
        // A(x), R(x, y) → B(y). Add A(alice) then R(alice, bob).
        let clause = make_clause(
            0,
            vec![
                Atom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    x: Term::Var(0),
                },
                Atom::Role {
                    r: r(0),
                    x: Term::Var(0),
                    y: Term::Var(1),
                },
            ],
            vec![Atom::Concept {
                c: cn(1),
                polarity: Polarity::Pos,
                x: Term::Var(1),
            }],
            2,
        );
        let mut fx = Fixture::new(vec![clause]);
        let alice = fx.abox.create_blockable_node();
        let bob = fx.abox.create_blockable_node();
        fx.abox.add_edge(alice, r(0), bob);

        let p_a = fx.fresh_proof();
        let p_r = fx.fresh_proof();
        fx.index.insert_concept(alice, cn(0), Polarity::Pos, p_a);
        fx.index.insert_edge_proof(alice, bob, r(0), p_r);

        // First, fire on the role atom — the concept atom is already in
        // the index, so the join should complete.
        let mut firings = Vec::new();
        fx.matcher().on_atom_added(
            &GroundAtom::Role {
                r: r(0),
                from: alice,
                to: bob,
            },
            p_r,
            &mut firings,
        );
        assert_eq!(firings.len(), 1);
        let (_, sub_v, prem_v) = unwrap_clause(&firings[0]);
        assert_eq!(sub_v.get_node(0), Some(alice));
        assert_eq!(sub_v.get_node(1), Some(bob));
        // Premises: role atom (firing) + concept atom (joined).
        assert_eq!(prem_v.as_slice().len(), 2);
        assert!(prem_v.contains(&p_r));
        assert!(prem_v.contains(&p_a));
    }

    #[test]
    fn no_firing_when_join_partner_absent() {
        let clause = make_clause(
            0,
            vec![
                Atom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    x: Term::Var(0),
                },
                Atom::Role {
                    r: r(0),
                    x: Term::Var(0),
                    y: Term::Var(1),
                },
            ],
            vec![],
            2,
        );
        let mut fx = Fixture::new(vec![clause]);
        let alice = fx.abox.create_blockable_node();
        let bob = fx.abox.create_blockable_node();
        // Add the role atom but NOT the concept partner.
        fx.abox.add_edge(alice, r(0), bob);
        let p_r = fx.fresh_proof();
        fx.index.insert_edge_proof(alice, bob, r(0), p_r);

        let mut firings = Vec::new();
        fx.matcher().on_atom_added(
            &GroundAtom::Role {
                r: r(0),
                from: alice,
                to: bob,
            },
            p_r,
            &mut firings,
        );
        assert!(firings.is_empty(), "should not fire without A(alice)");
    }

    #[test]
    fn multiple_concept_witnesses_yield_multiple_firings() {
        // R(x, y), A(y) → B(x). With two A-witnesses for one source.
        let clause = make_clause(
            0,
            vec![
                Atom::Role {
                    r: r(0),
                    x: Term::Var(0),
                    y: Term::Var(1),
                },
                Atom::Concept {
                    c: cn(0),
                    polarity: Polarity::Pos,
                    x: Term::Var(1),
                },
            ],
            vec![],
            2,
        );
        let mut fx = Fixture::new(vec![clause]);
        let alice = fx.abox.create_blockable_node();
        let bob = fx.abox.create_blockable_node();
        let carol = fx.abox.create_blockable_node();
        fx.abox.add_edge(alice, r(0), bob);
        fx.abox.add_edge(alice, r(0), carol);
        let p_eab = fx.fresh_proof();
        let p_eac = fx.fresh_proof();
        fx.index.insert_edge_proof(alice, bob, r(0), p_eab);
        fx.index.insert_edge_proof(alice, carol, r(0), p_eac);
        let p_b = fx.fresh_proof();
        let p_c = fx.fresh_proof();
        fx.index.insert_concept(bob, cn(0), Polarity::Pos, p_b);
        fx.index.insert_concept(carol, cn(0), Polarity::Pos, p_c);

        // Fire on A(bob) — joins via incoming role.
        let mut firings = Vec::new();
        fx.matcher().on_atom_added(
            &GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n: bob,
            },
            p_b,
            &mut firings,
        );
        assert_eq!(firings.len(), 1);
        let (_, sub_v, _) = unwrap_clause(&firings[0]);
        assert_eq!(sub_v.get_node(0), Some(alice));
        assert_eq!(sub_v.get_node(1), Some(bob));
    }

    #[test]
    fn polarity_mismatch_does_not_fire() {
        // Body wants ¬A(x), the asserted atom is +A(x).
        let clause = make_clause(
            0,
            vec![Atom::Concept {
                c: cn(0),
                polarity: Polarity::Neg,
                x: Term::Var(0),
            }],
            vec![],
            1,
        );
        let mut fx = Fixture::new(vec![clause]);
        let n = fx.abox.create_blockable_node();
        let proof = fx.fresh_proof();
        fx.index.insert_concept(n, cn(0), Polarity::Pos, proof);

        let mut firings = Vec::new();
        fx.matcher().on_atom_added(
            &GroundAtom::Concept {
                c: cn(0),
                polarity: Polarity::Pos,
                n,
            },
            proof,
            &mut firings,
        );
        assert!(firings.is_empty(), "polarity mismatch must not fire");
    }

    // ---------------------------------------------- Phase 10 chunk 7C tests

    #[test]
    fn data_property_clause_with_var_value_binds_literal() {
        // Body shape: P(x, y) ∧ Q(x, y) — both x and y are clause-local
        // variables. y is in literal-position (data variable, requires
        // the LiteralId-aware Substitution path). When P(alice, lit5) is
        // asserted as the trigger and Q(alice, lit5) is already in the
        // index, the matcher must fire with the substitution carrying
        // BOTH x ↦ alice AND y ↦ lit5.
        use sroiq_syntax::{DataPropertyName, datatype::Literal};

        let p = DataPropertyName::from_raw(0);
        let q = DataPropertyName::from_raw(1);
        let clause = make_clause(
            0,
            vec![
                Atom::DataProperty {
                    p,
                    x: Term::Var(0),
                    y: Term::Var(1),
                },
                Atom::DataProperty {
                    p: q,
                    x: Term::Var(0),
                    y: Term::Var(1),
                },
            ],
            vec![],
            2,
        );
        let mut fx = Fixture::new(vec![clause]);
        let alice = fx.abox.create_blockable_node();

        // Intern lit5 in the dedicated literal pool.
        let mut interner = sroiq_syntax::Interner::new();
        let lit5 = interner.intern_literal(Literal::int_literal("5"));

        let p_proof = fx.fresh_proof();
        let q_proof = fx.fresh_proof();
        fx.index.insert_data_proof(alice, p, lit5, p_proof);
        fx.index.insert_data_proof(alice, q, lit5, q_proof);

        // Trigger on the q atom; the matcher should join against p.
        let mut firings = Vec::new();
        fx.matcher().on_atom_added(
            &GroundAtom::DataProperty {
                p: q,
                from: alice,
                to: lit5,
            },
            q_proof,
            &mut firings,
        );

        assert_eq!(firings.len(), 1, "matcher must fire on shared (x, y) join");
        let (cid_v, sub_v, _) = unwrap_clause(&firings[0]);
        assert_eq!(cid_v, cid(0));
        // Both bindings present: x is a node, y is a literal.
        assert_eq!(sub_v.get_node(0), Some(alice));
        assert_eq!(sub_v.get_literal(1), Some(lit5));
    }

    #[test]
    fn substitution_extend_literal_blocks_node_binding_on_same_var() {
        // A var bound as a literal cannot subsequently be bound as a
        // node, and vice versa — guards against ill-formed clauses
        // that mix node-position and literal-position uses of the
        // same variable.
        use sroiq_syntax::{Interner, datatype::Literal};

        let mut wa = WorkingAbox::new();
        let alice = wa.create_blockable_node();
        let mut interner = Interner::new();
        let lit5 = interner.intern_literal(Literal::int_literal("5"));

        let s = Substitution::EMPTY.extend_literal(0, lit5).unwrap();
        assert_eq!(s.get_literal(0), Some(lit5));
        // Cross-bind to a node on the same variable must fail.
        assert_eq!(s.extend_node(0, alice), None);
    }
}
