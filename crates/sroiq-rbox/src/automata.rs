//! Role automata.
//!
//! For each (canonical) directed role `R`, an NFA `A_R` accepts the chains
//! `S₁ ∘ ... ∘ Sₙ` whose implied role tuples lie in `R`'s extension. The
//! tableau will use these automata to decide when role chains drive
//! existing R-edges and when an R-edge propagates to its super-roles.
//!
//! ## Alphabet
//!
//! Per ADR 0001, the alphabet is the union `RoleName ⊎ RoleName⁻`. Inverses
//! are first-class symbols, never patched in afterwards. Chains spanning
//! both directions (e.g. `R ∘ S⁻ ⊑ T`) are ordinary NFA paths.
//!
//! ## Representation
//!
//! All per-role NFAs share a single state pool ([`Nfa`]) — every role's
//! `(start, accept)` pair lives in the common state space, with ε-edges
//! linking them. This:
//!
//! - keeps state counts modest (sub-NFAs are reused across inclusions and
//!   chains), and
//! - makes determinisation a per-role projection rather than building
//!   independent automata.
//!
//! ## Construction — per-role unfolding (Horrocks–Sattler)
//!
//! Each canonical role `R` gets its **own** automaton, assembled by
//! *unfolding*: every reference to a sub-role `S` embeds a **fresh copy**
//! of `S`'s fully-built automaton. No states are shared between roles or
//! between two embeddings of the same role, so an ε-path can never wander
//! out of one inclusion context and back in through another — the
//! cross-talk that made the previous shared-state-pool construction
//! unsound (a role that was the last link of one chain and a link of
//! another aliased accept states across contexts; recursive chain RIAs
//! like `T∘T ⊑ T`, `R∘S ⊑ R`, `S∘R ⊑ R` leaked loops into sibling and
//! constituent roles' automata).
//!
//! Per canonical role `R`, the level-0 skeleton is `start --R--> accept`
//! plus, per RIA (with `H = canonical(R)` and the chain canonicalised):
//!
//! - **Inclusion** `S ⊑ R`: embed a copy of `A_S` between `start` and
//!   `accept`. Implies `S⁻ ⊑ R⁻` (mirrored onto `R⁻`'s specs).
//! - **Transitivity** `Trans(R)` or the chain form `R ∘ R ⊑ R`: ε-edge
//!   `accept → start`, local to `R`'s own automaton.
//! - **Head-recursive chain** `R ∘ w ⊑ R`: thread `w` as a loop from
//!   `accept` back to `accept`.
//! - **Tail-recursive chain** `w ∘ R ⊑ R`: thread `w` as a loop from
//!   `start` back to `start`.
//! - **Plain chain** `w ⊑ R` (no `R` at the endpoints): thread `w` from
//!   `start` to `accept` through fresh intermediate states.
//! - Every chain implies its reversed-and-inverted twin on `R⁻`
//!   (`R₁ ∘ ... ∘ Rₙ ⊑ R` ⇒ `Rₙ⁻ ∘ ... ∘ R₁⁻ ⊑ R⁻`).
//!
//! "Threading" a chain link `S` means embedding a fresh copy of `A_S`
//! (so chains entailing `S` are accepted in that position), except when
//! `S` is `R` itself / its inverse / a role currently being built
//! (recursion, which the inverse-aware regularity check rejects): then a
//! plain symbol transition is laid down instead — sound (a literal
//! `S`-edge always entails `S`), at worst incomplete on inputs the
//! regularity check would reject anyway.
//!
//! Unfolding is memoised per canonical role and worst-case exponential in
//! chain-nesting depth (the known cost of the Horrocks–Sattler
//! construction); a per-role state cap degrades further embeddings to
//! symbol transitions (sound) rather than blowing up.
//!
//! Equivalence is folded in by canonicalising every role via
//! [`EquivalenceTable::representative`] before lookup, so equivalent
//! roles share a single automaton automatically.

use crate::equivalence::EquivalenceTable;
use sroiq_syntax::{Axiom, FxMap, FxSet, Ontology, Role, SubRoleExpression};
use std::collections::BTreeSet;

/// Index into [`Nfa::state_count`]. Allocation is sequential, so state IDs
/// also serve as deterministic tie-breakers.
#[derive(Copy, Clone, Eq, PartialEq, Ord, PartialOrd, Hash, Debug)]
pub struct StateId(u32);

impl StateId {
    #[inline]
    pub const fn from_raw(id: u32) -> Self {
        Self(id)
    }

    #[inline]
    pub const fn as_u32(self) -> u32 {
        self.0
    }
}

/// NFA alphabet symbol.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug)]
pub enum Symbol {
    /// Empty-string move.
    Epsilon,
    /// A directed role symbol from `RoleName ⊎ RoleName⁻`.
    Role(Role),
}

/// Non-deterministic finite automaton over [`Symbol`].
///
/// Owns the shared state pool for every role's automaton. Iteration over
/// transitions is `FxMap`-ordered (insertion-ordered, deterministic).
#[derive(Default, Debug, Clone)]
pub struct Nfa {
    state_count: u32,
    /// Adjacency: `transitions[from][symbol]` is the set of destinations.
    /// Empty inner sets / missing entries both indicate "no transition".
    transitions: FxMap<StateId, FxMap<Symbol, FxSet<StateId>>>,
}

impl Nfa {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn fresh_state(&mut self) -> StateId {
        let id = StateId(self.state_count);
        self.state_count = self
            .state_count
            .checked_add(1)
            .expect("NFA state count overflow (>2^32 states)");
        id
    }

    pub fn state_count(&self) -> usize {
        self.state_count as usize
    }

    pub fn add_transition(&mut self, from: StateId, sym: Symbol, to: StateId) {
        self.transitions
            .entry(from)
            .or_default()
            .entry(sym)
            .or_default()
            .insert(to);
    }

    #[inline]
    pub fn add_epsilon(&mut self, from: StateId, to: StateId) {
        self.add_transition(from, Symbol::Epsilon, to);
    }

    #[inline]
    pub fn add_role_transition(&mut self, from: StateId, role: Role, to: StateId) {
        self.add_transition(from, Symbol::Role(role), to);
    }

    /// Outbound transitions from `state`, grouped by symbol.
    pub fn transitions_from(&self, state: StateId) -> Option<&FxMap<Symbol, FxSet<StateId>>> {
        self.transitions.get(&state)
    }

    /// ε-closure of a single state — every state reachable via zero or
    /// more ε-moves, including `start` itself.
    pub fn epsilon_closure(&self, start: StateId) -> FxSet<StateId> {
        let mut closure: FxSet<StateId> = FxSet::default();
        closure.insert(start);
        let mut worklist: Vec<StateId> = vec![start];
        while let Some(s) = worklist.pop() {
            if let Some(trans) = self.transitions.get(&s)
                && let Some(next) = trans.get(&Symbol::Epsilon)
            {
                for &n in next {
                    if closure.insert(n) {
                        worklist.push(n);
                    }
                }
            }
        }
        closure
    }

    /// ε-closure of a set of states.
    pub fn epsilon_closure_set(&self, states: &FxSet<StateId>) -> FxSet<StateId> {
        let mut closure = states.clone();
        let mut worklist: Vec<StateId> = states.iter().copied().collect();
        while let Some(s) = worklist.pop() {
            if let Some(trans) = self.transitions.get(&s)
                && let Some(next) = trans.get(&Symbol::Epsilon)
            {
                for &n in next {
                    if closure.insert(n) {
                        worklist.push(n);
                    }
                }
            }
        }
        closure
    }

    /// Step a state set by a non-ε symbol. Does **not** apply ε-closure
    /// after — callers chain `step_set` with `epsilon_closure_set`.
    pub fn step_set(&self, states: &FxSet<StateId>, role: Role) -> FxSet<StateId> {
        let mut next: FxSet<StateId> = FxSet::default();
        for &s in states {
            if let Some(trans) = self.transitions.get(&s)
                && let Some(dests) = trans.get(&Symbol::Role(role))
            {
                for &d in dests {
                    next.insert(d);
                }
            }
        }
        next
    }
}

/// Per-role NFA endpoints over a shared [`Nfa`] state pool.
///
/// Although the states live in one pool (so [`StateId`]s are globally
/// unique and the DFA builder can reuse them), each role's automaton
/// occupies its **own disjoint region** of that pool — there are no
/// ε-edges between regions. See the module docs for why (the previous
/// shared-sub-automata construction was unsound).
#[derive(Default, Debug, Clone)]
pub struct RoleAutomata {
    /// State pool holding every role's (disjoint) automaton.
    pub nfa: Nfa,
    /// `endpoints[canonical(R)] = (start_R, accept_R)`. Lookups should
    /// canonicalise via the equivalence table first; the public
    /// [`endpoints_for`](Self::endpoints_for) method does this.
    pub endpoints: FxMap<Role, (StateId, StateId)>,
}

impl RoleAutomata {
    /// Build the per-role automata from `ontology`'s RBox using `eq` to
    /// canonicalise equivalent roles to a shared `(start, accept)` pair.
    pub fn build(ontology: &Ontology, eq: &EquivalenceTable) -> Self {
        let axioms: Vec<&Axiom> = ontology.axioms().map(|(_, a)| a).collect();
        Self::build_inner(&axioms, eq)
    }

    /// Pre-filtered slice variant. Same shape as [`Self::build`], but
    /// iterates only the role-relevant subset.
    pub fn from_role_axioms(
        role_axioms: &[(sroiq_syntax::AxiomId, &Axiom)],
        eq: &EquivalenceTable,
    ) -> Self {
        let axioms: Vec<&Axiom> = role_axioms.iter().map(|(_, a)| *a).collect();
        Self::build_inner(&axioms, eq)
    }

    fn build_inner(axioms: &[&Axiom], eq: &EquivalenceTable) -> Self {
        // Pass 1: collect every directed role mentioned anywhere in the
        // RBox, plus its inverse twin. The full set is needed before
        // building so the per-role build order (hence state allocation)
        // is independent of axiom visit order.
        let mut all_roles: FxSet<Role> = FxSet::default();
        for axiom in axioms {
            collect_roles_in_axiom(axiom, &mut all_roles);
        }

        // Pass 2: classify every RIA into per-canonical-role specs
        // (inclusions / plain chains / head- and tail-recursive loops /
        // transitivity), mirroring each axiom onto the inverse side.
        let specs = collect_specs(axioms, eq);

        // Pass 3: unfold each canonical role into its own standalone
        // automaton (memoised; embeddings are fresh copies).
        let mut builder = Unfolder {
            specs: &specs,
            built: FxMap::default(),
            in_progress: FxSet::default(),
            complex: FxMap::default(),
            singleton_closure: FxMap::default(),
        };
        let mut canonical_order: Vec<Role> = Vec::new();
        let mut seen: FxSet<Role> = FxSet::default();
        for r in all_roles.iter().copied() {
            let c = eq.representative(r);
            if seen.insert(c) {
                canonical_order.push(c);
            }
        }
        for &c in &canonical_order {
            builder.build_role(c);
        }

        // Pass 4: assemble the standalone automata into one shared state
        // pool (disjoint regions), preserving the deterministic role order.
        let mut nfa = Nfa::new();
        let mut endpoints: FxMap<Role, (StateId, StateId)> = FxMap::default();
        for &c in &canonical_order {
            let standalone = &builder.built[&c];
            let (start, accept) = copy_region(&mut nfa, standalone);
            endpoints.insert(c, (start, accept));
        }

        Self { nfa, endpoints }
    }

    /// `(start, accept)` for `role`'s NFA, after canonicalisation.
    pub fn endpoints_for(&self, role: Role, eq: &EquivalenceTable) -> Option<(StateId, StateId)> {
        let canonical = eq.representative(role);
        self.endpoints.get(&canonical).copied()
    }

    /// `true` iff `role`'s NFA accepts `chain`. Forward simulation —
    /// ε-closure ∘ step ∘ ε-closure repeated per chain symbol.
    ///
    /// Returns `false` for roles never mentioned by any RBox axiom (the
    /// NFA was never built for them); the caller should treat unknown
    /// roles as accepting only the singleton chain `[role]` if needed.
    pub fn accepts(&self, role: Role, chain: &[Role], eq: &EquivalenceTable) -> bool {
        let Some((initial, accept)) = self.endpoints_for(role, eq) else {
            return false;
        };
        let mut current = self.nfa.epsilon_closure(initial);
        for &symbol in chain {
            let canonical = eq.representative(symbol);
            let stepped = self.nfa.step_set(&current, canonical);
            current = self.nfa.epsilon_closure_set(&stepped);
            if current.is_empty() {
                return false;
            }
        }
        current.contains(&accept)
    }
}

// --------------------------------------------------------- unfolding builder

/// RIA specs for one canonical role, accumulated before unfolding.
#[derive(Default, Debug, Clone)]
struct RoleSpec {
    /// `S ⊑ R` — canonical sub-roles (each ≠ this role's pair).
    subs: Vec<Role>,
    /// `w ⊑ R` with no `R` at the chain endpoints.
    paths: Vec<Vec<Role>>,
    /// `R ∘ w ⊑ R` — loop threaded from accept back to accept.
    loops_at_accept: Vec<Vec<Role>>,
    /// `w ∘ R ⊑ R` — loop threaded from start back to start.
    loops_at_start: Vec<Vec<Role>>,
    /// `Trans(R)` or the chain form `R ∘ R ⊑ R`.
    transitive: bool,
}

/// A standalone per-role automaton: private state space `0..nfa.state_count()`.
#[derive(Debug, Clone)]
struct StandaloneNfa {
    nfa: Nfa,
    start: StateId,
    accept: StateId,
}

/// Per-role state cap. Unfolding is worst-case exponential in chain
/// nesting depth; past this many states further embeddings degrade to
/// plain symbol transitions (sound, possibly incomplete) instead of
/// growing without bound. Realistic RBoxes (GALEN: 413 roles, SNOMED:
/// a handful of chains) stay orders of magnitude below it.
const MAX_STATES_PER_ROLE: usize = 200_000;

/// Classify all RIAs into per-canonical-role [`RoleSpec`]s, mirroring
/// each axiom onto the inverse side (`w ⊑ R` ⇒ `reverse(w)⁻ ⊑ R⁻`).
fn collect_specs(axioms: &[&Axiom], eq: &EquivalenceTable) -> FxMap<Role, RoleSpec> {
    let mut specs: FxMap<Role, RoleSpec> = FxMap::default();
    let add_inclusion = |specs: &mut FxMap<Role, RoleSpec>, lhs: Role, rhs: Role| {
        let l = eq.representative(lhs);
        let r = eq.representative(rhs);
        if l == r {
            return;
        }
        specs.entry(r).or_default().subs.push(l);
    };
    let add_chain = |specs: &mut FxMap<Role, RoleSpec>, chain: Vec<Role>, rhs: Role| {
        let head = eq.representative(rhs);
        let chain: Vec<Role> = chain.iter().map(|r| eq.representative(*r)).collect();
        let spec = specs.entry(head).or_default();
        let n = chain.len();
        if n == 2 && chain[0] == head && chain[1] == head {
            // Transitivity in chain form.
            spec.transitive = true;
        } else if chain[0] == head && chain[1..].iter().all(|&r| r != head) {
            spec.loops_at_accept.push(chain[1..].to_vec());
        } else if chain[n - 1] == head && chain[..n - 1].iter().all(|&r| r != head) {
            spec.loops_at_start.push(chain[..n - 1].to_vec());
        } else {
            // Plain chain — or a non-regular shape (head strictly inside),
            // which the regularity check rejects; threading it as a plain
            // path keeps construction total and sound regardless.
            spec.paths.push(chain);
        }
    };
    for axiom in axioms {
        match axiom {
            Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) => {
                add_inclusion(&mut specs, *lhs, *rhs);
                add_inclusion(&mut specs, lhs.invert(), rhs.invert());
            }
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs)
                if chain.len() >= 2 =>
            {
                add_chain(&mut specs, chain.clone(), *rhs);
                let inverse_chain: Vec<Role> = chain.iter().rev().map(|r| r.invert()).collect();
                add_chain(&mut specs, inverse_chain, rhs.invert());
            }
            Axiom::TransitiveObjectProperty(r) => {
                for role in [*r, r.invert()] {
                    specs.entry(eq.representative(role)).or_default().transitive = true;
                }
            }
            _ => {}
        }
    }
    specs
}

struct Unfolder<'a> {
    specs: &'a FxMap<Role, RoleSpec>,
    built: FxMap<Role, StandaloneNfa>,
    /// Canonical roles currently being built — a reference back into this
    /// set is genuine recursion (rejected by the inverse-aware regularity
    /// check; degraded to a symbol transition here for totality).
    in_progress: FxSet<Role>,
    /// Memo: is the role's spec-closure CHAIN-AFFECTED (transitivity, a
    /// loop, or a chain path on itself or any ⊑*-sub)? Non-complex roles
    /// accept exactly their singleton sub-role symbols, so they are
    /// FLATTENED (direct symbol transitions from the memoised
    /// [`Self::singleton_closure`]) instead of embedded as copies —
    /// without this, deep inclusion hierarchies blow up multiplicatively
    /// under unfolding (GALEN: 21 s of DFA construction over the bloated
    /// pool, vs ~0.1 s flattened).
    complex: FxMap<Role, bool>,
    /// Memo: reflexive singleton sub-role closure of a NON-complex role —
    /// `{Y : Y ⊑* R}`, which is exactly its accepted language.
    singleton_closure: FxMap<Role, BTreeSet<Role>>,
}

impl Unfolder<'_> {
    /// Is `role`'s language more than its singleton sub-role closure?
    /// Conservative on recursion (treated as complex).
    fn is_complex(&mut self, role: Role) -> bool {
        if let Some(&c) = self.complex.get(&role) {
            return c;
        }
        if self.in_progress.contains(&role) {
            return true;
        }
        // Mark in-progress for the recursive walk (separate from the
        // build walk — reuse the same guard set is fine because complex
        // queries never interleave with a partially-built role's own
        // query: build_role asks about LINKS, not itself).
        self.in_progress.insert(role);
        let c = match self.specs.get(&role) {
            None => false,
            Some(spec) => {
                spec.transitive
                    || !spec.paths.is_empty()
                    || !spec.loops_at_accept.is_empty()
                    || !spec.loops_at_start.is_empty()
                    || spec.subs.clone().into_iter().any(|s| self.is_complex(s))
            }
        };
        self.in_progress.swap_remove(&role);
        self.complex.insert(role, c);
        c
    }

    /// `{Y : Y ⊑* role}` for a non-complex role — its exact language.
    fn singleton_closure_of(&mut self, role: Role) -> BTreeSet<Role> {
        if let Some(c) = self.singleton_closure.get(&role) {
            return c.clone();
        }
        let mut out: BTreeSet<Role> = BTreeSet::new();
        out.insert(role);
        if let Some(spec) = self.specs.get(&role) {
            for s in spec.subs.clone() {
                // Subs of a non-complex role are non-complex by
                // definition of `is_complex`.
                out.extend(self.singleton_closure_of(s));
            }
        }
        self.singleton_closure.insert(role, out.clone());
        out
    }
    /// Build (memoised) the standalone automaton for canonical `role`.
    fn build_role(&mut self, role: Role) {
        if self.built.contains_key(&role) || self.in_progress.contains(&role) {
            return;
        }

        // Non-complex fast path: the language is exactly the singleton
        // sub-role closure — a 2-state automaton, no embeds.
        if !self.is_complex(role) {
            let closure = self.singleton_closure_of(role);
            let mut nfa = Nfa::new();
            let start = nfa.fresh_state();
            let accept = nfa.fresh_state();
            for y in closure {
                nfa.add_role_transition(start, y, accept);
            }
            self.built
                .insert(role, StandaloneNfa { nfa, start, accept });
            return;
        }

        self.in_progress.insert(role);

        let mut nfa = Nfa::new();
        let start = nfa.fresh_state();
        let accept = nfa.fresh_state();
        // Base transition: a literal R-edge is an R-chain.
        nfa.add_role_transition(start, role, accept);

        if let Some(spec) = self.specs.get(&role).cloned() {
            if spec.transitive {
                nfa.add_epsilon(accept, start);
            }
            for sub in &spec.subs {
                self.embed_or_symbol(role, &mut nfa, *sub, start, accept);
            }
            for path in &spec.paths {
                self.thread_chain(role, &mut nfa, path, start, accept);
            }
            for w in &spec.loops_at_accept {
                self.thread_chain(role, &mut nfa, w, accept, accept);
            }
            for w in &spec.loops_at_start {
                self.thread_chain(role, &mut nfa, w, start, start);
            }
        }

        self.in_progress.swap_remove(&role);
        self.built
            .insert(role, StandaloneNfa { nfa, start, accept });
    }

    /// Thread chain `w` from `from` to `to` through fresh intermediates,
    /// embedding each link's automaton (or a symbol transition).
    fn thread_chain(&mut self, owner: Role, nfa: &mut Nfa, w: &[Role], from: StateId, to: StateId) {
        let mut prev = from;
        for (i, &link) in w.iter().enumerate() {
            let next = if i == w.len() - 1 {
                to
            } else {
                nfa.fresh_state()
            };
            self.embed_or_symbol(owner, nfa, link, prev, next);
            prev = next;
        }
    }

    /// Connect `from --link--> to` inside `owner`'s automaton: embed a
    /// fresh copy of `link`'s unfolded automaton, or fall back to a plain
    /// symbol transition for self/inverse/recursive references and past
    /// the state cap.
    fn embed_or_symbol(
        &mut self,
        owner: Role,
        nfa: &mut Nfa,
        link: Role,
        from: StateId,
        to: StateId,
    ) {
        let self_reference = link == owner || link == owner.invert();
        // Non-complex links FLATTEN: their language is the singleton
        // sub-role closure, so direct symbol transitions are exact and
        // avoid the multiplicative copy blowup along deep inclusion
        // hierarchies.
        if !self_reference && !self.in_progress.contains(&link) && !self.is_complex(link) {
            for y in self.singleton_closure_of(link) {
                nfa.add_role_transition(from, y, to);
            }
            return;
        }
        if !self_reference && !self.in_progress.contains(&link) {
            self.build_role(link);
        }
        let embeddable = !self_reference
            && !self.in_progress.contains(&link)
            && self.built.contains_key(&link)
            && nfa.state_count() + self.built[&link].nfa.state_count() <= MAX_STATES_PER_ROLE;
        if embeddable {
            let copy = self.built[&link].clone();
            let (s, a) = copy_into(nfa, &copy);
            nfa.add_epsilon(from, s);
            nfa.add_epsilon(a, to);
        } else {
            nfa.add_role_transition(from, link, to);
        }
    }
}

/// Copy `src`'s entire state space into `dest` with fresh ids. Returns
/// the relocated `(start, accept)`.
fn copy_into(dest: &mut Nfa, src: &StandaloneNfa) -> (StateId, StateId) {
    let offset = dest.state_count() as u32;
    for _ in 0..src.nfa.state_count() {
        dest.fresh_state();
    }
    let relocate = |s: StateId| StateId::from_raw(s.as_u32() + offset);
    for from_idx in 0..src.nfa.state_count() {
        let from = StateId::from_raw(from_idx as u32);
        if let Some(trans) = src.nfa.transitions_from(from) {
            for (sym, dests) in trans {
                for &to in dests {
                    dest.add_transition(relocate(from), *sym, relocate(to));
                }
            }
        }
    }
    (relocate(src.start), relocate(src.accept))
}

/// Copy a standalone automaton into the shared pool (same mechanics as
/// [`copy_into`], named separately for the assembly pass).
fn copy_region(pool: &mut Nfa, src: &StandaloneNfa) -> (StateId, StateId) {
    copy_into(pool, src)
}

// ---------------------------------------------------------------- helpers

fn collect_roles_in_axiom(axiom: &Axiom, out: &mut FxSet<Role>) {
    match axiom {
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) => {
            insert_with_inverse(*lhs, out);
            insert_with_inverse(*rhs, out);
        }
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs) => {
            for r in chain {
                insert_with_inverse(*r, out);
            }
            insert_with_inverse(*rhs, out);
        }
        Axiom::TransitiveObjectProperty(r)
        | Axiom::SymmetricObjectProperty(r)
        | Axiom::ReflexiveObjectProperty(r)
        | Axiom::IrreflexiveObjectProperty(r)
        | Axiom::AsymmetricObjectProperty(r)
        | Axiom::FunctionalObjectProperty(r)
        | Axiom::InverseFunctionalObjectProperty(r) => {
            insert_with_inverse(*r, out);
        }
        Axiom::EquivalentObjectProperties(roles) | Axiom::DisjointObjectProperties(roles) => {
            for r in roles {
                insert_with_inverse(*r, out);
            }
        }
        Axiom::InverseObjectProperties(r, s) => {
            insert_with_inverse(*r, out);
            insert_with_inverse(*s, out);
        }
        Axiom::ObjectPropertyDomain(r, _) | Axiom::ObjectPropertyRange(r, _) => {
            insert_with_inverse(*r, out);
        }
        Axiom::ObjectPropertyAssertion(r, _, _)
        | Axiom::NegativeObjectPropertyAssertion(r, _, _) => {
            insert_with_inverse(*r, out);
        }
        // HasKey carries object-property roles in its key list.
        Axiom::HasKey(_, roles, _) => {
            for r in roles {
                insert_with_inverse(*r, out);
            }
        }
        Axiom::DlSafeRule(rule) => {
            for atom in rule.body.iter().chain(&rule.head) {
                if let sroiq_syntax::Atom::Role { r, .. } = atom {
                    insert_with_inverse(*r, out);
                }
            }
        }
        // No role payload.
        Axiom::SubClassOf(..)
        | Axiom::EquivalentClasses(..)
        | Axiom::DisjointClasses(..)
        | Axiom::ClassAssertion(..)
        | Axiom::SameIndividual(..)
        | Axiom::DifferentIndividuals(..)
        | Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::DataPropertyDomain(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(..)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(..)
        | Axiom::DisjointDataProperties(..)
        | Axiom::DatatypeDefinition(..) => {}
    }
}

fn insert_with_inverse(r: Role, out: &mut FxSet<Role>) {
    out.insert(r);
    out.insert(r.invert());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compile_rbox;
    use sroiq_syntax::RoleName;

    fn r(name: RoleName) -> Role {
        Role::Atomic(name)
    }
    fn rinv(name: RoleName) -> Role {
        Role::Inverse(name)
    }
    fn intern(o: &mut Ontology, s: &str) -> RoleName {
        o.interner_mut().intern_role(s)
    }

    #[test]
    fn empty_ontology_has_empty_automata() {
        let o = Ontology::new();
        let c = compile_rbox(&o).unwrap();
        assert_eq!(c.automata.endpoints.len(), 0);
        assert_eq!(c.automata.nfa.state_count(), 0);
    }

    #[test]
    fn single_inclusion_accepts_sub_role() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        // A ⊑ B
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        // B's NFA accepts both [A] (via inclusion) and [B] (base transition).
        assert!(c.automata.accepts(r(b), &[r(a)], &c.equivalence));
        assert!(c.automata.accepts(r(b), &[r(b)], &c.equivalence));
        // A's NFA accepts only [A] — no axiom routes B into A.
        assert!(c.automata.accepts(r(a), &[r(a)], &c.equivalence));
        assert!(!c.automata.accepts(r(a), &[r(b)], &c.equivalence));
    }

    #[test]
    fn empty_chain_is_not_accepted() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        // Mention A so its NFA exists.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(a),
        ));
        let c = compile_rbox(&o).unwrap();
        // The empty chain represents zero R-edges; the NFA shouldn't accept
        // it because start ≠ accept and no ε-path bridges them without
        // transitivity.
        assert!(!c.automata.accepts(r(a), &[], &c.equivalence));
    }

    #[test]
    fn transitive_role_accepts_arbitrary_repetitions() {
        let mut o = Ontology::new();
        let r0 = intern(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let c = compile_rbox(&o).unwrap();
        for n in 1..=5 {
            let chain: Vec<Role> = std::iter::repeat_n(r(r0), n).collect();
            assert!(
                c.automata.accepts(r(r0), &chain, &c.equivalence),
                "transitive R should accept chain of length {n}"
            );
        }
        // Inverse twin also gets the loop.
        for n in 1..=5 {
            let chain: Vec<Role> = std::iter::repeat_n(rinv(r0), n).collect();
            assert!(
                c.automata.accepts(rinv(r0), &chain, &c.equivalence),
                "transitive R⁻ should accept chain of length {n}"
            );
        }
    }

    #[test]
    fn chain_axiom_makes_nfa_accept_the_chain() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_name = intern(&mut o, "C");
        // A ∘ B ⊑ C
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(b)]),
            r(c_name),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(c.automata.accepts(r(c_name), &[r(a), r(b)], &c.equivalence));
        // C's NFA also accepts [C] (base transition).
        assert!(c.automata.accepts(r(c_name), &[r(c_name)], &c.equivalence));
        // It does not accept [B, A] (the reverse chain — order matters).
        assert!(!c.automata.accepts(r(c_name), &[r(b), r(a)], &c.equivalence));
        // And not [A] alone (chain isn't satisfied).
        assert!(!c.automata.accepts(r(c_name), &[r(a)], &c.equivalence));
    }

    #[test]
    fn inclusion_propagates_to_inverses() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        // A ⊑ B implies A⁻ ⊑ B⁻.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        // B⁻'s NFA accepts [A⁻].
        assert!(c.automata.accepts(rinv(b), &[rinv(a)], &c.equivalence));
        // But not [A] (mixed direction).
        assert!(!c.automata.accepts(rinv(b), &[r(a)], &c.equivalence));
    }

    #[test]
    fn chain_inverse_reverses_and_inverts() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_name = intern(&mut o, "C");
        // A ∘ B ⊑ C implies B⁻ ∘ A⁻ ⊑ C⁻ (reversed AND inverted).
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(b)]),
            r(c_name),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(
            c.automata
                .accepts(rinv(c_name), &[rinv(b), rinv(a)], &c.equivalence),
            "C⁻ should accept B⁻ ∘ A⁻"
        );
        // It does NOT accept A⁻ ∘ B⁻ (reversed chain).
        assert!(
            !c.automata
                .accepts(rinv(c_name), &[rinv(a), rinv(b)], &c.equivalence),
            "C⁻ must not accept A⁻ ∘ B⁻"
        );
    }

    #[test]
    fn inverse_axiom_collapses_endpoints() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "R");
        let b = intern(&mut o, "S");
        o.add_axiom(Axiom::InverseObjectProperties(r(a), r(b)));
        let c = compile_rbox(&o).unwrap();
        // R and S⁻ share an equivalence class, so they share endpoints.
        assert_eq!(
            c.automata.endpoints_for(r(a), &c.equivalence),
            c.automata.endpoints_for(rinv(b), &c.equivalence)
        );
        assert_eq!(
            c.automata.endpoints_for(rinv(a), &c.equivalence),
            c.automata.endpoints_for(r(b), &c.equivalence)
        );
    }

    #[test]
    fn symmetric_role_accepts_inverse() {
        let mut o = Ontology::new();
        let r0 = intern(&mut o, "R");
        // Symmetric(R) means R ≡ R⁻ — equivalence collapses both sides
        // to one NFA, so [R] and [R⁻] are accepted by either lookup.
        o.add_axiom(Axiom::SymmetricObjectProperty(r(r0)));
        let c = compile_rbox(&o).unwrap();
        assert!(c.automata.accepts(r(r0), &[r(r0)], &c.equivalence));
        assert!(c.automata.accepts(r(r0), &[rinv(r0)], &c.equivalence));
        assert!(c.automata.accepts(rinv(r0), &[r(r0)], &c.equivalence));
    }

    #[test]
    fn transitive_inclusion_super_role_inherits_repetition() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        // Trans(A); A ⊑ B. NFA for B should accept any number of A-steps.
        o.add_axiom(Axiom::TransitiveObjectProperty(r(a)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        for n in 1..=3 {
            let chain: Vec<Role> = std::iter::repeat_n(r(a), n).collect();
            assert!(
                c.automata.accepts(r(b), &chain, &c.equivalence),
                "B should accept {n} A-steps"
            );
        }
    }

    #[test]
    fn transitive_super_role_does_not_leak_to_sibling_subroles() {
        // hSD ⊑ Cons, bs ⊑ Cons, Trans(Cons). hSD and bs are SIBLING sub-roles
        // of the transitive super-role Cons. The Cons automaton must accept the
        // mixed chain [hSD, bs, hSD] (each step ⊑ Cons, Cons transitive ⇒ the
        // endpoints are Cons-related). But the hSD automaton must NOT — that
        // chain entails only a Cons-edge, not a hSD-edge. If it does, ∀hSD.C
        // leaks across sibling sub-roles via the transitive super-role's loop.
        //
        // This is the GALEN InterCondylar ⊑ MirrorImagedBodyStructure
        // unsoundness at the role-automata layer (see
        // docs/design/sroiq-reasoner/ET_MIRRORIMAGED_UNSOUNDNESS.md): there
        // hSD = hasSolidDivision, bs = boundsSpace, Cons = ConstructiveAttribute.
        let mut o = Ontology::new();
        let hsd = intern(&mut o, "hSD");
        let bs = intern(&mut o, "bs");
        let cons = intern(&mut o, "Cons");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(cons)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(hsd)),
            r(cons),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(bs)),
            r(cons),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(
            c.automata
                .accepts(r(cons), &[r(hsd), r(bs), r(hsd)], &c.equivalence),
            "transitive super-role Cons should accept the mixed sub-role chain"
        );
        assert!(
            !c.automata
                .accepts(r(hsd), &[r(hsd), r(bs), r(hsd)], &c.equivalence),
            "UNSOUND: hSD automaton accepts a chain entailing only a Cons-edge — \
             leaks through the transitive super-role's loop to sibling sub-role bs"
        );
    }

    #[test]
    fn nfa_construction_is_deterministic() {
        let build = || {
            let mut o = Ontology::new();
            let a = intern(&mut o, "A");
            let b = intern(&mut o, "B");
            let c_name = intern(&mut o, "C");
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![r(a), r(b)]),
                r(c_name),
            ));
            o.add_axiom(Axiom::TransitiveObjectProperty(r(a)));
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(r(a)),
                r(b),
            ));
            o
        };
        let c1 = compile_rbox(&build()).unwrap();
        let c2 = compile_rbox(&build()).unwrap();
        // Same number of states, same endpoint allocation order.
        assert_eq!(c1.automata.nfa.state_count(), c2.automata.nfa.state_count());
        let e1: Vec<_> = c1.automata.endpoints.iter().collect();
        let e2: Vec<_> = c2.automata.endpoints.iter().collect();
        assert_eq!(e1, e2);
    }

    #[test]
    fn unrelated_roles_do_not_share_state() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        // Two independent roles, no axioms relating them.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(a),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(b)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        // A's NFA does not accept B and vice versa.
        assert!(!c.automata.accepts(r(a), &[r(b)], &c.equivalence));
        assert!(!c.automata.accepts(r(b), &[r(a)], &c.equivalence));
    }

    #[test]
    fn long_chain_accepted_through_intermediates() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_name = intern(&mut o, "C");
        let d = intern(&mut o, "D");
        // A ∘ B ∘ C ⊑ D
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(b), r(c_name)]),
            r(d),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(
            c.automata
                .accepts(r(d), &[r(a), r(b), r(c_name)], &c.equivalence)
        );
        // Partial chain not accepted.
        assert!(!c.automata.accepts(r(d), &[r(a), r(b)], &c.equivalence));
        assert!(!c.automata.accepts(r(d), &[r(b), r(c_name)], &c.equivalence));
    }
}
