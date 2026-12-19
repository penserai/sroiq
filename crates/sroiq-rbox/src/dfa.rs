//! Deterministic finite automata for role chains.
//!
//! The matching engine consults a DFA per canonical directed role to ask
//! "does this chain `S₁, S₂, ..., Sₙ` reach `R`'s accept state?" with O(n)
//! work and no backtracking. NFAs (see [`crate::automata`]) are easier to
//! construct from RIA axioms, but cost O(states²) per chain step in the
//! worst case; DFAs trade construction time for predictable simulation.
//!
//! ## Construction
//!
//! Brzozowski's algorithm: reverse + subset-construct + reverse +
//! subset-construct. The output is the unique minimal DFA equivalent to
//! the input NFA.
//!
//! Subset construction canonicalises state subsets via [`BTreeSet<StateId>`]
//! so two NFA-state subsets compare and hash identically regardless of
//! the order they were assembled in. Determinism is preserved end-to-end.

use crate::RoleAutomata;
use crate::automata::{Nfa, StateId, Symbol};
use crate::equivalence::EquivalenceTable;
use sroiq_syntax::{Axiom, AxiomId, FxMap, FxSet, Role, SubRoleExpression};
use std::collections::BTreeSet;
use std::sync::{Arc, OnceLock};

/// Deterministic finite automaton over the [`Role`] alphabet.
///
/// Sharing the [`StateId`] type with [`Nfa`] keeps conversions cheap; the
/// `Dfa` invariant is just "no ε-edges, at most one transition per
/// (state, role) pair", enforced by [`Dfa::set_transition`].
#[derive(Default, Debug, Clone)]
pub struct Dfa {
    state_count: u32,
    transitions: FxMap<StateId, FxMap<Role, StateId>>,
    initial: Option<StateId>,
    accepts: FxSet<StateId>,
}

impl Dfa {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn fresh_state(&mut self) -> StateId {
        let id = StateId::from_raw(self.state_count);
        self.state_count = self
            .state_count
            .checked_add(1)
            .expect("DFA state count overflow (>2^32 states)");
        id
    }

    pub fn state_count(&self) -> usize {
        self.state_count as usize
    }

    pub fn set_initial(&mut self, state: StateId) {
        self.initial = Some(state);
    }

    pub fn initial(&self) -> Option<StateId> {
        self.initial
    }

    pub fn mark_accept(&mut self, state: StateId) {
        self.accepts.insert(state);
    }

    pub fn accepts_state(&self, state: StateId) -> bool {
        self.accepts.contains(&state)
    }

    pub fn accept_states(&self) -> impl Iterator<Item = StateId> + '_ {
        self.accepts.iter().copied()
    }

    /// Set a deterministic transition. Panics if a different destination
    /// is already recorded for the same `(from, role)` pair (DFA
    /// invariant).
    pub fn set_transition(&mut self, from: StateId, role: Role, to: StateId) {
        let entry = self.transitions.entry(from).or_default();
        if let Some(&existing) = entry.get(&role) {
            assert_eq!(
                existing, to,
                "DFA invariant violated: ({from:?}, {role:?}) -> {to:?} but already maps to {existing:?}"
            );
            return;
        }
        entry.insert(role, to);
    }

    pub fn step(&self, state: StateId, role: Role) -> Option<StateId> {
        self.transitions.get(&state)?.get(&role).copied()
    }

    pub fn transitions_from(&self, state: StateId) -> Option<&FxMap<Role, StateId>> {
        self.transitions.get(&state)
    }

    pub fn transitions(&self) -> &FxMap<StateId, FxMap<Role, StateId>> {
        &self.transitions
    }

    /// Set of every role symbol that appears as a transition label in
    /// the DFA. Used as a cheap pre-filter before retriggering the
    /// ∀-rule on a new edge: if the new edge's role isn't in any
    /// transition, no DFA walk could be advanced by it.
    pub fn alphabet(&self) -> FxSet<Role> {
        let mut out: FxSet<Role> = FxSet::default();
        for (_, transitions) in self.transitions.iter() {
            for (&role, _) in transitions.iter() {
                out.insert(role);
            }
        }
        out
    }

    /// Run the DFA forward over a chain. Returns `true` iff acceptance is
    /// reached, treating role symbols literally (the caller is responsible
    /// for canonicalising via [`EquivalenceTable`] if relevant).
    pub fn accepts_chain(&self, chain: &[Role]) -> bool {
        let Some(mut state) = self.initial else {
            return false;
        };
        for &symbol in chain {
            let Some(next) = self.step(state, symbol) else {
                return false;
            };
            state = next;
        }
        self.accepts_state(state)
    }
}

/// Per-role determinised automata. Lookup canonicalises via the matching
/// [`EquivalenceTable`] before consulting the role's DFA.
///
/// Supports both eager (trivial-RBox fast path) and lock-free demand-driven
/// (`OnceLock`) Brzozowski determinisation so ontologies that never query most
/// role DFAs (e.g., Horn-$\mathcal{SHIF}$, EL, RL, QL, or large RBoxes with
/// few universal restrictions) pay zero upfront determinisation cost while
/// preserving byte-identical DFAs on every accessed role.
#[derive(Default, Debug, Clone)]
pub struct RoleDfas {
    slots: FxMap<Role, Arc<OnceLock<Dfa>>>,
    automata: Option<Arc<RoleAutomata>>,
}

impl RoleDfas {
    pub fn new() -> Self {
        Self::default()
    }

    /// Build a lock-free demand-driven [`RoleDfas`] backed by `automata`.
    ///
    /// Pre-registers every canonical role endpoint in deterministic insertion
    /// order (`O(|roles|)`), deferring per-role Brzozowski determinisation
    /// until [`Self::for_role`] first requests that role.
    #[must_use]
    pub fn build_lazy(automata: Arc<RoleAutomata>) -> Self {
        let mut slots: FxMap<Role, Arc<OnceLock<Dfa>>> =
            FxMap::with_capacity_and_hasher(automata.endpoints.len(), Default::default());
        for &role in automata.endpoints.keys() {
            slots.insert(role, Arc::new(OnceLock::new()));
        }
        Self {
            slots,
            automata: Some(automata),
        }
    }

    /// Determinise every role NFA into its minimal DFA eagerly in parallel.
    pub fn build(automata: &RoleAutomata) -> Self {
        use rayon::prelude::*;
        let endpoints: Vec<(Role, (StateId, StateId))> =
            automata.endpoints.iter().map(|(&r, &e)| (r, e)).collect();
        let built: Vec<(Role, Arc<OnceLock<Dfa>>)> = endpoints
            .par_iter()
            .map(|&(role, (start, accept))| {
                let (region, r_start, r_accept) =
                    extract_reachable_region(&automata.nfa, start, accept);
                let cell = OnceLock::new();
                let _ = cell.set(brzozowski(&region, r_start, r_accept));
                (role, Arc::new(cell))
            })
            .collect();
        let slots: FxMap<Role, Arc<OnceLock<Dfa>>> = built.into_iter().collect();
        Self {
            slots,
            automata: None,
        }
    }

    /// Trivial-RBox fast path. Skips the per-role Brzozowski
    /// determinisation and produces minimal DFAs directly from the
    /// flat role-inclusion graph.
    ///
    /// # Preconditions
    ///
    /// **Caller is responsible** for verifying that the RBox is trivial
    /// via [`is_trivial_rbox`] before calling. A trivial RBox has:
    ///
    /// - No role chains (`SubObjectPropertyOf(Chain(...), _)`).
    /// - No transitivity (`TransitiveObjectProperty`).
    ///
    /// Under those conditions every role's accepted language consists
    /// of singleton chains `[Y]` where `Y ⊑* X` (the canonical sub-roles
    /// of `X`, including `X` itself). The minimal DFA for that language
    /// has exactly two states: `q0` (initial) and `q1` (accept), with a
    /// transition `q0 -- canonical(Y) --> q1` for every canonical
    /// sub-role `Y`. No other determinisation is needed.
    ///
    /// # Soundness
    ///
    /// Every DFA produced here is structurally identical to the DFA
    /// Brzozowski would produce on the same NFA, just without the
    /// detour through the NFA representation. Equivalence-class
    /// canonicalisation is preserved: the per-role DFA is keyed by the
    /// equivalence-class representative, transitions use canonical
    /// roles, and `RoleDfas::accepts` canonicalises chain symbols
    /// before stepping (so equivalent roles share acceptance verdicts).
    pub fn build_trivial(role_axioms: &[(AxiomId, &Axiom)], eq: &EquivalenceTable) -> Self {
        // Pass 1: collect every role mentioned by any role-relevant
        // axiom (with inverse twin), then canonicalise. We need both
        // forward and inverse sides registered as DFA roots so that
        // the matching engine's `for_role(R⁻, ..)` lookups succeed
        // even when only the forward direction is named in axioms
        // (`A ⊑ B` implies `A⁻ ⊑ B⁻`).
        let mut nodes: FxSet<Role> = FxSet::default();
        for (_, axiom) in role_axioms {
            collect_role_nodes(axiom, eq, &mut nodes);
        }

        // Pass 2: build the inclusion adjacency (sub -> super) over
        // canonical roles. Walk only `SubObjectPropertyOf(Role(_), _)`
        // — chain RIAs are forbidden by the triviality predicate, and
        // every other axiom shape contributes nothing to chain
        // acceptance for trivial RBoxes.
        let mut sub_to_super: FxMap<Role, FxSet<Role>> = FxMap::default();
        for (_, axiom) in role_axioms {
            if let Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) = axiom {
                add_inclusion_pair(*lhs, *rhs, eq, &mut sub_to_super);
                // Inverse-side propagation: A ⊑ B ⇒ A⁻ ⊑ B⁻.
                add_inclusion_pair(lhs.invert(), rhs.invert(), eq, &mut sub_to_super);
            }
        }

        // Pass 3: per super-role X, compute its reflexive-transitive
        // sub-role set (X plus everything that flows up to X). For
        // each sub-role Y, emit a DFA transition `q0 --Y--> q1`. Two
        // states per role; this is the minimal DFA over the chain
        // language `{[Y] : Y ⊑* X}`.
        let mut slots: FxMap<Role, Arc<OnceLock<Dfa>>> =
            FxMap::with_capacity_and_hasher(nodes.len(), Default::default());
        for &x in &nodes {
            // Reflexive-transitive subs of x via reverse BFS over the
            // sub_to_super graph: y is a sub of x iff there's a path
            // y -> ... -> x. We build the closure on demand for each
            // x rather than materialising a full transpose, since the
            // graphs are tiny in trivial RBoxes.
            let subs = reflexive_subs(x, &sub_to_super);
            let mut dfa = Dfa::new();
            let q0 = dfa.fresh_state();
            let q1 = dfa.fresh_state();
            dfa.set_initial(q0);
            dfa.mark_accept(q1);
            // Sort for determinism — FxSet iteration is insertion-
            // ordered, but the closure-construction order depends on
            // BFS visitation, which itself depends on FxMap iteration
            // order over the adjacency. Sorting by Role's Ord pins
            // the transition list shape independent of any of that.
            let mut subs_sorted: Vec<Role> = subs.into_iter().collect();
            subs_sorted.sort_unstable();
            for sub in subs_sorted {
                dfa.set_transition(q0, sub, q1);
            }
            let cell = OnceLock::new();
            let _ = cell.set(dfa);
            slots.insert(x, Arc::new(cell));
        }

        Self {
            slots,
            automata: None,
        }
    }

    pub fn for_role(&self, role: Role, eq: &EquivalenceTable) -> Option<&Dfa> {
        let rep = eq.representative(role);
        let slot = self.slots.get(&rep)?;
        Some(slot.get_or_init(|| {
            let automata = self
                .automata
                .as_ref()
                .expect("lazy RoleDfas slot initialized without RoleAutomata");
            let &(start, accept) = automata
                .endpoints
                .get(&rep)
                .expect("registered role missing NFA endpoints");
            let (region, r_start, r_accept) =
                extract_reachable_region(&automata.nfa, start, accept);
            brzozowski(&region, r_start, r_accept)
        }))
    }

    /// Forward-simulate the DFA for `role` on `chain`. Returns `false` for
    /// roles never mentioned in any RBox axiom (no DFA was built).
    pub fn accepts(&self, role: Role, chain: &[Role], eq: &EquivalenceTable) -> bool {
        let Some(dfa) = self.for_role(role, eq) else {
            return false;
        };
        let canonical: Vec<Role> = chain.iter().map(|r| eq.representative(*r)).collect();
        dfa.accepts_chain(&canonical)
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }
}

// ---------------------------------------------------------------- Brzozowski

/// Extract the sub-NFA reachable from `initial` into a freshly-numbered
/// compact NFA. Returns the remapped `(nfa, initial, accept)`; when
/// `accept` is unreachable the returned accept is a fresh isolated state
/// (language ∅ — subset construction then marks nothing accepting).
fn extract_reachable_region(
    nfa: &Nfa,
    initial: StateId,
    accept: StateId,
) -> (Nfa, StateId, StateId) {
    let mut out = Nfa::new();
    let mut map: FxMap<StateId, StateId> = FxMap::default();
    let mut order: Vec<StateId> = vec![initial];
    map.insert(initial, out.fresh_state());
    let mut i = 0;
    while i < order.len() {
        let s = order[i];
        i += 1;
        if let Some(trans) = nfa.transitions_from(s) {
            for (_, dests) in trans {
                for &d in dests {
                    if !map.contains_key(&d) {
                        map.insert(d, out.fresh_state());
                        order.push(d);
                    }
                }
            }
        }
    }
    for &s in &order {
        if let Some(trans) = nfa.transitions_from(s) {
            for (sym, dests) in trans {
                for &d in dests {
                    out.add_transition(map[&s], *sym, map[&d]);
                }
            }
        }
    }
    let mapped_accept = map
        .get(&accept)
        .copied()
        .unwrap_or_else(|| out.fresh_state());
    (out, map[&initial], mapped_accept)
}

/// Brzozowski determinisation: returns the minimal DFA equivalent to the
/// sub-NFA reachable from `initial`, with `accept` as the (single) accept
/// state.
///
/// Algorithm:
///
/// 1. **Reverse** the NFA: flip every edge and swap `(initial, accept)`.
///    The resulting NFA accepts the *reverse* of the original language.
/// 2. **Subset-construct** a DFA from the reversed NFA. The DFA accepts
///    the reverse language.
/// 3. **Reverse** the DFA again. Multiple accepts may collapse onto a
///    single new initial via ε-edges; this gives an NFA over the
///    original language.
/// 4. **Subset-construct** once more. The result is the minimal DFA over
///    the original language.
pub fn brzozowski(nfa: &Nfa, initial: StateId, accept: StateId) -> Dfa {
    // Step 1+2.
    let (rev1_nfa, rev1_initial, rev1_accept) = reverse_nfa(nfa, initial, accept);
    let dfa1 = subset_construct(&rev1_nfa, rev1_initial, rev1_accept);

    // Step 3+4.
    let (rev2_nfa, rev2_initial, rev2_accept) = reverse_dfa(&dfa1);
    subset_construct(&rev2_nfa, rev2_initial, rev2_accept)
}

/// Reverse an NFA: flip every transition and swap initial/accept.
///
/// Returns `(reversed_nfa, new_initial, new_accept)` where
/// `new_initial = old accept` and `new_accept = old initial`.
fn reverse_nfa(nfa: &Nfa, initial: StateId, accept: StateId) -> (Nfa, StateId, StateId) {
    let mut reversed = Nfa::new();
    for _ in 0..nfa.state_count() {
        reversed.fresh_state();
    }
    for from_idx in 0..nfa.state_count() {
        let from = StateId::from_raw(from_idx as u32);
        if let Some(trans) = nfa.transitions_from(from) {
            for (sym, dests) in trans {
                for &to in dests {
                    reversed.add_transition(to, *sym, from);
                }
            }
        }
    }
    (reversed, accept, initial)
}

/// Convert a DFA into the equivalent reversed NFA. The DFA's initial
/// state becomes the (single) accept of the NFA. The DFA's accept set
/// becomes the NFA's initial set, unified into one new initial state via
/// ε-transitions.
fn reverse_dfa(dfa: &Dfa) -> (Nfa, StateId, StateId) {
    let mut nfa = Nfa::new();
    for _ in 0..dfa.state_count() {
        nfa.fresh_state();
    }
    // Reverse every (state, role) -> next into next -> (role) -> state.
    for (&from, trans) in dfa.transitions() {
        for (&role, &to) in trans {
            nfa.add_role_transition(to, role, from);
        }
    }
    let new_accept = dfa.initial().expect("DFA has no initial state");
    let new_initial = nfa.fresh_state();
    for accept in dfa.accept_states() {
        nfa.add_epsilon(new_initial, accept);
    }
    (nfa, new_initial, new_accept)
}

/// Subset construction: produce a DFA from an NFA, identifying each DFA
/// state with the ε-closed set of NFA states reachable so far.
fn subset_construct(nfa: &Nfa, initial: StateId, accept: StateId) -> Dfa {
    let mut subset_to_state: FxMap<BTreeSet<StateId>, StateId> = FxMap::default();
    let mut dfa = Dfa::new();

    // Initial subset: ε-closure of initial.
    let initial_subset = ordered_subset(&nfa.epsilon_closure(initial));
    let initial_dfa_state = dfa.fresh_state();
    dfa.set_initial(initial_dfa_state);
    if initial_subset.contains(&accept) {
        dfa.mark_accept(initial_dfa_state);
    }
    subset_to_state.insert(initial_subset.clone(), initial_dfa_state);

    let mut worklist: Vec<(BTreeSet<StateId>, StateId)> = vec![(initial_subset, initial_dfa_state)];

    while let Some((subset, dfa_state)) = worklist.pop() {
        // Collect every role symbol any state in `subset` has an outgoing
        // edge on. Use a BTreeSet so iteration order is independent of the
        // NFA's internal map order.
        let mut symbols: BTreeSet<Role> = BTreeSet::new();
        for &s in &subset {
            if let Some(trans) = nfa.transitions_from(s) {
                for sym in trans.keys() {
                    if let Symbol::Role(r) = sym {
                        symbols.insert(*r);
                    }
                }
            }
        }

        for role in symbols {
            // Step the subset on `role`, then ε-close.
            let subset_fx: FxSet<StateId> = subset.iter().copied().collect();
            let stepped = nfa.step_set(&subset_fx, role);
            if stepped.is_empty() {
                continue;
            }
            let next_subset_fx = nfa.epsilon_closure_set(&stepped);
            let next_subset = ordered_subset(&next_subset_fx);
            if next_subset.is_empty() {
                continue;
            }

            let next_dfa_state = if let Some(&existing) = subset_to_state.get(&next_subset) {
                existing
            } else {
                let id = dfa.fresh_state();
                if next_subset.contains(&accept) {
                    dfa.mark_accept(id);
                }
                subset_to_state.insert(next_subset.clone(), id);
                worklist.push((next_subset, id));
                id
            };

            dfa.set_transition(dfa_state, role, next_dfa_state);
        }
    }

    dfa
}

/// Convert an `FxSet<StateId>` to a sorted `BTreeSet<StateId>` for use as
/// a canonical subset key.
fn ordered_subset(set: &FxSet<StateId>) -> BTreeSet<StateId> {
    set.iter().copied().collect()
}

// ----------------------------------------------------- trivial-RBox helpers

/// Add `r` and its inverse twin to `nodes`, post-canonicalisation.
/// Used by [`RoleDfas::build_trivial`] to register every canonical role
/// that needs a DFA, regardless of which direction (forward / inverse)
/// the surface axiom mentioned.
fn collect_role_nodes(axiom: &Axiom, eq: &EquivalenceTable, nodes: &mut FxSet<Role>) {
    let mut push = |r: Role| {
        nodes.insert(eq.representative(r));
        nodes.insert(eq.representative(r.invert()));
    };
    match axiom {
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(lhs), rhs) => {
            push(*lhs);
            push(*rhs);
        }
        // Chain forms are forbidden by the triviality predicate; we
        // include the case to keep collection complete in case the
        // predicate ever loosens — an unused chain still contributes
        // its roles to the node set.
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(chain), rhs) => {
            for r in chain {
                push(*r);
            }
            push(*rhs);
        }
        Axiom::TransitiveObjectProperty(r)
        | Axiom::SymmetricObjectProperty(r)
        | Axiom::ReflexiveObjectProperty(r)
        | Axiom::IrreflexiveObjectProperty(r)
        | Axiom::AsymmetricObjectProperty(r)
        | Axiom::FunctionalObjectProperty(r)
        | Axiom::InverseFunctionalObjectProperty(r) => push(*r),
        Axiom::EquivalentObjectProperties(roles) | Axiom::DisjointObjectProperties(roles) => {
            for r in roles {
                push(*r);
            }
        }
        Axiom::InverseObjectProperties(r, s) => {
            push(*r);
            push(*s);
        }
        Axiom::ObjectPropertyDomain(r, _) | Axiom::ObjectPropertyRange(r, _) => push(*r),
        _ => {}
    }
}

/// Record `canonical(lhs) ⊑ canonical(rhs)` in the trivial-path
/// inclusion adjacency. No-op for self-inclusions and for inclusions
/// that collapse to identity under the equivalence quotient.
fn add_inclusion_pair(
    lhs: Role,
    rhs: Role,
    eq: &EquivalenceTable,
    sub_to_super: &mut FxMap<Role, FxSet<Role>>,
) {
    let l = eq.representative(lhs);
    let r = eq.representative(rhs);
    if l == r {
        return;
    }
    sub_to_super.entry(l).or_default().insert(r);
}

/// Reflexive-transitive sub-role set: every `y` such that `y ⊑* x`,
/// computed by reverse BFS over the canonical sub_to_super adjacency.
/// Always includes `x` itself.
fn reflexive_subs(x: Role, sub_to_super: &FxMap<Role, FxSet<Role>>) -> FxSet<Role> {
    let mut subs: FxSet<Role> = FxSet::default();
    subs.insert(x);
    // Compute the transpose adjacency (super -> {sub}) on the fly via
    // the existing forward map — for each entry `(sub, supers)`, if
    // `x ∈ supers`, then `sub` is a candidate to add. With trivial
    // RBoxes the adjacency is tiny (~10 entries at twin-50), so the
    // O(|edges|) scan per role is cheaper than materialising a full
    // transposed map.
    let mut worklist: Vec<Role> = vec![x];
    while let Some(cur) = worklist.pop() {
        for (sub, supers) in sub_to_super.iter() {
            if supers.contains(&cur) && subs.insert(*sub) {
                worklist.push(*sub);
            }
        }
    }
    subs
}

#[cfg(test)]
mod tests {
    use crate::compile_rbox;
    use sroiq_syntax::{Axiom, Ontology, Role, RoleName, SubRoleExpression};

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
    fn empty_ontology_has_no_dfas() {
        let o = Ontology::new();
        let c = compile_rbox(&o).unwrap();
        assert!(c.dfas.is_empty());
    }

    #[test]
    fn single_inclusion_dfa_matches_nfa() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        // B accepts both [B] and [A]; A accepts only [A].
        for chain in [vec![r(b)], vec![r(a)]] {
            assert_eq!(
                c.dfas.accepts(r(b), &chain, &c.equivalence),
                c.automata.accepts(r(b), &chain, &c.equivalence),
                "DFA(B) and NFA(B) disagreed on {chain:?}"
            );
        }
        for chain in [vec![r(a)], vec![r(b)]] {
            assert_eq!(
                c.dfas.accepts(r(a), &chain, &c.equivalence),
                c.automata.accepts(r(a), &chain, &c.equivalence),
                "DFA(A) and NFA(A) disagreed on {chain:?}"
            );
        }
    }

    #[test]
    fn transitive_role_dfa_accepts_repetitions() {
        let mut o = Ontology::new();
        let r0 = intern(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(r(r0)));
        let c = compile_rbox(&o).unwrap();
        for n in 1..=6 {
            let chain: Vec<Role> = std::iter::repeat_n(r(r0), n).collect();
            assert!(c.dfas.accepts(r(r0), &chain, &c.equivalence));
        }
        // Inverse twin too.
        for n in 1..=4 {
            let chain: Vec<Role> = std::iter::repeat_n(rinv(r0), n).collect();
            assert!(c.dfas.accepts(rinv(r0), &chain, &c.equivalence));
        }
    }

    #[test]
    fn chain_axiom_dfa_accepts_chain() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_name = intern(&mut o, "C");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(b)]),
            r(c_name),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(c.dfas.accepts(r(c_name), &[r(a), r(b)], &c.equivalence));
        assert!(c.dfas.accepts(r(c_name), &[r(c_name)], &c.equivalence));
        assert!(!c.dfas.accepts(r(c_name), &[r(b), r(a)], &c.equivalence));
        assert!(!c.dfas.accepts(r(c_name), &[r(a)], &c.equivalence));
    }

    /// Exhaustive equivalence check: enumerate every short chain and
    /// confirm DFA and NFA agree on acceptance for the role under test.
    fn assert_dfa_matches_nfa(
        c: &crate::CompiledRBox,
        role: Role,
        alphabet: &[Role],
        max_len: usize,
    ) {
        // Walk every chain of length 0..=max_len from `alphabet`.
        let mut chains: Vec<Vec<Role>> = vec![vec![]];
        for _ in 0..max_len {
            let mut next = Vec::new();
            for chain in &chains {
                for sym in alphabet {
                    let mut extended = chain.clone();
                    extended.push(*sym);
                    next.push(extended);
                }
            }
            chains.extend(next);
        }
        for chain in &chains {
            let dfa_result = c.dfas.accepts(role, chain, &c.equivalence);
            let nfa_result = c.automata.accepts(role, chain, &c.equivalence);
            assert_eq!(
                dfa_result, nfa_result,
                "DFA and NFA disagreed for role {role:?} on chain {chain:?}: dfa={dfa_result}, nfa={nfa_result}"
            );
        }
    }

    #[test]
    fn dfa_equivalent_to_nfa_on_complex_hierarchy() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_name = intern(&mut o, "C");
        // A ⊑ B; Trans(A); A ∘ A ⊑ C
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        o.add_axiom(Axiom::TransitiveObjectProperty(r(a)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(a), r(a)]),
            r(c_name),
        ));
        let c = compile_rbox(&o).unwrap();
        let alphabet = [r(a), r(b), r(c_name)];
        for role in [r(a), r(b), r(c_name)] {
            assert_dfa_matches_nfa(&c, role, &alphabet, 3);
        }
    }

    #[test]
    fn dfa_equivalent_with_inverses() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        // A ⊑ B implies A⁻ ⊑ B⁻.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        let alphabet = [r(a), r(b), rinv(a), rinv(b)];
        for role in [r(a), r(b), rinv(a), rinv(b)] {
            assert_dfa_matches_nfa(&c, role, &alphabet, 2);
        }
    }

    #[test]
    fn dfa_equivalent_after_equivalence_quotient() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        // A ≡ B; Trans(A) (so Trans(B) too via equivalence).
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        o.add_axiom(Axiom::TransitiveObjectProperty(r(a)));
        let c = compile_rbox(&o).unwrap();
        // Both A and B's DFAs accept any number of A or B steps mixed.
        for chain in [
            vec![r(a)],
            vec![r(b)],
            vec![r(a), r(b)],
            vec![r(b), r(a), r(b)],
        ] {
            assert!(c.dfas.accepts(r(a), &chain, &c.equivalence));
            assert!(c.dfas.accepts(r(b), &chain, &c.equivalence));
        }
    }

    #[test]
    fn dfa_construction_is_deterministic() {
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
            o
        };
        let c1 = compile_rbox(&build()).unwrap();
        let c2 = compile_rbox(&build()).unwrap();
        // Same role count and same per-role state count.
        assert_eq!(c1.dfas.len(), c2.dfas.len());
        for &role in c1.dfas.slots.keys() {
            let dfa1 = c1.dfas.for_role(role, &c1.equivalence).unwrap();
            let dfa2 = c2.dfas.for_role(role, &c2.equivalence).unwrap();
            assert_eq!(
                dfa1.state_count(),
                dfa2.state_count(),
                "DFA state count diverged for role {role:?}"
            );
            assert_eq!(dfa1.transitions(), dfa2.transitions());
        }
    }

    #[test]
    fn dfa_step_returns_none_for_unmatched_symbol() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(a),
        ));
        let c = compile_rbox(&o).unwrap();
        let dfa = c.dfas.for_role(r(a), &c.equivalence).unwrap();
        let initial = dfa.initial().unwrap();
        // After consuming A, we're at accept; another A from the accept
        // state has no transition (not transitive).
        let after_a = dfa.step(initial, r(a)).unwrap();
        assert!(dfa.accepts_state(after_a));
        assert_eq!(dfa.step(after_a, r(a)), None);
    }

    #[test]
    fn dfa_minimality_for_simple_inclusion() {
        // For a single inclusion R ⊑ R (and nothing else), the minimal
        // DFA has exactly two states: initial (non-accept) and accept.
        let mut o = Ontology::new();
        let r0 = intern(&mut o, "R");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(r0)),
            r(r0),
        ));
        let c = compile_rbox(&o).unwrap();
        let dfa = c.dfas.for_role(r(r0), &c.equivalence).unwrap();
        assert_eq!(dfa.state_count(), 2);
    }

    // ---------------------- trivial-RBox fast-path coverage ----------------

    /// A trivial RBox (no chains, no transitivity) compiled via the
    /// [`compile_rbox`] dispatch should produce DFAs structurally
    /// identical to what the full Brzozowski path would have produced.
    /// We can't rebuild the same DFAs through the slow path here (there
    /// is no public `disable-fast-path` knob), so the assertion is the
    /// language-equivalence invariant: every DFA accepts exactly the
    /// singleton chains over its sub-role set.
    #[test]
    fn trivial_rbox_dfa_accepts_exactly_canonical_subs() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c_r = intern(&mut o, "C");
        // A ⊑ B ⊑ C — pure inclusion chain. No Trans, no Chain RIA.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(b)),
            r(c_r),
        ));
        let compiled = compile_rbox(&o).unwrap();

        // C's DFA accepts [A], [B], and [C] (every sub via reflexive
        // closure) — and rejects empty + 2+-step chains (no transitivity).
        let dfa_c = compiled
            .dfas
            .for_role(r(c_r), &compiled.equivalence)
            .unwrap();
        assert_eq!(dfa_c.state_count(), 2);
        assert!(
            compiled
                .dfas
                .accepts(r(c_r), &[r(a)], &compiled.equivalence)
        );
        assert!(
            compiled
                .dfas
                .accepts(r(c_r), &[r(b)], &compiled.equivalence)
        );
        assert!(
            compiled
                .dfas
                .accepts(r(c_r), &[r(c_r)], &compiled.equivalence)
        );
        assert!(!compiled.dfas.accepts(r(c_r), &[], &compiled.equivalence));
        assert!(
            !compiled
                .dfas
                .accepts(r(c_r), &[r(a), r(b)], &compiled.equivalence)
        );

        // B accepts [A] and [B] but not [C] (super-role is unrelated
        // to acceptance).
        assert!(compiled.dfas.accepts(r(b), &[r(a)], &compiled.equivalence));
        assert!(compiled.dfas.accepts(r(b), &[r(b)], &compiled.equivalence));
        assert!(
            !compiled
                .dfas
                .accepts(r(b), &[r(c_r)], &compiled.equivalence)
        );

        // A accepts only [A] (no sub-roles).
        assert!(compiled.dfas.accepts(r(a), &[r(a)], &compiled.equivalence));
        assert!(!compiled.dfas.accepts(r(a), &[r(b)], &compiled.equivalence));
    }

    /// Inverse propagation must survive the fast path: `A ⊑ B`
    /// implies `A⁻ ⊑ B⁻`, so `B⁻`'s DFA must accept `[A⁻]`.
    #[test]
    fn trivial_rbox_inverse_propagation_in_dfa() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        let c = compile_rbox(&o).unwrap();
        // Forward inclusion holds.
        assert!(c.dfas.accepts(r(b), &[r(a)], &c.equivalence));
        // Inverse-side propagation: B⁻ accepts [A⁻].
        assert!(c.dfas.accepts(rinv(b), &[rinv(a)], &c.equivalence));
        // Cross-direction must NOT hold.
        assert!(!c.dfas.accepts(r(b), &[rinv(a)], &c.equivalence));
        assert!(!c.dfas.accepts(rinv(b), &[r(a)], &c.equivalence));
    }

    /// Equivalence-class quotienting must survive the fast path.
    /// `A ≡ B` collapses both roles to one DFA; `accepts(A, [B])` and
    /// `accepts(B, [A])` should both report `true` because the chain
    /// symbol is canonicalised before stepping.
    #[test]
    fn trivial_rbox_equivalence_collapses_dfa() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        let c = compile_rbox(&o).unwrap();
        assert!(c.dfas.accepts(r(a), &[r(a)], &c.equivalence));
        assert!(c.dfas.accepts(r(a), &[r(b)], &c.equivalence));
        assert!(c.dfas.accepts(r(b), &[r(a)], &c.equivalence));
        assert!(c.dfas.accepts(r(b), &[r(b)], &c.equivalence));
    }

    /// Determinism: re-compiling the same trivial RBox must produce
    /// the same DFAs (state counts and transition tables byte-equal).
    #[test]
    fn trivial_rbox_compile_is_deterministic() {
        let build = || {
            let mut o = Ontology::new();
            let a = intern(&mut o, "A");
            let b = intern(&mut o, "B");
            let c_r = intern(&mut o, "C");
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(r(a)),
                r(b),
            ));
            o.add_axiom(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(r(b)),
                r(c_r),
            ));
            o.add_axiom(Axiom::InverseObjectProperties(r(a), r(b)));
            o
        };
        let c1 = compile_rbox(&build()).unwrap();
        let c2 = compile_rbox(&build()).unwrap();
        assert_eq!(c1.dfas.len(), c2.dfas.len());
        for &role in c1.dfas.slots.keys() {
            let d1 = c1.dfas.for_role(role, &c1.equivalence).unwrap();
            let d2 = c2.dfas.for_role(role, &c2.equivalence).unwrap();
            assert_eq!(d1.state_count(), d2.state_count());
            assert_eq!(d1.transitions(), d2.transitions());
        }
    }
}
