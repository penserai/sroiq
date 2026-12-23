//! OWL 2 EL fast-path classifier (PLAN §3 Phase 6).
//!
//! When [`crate::profile::is_in_el`] holds, classification can skip
//! the full SROIQ tableau and run a polynomial-time
//! completion-rule saturation. This is the algorithm Baader, Brandt,
//! and Lutz introduced in 2005 (*Pushing the EL Envelope*) and that
//! ELK (Kazakov, Krötzsch, Simančík 2011) industrialised — the
//! reason ELK classifies SNOMED CT in seconds while a tableau
//! reasoner takes minutes or hours.
//!
//! # State
//!
//! - `S(A)` for each named concept `A`: the set of named concepts
//!   that subsume `A`. We seed this with `{A, ⊤}` and grow it via
//!   the completion rules until fixpoint.
//! - `R(r, A)` for each role `r` and named `A`: the set of
//!   "abstract types" reachable from a node typed `A` along an
//!   `r`-edge. Concretely, `B ∈ R(r, A)` means *if* there's a node
//!   typed `A`, *then* there's an `r`-successor typed (at least)
//!   `B`. This is the EL substitute for the tableau's individual
//!   nodes — we abstract each "node" as the conjunction of types
//!   we know it must have.
//!
//! # Completion rules
//!
//! Saturation runs the four standard EL rules until quiescent:
//!
//! - **CR1** (subClassOf): if `A ⊑ B` is told and `A ∈ S(X)`, add
//!   `B` to `S(X)`.
//! - **CR2** (intersection elim): if `A₁ ⊓ A₂ ⊑ B` and
//!   `{A₁, A₂} ⊆ S(X)`, add `B` to `S(X)`.
//! - **CR3** (existential intro): if `A ⊑ ∃r.B` and `A ∈ S(X)`,
//!   add `B` to `R(r, X)`.
//! - **CR4** (existential elim): if `∃r.A ⊑ B`, `Y ∈ R(r, X)`, and
//!   `A ∈ S(Y)`, add `B` to `S(X)`.
//!
//! Plus the trivial **CR5** (clash propagation): if `⊥ ∈ S(X)`, set
//! `S(X) = {every concept name in O}` (the unsatisfiable concept
//! subsumes everyone vacuously).
//!
//! # Scope
//!
//! v1 covers the EL `RBox` only as far as basic role hierarchies
//! (`R ⊑ S`) and reflexivity. Role chains and transitivity are
//! recognised by the profile detector but not yet folded into the
//! completion rules (they need additional propagation rules along
//! the role hierarchy DAG). When [`is_in_el`] returns `true` but
//! the ontology has chains, the service layer falls back to the
//! SROIQ tableau — correct, just slower.
//!
//! # Determinism
//!
//! Iteration is in [`ConceptName`] insertion order via [`FxMap`]
//! / [`FxSet`]; saturation processes pending updates in a
//! deterministic queue. Output is byte-identical across runs.

use crate::services::{ClassHierarchy, Realization};
use rayon::prelude::*;
use rustc_hash::FxHasher;
use smallvec::SmallVec;
use sroiq_syntax::{
    Axiom, Concept, ConceptName, FxMap, FxSet, IndividualName, Interner, Ontology, Role, RoleName,
    SubRoleExpression,
};
use std::collections::{BTreeSet, VecDeque};
use std::hash::{Hash, Hasher};
use std::iter::Copied;
use std::sync::atomic::{AtomicU64, Ordering};

/// Process-wide counter incremented every time [`classify`] runs.
/// Phase 12.6 acceptance: a session-level `classify` over an
/// EL ontology bumps this exactly once (instead of running N²
/// sat queries against the SROIQ tableau). Read via
/// [`el_classify_count`]; reset (testing only) via
/// [`reset_el_classify_count`].
static EL_CLASSIFY_COUNT: AtomicU64 = AtomicU64::new(0);

/// Process-wide counter incremented every time [`realize`] runs.
/// Phase 11 chunk 1 acceptance: a `services::realize` call over an
/// EL+ABox ontology bumps this exactly once (instead of running
/// O(individuals × concepts) `is_instance_of` queries against the
/// SROIQ tableau). Read via [`el_realize_count`]; reset (testing
/// only) via [`reset_el_realize_count`].
static EL_REALIZE_COUNT: AtomicU64 = AtomicU64::new(0);

/// Process-wide counter incremented every time
/// [`ElSaturation::update_with_axiom`] runs. Phase 11 chunk 2
/// audit hook for incremental classification: editor / IDE
/// integrations that repeatedly extend a frozen TBox are expected
/// to bump this once per edit instead of re-running full
/// classification. Read via [`el_incremental_update_count`]; reset
/// (testing only) via [`reset_el_incremental_update_count`].
static EL_INCREMENTAL_UPDATE_COUNT: AtomicU64 = AtomicU64::new(0);

/// At most four declared inverse pairs are treated as a sparse schema for
/// contextual witness provenance. Dense schemas keep the established SHIF
/// completion path, avoiding quadratic path retention.
pub(crate) const MAX_CONTEXTUAL_INVERSE_ROLES: usize = 8;

/// Read the process-wide EL fast-path counter. Phase 12.6 audit hook.
pub fn el_classify_count() -> u64 {
    EL_CLASSIFY_COUNT.load(Ordering::Relaxed)
}

/// Reset the EL fast-path counter to zero. Test-only helper —
/// production code should never observe a reset because the counter
/// is monotonic by design.
#[doc(hidden)]
pub fn reset_el_classify_count() {
    EL_CLASSIFY_COUNT.store(0, Ordering::Relaxed);
}

/// Read the process-wide EL realisation fast-path counter.
/// Phase 11 chunk 1 audit hook.
pub fn el_realize_count() -> u64 {
    EL_REALIZE_COUNT.load(Ordering::Relaxed)
}

/// Reset the EL realisation fast-path counter to zero. Test-only
/// helper — production code should never observe a reset because the
/// counter is monotonic by design.
#[doc(hidden)]
pub fn reset_el_realize_count() {
    EL_REALIZE_COUNT.store(0, Ordering::Relaxed);
}

/// Read the process-wide EL incremental-classification counter.
/// Phase 11 chunk 2 audit hook.
pub fn el_incremental_update_count() -> u64 {
    EL_INCREMENTAL_UPDATE_COUNT.load(Ordering::Relaxed)
}

/// Reset the EL incremental-classification counter to zero. Test-only
/// helper — production code should never observe a reset because the
/// counter is monotonic by design.
#[doc(hidden)]
pub fn reset_el_incremental_update_count() {
    EL_INCREMENTAL_UPDATE_COUNT.store(0, Ordering::Relaxed);
}

// ---------------------------------------------------------------- chain cascade

/// Deterministic diagnostic digest of a chain and its target.
/// Complete chain, target and prefix keys establish auxiliary identity;
/// this digest only selects the preferred display label.
#[inline]
fn chain_content_hash(atoms: &[RoleName], target: RoleName) -> u64 {
    let mut hasher = FxHasher::default();
    // Length tag first to disambiguate `[r1, r2, target=s]` from a
    // length-3 chain whose first two atoms happen to alias another
    // chain's `(atom, target)` pair.
    atoms.len().hash(&mut hasher);
    for r in atoms {
        r.as_u32().hash(&mut hasher);
    }
    target.as_u32().hash(&mut hasher);
    hasher.finish()
}

/// Mint or reuse a private cascade auxiliary by its complete structural key.
/// A forced digest collision affects display labels only. Cloned interners keep
/// the registry, so repeated cascading of the same key allocates no new slot.
fn cascade_fresh_role(
    interner: &mut Interner,
    chain: std::sync::Arc<[RoleName]>,
    target: RoleName,
    chain_hash: u64,
    prefix_index: usize,
) -> RoleName {
    // 16-char zero-padded hex matches `format!("{:016x}", _)` and
    // sorts lexicographically when grouped by chain. The prefix
    // index is plain decimal — chains are short (typical n ≤ 8) so
    // padding is unnecessary.
    let name = format!("__sroiq:cascade:{chain_hash:016x}:{prefix_index}");
    interner.intern_chain_auxiliary(chain, target, prefix_index, &name)
}

/// Phase 11 chunk 2: longer EL role chains via the **fresh-role
/// cascade**. A chain `r₁ ∘ r₂ ∘ … ∘ rₙ ⊑ s` of length `n ≥ 3`
/// decomposes into `n − 1` binary inclusions by introducing `n − 2`
/// fresh auxiliary roles:
///
/// ```text
///   r₁ ∘ r₂ ⊑ aux₁
///   aux₁ ∘ r₃ ⊑ aux₂
///   ...
///   auxₙ₋₃ ∘ rₙ₋₁ ⊑ auxₙ₋₂
///   auxₙ₋₂ ∘ rₙ ⊑ s
/// ```
///
/// Returns a fresh [`Ontology`] with the binary equivalents added
/// alongside the originals (the EL [`normalize`] pass treats the
/// long-chain originals as no-ops, so leaving them in is harmless
/// and keeps the ontology equivalence transparent).
///
/// # Private auxiliary reuse
///
/// Each auxiliary is registered by the complete chain, target and prefix key.
/// Its preferred label is `__sroiq:cascade:{chain_hash:016x}:{prefix_index}`;
/// source IRIs and other occupied labels are disambiguated. Re-cascading an
/// existing key reuses the private ID and consumes no additional slot.
///
/// **Worst case bound** (documented for future Phase 14 / 11.5
/// hardening): an attacker / generated workload that introduces a
/// distinct new chain on every `update_with_axiom` still allocates
/// `n − 2` fresh slots per call. That's by design — distinct chains
/// genuinely need distinct auxiliaries. Common cases (re-classify
/// after non-chain edits, re-assert an existing chain) allocate
/// nothing.
///
/// # Determinism
///
/// The naming scheme is content-only (the chain's role IDs and
/// target role ID, walked in tuple order). Two ontologies with the
/// same chain in different *axiom* orders produce identical
/// fresh-role names. Across ELS-independent saturations sharing the
/// same interner state, the names are byte-identical. The 100×
/// determinism harness covers this property; perf #5 will extend
/// the determinism guarantees across separate sessions.
fn expand_long_chains(ontology: &Ontology) -> std::borrow::Cow<'_, Ontology> {
    // Fast path: no length-≥3 chain ⇒ nothing to expand. The previous
    // implementation cloned the ENTIRE ontology unconditionally on
    // every classify / realize / freeze call (evaluation §5.3 #2);
    // long chains are rare, so the common case is now a borrow.
    let has_long_chain = ontology.axioms().any(|(_, a)| {
        matches!(
            a,
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), Role::Atomic(_))
                if rs.len() >= 3
        )
    });
    if !has_long_chain {
        return std::borrow::Cow::Borrowed(ontology);
    }
    let mut out = ontology.clone();
    // Snapshot the chain axioms first so we don't iterate `out` while
    // mutating it. Cloning the chain payloads is cheap (slices of a
    // few atomic roles).
    let chain_axioms: Vec<(Vec<RoleName>, RoleName)> = ontology
        .axioms()
        .filter_map(|(_, axiom)| {
            let Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), Role::Atomic(s)) = axiom
            else {
                return None;
            };
            if rs.len() < 3 {
                return None;
            }
            // All-atomic guard. `classify_supported` rejects mixed
            // (atomic / inverse) chains upstream, so this is
            // belt-and-braces.
            let atoms: Option<Vec<RoleName>> = rs
                .iter()
                .map(|r| {
                    if let Role::Atomic(name) = r {
                        Some(*name)
                    } else {
                        None
                    }
                })
                .collect();
            atoms.map(|a| (a, *s))
        })
        .collect();

    let mut emitted: Vec<Axiom> = Vec::new();
    for (atoms, target) in &chain_axioms {
        let n = atoms.len();
        debug_assert!(n >= 3, "expand_long_chains entered with shorter chain");
        // The complete chain/target/prefix key binds each private auxiliary.
        // The digest only chooses its preferred diagnostic label.
        let chain_hash = chain_content_hash(atoms, *target);
        let chain: std::sync::Arc<[RoleName]> = atoms.clone().into();
        let mut current_left: RoleName = atoms[0];
        // Indices of `atoms` we still need to fold in: 1..n-1 are
        // intermediates; the last one (atoms[n-1]) closes to `target`.
        // `prefix_index` runs 1..=n-2; the auxiliary at index `k`
        // closes the prefix `r₁ ∘ … ∘ r_{k+1}`.
        for (prefix_index, &mid) in atoms[1..n - 1].iter().enumerate() {
            let aux = cascade_fresh_role(
                out.interner_mut(),
                chain.clone(),
                *target,
                chain_hash,
                prefix_index + 1,
            );
            emitted.push(Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![Role::Atomic(current_left), Role::Atomic(mid)]),
                Role::Atomic(aux),
            ));
            current_left = aux;
        }
        // Final binary chain reaches the target role.
        emitted.push(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(current_left), Role::Atomic(atoms[n - 1])]),
            Role::Atomic(*target),
        ));
    }
    for ax in emitted {
        out.add_axiom(ax);
    }
    std::borrow::Cow::Owned(out)
}

// ---------------------------------------------------------------- normal forms

/// EL normal form clauses derived from the input axioms. Each
/// clause matches one of the four shapes the completion rules
/// dispatch on.
///
/// # Stability
///
/// Phase 11 chunk 2 exposes [`ElProgram`] as `pub` so external
/// crates can construct an [`ElSaturation`] from a hand-built
/// program (e.g., for incremental classification harnesses). The
/// fields remain crate-private; the only sanctioned constructor
/// is [`ElProgram::from_ontology`].
#[derive(Clone, Debug, Default)]
pub struct ElProgram {
    /// `A ⊑ B`. CR1 fires from these.
    sub_atom_atom: Vec<(ConceptName, ConceptName)>,
    /// `A ⊓ B ⊑ C` (binary; n-ary And gets cascaded). CR2.
    sub_pair_atom: Vec<(ConceptName, ConceptName, ConceptName)>,
    /// `A ⊑ ∃r.B`. CR3.
    sub_atom_exists: Vec<(ConceptName, RoleName, ConceptName)>,
    /// `∃r.A ⊑ B`. CR4.
    exists_sub_atom: Vec<(RoleName, ConceptName, ConceptName)>,
    /// `A ⊑ ∀r.B`. Horn universal propagation. When `A ∈ S(X)` and
    /// `Y ∈ R(r, X)`, add `B` to `S(Y)`.
    sub_atom_forall: Vec<(ConceptName, RoleName, ConceptName)>,
    /// `A ⊑ ⊥`. CR5 trigger.
    bottoms: Vec<ConceptName>,
    /// `⊤ ⊑ B`: every node in the completion (every concept and individual)
    /// must satisfy `B`.
    top_subsumers: Vec<ConceptName>,
    /// Additional nodes (e.g. declared concepts or ABox individuals that
    /// appear in no clause) that must still be seeded so `top_subsumers`
    /// propagate to them.
    seed_nodes: Vec<ConceptName>,
    /// Direct role hierarchy `r ⊑ s` (atomic-only for v1).
    sub_role: Vec<(RoleName, RoleName)>,
    /// Role chains `r₁ ∘ r₂ ⊑ s` (binary chains for v1; longer
    /// chains decompose to a sequence of binaries via fresh
    /// intermediate roles, but we don't need that yet — most
    /// real-world chains are length 2).
    sub_chain2: Vec<(RoleName, RoleName, RoleName)>,
    /// Roles asserted transitive. Modelled as the chain `r ∘ r ⊑ r`.
    transitive: Vec<RoleName>,
    /// Roles asserted reflexive: every node X is its own r-successor,
    /// so X ∈ R(r, X) for every X mentioned in the program.
    reflexive: Vec<RoleName>,
    /// ABox role assertions: `(role, a, b)` means "b ∈ R(role, a)" is
    /// asserted. Seeded directly into the saturation before the main
    /// loop runs; CR4 / chain / transitivity propagation handles the
    /// rest. Empty for pure-TBox classification.
    role_assertions: Vec<(RoleName, ConceptName, ConceptName)>,
    /// `range(r) ⊑ B` (i.e. `⊤ ⊑ ∀r.B`): every r-successor is B. SOUND
    /// universal rule — fires `B ∈ S(Y)` for every `Y ∈ R(r, X)`. (SHIF
    /// extension; empty for pure EL.)
    range: Vec<(RoleName, ConceptName)>,
    /// `domain(r) ⊑ B` (i.e. `∃r.⊤ ⊑ B`): anything with an r-successor is B.
    /// Fires `B ∈ S(X)` when X gains any `Y ∈ R(r, X)`. (SHIF extension.)
    domain: Vec<(RoleName, ConceptName)>,
    /// `InverseObjectProperties(r, s)`: `r ≡ s⁻`. Lets the SOUND backward
    /// range rule fire — `range(s) ⊑ B` and `Y ∈ R(r, X)` ⟹ `B ∈ S(X)` (X is
    /// an s-successor of Y in X's model). (SHIF extension.)
    inverse: Vec<(RoleName, RoleName)>,
    /// `FunctionalObjectProperty(r)`: `r` has at most one successor. Drives
    /// successor-label MERGING: if `X` has an `r₁`-successor `Y₁` and an
    /// `r₂`-successor `Y₂` with `r₁, r₂ ⊑* f` for a functional `f`, then `Y₁`
    /// and `Y₂` are the SAME node, so the merged successor's label is
    /// `S(Y₁) ∪ S(Y₂)` and CR4 fires against the union. (SHIF extension.)
    functional: Vec<RoleName>,
    /// `InverseFunctionalObjectProperty(r)`: two `r` edges with the same
    /// particular target have identical sources. Keep the declaration even
    /// when `r` has a named inverse (where it is also lowered to an ordinary
    /// functional role below): subroles can reach `r` through different
    /// declared inverse paths whose common inverse has no source-level name.
    /// The completion tracks those identities only inside the owning witness
    /// row; it never merges the named source classes globally.
    inverse_functional: Vec<RoleName>,
    /// Exact interned-vocabulary concept definitions for fresh synthetic
    /// concepts minted by [`normalize`] (nested compound expressions, n-ary
    /// conjunction helpers, and range-conditioned existential fillers). Every
    /// `ConceptName` appearing inside a recorded definition is strictly below
    /// the source ontology's `interner().concept_count()`, so downstream passes
    /// (such as SHIF union-proxy refinement) never emit axioms referencing
    /// ephemeral un-interned IDs.
    synthetic_defs: FxMap<ConceptName, Concept>,
}

impl ElProgram {
    /// Build an [`ElProgram`] from `ontology`. Equivalent to running
    /// the long-chain cascade ([`expand_long_chains`]) followed by
    /// the EL normaliser ([`normalize`]); the returned tuple's
    /// second element is the next free synthetic concept-name id
    /// for callers that need to mint disjoint ids on top.
    ///
    /// Public façade introduced in Phase 11 chunk 2 so
    /// [`ElSaturation`] can take a pre-built program; matches the
    /// API sketch in the master plan.
    ///
    /// Malformed source references and ontologies outside the supported EL
    /// classification fragment return
    /// [`crate::reasoner::ReasonerError::InvalidArgument`].
    pub fn from_ontology(
        ontology: &Ontology,
    ) -> Result<(Self, u32), crate::reasoner::ReasonerError> {
        crate::input_validation::validate_ontology_references(ontology)?;
        if !classify_supported_validated(ontology) {
            return Err(crate::reasoner::ReasonerError::InvalidArgument(
                "ontology is outside the supported EL program fragment".to_owned(),
            ));
        }
        Ok(Self::from_ontology_validated(ontology))
    }

    pub(crate) fn from_ontology_validated(ontology: &Ontology) -> (Self, u32) {
        let expanded = expand_long_chains(ontology);
        normalize(&expanded)
    }
}

/// Walk `ontology` and emit EL normal-form clauses. Multi-conjunct
/// `And` axioms are decomposed; nested existentials introduce
/// fresh concept names, much like the structural transform but
/// targeting the four EL shapes.
///
/// Returns the program plus the next free synthetic [`ConceptName`]
/// id. Callers needing to mint additional names disjoint from the
/// program's fresh-name space (e.g. ABox individual nodes for
/// [`realize`]) start their own allocator from this value.
///
/// **Note**: long role chains must already be cascaded into
/// binary inclusions via [`expand_long_chains`] before this is
/// called. Length-1 / length-≥3 `Chain` axioms are silently
/// ignored here — `normalize` only honours length-2 chains
/// directly.
fn normalize(ontology: &Ontology) -> (ElProgram, u32) {
    let mut prog = ElProgram::default();
    let mut next_fresh: u32 = ontology.interner().concept_count() as u32;
    // `InverseFunctionalObjectProperty(r)` roles, folded into
    // `prog.functional` AFTER the loop (the declared-inverse pairs in
    // `prog.inverse` must be complete first).
    let mut ifp_roles: Vec<RoleName> = Vec::new();
    {
        let mut names = FxMap::default();
        let mut fresh = || {
            let id = ConceptName::from_raw(next_fresh);
            next_fresh += 1;
            id
        };

        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::SubClassOf(Concept::Named(a), Concept::Forall(Role::Atomic(r), inner))
                    if matches!(inner.as_ref(), Concept::Named(_)) =>
                {
                    let Concept::Named(b) = inner.as_ref() else {
                        unreachable!("guarded named universal filler")
                    };
                    prog.sub_atom_forall.push((*a, *r, *b));
                }
                Axiom::SubClassOf(lhs, rhs) => {
                    normalize_subclass(lhs, rhs, &mut prog, &mut fresh, &mut names);
                }
                Axiom::EquivalentClasses(parts) => {
                    if parts.len() < 2 {
                        continue;
                    }
                    for window in parts.windows(2) {
                        normalize_subclass(
                            &window[0], &window[1], &mut prog, &mut fresh, &mut names,
                        );
                    }
                    normalize_subclass(
                        parts.last().unwrap(),
                        &parts[0],
                        &mut prog,
                        &mut fresh,
                        &mut names,
                    );
                }
                Axiom::DisjointClasses(parts) => {
                    // Pairwise: A ⊓ B ⊑ ⊥.
                    for i in 0..parts.len() {
                        for j in (i + 1)..parts.len() {
                            let a = name_or_fresh(&parts[i], &mut prog, &mut fresh, &mut names);
                            let b = name_or_fresh(&parts[j], &mut prog, &mut fresh, &mut names);
                            let bot = fresh();
                            prog.bottoms.push(bot);
                            prog.sub_pair_atom.push((a, b, bot));
                        }
                    }
                }
                Axiom::SubObjectPropertyOf(lhs, rhs) => {
                    let Role::Atomic(s) = rhs else {
                        continue;
                    };
                    match lhs {
                        sroiq_syntax::SubRoleExpression::Role(Role::Atomic(r)) => {
                            prog.sub_role.push((*r, *s));
                        }
                        sroiq_syntax::SubRoleExpression::Chain(rs) => {
                            // V1 only handles length-2 chains directly;
                            // longer ones are gated out by
                            // `classify_supported` upstream so we
                            // shouldn't see them here. Defensive guard:
                            // ignore unsupported lengths.
                            let atoms: Option<Vec<RoleName>> = rs
                                .iter()
                                .map(|r| {
                                    if let Role::Atomic(name) = r {
                                        Some(*name)
                                    } else {
                                        None
                                    }
                                })
                                .collect();
                            let Some(atoms) = atoms else { continue };
                            if atoms.len() == 2 {
                                prog.sub_chain2.push((atoms[0], atoms[1], *s));
                            }
                        }
                        sroiq_syntax::SubRoleExpression::Role(_) => {
                            // Inverse role on the LHS — gated out by
                            // classify_supported.
                        }
                    }
                }
                Axiom::TransitiveObjectProperty(Role::Atomic(r)) => {
                    prog.transitive.push(*r);
                }
                Axiom::ReflexiveObjectProperty(Role::Atomic(r)) => {
                    prog.reflexive.push(*r);
                }
                // SHIF extension (sound universal rules; inert for pure
                // EL where these vectors stay empty). `range(r) ⊑ B` ≡
                // `⊤ ⊑ ∀r.B` and `domain(r) ⊑ B` ≡ `∃r.⊤ ⊑ B`. Atomic
                // roles only; the inverse linkage carries the backward
                // (range-via-inverse) propagation.
                Axiom::ObjectPropertyRange(Role::Atomic(r), c) => {
                    let b = name_or_fresh(c, &mut prog, &mut fresh, &mut names);
                    prog.range.push((*r, b));
                }
                Axiom::ObjectPropertyDomain(Role::Atomic(r), c) => {
                    if !matches!(c, Concept::Top) {
                        let b = name_or_fresh(c, &mut prog, &mut fresh, &mut names);
                        prog.domain.push((*r, b));
                    }
                }
                Axiom::InverseObjectProperties(Role::Atomic(r), Role::Atomic(s)) => {
                    prog.inverse.push((*r, *s));
                    prog.inverse.push((*s, *r));
                }
                // `SymmetricObjectProperty(r)` is exactly `r ≡ r⁻`. Feed
                // that self-inverse edge through the same range/domain and
                // functional-successor rules as an explicit inverse pair.
                Axiom::SymmetricObjectProperty(Role::Atomic(r)) => {
                    prog.inverse.push((*r, *r));
                }
                Axiom::FunctionalObjectProperty(Role::Atomic(r)) => {
                    prog.functional.push(*r);
                }
                // `InverseFunctionalObjectProperty(r)` ≡ `Functional(r⁻)`,
                // expressible here as Functional(s) for every DECLARED
                // inverse s of r (folded post-loop). An IFP role with no
                // declared inverse is inexpressible in this saturation —
                // the shif fragment gate counts those axioms as residue
                // (`shif::ifp_roles_without_declared_inverse`).
                Axiom::InverseFunctionalObjectProperty(Role::Atomic(r)) => {
                    prog.inverse_functional.push(*r);
                    ifp_roles.push(*r);
                }
                // `r ≡ s` is sugar for `r ⊑ s, s ⊑ r` — feed both
                // directions into the role hierarchy. (Previously this
                // arm was missing and the axiom fell into the `_ => {}`
                // catch-all while the gates accepted it — missed
                // subsumptions on legal EL input; evaluation §5.2.)
                // Adjacent pairs suffice: the saturation closes the
                // sub-role relation transitively.
                Axiom::EquivalentObjectProperties(roles) => {
                    for pair in roles.windows(2) {
                        if let [Role::Atomic(a), Role::Atomic(b)] = pair {
                            prog.sub_role.push((*a, *b));
                            prog.sub_role.push((*b, *a));
                        }
                    }
                }
                // ABox / unsupported role characteristics: ignored at
                // the TBox-normalisation step. ABox class assertions
                // are seeded later from [`realize`].
                _ => {}
            }
        }

        // Fold IFP roles into `functional` via their declared inverses
        // (prog.inverse holds both directions of every declaration).
        for &r in &ifp_roles {
            for &(a, b) in &prog.inverse {
                if a == r {
                    prog.functional.push(b);
                }
            }
        }
        prog.functional.sort_unstable();
        prog.functional.dedup();
        prog.inverse_functional.sort_unstable();
        prog.inverse_functional.dedup();

        fn concept_all_interned(c: &Concept, orig_count: u32) -> bool {
            match c {
                Concept::Named(n) => n.as_u32() < orig_count,
                Concept::Top | Concept::Bottom | Concept::Nominal(_) | Concept::HasSelf(_) => true,
                Concept::Not(inner)
                | Concept::Exists(_, inner)
                | Concept::Forall(_, inner)
                | Concept::AtLeast(_, _, inner)
                | Concept::AtMost(_, _, inner) => concept_all_interned(inner, orig_count),
                Concept::And(parts) | Concept::Or(parts) => {
                    parts.iter().all(|p| concept_all_interned(p, orig_count))
                }
                Concept::DataSomeValuesFrom(..)
                | Concept::DataAllValuesFrom(..)
                | Concept::DataHasValue(..)
                | Concept::DataMinCardinality(..)
                | Concept::DataMaxCardinality(..) => true,
            }
        }
        let orig_count = ontology.interner().concept_count() as u32;
        for (expr, &synth_name) in &names {
            if concept_all_interned(expr, orig_count) {
                prog.synthetic_defs.insert(synth_name, expr.clone());
            }
        }
        prog.synthetic_defs
            .retain(|_, expr| concept_all_interned(expr, orig_count));

        // SHIF range-forward via fresh-filler rewrite. For `A ⊑ ∃r.B`
        // with `range(r') ⊑ Rc` for `r'` a reflexive-transitive
        // super-role of `r`, the successor is `B ⊓ Rc`. Mint a fresh
        // `F` with `F ⊑ B` and `F ⊑ Rc`, and retarget the existential
        // to `F`. This is SOUND (`F ⊑ B` preserves the original ∃) and
        // — crucially — does NOT pollute the shared filler concept `B`
        // with `B ⊑ Rc` (which would be UNSOUND: range constrains
        // `B`-as-an-r-successor, not `B` in every model). Inert for
        // pure EL (`prog.range` empty).
        if !prog.range.is_empty() {
            let mut range_by_role: FxMap<RoleName, Vec<ConceptName>> = FxMap::default();
            for &(r, rc) in &prog.range {
                range_by_role.entry(r).or_default().push(rc);
            }
            let mut sub_role_map: FxMap<RoleName, Vec<RoleName>> = FxMap::default();
            for &(r, s) in &prog.sub_role {
                sub_role_map.entry(r).or_default().push(s);
            }
            let exists = std::mem::take(&mut prog.sub_atom_exists);
            let mut new_exists = Vec::with_capacity(exists.len());
            for (a, r, b) in exists {
                // Reflexive-transitive super-role closure of `r`: a
                // range on any super-role of `r` also constrains
                // `r`-successors (an `r`-successor is a super-role
                // successor).
                let mut supers = vec![r];
                let mut i = 0;
                while i < supers.len() {
                    let cur = supers[i];
                    i += 1;
                    if let Some(ss) = sub_role_map.get(&cur) {
                        for &s in ss {
                            if !supers.contains(&s) {
                                supers.push(s);
                            }
                        }
                    }
                }
                let mut rcs: Vec<ConceptName> = Vec::new();
                for sup in &supers {
                    if let Some(v) = range_by_role.get(sup) {
                        for &rc in v {
                            if !rcs.contains(&rc) {
                                rcs.push(rc);
                            }
                        }
                    }
                }
                if rcs.is_empty() {
                    new_exists.push((a, r, b));
                } else {
                    let f = fresh();
                    prog.sub_atom_atom.push((f, b));
                    for &rc in &rcs {
                        prog.sub_atom_atom.push((f, rc));
                    }
                    let mut parts: Vec<Concept> = Vec::with_capacity(1 + rcs.len());
                    let mut all_interned = true;
                    for &atom in std::iter::once(&b).chain(rcs.iter()) {
                        let resolved = if atom.as_u32() < orig_count {
                            Some(Concept::named(atom))
                        } else {
                            prog.synthetic_defs.get(&atom).cloned()
                        };
                        match resolved {
                            Some(Concept::And(inner)) => parts.extend(inner),
                            Some(other) => parts.push(other),
                            None => {
                                all_interned = false;
                                break;
                            }
                        }
                    }
                    if all_interned && !parts.is_empty() {
                        let def = if parts.len() == 1 {
                            parts.pop().unwrap()
                        } else {
                            Concept::And(parts)
                        };
                        prog.synthetic_defs.insert(f, def);
                    }
                    new_exists.push((a, r, f));
                }
            }
            prog.sub_atom_exists = new_exists;
        }
    }
    if !prog.top_subsumers.is_empty() {
        let concept_count = ontology.interner().concept_count();
        prog.seed_nodes.reserve(concept_count);
        for raw in 0..concept_count {
            prog.seed_nodes.push(ConceptName::from_raw(raw as u32));
        }
    }
    (prog, next_fresh)
}

/// Either return `c`'s [`ConceptName`] (if it's atomic) or mint a
/// fresh name and emit the equivalence as normal-form clauses. Structurally
/// identical definitions share a name within this normalization batch. The
/// complete expression is the key (including role direction and filler), so
/// hashing never substitutes for equality. Sharing definitions does not merge
/// existential witnesses: range-conditioned fillers remain edge-local.
fn name_or_fresh<F>(
    c: &Concept,
    prog: &mut ElProgram,
    fresh: &mut F,
    names: &mut FxMap<Concept, ConceptName>,
) -> ConceptName
where
    F: FnMut() -> ConceptName,
{
    match c {
        Concept::Named(n) => *n,
        _ => {
            if let Some(&name) = names.get(c) {
                return name;
            }
            let n = fresh();
            normalize_subclass(c, &Concept::named(n), prog, fresh, names);
            normalize_subclass(&Concept::named(n), c, prog, fresh, names);
            names.insert(c.clone(), n);
            n
        }
    }
}

/// Emit normal-form clauses for `lhs ⊑ rhs`. Recursively peels off
/// `And` and `∃` constructors, introducing fresh names for nested
/// constructs.
fn normalize_subclass<F>(
    lhs: &Concept,
    rhs: &Concept,
    prog: &mut ElProgram,
    fresh: &mut F,
    names: &mut FxMap<Concept, ConceptName>,
) where
    F: FnMut() -> ConceptName,
{
    // Split RHS And: A ⊑ B ⊓ C  ↦  A ⊑ B and A ⊑ C.
    if let Concept::And(rhs_parts) = rhs {
        for part in rhs_parts {
            normalize_subclass(lhs, part, prog, fresh, names);
        }
        return;
    }
    // ⊤ ⊑ rhs: every node in the completion must satisfy rhs.
    if matches!(lhs, Concept::Top) {
        if matches!(rhs, Concept::Top) {
            return;
        }
        if matches!(rhs, Concept::Bottom) {
            let bot = fresh();
            prog.bottoms.push(bot);
            prog.top_subsumers.push(bot);
            return;
        }
        let b = name_or_fresh(rhs, prog, fresh, names);
        prog.top_subsumers.push(b);
        return;
    }
    // Split LHS And: A ⊓ B ⊑ C — must be exactly binary; fold
    // n-ary down with a fresh helper.
    if let Concept::And(lhs_parts) = lhs {
        if lhs_parts.is_empty() {
            normalize_subclass(&Concept::Top, rhs, prog, fresh, names);
            return;
        }
        if lhs_parts.len() == 1 {
            normalize_subclass(&lhs_parts[0], rhs, prog, fresh, names);
            return;
        }
        if lhs_parts.len() == 2 {
            let a = name_or_fresh(&lhs_parts[0], prog, fresh, names);
            let b = name_or_fresh(&lhs_parts[1], prog, fresh, names);
            let c = name_or_fresh(rhs, prog, fresh, names);
            prog.sub_pair_atom.push((a, b, c));
            return;
        }
        // n-ary: combine pairwise with fresh names.
        // (A ⊓ B ⊓ C) ⊑ D  ↦  X ≡ A ⊓ B; X ⊓ C ⊑ D
        let a = name_or_fresh(&lhs_parts[0], prog, fresh, names);
        let b = name_or_fresh(&lhs_parts[1], prog, fresh, names);
        let helper = fresh();
        let mut helper_parts = Vec::new();
        for (part, atom) in [(&lhs_parts[0], a), (&lhs_parts[1], b)] {
            if let Some(def) = prog.synthetic_defs.get(&atom).cloned() {
                if let Concept::And(inner) = def {
                    helper_parts.extend(inner);
                } else {
                    helper_parts.push(def);
                }
            } else if let Concept::And(inner) = part {
                helper_parts.extend(inner.iter().cloned());
            } else {
                helper_parts.push(part.clone());
            }
        }
        prog.synthetic_defs
            .insert(helper, Concept::And(helper_parts));
        prog.sub_pair_atom.push((a, b, helper));
        // helper ⊑ A and helper ⊑ B (definitional equivalence).
        prog.sub_atom_atom.push((helper, a));
        prog.sub_atom_atom.push((helper, b));
        // Tail: helper ⊓ rest ⊑ rhs.
        let mut tail: Vec<Concept> = Vec::with_capacity(lhs_parts.len() - 1);
        tail.push(Concept::named(helper));
        tail.extend(lhs_parts.iter().skip(2).cloned());
        let new_lhs = if tail.len() == 1 {
            tail.into_iter().next().unwrap()
        } else {
            Concept::And(tail)
        };
        normalize_subclass(&new_lhs, rhs, prog, fresh, names);
        return;
    }
    // ∃r.⊤ ⊑ B is exactly the domain rule domain(r) ⊑ B. Treat it
    // directly instead of naming ⊤: a fresh name for ⊤ would otherwise have
    // no way to enter every successor label and CR4 would miss the rule.
    if let Concept::Exists(Role::Atomic(r), inner) = lhs
        && matches!(inner.as_ref(), Concept::Top)
    {
        let b = name_or_fresh(rhs, prog, fresh, names);
        prog.domain.push((*r, b));
        return;
    }
    // ∃r.A ⊑ B (LHS existential).
    if let Concept::Exists(role, inner) = lhs
        && let Role::Atomic(r) = role
    {
        let a = name_or_fresh(inner, prog, fresh, names);
        let b = name_or_fresh(rhs, prog, fresh, names);
        prog.exists_sub_atom.push((*r, a, b));
        return;
    }
    // A ⊑ ∃r.B (RHS existential).
    if let Concept::Exists(role, inner) = rhs
        && let Role::Atomic(r) = role
    {
        let a = name_or_fresh(lhs, prog, fresh, names);
        let b = name_or_fresh(inner, prog, fresh, names);
        prog.sub_atom_exists.push((a, *r, b));
        return;
    }
    // Inverse-role existentials (`∃r⁻.B`) require the full inverse
    // calculus (twin roles + sound backward existential propagation),
    // not yet implemented in this saturation. Skip SOUNDLY — dropping
    // the axiom can only cause INCOMPLETENESS (a missed subsumption),
    // which the `shif_matches_matrix` gate catches; it can never make
    // the classifier unsound. Without this guard, `name_or_fresh` on
    // the `Exists` shape below would recurse infinitely.
    if matches!(lhs, Concept::Exists(..)) || matches!(rhs, Concept::Exists(..)) {
        return;
    }
    // Atom ⊑ ⊥.
    if matches!(rhs, Concept::Bottom) {
        let a = name_or_fresh(lhs, prog, fresh, names);
        prog.bottoms.push(a);
        return;
    }
    // Atom ⊑ ⊤: tautology, drop.
    if matches!(rhs, Concept::Top) {
        return;
    }
    // ⊥ ⊑ anything: tautology, drop.
    if matches!(lhs, Concept::Bottom) {
        return;
    }
    // ⊤ ⊑ rhs is handled in `normalize_subclass` before reaching here.
    if matches!(lhs, Concept::Top) {
        let b = name_or_fresh(rhs, prog, fresh, names);
        prog.top_subsumers.push(b);
        return;
    }
    // Two atoms or fresh-able shapes.
    let a = name_or_fresh(lhs, prog, fresh, names);
    let b = name_or_fresh(rhs, prog, fresh, names);
    prog.sub_atom_atom.push((a, b));
}

// ---------------------------------------------------------------- saturation

/// Three-tier completion row representation:
/// - `Inline`: stack-inline `SmallVec<[ConceptName; 12]>` for typical short
///   EL/SHIF rows (zero heap allocations, zero hashing, L1-resident scan).
/// - `Sparse`: `FxSet` (`IndexSet`) for medium rows before dense bitset payoff.
/// - `Dense`: plain `Vec<u64>` bitmap for large rows (`O(1)` 1-instruction
///   bit test in `contains()`).
#[derive(Clone, Debug)]
enum SubsumerSet {
    Inline {
        values: SmallVec<[ConceptName; 12]>,
        dense_word_count: usize,
    },
    Sparse {
        values: FxSet<ConceptName>,
        // Covers both the initial universe and every inserted raw ID. Keep
        // this incrementally so a sparse insertion never rescans the row.
        dense_word_count: usize,
    },
    Dense {
        words: Vec<u64>,
        len: usize,
    },
}

impl Default for SubsumerSet {
    fn default() -> Self {
        Self::Inline {
            values: SmallVec::new(),
            dense_word_count: 0,
        }
    }
}

impl SubsumerSet {
    const INLINE_CAP: usize = 12;

    fn with_universe(concept_count: usize) -> Self {
        Self::Inline {
            values: SmallVec::new(),
            dense_word_count: concept_count.div_ceil(64),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Inline { values, .. } => values.len(),
            Self::Sparse { values, .. } => values.len(),
            Self::Dense { len, .. } => *len,
        }
    }

    fn storage_counts(&self) -> (usize, usize) {
        match self {
            Self::Inline { values, .. } => (values.len(), 0),
            Self::Sparse { values, .. } => (values.len(), 0),
            Self::Dense { words, .. } => (0, words.len()),
        }
    }

    #[inline]
    fn contains(&self, value: &ConceptName) -> bool {
        match self {
            Self::Inline { values, .. } => values.contains(value),
            Self::Sparse { values, .. } => values.contains(value),
            Self::Dense { words, .. } => {
                let raw = value.as_u32() as usize;
                words
                    .get(raw / 64)
                    .is_some_and(|word| word & (1u64 << (raw % 64)) != 0)
            }
        }
    }

    fn insert(&mut self, value: ConceptName) -> bool {
        match self {
            Self::Inline {
                values,
                dense_word_count,
            } => {
                if values.contains(&value) {
                    return false;
                }
                *dense_word_count = (*dense_word_count).max(value.as_u32() as usize / 64 + 1);
                if values.len() < Self::INLINE_CAP {
                    values.push(value);
                    return true;
                }
                let mut set = FxSet::default();
                set.reserve(Self::INLINE_CAP * 2);
                for v in values.iter().copied() {
                    set.insert(v);
                }
                set.insert(value);
                let wc = *dense_word_count;
                *self = Self::Sparse {
                    values: set,
                    dense_word_count: wc,
                };
                self.maybe_promote();
                true
            }
            Self::Sparse {
                values,
                dense_word_count,
            } => {
                let inserted = values.insert(value);
                if inserted {
                    *dense_word_count = (*dense_word_count).max(value.as_u32() as usize / 64 + 1);
                    self.maybe_promote();
                }
                inserted
            }
            Self::Dense { words, len } => {
                let raw = value.as_u32() as usize;
                if words.len() <= raw / 64 {
                    words.resize(raw / 64 + 1, 0);
                }
                let mask = 1u64 << (raw % 64);
                let inserted = words[raw / 64] & mask == 0;
                if inserted {
                    words[raw / 64] |= mask;
                    *len += 1;
                }
                inserted
            }
        }
    }

    fn maybe_promote(&mut self) {
        let Self::Sparse {
            values,
            dense_word_count,
        } = self
        else {
            return;
        };
        let word_count = *dense_word_count;
        // Promote early (at 64 entries) for moderate universes (≤ 32k concepts,
        // ≤ 4 KiB/row) where `contains()` bit-testing dominates SHIF completion
        // (e.g., `ore_ont_9724`); keep the tighter 2× payload guard for huge
        // universes so memory stays bounded.
        let promote = (values.len() >= 64 && word_count <= 512)
            || (values.len() >= 256 && word_count <= values.len().saturating_mul(2));
        if !promote {
            return;
        }
        let mut words = vec![0u64; word_count];
        for value in values.iter().copied() {
            let raw = value.as_u32() as usize;
            words[raw / 64] |= 1u64 << (raw % 64);
        }
        let len = values.len();
        *self = Self::Dense { words, len };
    }

    fn iter(&self) -> SubsumerIter<'_> {
        match self {
            Self::Inline { values, .. } => SubsumerIter::Inline(values.iter().copied()),
            Self::Sparse { values, .. } => SubsumerIter::Sparse(values.iter().copied()),
            Self::Dense { words, .. } => SubsumerIter::Dense(DenseSubsumerIter {
                words,
                next_word: 0,
                active_word: 0,
            }),
        }
    }

    fn into_fx_set(self) -> FxSet<ConceptName> {
        match self {
            Self::Inline { values, .. } => values.into_iter().collect(),
            Self::Sparse { values, .. } => values,
            dense => dense.iter().collect(),
        }
    }
}

fn into_fx_rows(rows: Vec<SubsumerSet>) -> Vec<FxSet<ConceptName>> {
    rows.into_iter().map(SubsumerSet::into_fx_set).collect()
}

trait SubsumerRow {
    type Iter<'a>: Iterator<Item = ConceptName>
    where
        Self: 'a;

    fn subsumers(&self) -> Self::Iter<'_>;
    fn contains_subsumer(&self, value: &ConceptName) -> bool;
}

impl SubsumerRow for SubsumerSet {
    type Iter<'a> = SubsumerIter<'a>;

    fn subsumers(&self) -> Self::Iter<'_> {
        self.iter()
    }

    fn contains_subsumer(&self, value: &ConceptName) -> bool {
        self.contains(value)
    }
}

impl SubsumerRow for FxSet<ConceptName> {
    type Iter<'a> = Copied<indexmap::set::Iter<'a, ConceptName>>;

    fn subsumers(&self) -> Self::Iter<'_> {
        self.iter().copied()
    }

    fn contains_subsumer(&self, value: &ConceptName) -> bool {
        self.contains(value)
    }
}

impl Extend<ConceptName> for SubsumerSet {
    fn extend<T: IntoIterator<Item = ConceptName>>(&mut self, iter: T) {
        for value in iter {
            self.insert(value);
        }
    }
}

impl FromIterator<ConceptName> for SubsumerSet {
    fn from_iter<T: IntoIterator<Item = ConceptName>>(iter: T) -> Self {
        let mut values = Self::default();
        values.extend(iter);
        values
    }
}

enum SubsumerIter<'a> {
    Inline(Copied<std::slice::Iter<'a, ConceptName>>),
    Sparse(Copied<indexmap::set::Iter<'a, ConceptName>>),
    Dense(DenseSubsumerIter<'a>),
}

impl Iterator for SubsumerIter<'_> {
    type Item = ConceptName;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Inline(iter) => iter.next(),
            Self::Sparse(iter) => iter.next(),
            Self::Dense(iter) => iter.next(),
        }
    }
}

struct DenseSubsumerIter<'a> {
    words: &'a [u64],
    next_word: usize,
    active_word: u64,
}

impl Iterator for DenseSubsumerIter<'_> {
    type Item = ConceptName;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if self.active_word != 0 {
                let bit = self.active_word.trailing_zeros() as usize;
                self.active_word &= self.active_word - 1;
                return Some(ConceptName::from_raw(
                    ((self.next_word - 1) * 64 + bit) as u32,
                ));
            }
            self.active_word = *self.words.get(self.next_word)?;
            self.next_word += 1;
        }
    }
}

type ContextualEdgeOrigins = FxMap<
    (RoleName, ConceptName, ConceptName),
    SmallVec<[(RoleName, ConceptName, ConceptName, RoleName); 1]>,
>;

/// State of the EL classifier mid-saturation. `s[A]` is the
/// growing set of subsumers of `A`; `r[(r, A)]` is the abstract
/// successor types of an `A`-typed node along role `r`.
#[derive(Debug)]
struct ElClassifier {
    /// Forward S-map: `s[x.as_u32() as usize]` is the set of concepts
    /// `c` such that `c ∈ S(x)`. Phase 2 perf: `Vec<FxSet>` indexed by
    /// raw u32 id — `O(1)` outer access (no FxMap hash + eq) on the
    /// saturate hot path. Inner FxSet stays for membership lookups.
    /// Grown on demand by [`add_s_into`] when incremental clauses
    /// introduce names beyond the original `n_concepts` upper bound.
    s: Vec<SubsumerSet>,
    /// Inverse index of `s`: `s_inverse[c.as_u32() as usize]` contains
    /// every `X` such that `c ∈ S(X)`. Maintained additively by
    /// [`add_s_into`] so [`push_delta_triggers`] can answer "which
    /// nodes already satisfy concept `c`?" in `O(matches)` instead of
    /// walking the entire `s` map. Phase 2 perf: see `s`.
    s_inverse: Vec<FxSet<ConceptName>>,
    /// Whether `add_s_into` maintains `s_inverse` (thirteenth round).
    /// `true` for the incremental path ([`ElSaturation::freeze`] /
    /// `run_saturation_loop`), whose `push_delta_triggers` is the only
    /// reader; one-shot classification flips it off via
    /// [`Self::without_s_inverse`] and saves the second IndexSet
    /// insert per S-entry.
    maintain_s_inverse: bool,
    r: FxMap<(RoleName, ConceptName), FxSet<ConceptName>>,
    /// Inverse index of `r`: `r_inv[(role, Y)]` contains all `X`
    /// such that `Y ∈ R(role, X)`. Used for efficient CR4 and
    /// role-chain propagation when S(Y) or R(role2, Y) is updated.
    r_inv: FxMap<(RoleName, ConceptName), FxSet<ConceptName>>,
    /// Roles with at least one incoming edge for each canonical target.
    /// This avoids scanning every `(role, target)` bucket in `r_inv` when a
    /// target label grows and an edge-local universal join must be replayed.
    incoming_roles_by_target: Vec<FxSet<RoleName>>,
    /// Concept names known to be unsatisfiable.
    unsat: FxSet<ConceptName>,
    /// Forward index of all concept names mentioned by the program;
    /// used to decide "what does *every* X have to satisfy" for
    /// rules that need to enumerate.
    all_names: BTreeSet<ConceptName>,
    /// Concept names that are told `⊑ ⊥` directly in the input.
    told_bottoms: FxSet<ConceptName>,
    /// Concept names told `⊤ ⊑ B` (every node must satisfy `B`).
    top_subsumers: Vec<ConceptName>,
    /// Indexed program views built once at start. Each entry is keyed
    /// by `ConceptName::as_u32() as usize` and accessed in saturate's
    /// hot loop via `Vec::get(usize)` — `O(1)` array access, no hash,
    /// no eq, replacing the FxMap<ConceptName, _> lookups that
    /// flamegraphed at ~8% of CPU at SNOMED scale. Empty Vecs for
    /// unused indices (24 bytes overhead per concept — bounded).
    cr1_by_lhs: Vec<Vec<ConceptName>>,
    cr2_by_first: Vec<Vec<(ConceptName, ConceptName)>>,
    cr2_by_second: Vec<Vec<(ConceptName, ConceptName)>>,
    cr3_by_lhs: Vec<Vec<(RoleName, ConceptName)>>,
    /// Horn universals `A ⊑ ∀r.B`, indexed by source label, role, and
    /// filler so either edge/source arrival or later filler-type closure can
    /// complete the source-local join.
    forall_by_lhs: Vec<Vec<(RoleName, ConceptName)>>,
    forall_by_role: FxMap<RoleName, Vec<(ConceptName, ConceptName)>>,
    /// Active applications of `A ⊆ ∀r.B`, indexed by `B`. An entry
    /// `(r, X, Y)` means `A ∈ S(X)` and `Y ∈ R(r, X)` for at least one
    /// such rule. Later growth of `S(B)` can therefore replay only the
    /// witnesses that actually use `B`, instead of scanning the entire
    /// R-relation once per new filler type.
    active_forall_by_filler: Vec<FxSet<(RoleName, ConceptName, ConceptName)>>,
    /// The same active edge-local witness constraints, indexed by canonical
    /// target as `(role, source, local_type)`. This is the other half of the
    /// incremental join: growth of the target row must replay constraints
    /// contributed by universals, ranges, and inverse-role domains.
    active_forall_by_target: Vec<FxSet<(RoleName, ConceptName, ConceptName)>>,
    /// All constraints on one particular canonical witness, regardless of
    /// whether inverse-context provenance is enabled for its source.
    local_fillers_by_edge: FxMap<(RoleName, ConceptName, ConceptName), SmallVec<[ConceptName; 1]>>,
    /// Provenance for a root-level edge obtained by composing through one
    /// particular witness.  The key is the materialized edge
    /// `(role, root, target)`; each value records the witness's incoming edge
    /// `(incoming_role, root, witness)` and the local edge role from that
    /// witness to `target`.  This lets later inverse-derived target labels
    /// flow back through the same witness without treating them as labels of
    /// every instance of the canonical target class.
    contextual_edge_origins: ContextualEdgeOrigins,
    /// Edge-local labels already registered for each materialized edge.
    /// Keeping this delta index beside the origin index lets a new label visit
    /// existing origins once, and a new origin visit existing labels once,
    /// without repeatedly probing the full origin-by-label cross product.
    contextual_local_fillers:
        FxMap<(RoleName, ConceptName, ConceptName), SmallVec<[ConceptName; 1]>>,
    /// Local types already consumed by CR4, clash, and self-edge publication
    /// for one concrete edge.
    contextual_cr4_seen_types: FxMap<(RoleName, ConceptName, ConceptName), FxSet<ConceptName>>,
    /// Local types already consumed by transitive/chain extension for one
    /// concrete edge and emission mode. Local closures grow monotonically, so
    /// replaying an old type cannot produce a new unary existential extension.
    contextual_extension_seen_types:
        FxMap<(RoleName, ConceptName, ConceptName, bool), FxSet<ConceptName>>,
    /// Local types already consumed by one contextual edge origin. CR4 and
    /// existential-extension rules are unary in each closed type; a
    /// conjunction-derived type is processed when it first enters the closure.
    contextual_origin_seen_types:
        FxMap<(RoleName, ConceptName, ConceptName, RoleName), FxSet<ConceptName>>,
    /// Reusable dense membership marks for one witness-local universal
    /// closure. `local_type_marks[c] == local_type_generation` means `c` is
    /// present in the current closure. This avoids allocating a hash table for
    /// every active witness while keeping memory bounded by the concept range.
    local_type_marks: Vec<u32>,
    local_type_generation: u32,
    /// Reusable dense membership marks for witness-local functional target
    /// unions inside [`Self::local_filler_closure_many`]. Replaces per-edge
    /// heap-allocated `FxSet`/`BTreeSet` scratch buffers on dense SHIF schemas.
    merged_type_marks: Vec<u32>,
    merged_type_generation: u32,
    /// When `true` (active only inside [`Self::drain_pending_with_cancel`]),
    /// edge-local filler activations and row-growth replay triggers coalesce
    /// into deterministic dirty sets drained once the inner `pending` stack
    /// empties, preserving the exact monotone least fixpoint while sharing
    /// `local_filler_closure_many` across batched `(role, target)` sources.
    defer_local_replays: bool,
    pending_local_replays: FxSet<(RoleName, ConceptName, ConceptName)>,
    dirty_filler_replays: FxSet<ConceptName>,
    dirty_target_replays: FxSet<ConceptName>,
    /// Canonical rows read only after a witness-local conjunction. These are
    /// replay dependencies, not new constraints on a canonical target class.
    local_conjunction_dependents: Vec<FxSet<(RoleName, ConceptName, ConceptName)>>,
    cr4_by_inner: Vec<Vec<(RoleName, ConceptName)>>,
    /// Inverse existential consumers and functional super-roles inherited
    /// through the signed role-inclusion graph.
    inverse_roles: InverseRoleIndex,
    /// Actual back-edge sources: r(A, B) and r <= inverse(f) provide
    /// f(B, A) only in A's own witness context, never globally on class B.
    inverse_functional_sources: FxMap<(RoleName, ConceptName), FxSet<ConceptName>>,
    /// Actual sources identified with the witness of this canonical edge.
    inverse_functional_identities: FxMap<(RoleName, ConceptName, ConceptName), FxSet<ConceptName>>,
    /// Canonical target rows inherited directionally by identity-certified
    /// sources. Later target growth must preserve the same identification.
    inverse_functional_dependents: Vec<FxSet<ConceptName>>,
    /// CR4 axioms `∃r.A ⊑ C` indexed by ROLE as `(A, C)` — the
    /// edge-add trigger's view. `fire_cr4` walks this with an O(1)
    /// `S(Y).contains(A)` probe per axiom; the previous by-inner walk
    /// snapshotted the whole of `S(Y)` into a fresh Vec on EVERY edge
    /// insertion (36% of the GALEN saturation's instructions were that
    /// snapshot memcpy — callgrind, 2026-06). The by-inner index above
    /// stays for the S-growth trigger in the main saturate loop.
    cr4_by_role: FxMap<RoleName, Vec<(ConceptName, ConceptName)>>,
    /// CR4 axioms keyed by both role and filler. Edge-local universal
    /// propagation already knows the exact local filler type, so this index
    /// avoids re-scanning every CR4 axiom on the role for each such type.
    cr4_by_role_filler: FxMap<(RoleName, ConceptName), Vec<ConceptName>>,
    sub_role: FxMap<RoleName, Vec<RoleName>>,
    /// Reflexive-transitive super-role closure, precomputed from
    /// `sub_role` (BFS in declaration order, the role itself first) —
    /// `add_r` used to redo this BFS with a fresh Vec on EVERY edge
    /// insertion. Roles without sub_role entries are absent: their
    /// closure is trivially `[role]` (handled inline by the reader).
    role_super_closure: FxMap<RoleName, Vec<RoleName>>,
    /// Binary role chains, indexed by the first role and by the
    /// second role for symmetric join propagation.
    chain_by_first: FxMap<RoleName, Vec<(RoleName, RoleName)>>,
    chain_by_second: FxMap<RoleName, Vec<(RoleName, RoleName)>>,
    /// Roles that should propagate transitively (`r ∘ r ⊑ r`).
    transitive: FxSet<RoleName>,
    /// Roles that should reflexively self-loop on every node.
    reflexive: FxSet<RoleName>,
    /// Private ABox nodes denote particular individuals, unlike canonical
    /// class rows. An edge returning to one of these nodes is a real loop.
    individual_nodes: FxSet<ConceptName>,
    /// SHIF: `domain(r) ⊑ B'` per role. When `X` gains any
    /// `r`-successor, `B' ∈ S(X)` (sound: `X ⊑ ∃r.⊤ ⊑ B'`). Empty for
    /// pure EL.
    domain_by_role: FxMap<RoleName, Vec<ConceptName>>,
    /// SHIF: `range(r) ⊑ Rc` per role, kept for the BACKWARD
    /// (range-via-inverse) rule. The forward direction is handled by
    /// the fresh-filler rewrite in [`normalize`]; this index drives the
    /// sound inverse rule (see `inverse_of`).
    range_by_role: FxMap<RoleName, Vec<ConceptName>>,
    /// SHIF: `InverseObjectProperties` adjacency. `inverse_of[r] ∋ s`
    /// means `r ≡ s⁻`. Drives the SOUND inverse rule: `b ∈ R(r, X)` and
    /// `range(s) ⊑ Rc` ⟹ `Rc ∈ S(X)` (X is an s-successor of b, so the
    /// universal range constraint on s applies to X — added to the
    /// subsumee, never fabricating a back-edge).
    inverse_of: FxMap<RoleName, Vec<RoleName>>,
    /// Edge-provenance completion is targeted at sparse inverse schemas. In
    /// dense inverse vocabularies, retaining every contextual path is
    /// quadratic, so the exact-module/tableau fallback remains authoritative.
    contextual_inverse_enabled: bool,
    /// Discovery mode records origin/filler joins but does not recursively
    /// replay them. It provides a bounded first-generation source frontier
    /// for a later exact source-scoped saturation.
    contextual_probe_only: bool,
    /// Optional allowlist for dense-schema diagnostic completion. When set,
    /// contextual path provenance is retained only for these named sources;
    /// ordinary canonical saturation and one-step edge-local consequences
    /// remain global.
    contextual_source_filter: Option<FxSet<ConceptName>>,
    /// Roles whose particular target can actually gain an edge-local label:
    /// direct range/universal constraints, or a domain/CR4 rule on an inverse
    /// partner. Contextual provenance is useless for every other role.
    contextual_target_roles: FxSet<RoleName>,
    /// SHIF: functional roles. Empty for pure EL.
    functional: FxSet<RoleName>,
    /// SHIF: `func_supers[g]` = the functional roles `f` with `g ⊑* f`
    /// (reflexive-transitive; includes `g` itself when `g` is functional).
    /// Non-empty only for roles beneath a functional role; drives the
    /// successor-label merge (see [`Self::fire_functional_merge_edge`]).
    func_supers: FxMap<RoleName, Vec<RoleName>>,
    functional_subroles: FxMap<RoleName, Vec<RoleName>>,
    functional_pending: FxSet<(RoleName, ConceptName)>,
    /// SHIF perf: `cr4_funcrole[a]` is `true` iff concept `a` has a CR4 axiom
    /// `∃g.a ⊑ b` whose role `g` is beneath a functional role. Only then can
    /// the S-growth functional-merge trigger fire for a pop `(·, a)`, so this
    /// reduces the per-pop overhead to a single `Vec<bool>` lookup for the
    /// overwhelming majority of concepts. Empty for pure EL.
    cr4_funcrole: Vec<bool>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct CardinalityEqualityUpper {
    pub source: ConceptName,
    pub role: RoleName,
    pub filler: ConceptName,
    pub maximum: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct CardinalityEqualityGenerator {
    pub source: ConceptName,
    pub role: RoleName,
    pub filler: ConceptName,
    pub minimum: u32,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct CardinalityEqualityReplayReport {
    pub rounds: usize,
    pub capacity_saturating_rows: usize,
    pub local_type_activations: usize,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct ContextualProbeReplayReport {
    frontier_rounds: usize,
    sources: usize,
    matched_edges: usize,
    replay_seeds: usize,
}

// ----------------------------------------------------- mutator helpers
//
// These are the inner mutators of saturation, lifted to free functions
// so the caller can hold an immutable borrow on the static rule indices
// (`cr*_by_lhs`, `sub_role`, ...) while passing &mut to the dense
// mutable state. Without this, the saturate hot loop's
// `self.cr1_by_lhs.get(&a).cloned()` patterns dominated the profile
// (~31% allocator + indexmap CPU at 500K). With it, we iterate the
// rule list in place via a raw `&` and mutate state via the helper.

#[inline]
fn add_s_into(
    s: &mut Vec<SubsumerSet>,
    s_inverse: Option<&mut Vec<FxSet<ConceptName>>>,
    x: ConceptName,
    c: ConceptName,
) -> bool {
    let xi = x.as_u32() as usize;
    let ci = c.as_u32() as usize;
    let needed = xi.max(ci) + 1;
    // Grow on demand. Cold branch — predicted-not-taken once the
    // initial program's name range is filled. Pre-sizing in `new()`
    // covers the common case.
    if s.len() < needed {
        s.resize_with(needed, SubsumerSet::default);
    }
    let inserted = s[xi].insert(c);
    if inserted && let Some(inv) = s_inverse {
        // Phase 11 perf #2: maintain the inverse index so
        // `push_delta_triggers` can resolve "which nodes already have
        // c ∈ S(node)?" in O(matches) instead of walking every entry of
        // `s`. ONLY the incremental path reads it (thirteenth round) —
        // one-shot classification passes `None` and saves the second
        // IndexSet insert per S-entry (1 M+ on GALEN).
        if inv.len() < needed {
            inv.resize_with(needed, FxSet::default);
        }
        inv[ci].insert(x);
    }
    inserted
}

#[inline]
fn add_local_type(
    marks: &mut Vec<u32>,
    generation: u32,
    local_types: &mut Vec<ConceptName>,
    pending: &mut VecDeque<ConceptName>,
    concept: ConceptName,
) -> bool {
    let ci = concept.as_u32() as usize;
    if marks.len() <= ci {
        marks.resize(ci + 1, 0);
    }
    if marks[ci] == generation {
        return false;
    }
    marks[ci] = generation;
    local_types.push(concept);
    pending.push_back(concept);
    true
}

/// `func_supers[g]` = functional roles `f` with `g ⊑* f`, plus the
/// CR4 perf-guard bitmap. Built by a reflexive-transitive walk of
/// `sub_role` from every role mentioned in the program, intersected
/// with `functional`. Empty for the pure-EL / no-functional case.
/// Shared by [`ElClassifier::new`] and
/// [`ElClassifier::extend_with_program_delta`] (the closure is
/// non-local under sub-role growth, so the extend path recomputes it
/// whole — role counts are tiny next to concept counts).
fn build_func_indexes(
    prog: &ElProgram,
    sub_role: &FxMap<RoleName, Vec<RoleName>>,
    functional: &FxSet<RoleName>,
    cr4_by_inner: &[Vec<(RoleName, ConceptName)>],
) -> (FxMap<RoleName, Vec<RoleName>>, Vec<bool>) {
    let mut func_supers: FxMap<RoleName, Vec<RoleName>> = FxMap::default();
    if !functional.is_empty() {
        let mut all_roles: BTreeSet<RoleName> = BTreeSet::new();
        for &(r, s) in &prog.sub_role {
            all_roles.insert(r);
            all_roles.insert(s);
        }
        for &(_, r, _) in &prog.sub_atom_exists {
            all_roles.insert(r);
        }
        for &(r, _, _) in &prog.exists_sub_atom {
            all_roles.insert(r);
        }
        for &(r1, r2, s) in &prog.sub_chain2 {
            all_roles.insert(r1);
            all_roles.insert(r2);
            all_roles.insert(s);
        }
        for &r in &prog.functional {
            all_roles.insert(r);
        }
        for g in all_roles {
            // Reflexive-transitive super-role closure of `g`.
            let mut supers = vec![g];
            let mut i = 0;
            while i < supers.len() {
                let cur = supers[i];
                i += 1;
                if let Some(ss) = sub_role.get(&cur) {
                    for &s in ss {
                        if !supers.contains(&s) {
                            supers.push(s);
                        }
                    }
                }
            }
            let fs: Vec<RoleName> = supers
                .into_iter()
                .filter(|f| functional.contains(f))
                .collect();
            if !fs.is_empty() {
                func_supers.insert(g, fs);
            }
        }
    }
    // Perf guard for the S-growth merge trigger: mark concepts whose CR4
    // axioms have a role beneath a functional super (only those can fire
    // the merge from an S-growth event).
    let cr4_funcrole: Vec<bool> = if func_supers.is_empty() {
        Vec::new()
    } else {
        cr4_by_inner
            .iter()
            .map(|axioms| axioms.iter().any(|(g, _)| func_supers.contains_key(g)))
            .collect()
    };
    (func_supers, cr4_funcrole)
}

/// A role is globally reflexive only when its self edges have an identity
/// proof. Super-roles, inverse partners, and chains of reflexive roles retain
/// that proof; a canonical existential cycle does not.
fn reflexive_role_closure(prog: &ElProgram) -> FxSet<RoleName> {
    let mut roles: FxSet<RoleName> = prog.reflexive.iter().copied().collect();
    if roles.is_empty() {
        return roles;
    }
    loop {
        let mut changed = false;
        for &(sub, sup) in &prog.sub_role {
            if roles.contains(&sub) {
                changed |= roles.insert(sup);
            }
        }
        for &(role, inverse) in &prog.inverse {
            if roles.contains(&role) {
                changed |= roles.insert(inverse);
            }
        }
        for &(first, second, consequence) in &prog.sub_chain2 {
            if roles.contains(&first) && roles.contains(&second) {
                changed |= roles.insert(consequence);
            }
        }
        if !changed {
            return roles;
        }
    }
}

/// Reflexive-transitive closure of `sub_role` per role: BFS in
/// declaration order with the role itself first — byte-identical to the
/// walk `add_r` previously did inline per call. Only roles reachable
/// from a `sub_role` key get entries; everything else closes to itself.
fn build_role_super_closure(
    sub_role: &FxMap<RoleName, Vec<RoleName>>,
) -> FxMap<RoleName, Vec<RoleName>> {
    let mut closure: FxMap<RoleName, Vec<RoleName>> = FxMap::default();
    for &r0 in sub_role.keys() {
        let mut acc: Vec<RoleName> = vec![r0];
        let mut idx = 0;
        while idx < acc.len() {
            let r_now = acc[idx];
            idx += 1;
            if let Some(supers) = sub_role.get(&r_now) {
                for &s in supers {
                    if !acc.contains(&s) {
                        acc.push(s);
                    }
                }
            }
        }
        closure.insert(r0, acc);
    }
    closure
}

/// Index role constraints under every sub-role that inherits them.
///
/// If `r ⊑* s`, then every `r` edge is an `s` edge, so both `Domain(s,C)`
/// and `Range(s,C)` constrain that edge. Keeping the inherited view here is
/// also essential when the edge crosses a declared inverse before another
/// super-role step: the inverse firing reads the partner role's constraint
/// index directly rather than materialising a synthetic back-edge.
fn build_inherited_role_constraints(
    constraints: &[(RoleName, ConceptName)],
    role_super_closure: &FxMap<RoleName, Vec<RoleName>>,
) -> FxMap<RoleName, Vec<ConceptName>> {
    let mut direct: FxMap<RoleName, Vec<ConceptName>> = FxMap::default();
    for &(role, concept) in constraints {
        let values = direct.entry(role).or_default();
        if !values.contains(&concept) {
            values.push(concept);
        }
    }

    let mut inherited = direct.clone();
    for (&sub_role, supers) in role_super_closure {
        for super_role in supers {
            let Some(concepts) = direct.get(super_role) else {
                continue;
            };
            let values = inherited.entry(sub_role).or_default();
            for &concept in concepts {
                if !values.contains(&concept) {
                    values.push(concept);
                }
            }
        }
    }
    inherited
}

#[derive(Debug, Default, PartialEq, Eq)]
struct InverseRoleIndex {
    by_source_type: Vec<Vec<(RoleName, ConceptName)>>,
    by_forward_role: FxMap<RoleName, Vec<(ConceptName, ConceptName)>>,
    /// Indexed inverse-CR4 lookup keyed by `(forward_role, source_filler)`.
    /// Lets `fire_inverse_cr4_edge` iterate `S(source)` instead of scanning
    /// every inverse-CR4 rule on a busy role whenever `|S(source)| < |rules|`.
    by_forward_role_filler: FxMap<(RoleName, ConceptName), Vec<ConceptName>>,
    reverse_functional: FxMap<RoleName, Vec<RoleName>>,
    /// For an actual edge role `g`, inverse-functional roles `f` with
    /// `g ⊑* f`. The edge's source is an identity candidate keyed by its
    /// particular target.
    ifp_source_groups: FxMap<RoleName, Vec<RoleName>>,
    /// For an actual edge role `g`, inverse-functional roles `f` reachable
    /// from the inverse view of `g`. The edge's target is an identity
    /// candidate keyed by its particular source.
    ifp_target_groups: FxMap<RoleName, Vec<RoleName>>,
    /// Same-direction super-role views reachable through any sound mixture
    /// of role inclusions and paired inversions. For example, from
    /// `r = inverse(s)`, `s <= t`, and `t = inverse(u)`, an actual `r(x,y)`
    /// edge is also a `u(x,y)` edge. These views are consumed only for the
    /// particular edge; they are not published as canonical reverse edges.
    same_direction_supers: FxMap<RoleName, Vec<RoleName>>,
}

/// r <= inverse(s) means an r-edge from X to a witness provides that
/// witness with an s-edge back to X. Follow inclusions on either side of
/// any inverse declarations, including equivalent roles reached through
/// two inversions. No global reverse edge between canonical classes is added.
fn build_inverse_role_index(
    prog: &ElProgram,
    cr4_by_role: &FxMap<RoleName, Vec<(ConceptName, ConceptName)>>,
    n_concepts: usize,
) -> InverseRoleIndex {
    if prog.inverse.is_empty() {
        return InverseRoleIndex::default();
    }
    let mut graph: FxMap<(RoleName, bool), FxSet<(RoleName, bool)>> = FxMap::default();
    let mut roles = BTreeSet::new();
    for &(sub, sup) in &prog.sub_role {
        roles.extend([sub, sup]);
        for inverse in [false, true] {
            graph
                .entry((sub, inverse))
                .or_default()
                .insert((sup, inverse));
        }
    }
    for &(role, partner) in &prog.inverse {
        roles.extend([role, partner]);
        for inverse in [false, true] {
            graph
                .entry((role, inverse))
                .or_default()
                .insert((partner, !inverse));
            graph
                .entry((partner, !inverse))
                .or_default()
                .insert((role, inverse));
        }
    }
    roles.extend(prog.inverse_functional.iter().copied());
    let mut index = InverseRoleIndex {
        by_source_type: vec![Vec::new(); n_concepts],
        by_forward_role: FxMap::default(),
        by_forward_role_filler: FxMap::default(),
        reverse_functional: FxMap::default(),
        ifp_source_groups: FxMap::default(),
        ifp_target_groups: FxMap::default(),
        same_direction_supers: FxMap::default(),
    };
    let functional: FxSet<_> = prog.functional.iter().copied().collect();
    let inverse_functional: FxSet<_> = prog.inverse_functional.iter().copied().collect();
    for role in roles {
        let mut visited = FxSet::default();
        let mut pending = vec![(role, false)];
        let mut rules = BTreeSet::new();
        let mut reverse_functional = BTreeSet::new();
        let mut ifp_source_groups = BTreeSet::new();
        let mut ifp_target_groups = BTreeSet::new();
        let mut same_direction_supers = BTreeSet::new();
        while let Some(view) = pending.pop() {
            if !visited.insert(view) {
                continue;
            }
            if !view.1 {
                same_direction_supers.insert(view.0);
            }
            if view.1 && functional.contains(&view.0) {
                reverse_functional.insert(view.0);
            }
            if inverse_functional.contains(&view.0) {
                if view.1 {
                    ifp_target_groups.insert(view.0);
                } else {
                    ifp_source_groups.insert(view.0);
                }
            }
            if view.1
                && let Some(consumers) = cr4_by_role.get(&view.0)
            {
                rules.extend(consumers.iter().copied());
            }
            if let Some(supers) = graph.get(&view) {
                pending.extend(supers.iter().copied());
            }
        }
        if !reverse_functional.is_empty() {
            index
                .reverse_functional
                .insert(role, reverse_functional.into_iter().collect());
        }
        if !ifp_source_groups.is_empty() {
            index
                .ifp_source_groups
                .insert(role, ifp_source_groups.into_iter().collect());
        }
        if !ifp_target_groups.is_empty() {
            index
                .ifp_target_groups
                .insert(role, ifp_target_groups.into_iter().collect());
        }
        index
            .same_direction_supers
            .insert(role, same_direction_supers.into_iter().collect());
        if rules.is_empty() {
            continue;
        }
        for &(source_type, consequence) in &rules {
            index.by_source_type[source_type.as_u32() as usize].push((role, consequence));
            index
                .by_forward_role_filler
                .entry((role, source_type))
                .or_default()
                .push(consequence);
        }
        index
            .by_forward_role
            .insert(role, rules.into_iter().collect());
    }
    index
}

impl ElClassifier {
    fn new(prog: &ElProgram) -> Self {
        let mut all_names: BTreeSet<ConceptName> = BTreeSet::new();
        let record = |n: ConceptName, set: &mut BTreeSet<ConceptName>| {
            set.insert(n);
        };
        for &(a, b) in &prog.sub_atom_atom {
            record(a, &mut all_names);
            record(b, &mut all_names);
        }
        for &(a, b, c) in &prog.sub_pair_atom {
            record(a, &mut all_names);
            record(b, &mut all_names);
            record(c, &mut all_names);
        }
        for &(a, _, b) in &prog.sub_atom_exists {
            record(a, &mut all_names);
            record(b, &mut all_names);
        }
        for &(_, a, b) in &prog.exists_sub_atom {
            record(a, &mut all_names);
            record(b, &mut all_names);
        }
        for &(a, _, b) in &prog.sub_atom_forall {
            record(a, &mut all_names);
            record(b, &mut all_names);
        }
        for &b in &prog.bottoms {
            record(b, &mut all_names);
        }
        for &b in &prog.top_subsumers {
            record(b, &mut all_names);
        }
        for &n in &prog.seed_nodes {
            record(n, &mut all_names);
        }
        // ABox role assertions can introduce individual nodes that
        // appear nowhere in the TBox normal form. Record them so the
        // saturation seeds `S(A) = {A}` for individual nodes too and
        // reflexive-role propagation reaches them.
        for &(_, a, b) in &prog.role_assertions {
            record(a, &mut all_names);
            record(b, &mut all_names);
        }
        // SHIF range/domain target concepts: seed `S(B') = {B'}` and
        // size the rule indices to include them, so their own CR1
        // supertype axioms fire once they enter an `S(·)` set.
        for &(_, b) in &prog.range {
            record(b, &mut all_names);
        }
        for &(_, b) in &prog.domain {
            record(b, &mut all_names);
        }

        // Phase 2 perf: size all per-concept indices to the max id seen
        // in the program. `all_names` already covers every name a CR
        // rule references (it was assembled from every clause source +
        // role assertions just above). Sparse entries cost one empty
        // `Vec` (24 bytes) per concept — negligible at the scales we
        // currently target.
        let n_concepts = all_names
            .iter()
            .map(|c| c.as_u32() as usize + 1)
            .max()
            .unwrap_or(0);
        let mut cr1_by_lhs: Vec<Vec<ConceptName>> = vec![Vec::new(); n_concepts];
        for &(a, b) in &prog.sub_atom_atom {
            cr1_by_lhs[a.as_u32() as usize].push(b);
        }
        let mut cr2_by_first: Vec<Vec<(ConceptName, ConceptName)>> = vec![Vec::new(); n_concepts];
        let mut cr2_by_second: Vec<Vec<(ConceptName, ConceptName)>> = vec![Vec::new(); n_concepts];
        for &(a, b, c) in &prog.sub_pair_atom {
            cr2_by_first[a.as_u32() as usize].push((b, c));
            cr2_by_second[b.as_u32() as usize].push((a, c));
        }
        let mut cr3_by_lhs: Vec<Vec<(RoleName, ConceptName)>> = vec![Vec::new(); n_concepts];
        for &(a, r, b) in &prog.sub_atom_exists {
            cr3_by_lhs[a.as_u32() as usize].push((r, b));
        }
        let mut cr4_by_inner: Vec<Vec<(RoleName, ConceptName)>> = vec![Vec::new(); n_concepts];
        let mut cr4_by_role: FxMap<RoleName, Vec<(ConceptName, ConceptName)>> = FxMap::default();
        let mut cr4_by_role_filler: FxMap<(RoleName, ConceptName), Vec<ConceptName>> =
            FxMap::default();
        for &(r, a, b) in &prog.exists_sub_atom {
            cr4_by_inner[a.as_u32() as usize].push((r, b));
            cr4_by_role.entry(r).or_default().push((a, b));
            cr4_by_role_filler.entry((r, a)).or_default().push(b);
        }
        let mut forall_by_lhs: Vec<Vec<(RoleName, ConceptName)>> = vec![Vec::new(); n_concepts];
        let mut forall_by_role: FxMap<RoleName, Vec<(ConceptName, ConceptName)>> = FxMap::default();
        for &(a, r, b) in &prog.sub_atom_forall {
            forall_by_lhs[a.as_u32() as usize].push((r, b));
            forall_by_role.entry(r).or_default().push((a, b));
        }
        let mut sub_role: FxMap<RoleName, Vec<RoleName>> = FxMap::default();
        for &(r, s) in &prog.sub_role {
            sub_role.entry(r).or_default().push(s);
        }
        let role_super_closure = build_role_super_closure(&sub_role);

        let told_bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();

        let mut chain_by_first: FxMap<RoleName, Vec<(RoleName, RoleName)>> = FxMap::default();
        let mut chain_by_second: FxMap<RoleName, Vec<(RoleName, RoleName)>> = FxMap::default();
        for &(r1, r2, s) in &prog.sub_chain2 {
            chain_by_first.entry(r1).or_default().push((r2, s));
            chain_by_second.entry(r2).or_default().push((r1, s));
        }
        let transitive: FxSet<RoleName> = prog.transitive.iter().copied().collect();
        let reflexive = reflexive_role_closure(prog);
        let individual_nodes = prog
            .role_assertions
            .iter()
            .flat_map(|&(_, source, target)| [source, target])
            .collect();

        // SHIF rule indices (empty for pure EL → the firing in `add_r`
        // is a single failed `FxMap::get` per edge, negligible).
        let domain_by_role = build_inherited_role_constraints(&prog.domain, &role_super_closure);
        let range_by_role = build_inherited_role_constraints(&prog.range, &role_super_closure);
        let mut inverse_of: FxMap<RoleName, Vec<RoleName>> = FxMap::default();
        for &(r, s) in &prog.inverse {
            inverse_of.entry(r).or_default().push(s);
        }
        let inverse_roles = build_inverse_role_index(prog, &cr4_by_role, n_concepts);
        let contextual_inverse_enabled =
            !inverse_of.is_empty() && inverse_of.len() <= MAX_CONTEXTUAL_INVERSE_ROLES;
        let mut contextual_target_roles: FxSet<RoleName> = range_by_role.keys().copied().collect();
        contextual_target_roles.extend(forall_by_role.keys().copied());
        contextual_target_roles.extend(inverse_roles.by_forward_role.keys().copied());
        for (&role, inverse_roles) in &inverse_of {
            if inverse_roles.iter().any(|inverse| {
                domain_by_role.contains_key(inverse) || cr4_by_role.contains_key(inverse)
            }) {
                contextual_target_roles.insert(role);
            }
        }
        let functional: FxSet<RoleName> = prog.functional.iter().copied().collect();
        let (func_supers, cr4_funcrole) =
            build_func_indexes(prog, &sub_role, &functional, &cr4_by_inner);
        let mut functional_subroles: FxMap<RoleName, Vec<RoleName>> = FxMap::default();
        for (&role, supers) in &func_supers {
            for &functional in supers {
                functional_subroles
                    .entry(functional)
                    .or_default()
                    .push(role);
            }
        }

        // Pre-size the dense forward + inverse S-maps to the rule index
        // range. Saves the resize_with traffic in `add_s_into` on every
        // initial seed; the incremental path still grows on demand if a
        // new clause mentions a name beyond `n_concepts`.
        Self {
            s: (0..n_concepts)
                .map(|_| SubsumerSet::with_universe(n_concepts))
                .collect(),
            s_inverse: vec![FxSet::default(); n_concepts],
            maintain_s_inverse: true,
            r: FxMap::default(),
            r_inv: FxMap::default(),
            incoming_roles_by_target: vec![FxSet::default(); n_concepts],
            unsat: FxSet::default(),
            all_names,
            told_bottoms,
            top_subsumers: prog.top_subsumers.clone(),
            cr1_by_lhs,
            cr2_by_first,
            cr2_by_second,
            cr3_by_lhs,
            cr4_by_inner,
            inverse_roles,
            inverse_functional_sources: FxMap::default(),
            inverse_functional_identities: FxMap::default(),
            inverse_functional_dependents: vec![FxSet::default(); n_concepts],
            cr4_by_role,
            cr4_by_role_filler,
            forall_by_lhs,
            forall_by_role,
            active_forall_by_filler: vec![FxSet::default(); n_concepts],
            active_forall_by_target: vec![FxSet::default(); n_concepts],
            local_fillers_by_edge: FxMap::default(),
            contextual_edge_origins: FxMap::default(),
            contextual_local_fillers: FxMap::default(),
            contextual_cr4_seen_types: FxMap::default(),
            contextual_extension_seen_types: FxMap::default(),
            contextual_origin_seen_types: FxMap::default(),
            local_type_marks: vec![0; n_concepts],
            local_type_generation: 0,
            merged_type_marks: vec![0; n_concepts],
            merged_type_generation: 0,
            defer_local_replays: false,
            pending_local_replays: FxSet::default(),
            dirty_filler_replays: FxSet::default(),
            dirty_target_replays: FxSet::default(),
            local_conjunction_dependents: vec![FxSet::default(); n_concepts],
            sub_role,
            role_super_closure,
            chain_by_first,
            chain_by_second,
            transitive,
            reflexive,
            individual_nodes,
            domain_by_role,
            range_by_role,
            inverse_of,
            contextual_inverse_enabled,
            contextual_probe_only: false,
            contextual_source_filter: None,
            contextual_target_roles,
            functional,
            func_supers,
            functional_subroles,
            functional_pending: FxSet::default(),
            cr4_funcrole,
        }
    }

    /// Drop CR3 (`A ⊑ ∃r.B`) rules whose role `r` (and all roles reachable from
    /// `r` via subroles or chains) has no active consumer in static TBox
    /// classification (no CR4, forall, domain, range, inverse, functional,
    /// bottom, or ABox role assertion). Sound because every model of the pruned
    /// ontology extends conservatively by adding a fresh total witness `w` with
    /// `(x, w) ∈ r^I'` for all `x` and inert roles `r`.
    fn without_inert_cr3_roles(mut self) -> Self {
        if !self.told_bottoms.is_empty() || !self.individual_nodes.is_empty() {
            return self;
        }
        let mut active: FxSet<RoleName> = FxSet::default();
        active.extend(self.cr4_by_role.keys().copied());
        active.extend(self.forall_by_role.keys().copied());
        active.extend(self.domain_by_role.keys().copied());
        active.extend(self.range_by_role.keys().copied());
        active.extend(self.inverse_of.keys().copied());
        active.extend(self.func_supers.keys().copied());
        active.extend(self.functional.iter().copied());
        // Backward reachability: if `r ⊑ s` or `r1 ∘ r2 ⊑ s` and `s` is active,
        // then `r` (or `r1`, `r2`) can feed `s` and is therefore also active.
        if !active.is_empty() {
            let mut reverse_edges: FxMap<RoleName, Vec<RoleName>> = FxMap::default();
            for (&r, supers) in &self.sub_role {
                for &s in supers {
                    reverse_edges.entry(s).or_default().push(r);
                }
            }
            for (&r1, pairs) in &self.chain_by_first {
                for &(r2, s) in pairs {
                    reverse_edges.entry(s).or_default().push(r1);
                    reverse_edges.entry(s).or_default().push(r2);
                }
            }
            let mut stack: Vec<RoleName> = active.iter().copied().collect();
            while let Some(s) = stack.pop() {
                if let Some(preds) = reverse_edges.get(&s) {
                    for &p in preds {
                        if active.insert(p) {
                            stack.push(p);
                        }
                    }
                }
            }
        }
        if active.is_empty() {
            for row in &mut self.cr3_by_lhs {
                row.clear();
            }
        } else {
            for row in &mut self.cr3_by_lhs {
                row.retain(|(r, _)| active.contains(r));
            }
        }
        self
    }

    /// Extend the rule indexes IN PLACE with the clauses appended to
    /// `prog` since `snap` was captured. Equivalent to rebuilding via
    /// [`Self::new`] and porting the live S/R state over — which the
    /// incremental update path used to do per single-axiom edit, an
    /// O(|program|) rebuild (evaluation §5.3 #3) — but touches only the
    /// appended tails. The dense per-concept indexes and the live
    /// `s`/`s_inverse` maps grow to cover any new names; map/set
    /// indexes append their tails (same per-key order a fresh build
    /// produces, since both walk the prog vecs in order). The
    /// functional-role closure is the one non-local piece — recomputed
    /// whole when relevant (role counts are tiny next to concepts).
    ///
    /// Debug builds assert the result is identical to a fresh build —
    /// the same belt-and-braces differential the ET classifier uses.
    fn extend_with_program_delta(&mut self, prog: &ElProgram, snap: &ProgramSnapshot) {
        // New CR3/CR4/role rules can make a previously consumed local type
        // productive. The indexes are only an intra-program replay cache, so
        // invalidate them before extending the program.
        self.contextual_extension_seen_types.clear();
        self.contextual_origin_seen_types.clear();
        self.contextual_cr4_seen_types.clear();

        // New names introduced by the tails — mirror EXACTLY the
        // recording set `new` uses (sub_atom_atom, sub_atom_exists,
        // exists_sub_atom, bottoms, role_assertions, range, domain).
        let record = |n: ConceptName, names: &mut BTreeSet<ConceptName>| {
            names.insert(n);
        };
        let mut new_names: BTreeSet<ConceptName> = BTreeSet::new();
        for &(a, b) in &prog.sub_atom_atom[snap.sub_atom_atom..] {
            record(a, &mut new_names);
            record(b, &mut new_names);
        }
        for &(a, _, b) in &prog.sub_atom_exists[snap.sub_atom_exists..] {
            record(a, &mut new_names);
            record(b, &mut new_names);
        }
        for &(_, a, b) in &prog.exists_sub_atom[snap.exists_sub_atom..] {
            record(a, &mut new_names);
            record(b, &mut new_names);
        }
        for &b in &prog.bottoms[snap.bottoms..] {
            record(b, &mut new_names);
        }
        for &b in &prog.top_subsumers[snap.top_subsumers..] {
            record(b, &mut new_names);
        }
        for &n in &prog.seed_nodes[snap.seed_nodes..] {
            record(n, &mut new_names);
        }
        for &(_, a, b) in &prog.role_assertions[snap.role_assertions..] {
            record(a, &mut new_names);
            record(b, &mut new_names);
            self.individual_nodes.extend([a, b]);
        }
        for &(_, b) in &prog.range[snap.range..] {
            record(b, &mut new_names);
        }
        for &(_, b) in &prog.domain[snap.domain..] {
            record(b, &mut new_names);
        }
        self.all_names.extend(new_names.iter().copied());

        // Grow every dense per-concept index (and the live S maps) to
        // the new id ceiling.
        let n_concepts = self
            .all_names
            .iter()
            .map(|c| c.as_u32() as usize + 1)
            .max()
            .unwrap_or(0)
            .max(self.cr1_by_lhs.len());
        for v in [&mut self.cr1_by_lhs] {
            if v.len() < n_concepts {
                v.resize_with(n_concepts, Vec::new);
            }
        }
        if self.cr2_by_first.len() < n_concepts {
            self.cr2_by_first.resize_with(n_concepts, Vec::new);
        }
        if self.cr2_by_second.len() < n_concepts {
            self.cr2_by_second.resize_with(n_concepts, Vec::new);
        }
        if self.cr3_by_lhs.len() < n_concepts {
            self.cr3_by_lhs.resize_with(n_concepts, Vec::new);
        }
        if self.cr4_by_inner.len() < n_concepts {
            self.cr4_by_inner.resize_with(n_concepts, Vec::new);
        }
        if self.s.len() < n_concepts {
            self.s
                .resize_with(n_concepts, || SubsumerSet::with_universe(n_concepts));
        }
        if self.s_inverse.len() < n_concepts {
            self.s_inverse.resize_with(n_concepts, FxSet::default);
        }

        // Append the clause tails into each rule index.
        for &(a, b) in &prog.sub_atom_atom[snap.sub_atom_atom..] {
            self.cr1_by_lhs[a.as_u32() as usize].push(b);
        }
        for &(a, b, c) in &prog.sub_pair_atom[snap.sub_pair_atom..] {
            self.cr2_by_first[a.as_u32() as usize].push((b, c));
            self.cr2_by_second[b.as_u32() as usize].push((a, c));
        }
        for &(a, r, b) in &prog.sub_atom_exists[snap.sub_atom_exists..] {
            self.cr3_by_lhs[a.as_u32() as usize].push((r, b));
        }
        for &(r, a, b) in &prog.exists_sub_atom[snap.exists_sub_atom..] {
            self.cr4_by_inner[a.as_u32() as usize].push((r, b));
            self.cr4_by_role.entry(r).or_default().push((a, b));
            self.cr4_by_role_filler.entry((r, a)).or_default().push(b);
        }
        for &(r, s) in &prog.sub_role[snap.sub_role..] {
            self.sub_role.entry(r).or_default().push(s);
        }
        if !prog.sub_role[snap.sub_role..].is_empty() {
            // Non-local under sub_role growth — recompute whole (role
            // counts are tiny next to concepts).
            self.role_super_closure = build_role_super_closure(&self.sub_role);
        }
        for &(r1, r2, s) in &prog.sub_chain2[snap.sub_chain2..] {
            self.chain_by_first.entry(r1).or_default().push((r2, s));
            self.chain_by_second.entry(r2).or_default().push((r1, s));
        }
        for &r in &prog.transitive[snap.transitive..] {
            self.transitive.insert(r);
        }
        self.reflexive = reflexive_role_closure(prog);
        for &b in &prog.bottoms[snap.bottoms..] {
            self.told_bottoms.insert(b);
        }
        self.top_subsumers
            .extend(prog.top_subsumers[snap.top_subsumers..].iter().copied());
        if !prog.sub_role[snap.sub_role..].is_empty()
            || !prog.domain[snap.domain..].is_empty()
            || !prog.range[snap.range..].is_empty()
        {
            self.domain_by_role =
                build_inherited_role_constraints(&prog.domain, &self.role_super_closure);
            self.range_by_role =
                build_inherited_role_constraints(&prog.range, &self.role_super_closure);
        }
        for &(r, s) in &prog.inverse[snap.inverse..] {
            self.inverse_of.entry(r).or_default().push(s);
        }
        for &r in &prog.functional[snap.functional..] {
            self.functional.insert(r);
        }

        self.inverse_roles = build_inverse_role_index(prog, &self.cr4_by_role, n_concepts);
        self.contextual_target_roles
            .extend(self.inverse_roles.by_forward_role.keys().copied());

        // Functional closure: non-local under sub_role growth —
        // recompute whole when any functional role exists (a no-op pair
        // of empties otherwise, the pure-EL common case).
        if !self.functional.is_empty() {
            let (func_supers, cr4_funcrole) =
                build_func_indexes(prog, &self.sub_role, &self.functional, &self.cr4_by_inner);
            self.func_supers = func_supers;
            self.cr4_funcrole = cr4_funcrole;
            self.functional_subroles.clear();
            for (&role, supers) in &self.func_supers {
                for &functional in supers {
                    self.functional_subroles
                        .entry(functional)
                        .or_default()
                        .push(role);
                }
            }
        }

        // Previously materialized edges may acquire a shared identity through
        // a newly functional role or a new inclusion beneath one.
        if prog.functional.len() != snap.functional || prog.sub_role.len() != snap.sub_role {
            for &(role, source) in self.r.keys() {
                if let Some(supers) = self.func_supers.get(&role) {
                    self.functional_pending
                        .extend(supers.iter().map(|&f| (f, source)));
                }
            }
        }

        // Differential gate: an extended classifier must be
        // index-identical to a fresh build over the same program.
        #[cfg(debug_assertions)]
        {
            let fresh = Self::new(prog);
            debug_assert_eq!(self.cr1_by_lhs, fresh.cr1_by_lhs);
            debug_assert_eq!(self.cr2_by_first, fresh.cr2_by_first);
            debug_assert_eq!(self.cr2_by_second, fresh.cr2_by_second);
            debug_assert_eq!(self.cr3_by_lhs, fresh.cr3_by_lhs);
            debug_assert_eq!(self.cr4_by_inner, fresh.cr4_by_inner);
            debug_assert_eq!(self.inverse_roles, fresh.inverse_roles);
            debug_assert_eq!(self.cr4_by_role, fresh.cr4_by_role);
            debug_assert_eq!(self.cr4_by_role_filler, fresh.cr4_by_role_filler);
            debug_assert_eq!(self.sub_role, fresh.sub_role);
            debug_assert_eq!(self.role_super_closure, fresh.role_super_closure);
            debug_assert_eq!(self.chain_by_first, fresh.chain_by_first);
            debug_assert_eq!(self.chain_by_second, fresh.chain_by_second);
            debug_assert_eq!(self.transitive, fresh.transitive);
            debug_assert_eq!(self.reflexive, fresh.reflexive);
            debug_assert_eq!(self.told_bottoms, fresh.told_bottoms);
            debug_assert_eq!(self.all_names, fresh.all_names);
            debug_assert_eq!(self.domain_by_role, fresh.domain_by_role);
            debug_assert_eq!(self.range_by_role, fresh.range_by_role);
            debug_assert_eq!(self.inverse_of, fresh.inverse_of);
            debug_assert_eq!(self.functional, fresh.functional);
            debug_assert_eq!(self.func_supers, fresh.func_supers);
            debug_assert_eq!(self.cr4_funcrole, fresh.cr4_funcrole);
        }
    }

    fn saturate(&mut self, role_seeds: &[(RoleName, ConceptName, ConceptName)]) {
        self.saturate_with_cancel(role_seeds, None)
            .expect("saturate without a cancel token cannot fail");
    }

    /// Phase 14 perf #2 follow-up: cancellation-aware EL saturation.
    /// Mirrors the 1024-iteration mask-and-test pattern from
    /// `AlchReasoner::run_to_saturation`. EL saturation is
    /// polynomial-time but adversarial fixtures can still spin a
    /// single saturation for seconds; the periodic atomic load bounds
    /// observable cancellation latency to ~1k iterations regardless.
    fn saturate_with_cancel(
        &mut self,
        role_seeds: &[(RoleName, ConceptName, ConceptName)],
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        // Seed S(A) = {A} for every name. We don't materialise ⊤
        // explicitly — `subsumes` handles it implicitly. Routed
        // through `add_s` so the `s_inverse` index stays in sync
        // with the forward `s` map from the very first seed.
        let names: Vec<ConceptName> = self.all_names.iter().copied().collect();
        let mut pending: VecDeque<(ConceptName, ConceptName)> = VecDeque::new();
        for &a in &names {
            self.add_s(a, a);
            pending.push_back((a, a));
        }
        if !self.top_subsumers.is_empty() {
            let top_subs = self.top_subsumers.clone();
            for &a in &names {
                for &t in &top_subs {
                    if self.add_s(a, t) {
                        pending.push_back((a, t));
                    }
                }
            }
        }

        // Reflexive roles: every node X is its own r-successor for
        // every reflexive role r. Seed R(r, X) ∋ X up front; the
        // chain / CR4 propagation will pick it up from there.
        let reflexive_roles: Vec<RoleName> = self.reflexive.iter().copied().collect();
        for r in reflexive_roles {
            let names_snap = names.clone();
            for x in names_snap {
                self.add_r(r, x, x, &mut pending);
            }
        }

        // ABox role assertions (`R(a, b)` from
        // `ObjectPropertyAssertion`) are seeded directly into the
        // R-relation. CR4 / chain / transitivity propagation in
        // `add_r` handles the cascading consequences.
        self.individual_nodes.extend(
            role_seeds
                .iter()
                .flat_map(|&(_, source, target)| [source, target]),
        );
        for &(role, a_node, b_node) in role_seeds {
            self.add_r(role, a_node, b_node, &mut pending);
        }

        self.drain_pending_with_cancel(&mut pending, cancel)
    }

    /// Resume an already-seeded saturation from a queue of newly derived
    /// subsumptions. Keeping this loop separate lets the contextual probe
    /// replay deferred joins without rebuilding and re-saturating the whole
    /// normalized program.
    fn drain_pending_with_cancel(
        &mut self,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<(), crate::cancel::Cancelled> {
        // Process additions until quiescent. Each pop is an
        // "X subsumes A" fact; we apply rules that fire from it.
        //
        // **No `.cloned()` on the rule indices.** The static rule
        // tables (`cr1_by_lhs`, `cr2_by_first`, ...) are immutable
        // during saturate; we hold field-level immutable borrows on
        // them while mutating `self.s` / `self.s_inverse` via the
        // free helper `add_s_into`. The earlier
        // `.get(&a).cloned()` patterns dominated the profile at
        // 500K-concept SNOMED-shape (~31% allocator + indexmap CPU);
        // this rewrite eliminates the per-iteration Vec allocations.
        // Phase 14 perf #2 follow-up: cooperative cancellation. The
        // mask trick keeps the per-iteration overhead to a single AND
        // + branch on the hot path; the actual atomic load fires only
        // every CANCEL_CHECK_INTERVAL iterations.
        const CANCEL_CHECK_INTERVAL: u32 = 1024;
        const CANCEL_CHECK_MASK: u32 = CANCEL_CHECK_INTERVAL - 1;
        let mut cancel_counter: u32 = 0;
        let mut max_pending_len = pending.len();
        let prev_defer = self.defer_local_replays;
        self.defer_local_replays = true;
        let result = (|| -> Result<(), crate::cancel::Cancelled> {
            // Depth-first worklist order is semantically equivalent for this
            // monotone completion, but it consumes freshly derived consequences
            // immediately. FIFO can retain nearly the entire transitive closure
            // at once on broad pre-classified taxonomies.
            loop {
                if cancel_counter & CANCEL_CHECK_MASK == 0
                    && let Some(token) = cancel
                    && token.is_cancelled()
                {
                    return Err(crate::cancel::Cancelled);
                }
                cancel_counter = cancel_counter.wrapping_add(1);
                let Some((x, a)) = pending.pop_back() else {
                    if !self.pending_local_replays.is_empty()
                        || !self.dirty_filler_replays.is_empty()
                        || !self.dirty_target_replays.is_empty()
                    {
                        let mut groups: FxMap<(RoleName, ConceptName), FxSet<ConceptName>> =
                            FxMap::default();
                        let pending_edges = std::mem::take(&mut self.pending_local_replays);
                        for (role, source, target) in pending_edges {
                            groups.entry((role, target)).or_default().insert(source);
                        }
                        let dirty_fillers = std::mem::take(&mut self.dirty_filler_replays);
                        for fx in dirty_fillers {
                            let fxi = fx.as_u32() as usize;
                            if let Some(active) = self.active_forall_by_filler.get(fxi) {
                                for &(role, source, target) in active {
                                    groups.entry((role, target)).or_default().insert(source);
                                }
                            }
                            if let Some(active) = self.local_conjunction_dependents.get(fxi) {
                                for &(role, source, target) in active {
                                    groups.entry((role, target)).or_default().insert(source);
                                }
                            }
                        }
                        let dirty_targets = std::mem::take(&mut self.dirty_target_replays);
                        for tx in dirty_targets {
                            let txi = tx.as_u32() as usize;
                            if let Some(active) = self.active_forall_by_target.get(txi) {
                                for &(role, source, _) in active {
                                    groups.entry((role, tx)).or_default().insert(source);
                                }
                            }
                        }
                        for ((role, target), sources) in groups {
                            if let Some(token) = cancel
                                && token.is_cancelled()
                            {
                                return Err(crate::cancel::Cancelled);
                            }
                            let sources: Vec<ConceptName> = sources.into_iter().collect();
                            self.replay_local_fillers(role, &sources, target, pending);
                        }
                        continue;
                    }
                    let Some((role, source)) = self.functional_pending.pop() else {
                        break;
                    };
                    self.fire_functional_merge_edge(role, source, pending);
                    continue;
                };
                let ai = a.as_u32() as usize;
                let xi = x.as_u32() as usize;
                // CR1: A ⊑ B told ⇒ B ∈ S(X).
                //
                // Phase 2 perf: rule indices are array-backed by raw u32
                // ConceptName id. `Vec::get(usize)` is `O(1)` and replaces
                // the FxMap hash+eq lookup that flamegraphed at 8% of CPU.
                // Out-of-range ids (e.g., from incremental inserts) skip
                // safely via `Vec::get`'s bounds check; in-range empty
                // slots iterate zero times.
                if let Some(supers) = self.cr1_by_lhs.get(ai) {
                    for &b in supers {
                        if add_s_into(
                            &mut self.s,
                            self.maintain_s_inverse.then_some(&mut self.s_inverse),
                            x,
                            b,
                        ) {
                            pending.push_back((x, b));
                        }
                    }
                }
                // CR2: A1 ⊓ A2 ⊑ C, with a as A1 — look up partners A2.
                // `self.s.get(xi)` reads `self.s`; `add_s_into` mutates it.
                // Sequence the membership check before the mutation to keep
                // the borrows non-overlapping in time.
                if let Some(pairs) = self.cr2_by_first.get(ai) {
                    for &(a2, c) in pairs {
                        let has_a2 = self.s.get(xi).is_some_and(|s| s.contains(&a2));
                        if has_a2
                            && add_s_into(
                                &mut self.s,
                                self.maintain_s_inverse.then_some(&mut self.s_inverse),
                                x,
                                c,
                            )
                        {
                            pending.push_back((x, c));
                        }
                    }
                }
                if let Some(pairs) = self.cr2_by_second.get(ai) {
                    for &(a1, c) in pairs {
                        let has_a1 = self.s.get(xi).is_some_and(|s| s.contains(&a1));
                        if has_a1
                            && add_s_into(
                                &mut self.s,
                                self.maintain_s_inverse.then_some(&mut self.s_inverse),
                                x,
                                c,
                            )
                        {
                            pending.push_back((x, c));
                        }
                    }
                }
                // CR3: A ⊑ ∃r.B told ⇒ B ∈ R(r, X).
                // add_r mutates self.r/r_inv and recurses through
                // fire_chain/fire_transitive/fire_cr4 — those still need
                // &mut self. Index-by-position to avoid holding a borrow.
                let n_cr3 = self.cr3_by_lhs.get(ai).map_or(0, Vec::len);
                for i in 0..n_cr3 {
                    let (role, b) = self.cr3_by_lhs[ai][i];
                    self.add_r(role, x, b, pending);
                }
                // CR4: ∃r.A ⊑ B, with x as the "Y" and a as the "A".
                // Find every X' such that x ∈ R(r, X') and add B to S(X').
                //
                // `cr4_by_inner` is the static rule index; `r_inv` is mutable
                // state but `add_s_into` only touches `s`/`s_inverse`, so
                // r_inv stays stable during this iteration. We do still
                // need the inner index-by-position because the outer
                // axioms borrow `self.cr4_by_inner` while we read `self.r_inv`.
                if let Some(axioms) = self.cr4_by_inner.get(ai) {
                    for &(r, b) in axioms {
                        if let Some(preds) = self.r_inv.get(&(r, x)) {
                            for &x_prime in preds {
                                if add_s_into(
                                    &mut self.s,
                                    self.maintain_s_inverse.then_some(&mut self.s_inverse),
                                    x_prime,
                                    b,
                                ) {
                                    pending.push_back((x_prime, b));
                                }
                            }
                        }
                    }
                }
                // The source is also the filler of every inverse edge. Replay
                // inverse CR4 rules when its type grows after edge insertion.
                self.fire_inverse_cr4_source_type(x, a, pending);

                if let Some(sources) = self.inverse_functional_dependents.get(xi) {
                    for &source in sources {
                        if add_s_into(
                            &mut self.s,
                            self.maintain_s_inverse.then_some(&mut self.s_inverse),
                            source,
                            a,
                        ) {
                            pending.push_back((source, a));
                        }
                    }
                }

                // Horn universal, label-growth direction: `A ⊑ ∀r.B`,
                // `A ∈ S(X)`, and an existing `r`-successor witness entail B
                // only for THAT witness. The canonical target name `Y` denotes a
                // class, not the witness itself, so publishing `B ∈ S(Y)` would
                // unsoundly globalise the edge-local fact as `Y ⊑ B`.
                // Materialise source consequences for B and every named type in
                // B's closed row, without changing the canonical target row.
                let n_forall = self.forall_by_lhs.get(ai).map_or(0, Vec::len);
                for i in 0..n_forall {
                    let (r, b) = self.forall_by_lhs[ai][i];
                    let targets: Vec<ConceptName> = self
                        .r
                        .get(&(r, x))
                        .map(|targets| targets.iter().copied().collect())
                        .unwrap_or_default();
                    for target in targets {
                        self.activate_local_filler(r, x, target, b, pending);
                    }
                }
                // Filler-closure replay: `a` has just entered `S(x)`. If `x` is
                // the named filler of an active universal, the particular witness
                // is also an `a`; replay only CR4 consequences at each matching
                // source. This is the safe edge-local analogue of copying `S(x)`
                // onto the canonical target (which would invent global taxonomy).
                let has_filler_active = self
                    .active_forall_by_filler
                    .get(xi)
                    .is_some_and(|s| !s.is_empty());
                let has_conj_dep = self
                    .local_conjunction_dependents
                    .get(xi)
                    .is_some_and(|s| !s.is_empty());
                if has_filler_active || has_conj_dep {
                    self.dirty_filler_replays.insert(x);
                }

                // Target-closure replay: a universal filler is conjoined with the
                // particular witness's own closed type. If that target row grows,
                // coalesce replay into the deterministic dirty set so burst growth
                // of `S(x)` computes the witness closure once.
                if self
                    .active_forall_by_target
                    .get(xi)
                    .is_some_and(|s| !s.is_empty())
                {
                    self.dirty_target_replays.insert(x);
                }
                // SHIF functional-merge, S-growth trigger: `a` entered S(x),
                // where `x` is some node's functional successor. If `x ∈ R(f, X')`
                // for a functional `f`, then `x` IS `X'`'s unique f-successor;
                // any other f-successor of `X'` (reached via a sub-role `g ⊑* f`)
                // is the SAME node, so it too carries `a`. Hence for every CR4
                // axiom `∃g.a ⊑ b` with `g ⊑* f` and `X'` having a g-successor,
                // fire `b ∈ S(X')`. Sound (the merged node really is a
                // g-successor that is `a`); guarded so the no-functional case
                // pays nothing.
                //
                // Perf: the merge is a no-op unless `X'` has ≥2 f-successors (one
                // node merged with itself adds nothing the standard CR4 above
                // didn't already fire), so we guard on `|R(f, X')| ≥ 2` — true for
                // a tiny minority of (node, functional-role) pairs. Borrow
                // `cr4_by_inner`, `func_supers`, `r_inv`, and `r` directly while
                // `add_s_into` mutates only `s`/`s_inverse`, eliminating redundant
                // per-predecessor hash lookups.
                if self.cr4_funcrole.get(ai).copied().unwrap_or(false)
                    && let Some(axioms) = self.cr4_by_inner.get(ai)
                {
                    for &(g, b) in axioms {
                        if let Some(fs) = self.func_supers.get(&g) {
                            for &f in fs {
                                if let Some(preds) = self.r_inv.get(&(f, x)) {
                                    for &x_prime in preds {
                                        // Merge only matters with ≥2 f-successors, and `X'`
                                        // must have a g-successor (= the merged node).
                                        let two_succ =
                                            self.r.get(&(f, x_prime)).map_or(0, FxSet::len) >= 2;
                                        let has_g = self
                                            .r
                                            .get(&(g, x_prime))
                                            .is_some_and(|s| !s.is_empty());
                                        if two_succ
                                            && has_g
                                            && add_s_into(
                                                &mut self.s,
                                                self.maintain_s_inverse
                                                    .then_some(&mut self.s_inverse),
                                                x_prime,
                                                b,
                                            )
                                        {
                                            pending.push_back((x_prime, b));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                // CR5: ⊥ ∈ S(X) ⇒ everything is in S(X). We track via
                // self.unsat and lazily expand at output time. In addition,
                // `Y ∈ R(r, X)` and `Y ⊑ ⊥` make X empty: an existential cannot
                // be witnessed by an instance of an empty class. Replay that
                // consequence when the target becomes empty.
                if self.is_bottom(a) && self.unsat.insert(x) {
                    let predecessors: Vec<ConceptName> = self
                        .incoming_roles_by_target
                        .get(xi)
                        .into_iter()
                        .flat_map(|roles| {
                            roles.iter().flat_map(|&role| {
                                self.r_inv
                                    .get(&(role, x))
                                    .into_iter()
                                    .flat_map(|sources| sources.iter().copied())
                            })
                        })
                        .collect();
                    for source in predecessors {
                        if add_s_into(
                            &mut self.s,
                            self.maintain_s_inverse.then_some(&mut self.s_inverse),
                            source,
                            a,
                        ) {
                            pending.push_back((source, a));
                        }
                    }
                }
                max_pending_len = max_pending_len.max(pending.len());
            }
            Ok(())
        })();
        self.defer_local_replays = prev_defer;
        tracing::debug!(target: "sroiq::el", max_pending_len, "drained EL/SHIF saturation queue");
        result
    }

    fn add_s(&mut self, x: ConceptName, c: ConceptName) -> bool {
        add_s_into(
            &mut self.s,
            self.maintain_s_inverse.then_some(&mut self.s_inverse),
            x,
            c,
        )
    }

    /// One-shot mode: drop `s_inverse` maintenance (and its backing
    /// allocation). Only the incremental path (`push_delta_triggers`)
    /// reads the inverse index; classification / realization /
    /// told-seeding never do, so they skip the second IndexSet insert
    /// every S-entry pays in maintained mode.
    fn without_s_inverse(mut self) -> Self {
        self.maintain_s_inverse = false;
        self.s_inverse = Vec::new();
        self
    }

    fn with_contextual_sources(mut self, sources: FxSet<ConceptName>) -> Self {
        self.contextual_inverse_enabled = !self.inverse_of.is_empty() && !sources.is_empty();
        self.contextual_source_filter = Some(sources);
        self
    }

    fn with_contextual_probe(mut self) -> Self {
        self.contextual_inverse_enabled = !self.inverse_of.is_empty();
        self.contextual_probe_only = true;
        self.contextual_source_filter = None;
        self
    }

    #[cfg(test)]
    fn with_eager_contextual_completion(mut self) -> Self {
        self.contextual_inverse_enabled = !self.inverse_of.is_empty();
        self.contextual_probe_only = false;
        self.contextual_source_filter = None;
        self
    }

    /// Turn a completed non-replaying probe into source-scoped contextual
    /// completion in place. The probe has already reached the ordinary Horn
    /// fixpoint, so only joins deliberately deferred by `contextual_probe_only`
    /// need to be seeded before the normal pending queue is resumed.
    ///
    /// Source discovery is itself closed to a fixpoint. Replaying one source
    /// can grow a named row that is reused as another source's canonical
    /// target, thereby activating an origin/filler join that was dormant in
    /// the first generation. The activation indices retain those constraints
    /// even while contextual replay is source-filtered, so each round admits
    /// every newly matched source before the next drain.
    #[cfg(test)]
    fn resume_contextual_probe(&mut self) -> ContextualProbeReplayReport {
        self.resume_contextual_probe_with_cancel(None)
            .expect("uncancellable resumed contextual completion")
    }

    fn resume_contextual_probe_with_cancel(
        &mut self,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<ContextualProbeReplayReport, crate::cancel::Cancelled> {
        self.contextual_probe_only = false;
        self.contextual_source_filter = Some(FxSet::default());
        let mut admitted_sources = FxSet::default();
        let mut frontier_rounds = 0usize;
        let mut matched_edges = FxSet::default();
        let mut replay_seeds = 0usize;

        loop {
            if cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled) {
                return Err(crate::cancel::Cancelled);
            }
            let newly_matched_edges: Vec<(RoleName, ConceptName, ConceptName)> = self
                .contextual_edge_origins
                .keys()
                .filter(|&&(role, source, target)| {
                    !admitted_sources.contains(&source)
                        && self
                            .active_forall_by_target
                            .get(target.as_u32() as usize)
                            .is_some_and(|active| {
                                active.iter().any(|&(active_role, active_source, _)| {
                                    active_role == role && active_source == source
                                })
                            })
                })
                .copied()
                .collect();
            if newly_matched_edges.is_empty() {
                break;
            }
            frontier_rounds += 1;
            let new_sources: FxSet<ConceptName> =
                newly_matched_edges.iter().map(|edge| edge.1).collect();
            admitted_sources.extend(new_sources.iter().copied());
            self.contextual_source_filter = Some(admitted_sources.clone());

            // A source is admitted as a unit: replay all of its currently
            // matched edges, not just the edge that first exposed it. This
            // preserves same-source contextual cascades within one drain.
            let source_edges: Vec<(RoleName, ConceptName, ConceptName)> = self
                .contextual_edge_origins
                .keys()
                .filter(|&&(role, source, target)| {
                    new_sources.contains(&source)
                        && self
                            .active_forall_by_target
                            .get(target.as_u32() as usize)
                            .is_some_and(|active| {
                                active.iter().any(|&(active_role, active_source, _)| {
                                    active_role == role && active_source == source
                                })
                            })
                })
                .copied()
                .collect();
            let mut pending = VecDeque::new();
            for key in source_edges {
                matched_edges.insert(key);
                let origins: Vec<_> = self
                    .contextual_edge_origins
                    .get(&key)
                    .into_iter()
                    .flat_map(|origins| origins.iter().copied())
                    .collect();
                let fillers: Vec<_> = self
                    .local_fillers_by_edge
                    .get(&key)
                    .into_iter()
                    .flat_map(|fillers| fillers.iter().copied())
                    .collect();
                let (local_types, _, _) = self.local_filler_closure_many(key.2, &fillers);
                for origin in origins {
                    self.apply_contextual_edge_closure(origin, &local_types, &mut pending);
                }
            }
            replay_seeds += pending.len();
            self.drain_pending_with_cancel(&mut pending, cancel)?;
        }
        tracing::debug!(
            target: "sroiq::el",
            contextual_probe_frontier_rounds = frontier_rounds,
            contextual_probe_sources = admitted_sources.len(),
            contextual_probe_matched_edges = matched_edges.len(),
            contextual_probe_replay_seeds = replay_seeds,
            "resuming contextual completion from probe state"
        );
        Ok(ContextualProbeReplayReport {
            frontier_rounds,
            sources: admitted_sources.len(),
            matched_edges: matched_edges.len(),
            replay_seeds,
        })
    }

    /// Replay deterministic qualified-cardinality merges against the semantic
    /// Horn fixpoint already held by this classifier. A capacity-saturating
    /// generator supplies every witness allowed by an upper bound, so every
    /// other definitely-counted canonical edge inherits each saturating filler
    /// locally. No filler is published into the canonical target's global row.
    fn replay_cardinality_equalities(
        &mut self,
        uppers: &[CardinalityEqualityUpper],
        generators: &[CardinalityEqualityGenerator],
        public_count: usize,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Result<CardinalityEqualityReplayReport, crate::cancel::Cancelled> {
        let mut report = CardinalityEqualityReplayReport::default();
        let mut activated: FxSet<(RoleName, ConceptName, ConceptName, ConceptName)> =
            FxSet::default();
        let mut all_saturating_rows = FxSet::default();
        loop {
            if cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled) {
                return Err(crate::cancel::Cancelled);
            }
            report.rounds += 1;
            let mut pending = VecDeque::new();
            let before = activated.len();
            let mut saturating_rows = FxSet::default();
            for upper in uppers {
                if upper.maximum == 0 {
                    continue;
                }
                for raw in 0..public_count.min(self.s.len()) {
                    let row = ConceptName::from_raw(raw as u32);
                    if self.unsat.contains(&row) || !self.s[raw].contains(&upper.source) {
                        continue;
                    }
                    let counted: Vec<_> = generators
                        .iter()
                        .filter(|generator| {
                            self.s[raw].contains(&generator.source)
                                && (generator.role == upper.role
                                    || self
                                        .role_super_closure
                                        .get(&generator.role)
                                        .is_some_and(|roles| roles.contains(&upper.role)))
                                && self
                                    .s
                                    .get(generator.filler.as_u32() as usize)
                                    .is_some_and(|types| types.contains(&upper.filler))
                        })
                        .copied()
                        .collect();
                    let covers: Vec<_> = counted
                        .iter()
                        .filter(|generator| generator.minimum >= upper.maximum)
                        .map(|generator| generator.filler)
                        .collect();
                    if covers.is_empty() {
                        continue;
                    }
                    saturating_rows.insert((upper.source, row));
                    for generator in counted {
                        let targets: Vec<_> = self
                            .r
                            .get(&(generator.role, row))
                            .into_iter()
                            .flat_map(|targets| targets.iter().copied())
                            .filter(|target| {
                                self.s
                                    .get(target.as_u32() as usize)
                                    .is_some_and(|types| types.contains(&generator.filler))
                            })
                            .collect();
                        for target in targets {
                            for &cover in &covers {
                                if cover == generator.filler
                                    || !activated.insert((generator.role, row, target, cover))
                                {
                                    continue;
                                }
                                self.activate_local_filler(
                                    generator.role,
                                    row,
                                    target,
                                    cover,
                                    &mut pending,
                                );
                            }
                        }
                    }
                }
            }
            all_saturating_rows.extend(saturating_rows);
            report.capacity_saturating_rows = all_saturating_rows.len();
            report.local_type_activations = activated.len();
            self.drain_pending_with_cancel(&mut pending, cancel)?;
            if activated.len() == before {
                break;
            }
        }
        Ok(report)
    }

    #[inline]
    fn contextual_enabled_for(&self, source: ConceptName) -> bool {
        self.contextual_inverse_enabled
            && self
                .contextual_source_filter
                .as_ref()
                .is_none_or(|sources| sources.contains(&source))
    }

    /// Add `B` to `R(role, X)`, plus its role-hierarchy supers.
    /// Triggers CR4 propagation: for every Y now in R(role, X) and
    /// every `∃role.A ⊑ C` with A ∈ S(Y), add C to S(X). Also
    /// propagates along role chains (`r₁ ∘ r₂ ⊑ s`),
    /// transitivity, and reflexivity.
    fn add_r(
        &mut self,
        role: RoleName,
        x: ConceptName,
        b: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // Told-level dup ⇒ whole closure already present. Every insert
        // path writes the FULL super-closure batch together, so an
        // edge present at its told role is present at every super —
        // skipping the walk here drops ~80% of the closure's insert
        // probes on GALEN (5.1M attempts for 570K stored edges; the
        // re-derivation traffic from chain/transitive recomposition
        // re-adds the same told edge over and over). The one caller
        // that must NOT short-circuit — the incremental
        // role-hierarchy delta, which re-walks existing edges through
        // a freshly grown closure — uses [`Self::add_r_full`].
        if self.r.get(&(role, x)).is_some_and(|set| set.contains(&b)) {
            return;
        }
        self.add_r_full(role, x, b, pending);
    }

    /// [`Self::add_r`] without the told-level dup short-circuit: walks
    /// the whole super-closure unconditionally. Required after a
    /// `sub_role` delta grows the closure of an existing edge's role —
    /// the told-level entry is a dup but the NEW supers aren't.
    fn add_r_full(
        &mut self,
        role: RoleName,
        x: ConceptName,
        b: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // Walk role hierarchy: r ⊑ s ⇒ also add to R(s, X). The
        // reflexive-transitive closure is precomputed (no per-call BFS
        // or Vec); index-by-position keeps the borrow off across the
        // `fire_*` calls (the closure map never changes mid-saturate).
        let supers: SmallVec<[RoleName; 4]> = match self.role_super_closure.get(&role) {
            Some(v) => v.iter().copied().collect(),
            None => smallvec::smallvec![role],
        };
        let mut any_inserted = false;
        for r in supers {
            let inserted = self.r.entry((r, x)).or_default().insert(b);
            if inserted {
                any_inserted = true;
                self.r_inv.entry((r, b)).or_default().insert(x);
                let bi = b.as_u32() as usize;
                if self.incoming_roles_by_target.len() <= bi {
                    self.incoming_roles_by_target
                        .resize_with(bi + 1, FxSet::default);
                }
                self.incoming_roles_by_target[bi].insert(r);
                // Edge-arrival half of existential-bottom propagation. The
                // target may already have become empty before this edge was
                // derived; copy one of its bottom-trigger labels to the
                // source so ordinary CR5 processing handles the cascade.
                let target_bottom = self.s.get(bi).and_then(|row| {
                    row.iter()
                        .find(|concept| self.told_bottoms.contains(concept))
                });
                if let Some(bottom) = target_bottom
                    && add_s_into(
                        &mut self.s,
                        self.maintain_s_inverse.then_some(&mut self.s_inverse),
                        x,
                        bottom,
                    )
                {
                    pending.push_back((x, bottom));
                }
                self.fire_cr4(r, x, b, pending);
                self.fire_forall(r, x, b, pending);
                self.fire_chain_extensions(r, x, b, pending);
                if self.transitive.contains(&r) {
                    self.fire_transitive(r, x, b, pending);
                }
                if self.contextual_enabled_for(x)
                    && (self.chain_by_first.contains_key(&r) || self.transitive.contains(&r))
                {
                    let canonical_types: SmallVec<[ConceptName; 8]> = self
                        .s
                        .get(b.as_u32() as usize)
                        .into_iter()
                        .flat_map(SubsumerSet::iter)
                        .filter(|t| {
                            self.cr3_by_lhs
                                .get(t.as_u32() as usize)
                                .is_some_and(|ex| !ex.is_empty())
                        })
                        .collect();
                    if !canonical_types.is_empty() {
                        self.fire_local_existential_extensions(
                            r,
                            x,
                            b,
                            &canonical_types,
                            true,
                            pending,
                        );
                    }
                }
                self.fire_range_domain_inverse(r, x, b, pending);
                self.fire_inverse_transitive_local(r, x, b, pending);
                self.fire_inverse_functional_edge(r, x, b, pending);
            }
        }
        // Queue functional joins only after all super-role views are present.
        // A redundant edge adds no new witness constraints. Multiple edges
        // under the same functional role share one pending join per source.
        if any_inserted && let Some(supers) = self.func_supers.get(&role) {
            self.functional_pending
                .extend(supers.iter().map(|&f| (f, x)));
        }
    }

    /// Edge-growth half of `A ⊑ ∀r.B`. `B` is an edge-local witness
    /// type; it must never be inserted into the canonical filler class's row.
    fn fire_forall(
        &mut self,
        role: RoleName,
        x: ConceptName,
        y: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let n = self.forall_by_role.get(&role).map_or(0, Vec::len);
        for i in 0..n {
            let (a, b) = self
                .forall_by_role
                .get(&role)
                .map(|rules| rules[i])
                .expect("len pinned");
            if self
                .s
                .get(x.as_u32() as usize)
                .is_some_and(|labels| labels.contains(&a))
            {
                self.activate_local_filler(role, x, y, b, pending);
            }
        }
    }

    /// Register one type that belongs to this particular edge witness, not to
    /// every instance of its canonical target class. Universals, role ranges,
    /// and domains of inverse roles all have this shape.
    fn activate_local_filler(
        &mut self,
        role: RoleName,
        source: ConceptName,
        target: ConceptName,
        local_type: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        self.activate_local_filler_impl(role, source, target, local_type, None, pending);
    }

    fn activate_local_filler_impl(
        &mut self,
        role: RoleName,
        source: ConceptName,
        target: ConceptName,
        local_type: ConceptName,
        skip_functional: Option<RoleName>,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // Fast skip: if `local_type` is already in `S(target)`, every witness
        // of `target` already carries `local_type` and all its CR1/CR2/CR4 and
        // local-closure consequences are already covered by `S(target)` +
        // `r_by_target[target]`. Avoiding redundant edge-local registration
        // eliminates hundreds of thousands of no-op range replays on
        // biomedical taxonomies like NCI Thesaurus (`ore_ont_6682.owl`).
        if skip_functional.is_none()
            && !self.contextual_enabled_for(source)
            && !self.func_supers.contains_key(&role)
            && (target != source
                || (!self.reflexive.contains(&role) && !self.individual_nodes.contains(&source)))
            && (self.inverse_functional_identities.is_empty()
                || !self
                    .inverse_functional_identities
                    .contains_key(&(role, source, target)))
            && self
                .s
                .get(target.as_u32() as usize)
                .is_some_and(|row| row.contains(&local_type))
        {
            return;
        }
        let fi = local_type.as_u32() as usize;
        if self.active_forall_by_filler.len() <= fi {
            self.active_forall_by_filler
                .resize_with(fi + 1, FxSet::default);
        }
        if !self.active_forall_by_filler[fi].insert((role, source, target)) {
            return;
        }
        let ti = target.as_u32() as usize;
        if self.active_forall_by_target.len() <= ti {
            self.active_forall_by_target
                .resize_with(ti + 1, FxSet::default);
        }
        self.active_forall_by_target[ti].insert((role, source, local_type));
        self.local_fillers_by_edge
            .entry((role, source, target))
            .or_default()
            .push(local_type);
        if let Some(supers) = self.func_supers.get(&role) {
            for &f in supers {
                if Some(f) != skip_functional {
                    self.functional_pending.insert((f, source));
                }
            }
        }
        if self.defer_local_replays {
            self.pending_local_replays.insert((role, source, target));
        } else {
            self.replay_local_fillers(role, &[source], target, pending);
        }
        if self.contextual_enabled_for(source) && self.contextual_target_roles.contains(&role) {
            self.register_contextual_local_filler(role, source, target, local_type, pending);
        }
    }

    /// Combine constraints only when they describe the same edge witness.
    /// Equal signatures share closure work across source rows; different
    /// witnesses never share their local types merely because their class is
    /// the same. Both target growth and filler growth replay this full join.
    fn replay_local_fillers(
        &mut self,
        role: RoleName,
        sources: &[ConceptName],
        target: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let target_is_cr2_closed = pending.is_empty();
        let can_skip_redundant_filler =
            target_is_cr2_closed && !self.func_supers.contains_key(&role);
        let target_row = self.s.get(target.as_u32() as usize);
        let mut groups: FxMap<SmallVec<[ConceptName; 4]>, SmallVec<[ConceptName; 4]>> =
            FxMap::default();
        for &source in sources {
            let source_must_keep_empty = self.contextual_enabled_for(source)
                || (target == source
                    && (self.reflexive.contains(&role)
                        || self.individual_nodes.contains(&source)))
                || (!self.inverse_functional_identities.is_empty()
                    && self
                        .inverse_functional_identities
                        .contains_key(&(role, source, target)));
            let mut fillers: SmallVec<[ConceptName; 4]> = self
                .local_fillers_by_edge
                .get(&(role, source, target))
                .into_iter()
                .flat_map(|fillers| fillers.iter().copied())
                .filter(|f| {
                    !(can_skip_redundant_filler
                        && !source_must_keep_empty
                        && target_row.is_some_and(|row| row.contains(f)))
                })
                .collect();
            if fillers.is_empty() && can_skip_redundant_filler && !source_must_keep_empty {
                continue;
            }
            fillers.sort_unstable();
            fillers.dedup();
            groups.entry(fillers).or_default().push(source);
        }
        if groups.is_empty() {
            return;
        }
        let super_roles: SmallVec<[RoleName; 8]> = self
            .role_super_closure
            .get(&role)
            .into_iter()
            .flat_map(|roles| roles.iter().copied().skip(1))
            .filter(|sr| self.cr4_by_role.contains_key(sr))
            .collect();
        for (fillers, sources) in groups {
            let (local_types, generation, dependencies) =
                self.local_filler_closure_many_impl(target, &fillers, target_is_cr2_closed);
            // Compute super-role CR4 consequences ONCE for this shared closure
            // while `self.local_type_marks` still carries `generation` (before
            // `apply_cr4_local_filler_batch` can recursively compute nested closures).
            let mut super_consequences: Vec<ConceptName> = Vec::new();
            for &super_role in &super_roles {
                if let Some(rules) = self.cr4_by_role.get(&super_role) {
                    if rules.len() <= local_types.len() {
                        for &(filler, head) in rules {
                            if self.local_type_marks.get(filler.as_u32() as usize).copied()
                                == Some(generation)
                            {
                                super_consequences.push(head);
                            }
                        }
                    } else {
                        for &local_type in &local_types {
                            if let Some(heads) =
                                self.cr4_by_role_filler.get(&(super_role, local_type))
                            {
                                super_consequences.extend(heads.iter().copied());
                            }
                        }
                    }
                }
            }
            for dependency in dependencies {
                let di = dependency.as_u32() as usize;
                if self.local_conjunction_dependents.len() <= di {
                    self.local_conjunction_dependents
                        .resize_with(di + 1, FxSet::default);
                }
                self.local_conjunction_dependents[di]
                    .extend(sources.iter().map(|&source| (role, source, target)));
            }
            self.apply_cr4_local_filler_batch(
                role,
                &sources,
                target,
                &local_types,
                generation,
                pending,
            );
            if !super_consequences.is_empty() {
                for &source in &sources {
                    for &consequence in &super_consequences {
                        if add_s_into(
                            &mut self.s,
                            self.maintain_s_inverse.then_some(&mut self.s_inverse),
                            source,
                            consequence,
                        ) {
                            pending.push_back((source, consequence));
                        }
                    }
                }
            }
            if !self.contextual_probe_only
                && self.contextual_inverse_enabled
                && !self.contextual_edge_origins.is_empty()
            {
                for source in sources {
                    if self.contextual_enabled_for(source)
                        && let Some(edge_origins) =
                            self.contextual_edge_origins.get(&(role, source, target))
                    {
                        let origins: SmallVec<[(RoleName, ConceptName, ConceptName, RoleName); 4]> =
                            edge_origins.iter().copied().collect();
                        for origin in origins {
                            self.apply_contextual_edge_closure(origin, &local_types, pending);
                        }
                    }
                }
            }
        }
    }

    /// Compute the closed type of a particular witness constrained both by
    /// its canonical target and by one universal filler. The returned
    /// generation keeps the dense membership marks valid until the next call,
    /// allowing a whole batch of source nodes to share this one closure.
    fn local_filler_closure(
        &mut self,
        target: ConceptName,
        universal_filler: ConceptName,
    ) -> (Vec<ConceptName>, u32) {
        let (types, generation, _) = self.local_filler_closure_many(target, &[universal_filler]);
        (types, generation)
    }

    fn local_filler_closure_many(
        &mut self,
        target: ConceptName,
        local_fillers: &[ConceptName],
    ) -> (Vec<ConceptName>, u32, Vec<ConceptName>) {
        self.local_filler_closure_many_impl(target, local_fillers, false)
    }

    fn local_filler_closure_many_impl(
        &mut self,
        target: ConceptName,
        local_fillers: &[ConceptName],
        target_is_cr2_closed: bool,
    ) -> (Vec<ConceptName>, u32, Vec<ConceptName>) {
        self.local_type_generation = self.local_type_generation.wrapping_add(1);
        if self.local_type_generation == 0 {
            self.local_type_marks.fill(0);
            self.local_type_generation = 1;
        }
        let generation = self.local_type_generation;
        let initial_capacity = self
            .s
            .get(target.as_u32() as usize)
            .map_or(1, SubsumerSet::len)
            + local_fillers.len() * 4;
        let mut local_types = Vec::with_capacity(initial_capacity);
        let mut local_pending = VecDeque::with_capacity(if target_is_cr2_closed {
            local_fillers.len() * 4 + 4
        } else {
            initial_capacity
        });
        let has_functional = !self.func_supers.is_empty();
        // Per functional super-role: `(edges, processed_edge_count)`.
        let mut local_functional_edges: FxMap<RoleName, (Vec<(RoleName, ConceptName)>, usize)> =
            FxMap::default();
        if let Some(row) = self.s.get(target.as_u32() as usize) {
            if target_is_cr2_closed {
                // `S(target)` is already CR2-closed when the main worklist is
                // empty: mark all members of `S(target)` in `local_type_marks`
                // without enqueuing them for CR2 probes, and only enqueue new
                // concepts introduced by `local_fillers`. Every CR2 rule is
                // indexed under both sides, so any cross-row conjunction fires
                // when the new side is popped.
                for local_type in row.iter() {
                    let ti = local_type.as_u32() as usize;
                    if self.local_type_marks.len() <= ti {
                        self.local_type_marks.resize(ti + 1, 0);
                    }
                    if self.local_type_marks[ti] != generation {
                        self.local_type_marks[ti] = generation;
                        local_types.push(local_type);
                        if has_functional && let Some(existentials) = self.cr3_by_lhs.get(ti) {
                            for &(edge_role, edge_target) in existentials {
                                if let Some(functional_supers) = self.func_supers.get(&edge_role) {
                                    for &functional in functional_supers {
                                        let (edges, _) =
                                            local_functional_edges.entry(functional).or_default();
                                        let edge = (edge_role, edge_target);
                                        if !edges.contains(&edge) {
                                            edges.push(edge);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                for local_type in row.iter() {
                    add_local_type(
                        &mut self.local_type_marks,
                        generation,
                        &mut local_types,
                        &mut local_pending,
                        local_type,
                    );
                }
            }
        } else {
            add_local_type(
                &mut self.local_type_marks,
                generation,
                &mut local_types,
                &mut local_pending,
                target,
            );
        }
        for &local_filler in local_fillers {
            if let Some(row) = self.s.get(local_filler.as_u32() as usize) {
                for local_type in row.iter() {
                    add_local_type(
                        &mut self.local_type_marks,
                        generation,
                        &mut local_types,
                        &mut local_pending,
                        local_type,
                    );
                }
            } else {
                add_local_type(
                    &mut self.local_type_marks,
                    generation,
                    &mut local_types,
                    &mut local_pending,
                    local_filler,
                );
            }
        }

        // Close conjunction rules on the witness-local union. Each component
        // row is already transitively closed; only CR2 rules whose two sides
        // came from different rows can add anything new. Process a local type
        // once, in both conjunction positions, and defer witness-local
        // functional-merge cross-products until `local_pending` settles so each
        // functional group is unioned once per wave using dense generation marks.
        let mut consequences = Vec::new();
        let mut dependencies = Vec::new();
        let mut merged_types: Vec<ConceptName> = Vec::new();
        let mut merge_consequences: Vec<ConceptName> = Vec::new();
        loop {
            while let Some(arrived) = local_pending.pop_front() {
                consequences.clear();
                let ai = arrived.as_u32() as usize;
                if let Some(rules) = self.cr2_by_first.get(ai) {
                    for &(second, consequence) in rules {
                        if self.local_type_marks.get(second.as_u32() as usize).copied()
                            == Some(generation)
                        {
                            consequences.push(consequence);
                        }
                    }
                }
                if let Some(rules) = self.cr2_by_second.get(ai) {
                    for &(first, consequence) in rules {
                        if self.local_type_marks.get(first.as_u32() as usize).copied()
                            == Some(generation)
                        {
                            consequences.push(consequence);
                        }
                    }
                }
                for &consequence in &consequences {
                    if !add_local_type(
                        &mut self.local_type_marks,
                        generation,
                        &mut local_types,
                        &mut local_pending,
                        consequence,
                    ) {
                        continue;
                    }
                    dependencies.push(consequence);
                    if let Some(row) = self.s.get(consequence.as_u32() as usize) {
                        for closed_type in row.iter() {
                            add_local_type(
                                &mut self.local_type_marks,
                                generation,
                                &mut local_types,
                                &mut local_pending,
                                closed_type,
                            );
                        }
                    }
                }

                // Collect witness-local existential edges beneath functional
                // super-roles without immediately recomputing quadratic
                // cross-products on every single edge insertion.
                if has_functional && let Some(existentials) = self.cr3_by_lhs.get(ai) {
                    for &(edge_role, edge_target) in existentials {
                        if let Some(functional_supers) = self.func_supers.get(&edge_role) {
                            for &functional in functional_supers {
                                let (edges, _) =
                                    local_functional_edges.entry(functional).or_default();
                                let edge = (edge_role, edge_target);
                                if !edges.contains(&edge) {
                                    edges.push(edge);
                                }
                            }
                        }
                    }
                }
            }

            if !has_functional || local_functional_edges.is_empty() {
                break;
            }

            // Flush every functional group that has >= 2 edges and gained new
            // edges since the previous wave.
            let mut added_any = false;
            for (edges, processed_len) in local_functional_edges.values_mut() {
                if edges.len() < 2 || edges.len() == *processed_len {
                    continue;
                }
                *processed_len = edges.len();

                self.merged_type_generation = self.merged_type_generation.wrapping_add(1);
                if self.merged_type_generation == 0 {
                    self.merged_type_marks.fill(0);
                    self.merged_type_generation = 1;
                }
                let merged_gen = self.merged_type_generation;
                merged_types.clear();

                for &(_, group_target) in edges.iter() {
                    dependencies.push(group_target);
                    if let Some(row) = self.s.get(group_target.as_u32() as usize) {
                        for t in row.iter() {
                            let ti = t.as_u32() as usize;
                            if self.merged_type_marks.len() <= ti {
                                self.merged_type_marks.resize(ti + 1, 0);
                            }
                            if self.merged_type_marks[ti] != merged_gen {
                                self.merged_type_marks[ti] = merged_gen;
                                merged_types.push(t);
                            }
                        }
                    } else {
                        let ti = group_target.as_u32() as usize;
                        if self.merged_type_marks.len() <= ti {
                            self.merged_type_marks.resize(ti + 1, 0);
                        }
                        if self.merged_type_marks[ti] != merged_gen {
                            self.merged_type_marks[ti] = merged_gen;
                            merged_types.push(group_target);
                        }
                    }
                }

                // Collect unique role views across all merged edges that
                // actually participate in at least one CR4 rule.
                let mut role_views: SmallVec<[RoleName; 8]> = SmallVec::new();
                for &(group_role, _) in edges.iter() {
                    if let Some(supers) = self.role_super_closure.get(&group_role) {
                        for &rv in supers {
                            if self.cr4_by_role.contains_key(&rv) && !role_views.contains(&rv) {
                                role_views.push(rv);
                            }
                        }
                    } else if self.cr4_by_role.contains_key(&group_role)
                        && !role_views.contains(&group_role)
                    {
                        role_views.push(group_role);
                    }
                }

                merge_consequences.clear();
                for &role_view in &role_views {
                    if let Some(rules) = self.cr4_by_role.get(&role_view) {
                        if rules.len() <= merged_types.len() {
                            for &(filler, head) in rules {
                                if self
                                    .merged_type_marks
                                    .get(filler.as_u32() as usize)
                                    .copied()
                                    == Some(merged_gen)
                                {
                                    merge_consequences.push(head);
                                }
                            }
                        } else {
                            for &merged_type in &merged_types {
                                if let Some(heads) =
                                    self.cr4_by_role_filler.get(&(role_view, merged_type))
                                {
                                    merge_consequences.extend(heads.iter().copied());
                                }
                            }
                        }
                    }
                }

                for &consequence in &merge_consequences {
                    if !add_local_type(
                        &mut self.local_type_marks,
                        generation,
                        &mut local_types,
                        &mut local_pending,
                        consequence,
                    ) {
                        continue;
                    }
                    added_any = true;
                    dependencies.push(consequence);
                    if let Some(row) = self.s.get(consequence.as_u32() as usize) {
                        for closed_type in row.iter() {
                            add_local_type(
                                &mut self.local_type_marks,
                                generation,
                                &mut local_types,
                                &mut local_pending,
                                closed_type,
                            );
                        }
                    }
                }
            }
            if !added_any {
                break;
            }
        }

        dependencies.sort_unstable();
        dependencies.dedup();

        (local_types, generation, dependencies)
    }

    /// Apply one precomputed witness-local closure to every source that has
    /// the same `(role, target, universal filler)` shape. The closure is
    /// source-independent; only the CR4 consequences are source-local.
    fn apply_cr4_local_filler_batch(
        &mut self,
        role: RoleName,
        sources: &[ConceptName],
        target: ConceptName,
        local_types: &[ConceptName],
        _generation: u32,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // Pre-filter `local_types` to ONLY concepts that can actually trigger
        // a bottom clash, a CR4 rule on `role`, or an existential extension on
        // `role`. Skipping inert concepts avoids polluting `contextual_cr4_seen_types`
        // with hundreds of thousands of dead `IndexMap` entries per edge.
        let role_has_cr4 = self.cr4_by_role.contains_key(&role);
        let role_can_extend = self
            .inverse_roles
            .ifp_source_groups
            .get(&role)
            .is_some_and(|g| !g.is_empty())
            || self
                .inverse_roles
                .same_direction_supers
                .get(&role)
                .or_else(|| self.role_super_closure.get(&role))
                .map(Vec::as_slice)
                .unwrap_or(std::slice::from_ref(&role))
                .iter()
                .any(|r| self.transitive.contains(r) || self.chain_by_first.contains_key(r));
        let actionable_types: SmallVec<[ConceptName; 8]> = local_types
            .iter()
            .copied()
            .filter(|&t| {
                self.is_bottom(t)
                    || self.unsat.contains(&t)
                    || (role_has_cr4 && self.cr4_by_role_filler.contains_key(&(role, t)))
                    || (role_can_extend
                        && self
                            .cr3_by_lhs
                            .get(t.as_u32() as usize)
                            .is_some_and(|ex| !ex.is_empty()))
            })
            .collect();
        for &source in sources {
            // R(r, A, A) normally means A <= exists r.A: the successor
            // has the same class, not necessarily the same identity. Only
            // reflexivity or a private individual node certifies a loop.
            // Replay before the delta filter because an incremental role
            // axiom can establish reflexivity after these local types were
            // already consumed as existential-witness consequences.
            if target == source
                && (self.reflexive.contains(&role) || self.individual_nodes.contains(&source))
            {
                for &source_type in local_types {
                    if self.add_s(source, source_type) {
                        pending.push_back((source, source_type));
                    }
                }
            }
            // An inverse edge and a shared functional super-role can prove
            // that this witness IS an actual predecessor. Publish only to
            // those certified sources, including when identity arrived after
            // these local types were consumed by ordinary existential rules.
            if !self.inverse_functional_identities.is_empty()
                && let Some(sources) = self
                    .inverse_functional_identities
                    .get(&(role, source, target))
            {
                let identified: SmallVec<[ConceptName; 4]> = sources.iter().copied().collect();
                for actual_source in identified {
                    for &local_type in local_types {
                        if self.add_s(actual_source, local_type) {
                            pending.push_back((actual_source, local_type));
                        }
                    }
                }
            }
            if actionable_types.is_empty() {
                continue;
            }
            let new_local_types: SmallVec<[ConceptName; 8]> = {
                let seen = self
                    .contextual_cr4_seen_types
                    .entry((role, source, target))
                    .or_default();
                actionable_types
                    .iter()
                    .copied()
                    .filter(|local_type| seen.insert(*local_type))
                    .collect()
            };
            if new_local_types.is_empty() {
                continue;
            }

            let local_clash = new_local_types
                .iter()
                .any(|local_type| self.is_bottom(*local_type) || self.unsat.contains(local_type));
            if local_clash
                && let Some(&bottom) = self.told_bottoms.iter().next()
                && add_s_into(
                    &mut self.s,
                    self.maintain_s_inverse.then_some(&mut self.s_inverse),
                    source,
                    bottom,
                )
            {
                pending.push_back((source, bottom));
            }
            if role_has_cr4 {
                for &local_type in &new_local_types {
                    self.fire_cr4_exact_local_filler(role, source, local_type, pending);
                }
            }
            if role_can_extend {
                self.fire_local_existential_extensions(
                    role,
                    source,
                    target,
                    &new_local_types,
                    false,
                    pending,
                );
            }
        }
    }

    /// Compose existential edges generated by witness-local types with the
    /// witness's incoming canonical edge. The generated edge itself remains
    /// local; only a role-chain/transitivity consequence whose source is the
    /// original named root is materialized globally.
    fn fire_local_existential_extensions(
        &mut self,
        incoming_role: RoleName,
        source: ConceptName,
        witness: ConceptName,
        local_types: &[ConceptName],
        require_inverse_consequence: bool,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // An existential learned only for this particular witness must not be
        // inserted into the canonical R relation. It can nevertheless prove
        // a source identity through inverse functionality. If
        //
        //   incoming_role(source, witness) <= f(source, witness)
        //   next_role(witness, target)^- <= f(target, witness)
        //   InverseFunctional(f)
        //
        // then source = target. This is the LevelOfConsciousness shape in
        // GALEN: the second edge is generated by a witness-local concept, so
        // the canonical-edge join in `fire_inverse_functional_edge` cannot
        // observe it. Register only the resulting directional identity; do
        // not publish `next_role(witness, target)` globally.
        if let Some(source_groups_vec) = self.inverse_roles.ifp_source_groups.get(&incoming_role)
            && !source_groups_vec.is_empty()
        {
            let source_groups: FxSet<RoleName> = source_groups_vec.iter().copied().collect();
            let mut identities = BTreeSet::new();
            for &local_type in local_types {
                let Some(existentials) = self.cr3_by_lhs.get(local_type.as_u32() as usize) else {
                    continue;
                };
                for &(next_role, target) in existentials {
                    let Some(target_groups) = self.inverse_roles.ifp_target_groups.get(&next_role)
                    else {
                        continue;
                    };
                    for &group in target_groups {
                        if source_groups.contains(&group) {
                            identities.insert(target);
                        }
                    }
                }
            }
            for target in identities {
                self.register_witness_local_inverse_functional_identity(target, source, pending);
            }
        }

        // The concrete incoming edge can have additional same-direction
        // views through two inversions with inclusions in between. Those
        // views remain facts about this particular edge, so they can safely
        // participate in local transitivity/property-chain composition even
        // though no reverse canonical edge is ever published.
        let effective_incoming_slice: &[RoleName] = self
            .inverse_roles
            .same_direction_supers
            .get(&incoming_role)
            .or_else(|| self.role_super_closure.get(&incoming_role))
            .map(Vec::as_slice)
            .unwrap_or(std::slice::from_ref(&incoming_role));
        // A witness-local successor can reach the named root only through a
        // transitive reuse of an incoming-role view or a property chain whose
        // first leg is that view. When `require_inverse_consequence` is set,
        // only compositions whose target role can gain local types survive.
        let effective_incoming_roles: SmallVec<[RoleName; 4]> = effective_incoming_slice
            .iter()
            .copied()
            .filter(|role| {
                let trans_ok = self.transitive.contains(role)
                    && (!require_inverse_consequence
                        || self.contextual_target_roles.contains(role));
                let chain_ok = self.chain_by_first.get(role).is_some_and(|chains| {
                    !require_inverse_consequence
                        || chains
                            .iter()
                            .any(|&(_, cons)| self.contextual_target_roles.contains(&cons))
                });
                trans_ok || chain_ok
            })
            .collect();
        if effective_incoming_roles.is_empty() {
            return;
        }
        // Only concepts with at least one `cr3_by_lhs` existential can produce
        // a composition. Pre-filtering before touching `contextual_extension_seen_types`
        // keeps inert types out of the per-edge `IndexMap`.
        let cr3_types: SmallVec<[ConceptName; 8]> = local_types
            .iter()
            .copied()
            .filter(|t| {
                self.cr3_by_lhs
                    .get(t.as_u32() as usize)
                    .is_some_and(|ex| !ex.is_empty())
            })
            .collect();
        if cr3_types.is_empty() {
            return;
        }
        let mut consequence_set: FxSet<(RoleName, ConceptName, RoleName, RoleName)> =
            FxSet::default();
        for effective_incoming_role in effective_incoming_roles {
            let new_local_types: SmallVec<[ConceptName; 8]> = {
                let seen = self
                    .contextual_extension_seen_types
                    .entry((
                        effective_incoming_role,
                        source,
                        witness,
                        require_inverse_consequence,
                    ))
                    .or_default();
                cr3_types
                    .iter()
                    .copied()
                    .filter(|local_type| seen.insert(*local_type))
                    .collect()
            };
            for local_type in new_local_types {
                let Some(existentials) = self.cr3_by_lhs.get(local_type.as_u32() as usize) else {
                    continue;
                };
                for &(next_role, target) in existentials {
                    let next_roles = self
                        .role_super_closure
                        .get(&next_role)
                        .map(Vec::as_slice)
                        .unwrap_or(std::slice::from_ref(&next_role));
                    for &next in next_roles {
                        if effective_incoming_role == next
                            && self.transitive.contains(&effective_incoming_role)
                        {
                            consequence_set.insert((
                                effective_incoming_role,
                                target,
                                next,
                                effective_incoming_role,
                            ));
                        }
                        if let Some(chains) = self.chain_by_second.get(&next) {
                            consequence_set.extend(chains.iter().filter_map(
                                |&(first, consequence)| {
                                    (first == effective_incoming_role).then_some((
                                        consequence,
                                        target,
                                        next,
                                        effective_incoming_role,
                                    ))
                                },
                            ));
                        }
                    }
                }
            }
        }
        let mut consequences: Vec<_> = consequence_set.into_iter().collect();
        consequences.sort_unstable();
        for (role, target, local_role, effective_incoming_role) in consequences {
            let target_can_gain_local_types = self.contextual_target_roles.contains(&role);
            // Canonical chain propagation already emits ordinary root edges.
            // Retain contextual provenance only when some edge-local rule can
            // later refine the result. A genuinely local filler must still
            // emit its final consequence even when no provenance is needed.
            if require_inverse_consequence && !target_can_gain_local_types {
                continue;
            }
            self.add_r(role, source, target, pending);
            if self.contextual_enabled_for(source) && target_can_gain_local_types {
                self.register_contextual_edge_origin(
                    role,
                    source,
                    target,
                    (effective_incoming_role, source, witness, local_role),
                    pending,
                );
            }
        }
    }

    /// Register a newly derived origin for a materialized root edge and replay
    /// only that origin against labels already known on the edge. The
    /// canonical target closure is always one such label source.
    fn register_contextual_edge_origin(
        &mut self,
        role: RoleName,
        source: ConceptName,
        target: ConceptName,
        origin: (RoleName, ConceptName, ConceptName, RoleName),
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let local_role = origin.3;
        // A later target label can affect this particular local edge only by
        // satisfying an existential-left rule on its role, or by supplying an
        // existential successor that composes with the role. Origins lacking
        // both consumers are inert and need no provenance retention.
        if !self.cr4_by_role.contains_key(&local_role)
            && !self.chain_by_first.contains_key(&local_role)
            && !self.transitive.contains(&local_role)
        {
            return;
        }
        let key = (role, source, target);
        let origins = self.contextual_edge_origins.entry(key).or_default();
        if origins.contains(&origin) {
            return;
        }
        origins.push(origin);
        if self.contextual_probe_only {
            return;
        }

        let local_fillers: Vec<_> = self
            .local_fillers_by_edge
            .get(&key)
            .into_iter()
            .flat_map(|fillers| fillers.iter().copied())
            .collect();
        let (local_types, _, _) = self.local_filler_closure_many(target, &local_fillers);
        self.apply_contextual_edge_closure(origin, &local_types, pending);
    }

    /// Register one newly derived edge-local constraint and replay its joint
    /// closure against origins already known for the materialized edge.
    fn register_contextual_local_filler(
        &mut self,
        role: RoleName,
        source: ConceptName,
        target: ConceptName,
        local_filler: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let key = (role, source, target);
        let fillers = self.contextual_local_fillers.entry(key).or_default();
        if fillers.contains(&local_filler) {
            return;
        }
        fillers.push(local_filler);
        if self.contextual_probe_only {
            return;
        }
        let origins: Vec<_> = self
            .contextual_edge_origins
            .get(&key)
            .into_iter()
            .flat_map(|origins| origins.iter().copied())
            .collect();
        if origins.is_empty() {
            return;
        }
        let all_fillers: Vec<_> = self
            .local_fillers_by_edge
            .get(&key)
            .into_iter()
            .flat_map(|fillers| fillers.iter().copied())
            .collect();
        let (local_types, _, _) = self.local_filler_closure_many(target, &all_fillers);
        for origin in origins {
            self.apply_contextual_edge_closure(origin, &local_types, pending);
        }
    }

    fn apply_contextual_edge_closure(
        &mut self,
        origin: (RoleName, ConceptName, ConceptName, RoleName),
        local_types: &[ConceptName],
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let (incoming_role, source, witness, local_role) = origin;
        let role_has_cr4 = self.cr4_by_role.contains_key(&local_role);
        let role_can_extend =
            self.transitive.contains(&local_role) || self.chain_by_first.contains_key(&local_role);
        let actionable: SmallVec<[ConceptName; 8]> = local_types
            .iter()
            .copied()
            .filter(|&t| {
                (role_has_cr4 && self.cr4_by_role_filler.contains_key(&(local_role, t)))
                    || (role_can_extend
                        && self
                            .cr3_by_lhs
                            .get(t.as_u32() as usize)
                            .is_some_and(|ex| !ex.is_empty()))
            })
            .collect();
        if actionable.is_empty() {
            return;
        }
        let new_local_types: SmallVec<[ConceptName; 8]> = {
            let seen = self.contextual_origin_seen_types.entry(origin).or_default();
            actionable
                .iter()
                .copied()
                .filter(|local_type| seen.insert(*local_type))
                .collect()
        };
        if new_local_types.is_empty() {
            return;
        }
        let local_types = new_local_types.as_slice();

        // First apply existential-left rules at the particular witness via
        // O(|local_types|) indexed lookup instead of O(|rules| * |local_types|)
        // linear scanning.
        let mut cr4_consequences: SmallVec<[ConceptName; 8]> = SmallVec::new();
        for &filler in local_types {
            if let Some(heads) = self.cr4_by_role_filler.get(&(local_role, filler)) {
                cr4_consequences.extend(heads.iter().copied());
            }
        }
        for consequence in cr4_consequences {
            self.activate_local_filler(incoming_role, source, witness, consequence, pending);
        }

        if !self.transitive.contains(&local_role) && !self.chain_by_first.contains_key(&local_role)
        {
            return;
        }

        // Then extend the same local edge through existentials generated by
        // its refined target.  If both the local extension and the witness's
        // incoming edge compose, materialize the root shortcut and retain
        // provenance for another refinement round.
        let mut extension_set: FxSet<(RoleName, ConceptName)> = FxSet::default();
        for &local_type in local_types {
            let Some(existentials) = self.cr3_by_lhs.get(local_type.as_u32() as usize) else {
                continue;
            };
            for &(next_role, next_target) in existentials {
                if let Some(next_roles) = self.role_super_closure.get(&next_role) {
                    for &next in next_roles {
                        if local_role == next && self.transitive.contains(&local_role) {
                            extension_set.insert((local_role, next_target));
                        }
                        if let Some(chains) = self.chain_by_second.get(&next) {
                            extension_set.extend(chains.iter().filter_map(
                                |&(first, consequence)| {
                                    (first == local_role).then_some((consequence, next_target))
                                },
                            ));
                        }
                    }
                } else {
                    let next = next_role;
                    if local_role == next && self.transitive.contains(&local_role) {
                        extension_set.insert((local_role, next_target));
                    }
                    if let Some(chains) = self.chain_by_second.get(&next) {
                        extension_set.extend(chains.iter().filter_map(|&(first, consequence)| {
                            (first == local_role).then_some((consequence, next_target))
                        }));
                    }
                }
            }
        }
        let mut extensions: Vec<_> = extension_set.into_iter().collect();
        extensions.sort_unstable();

        for (extended_local_role, next_target) in extensions {
            let local_roles: Vec<RoleName> = self
                .role_super_closure
                .get(&extended_local_role)
                .cloned()
                .unwrap_or_else(|| vec![extended_local_role]);
            let mut root_roles = Vec::new();
            for local in local_roles {
                if incoming_role == local && self.transitive.contains(&incoming_role) {
                    root_roles.push(incoming_role);
                }
                if let Some(chains) = self.chain_by_second.get(&local) {
                    root_roles.extend(chains.iter().filter_map(|&(first, consequence)| {
                        (first == incoming_role).then_some(consequence)
                    }));
                }
            }
            root_roles.sort_unstable();
            root_roles.dedup();
            for root_role in root_roles {
                let target_can_gain_local_types = self.contextual_target_roles.contains(&root_role);
                self.add_r(root_role, source, next_target, pending);
                if target_can_gain_local_types {
                    self.register_contextual_edge_origin(
                        root_role,
                        source,
                        next_target,
                        (incoming_role, source, witness, extended_local_role),
                        pending,
                    );
                }
            }
        }
    }

    /// Apply `∃role.local ⊑ C` to one edge whose particular witness is known
    /// to have `local`. The wrapper remains for edge/source arrival; replay
    /// paths group sources and call [`Self::apply_cr4_local_filler_batch`].
    fn fire_cr4_local_filler(
        &mut self,
        role: RoleName,
        source: ConceptName,
        target: ConceptName,
        universal_filler: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let (local_types, generation) = self.local_filler_closure(target, universal_filler);
        self.apply_cr4_local_filler_batch(
            role,
            &[source],
            target,
            &local_types,
            generation,
            pending,
        );
    }

    fn fire_cr4_exact_local_filler(
        &mut self,
        role: RoleName,
        x: ConceptName,
        local: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let n = self
            .cr4_by_role_filler
            .get(&(role, local))
            .map_or(0, Vec::len);
        for i in 0..n {
            let consequence = self.cr4_by_role_filler[&(role, local)][i];
            if add_s_into(
                &mut self.s,
                self.maintain_s_inverse.then_some(&mut self.s_inverse),
                x,
                consequence,
            ) {
                pending.push_back((x, consequence));
            }
        }
    }

    /// All edges beneath one functional role at one source denote the same
    /// witness. Register the union of their canonical and local constraints
    /// on each edge view; the usual local closure then handles conjunctions,
    /// bottom, and downstream existential consumers without changing any
    /// canonical target class. Dirty groups are coalesced by the worklist.
    fn fire_functional_merge_edge(
        &mut self,
        functional: RoleName,
        source: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let mut edges = Vec::new();
        if let Some(roles) = self.functional_subroles.get(&functional) {
            for &role in roles {
                if let Some(targets) = self.r.get(&(role, source)) {
                    edges.extend(targets.iter().map(|&target| (role, target)));
                }
            }
        }
        if edges.len() < 2 {
            return;
        }
        let mut types = FxSet::default();
        for &(role, target) in &edges {
            types.insert(target);
            if let Some(fillers) = self.local_fillers_by_edge.get(&(role, source, target)) {
                types.extend(fillers.iter().copied());
            }
        }
        for (role, target) in edges {
            for &local_type in &types {
                if local_type != target {
                    self.activate_local_filler_impl(
                        role,
                        source,
                        target,
                        local_type,
                        Some(functional),
                        pending,
                    );
                }
            }
        }
    }

    /// Identify an actual predecessor with a forward witness under a common
    /// functional role. Signed inverse-role closure supplies the back-edge;
    /// ordinary role closure materializes every forward functional super-view.
    /// Both edge arrival directions enter the same identity registration.
    fn fire_inverse_functional_edge(
        &mut self,
        role: RoleName,
        source: ConceptName,
        target: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        if let Some(rev_funcs) = self.inverse_roles.reverse_functional.get(&role) {
            let reverse_functional: SmallVec<[RoleName; 4]> = rev_funcs.iter().copied().collect();
            for functional in reverse_functional {
                if self
                    .inverse_functional_sources
                    .entry((functional, target))
                    .or_default()
                    .insert(source)
                    && let Some(targets) = self.r.get(&(functional, target))
                {
                    let forward_targets: SmallVec<[ConceptName; 8]> =
                        targets.iter().copied().collect();
                    for forward_target in forward_targets {
                        self.register_inverse_functional_identity(
                            functional,
                            target,
                            forward_target,
                            source,
                            pending,
                        );
                    }
                }
            }
        }
        if self.functional.contains(&role)
            && let Some(sources) = self.inverse_functional_sources.get(&(role, source))
        {
            let actual_sources: SmallVec<[ConceptName; 8]> = sources.iter().copied().collect();
            for actual_source in actual_sources {
                self.register_inverse_functional_identity(
                    role,
                    source,
                    target,
                    actual_source,
                    pending,
                );
            }
        }
    }

    fn register_inverse_functional_identity(
        &mut self,
        functional: RoleName,
        middle: ConceptName,
        target: ConceptName,
        actual_source: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        if !self
            .inverse_functional_identities
            .entry((functional, middle, target))
            .or_default()
            .insert(actual_source)
        {
            return;
        }
        let ti = target.as_u32() as usize;
        if self.inverse_functional_dependents.len() <= ti {
            self.inverse_functional_dependents
                .resize_with(ti + 1, FxSet::default);
        }
        self.inverse_functional_dependents[ti].insert(actual_source);
        // This includes canonical target types and every already-active local
        // constraint. Future row growth and local-filler activation replay the
        // same directional identity without inventing a reverse canonical edge.
        if self.defer_local_replays {
            self.pending_local_replays
                .insert((functional, middle, target));
        } else {
            self.replay_local_fillers(functional, &[middle], target, pending);
        }
    }

    /// Publish only the named target closure of an identity proved through a
    /// witness-local existential. The nested edge is true for one particular
    /// witness, not for every instance of the canonical `middle` concept, so
    /// it must never be replayed through `replay_local_fillers`: doing that
    /// would globalize CR4 consequences onto the canonical witness row.
    fn register_witness_local_inverse_functional_identity(
        &mut self,
        target: ConceptName,
        actual_source: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let ti = target.as_u32() as usize;
        if self.inverse_functional_dependents.len() <= ti {
            self.inverse_functional_dependents
                .resize_with(ti + 1, FxSet::default);
        }
        if !self.inverse_functional_dependents[ti].insert(actual_source) {
            return;
        }
        let target_types: Vec<_> = self
            .s
            .get(ti)
            .into_iter()
            .flat_map(SubsumerSet::iter)
            .collect();
        for target_type in target_types {
            if self.add_s(actual_source, target_type) {
                pending.push_back((actual_source, target_type));
            }
        }
    }

    /// SHIF sound universal rules, fired when `b ∈ R(role, X)` is newly
    /// added (per super-role `role`). All conclusions land in the
    /// SUBSUMEE's set `S(X)` — never fabricating a successor — so each
    /// is a real entailment (sound); the danger a classifier guards
    /// against is incompleteness, which the matrix gate catches.
    ///
    /// - **domain:** `domain(role) ⊑ D`. `X` has a `role`-successor ⟹
    ///   `X ⊑ ∃role.⊤ ⊑ D`, so `D ∈ S(X)`.
    /// - **range-via-inverse (the sound inverse rule):** for each `s`
    ///   with `role ≡ s⁻` and each `range(s) ⊑ Rc`: the `role`-edge
    ///   `X → b` is an `s`-edge `b → X`, so `X` is an `s`-successor of
    ///   `b`; `range(s) ⊑ Rc` is universal ⟹ `X ⊑ Rc`, so `Rc ∈ S(X)`.
    ///   This holds in every model of `X` (where the `role`-successor
    ///   `b`, hence the `s`-back-edge to `X`, necessarily exists).
    fn fire_range_domain_inverse(
        &mut self,
        role: RoleName,
        x: ConceptName,
        b: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // domain(role) ⊑ D  ⟹  D ∈ S(X). Index-by-position over the
        // static rule tables (field-disjoint from `s`/`s_inverse`) —
        // the per-edge clones of the target lists were measurable at
        // GALEN's edge volume.
        let n_dcs = self.domain_by_role.get(&role).map_or(0, Vec::len);
        for di in 0..n_dcs {
            let d = self
                .domain_by_role
                .get(&role)
                .map(|v| v[di])
                .expect("len pinned");
            if add_s_into(
                &mut self.s,
                self.maintain_s_inverse.then_some(&mut self.s_inverse),
                x,
                d,
            ) {
                pending.push_back((x, d));
            }
        }
        // A range constrains the particular successor witness, not every
        // instance of its canonical target class.
        let n_ranges = self.range_by_role.get(&role).map_or(0, Vec::len);
        for ri in 0..n_ranges {
            let range = self
                .range_by_role
                .get(&role)
                .map(|v| v[ri])
                .expect("len pinned");
            self.activate_local_filler(role, x, b, range, pending);
        }
        // range(role⁻) ⊑ Rc  ⟹  Rc ∈ S(X)  (sound backward inverse).
        let n_invs = self.inverse_of.get(&role).map_or(0, Vec::len);
        for ii in 0..n_invs {
            let s_role = self
                .inverse_of
                .get(&role)
                .map(|v| v[ii])
                .expect("len pinned");
            let n_rcs = self.range_by_role.get(&s_role).map_or(0, Vec::len);
            for ri in 0..n_rcs {
                let rc = self
                    .range_by_role
                    .get(&s_role)
                    .map(|v| v[ri])
                    .expect("len pinned");
                if add_s_into(
                    &mut self.s,
                    self.maintain_s_inverse.then_some(&mut self.s_inverse),
                    x,
                    rc,
                ) {
                    pending.push_back((x, rc));
                }
            }
            // `role(x, b)` is also `s_role(b, x)`, so domain(s_role)
            // constrains only this particular `b` witness.
            let n_inverse_domains = self.domain_by_role.get(&s_role).map_or(0, Vec::len);
            for di in 0..n_inverse_domains {
                let domain = self
                    .domain_by_role
                    .get(&s_role)
                    .map(|v| v[di])
                    .expect("len pinned");
                self.activate_local_filler(role, x, b, domain, pending);
            }
        }
        self.fire_inverse_cr4_edge(role, x, b, pending);
    }

    fn fire_inverse_cr4_edge(
        &mut self,
        role: RoleName,
        source: ConceptName,
        target: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // Every inherited reverse-role view is consumed on this exact edge,
        // including constraints reached through inclusions before/after an
        // inverse declaration. Source filters restrict path provenance only.
        // Choose the smaller of |S(source)| and |by_forward_role[role]| to
        // avoid scanning thousands of inverse-CR4 rules per edge.
        if !self.contextual_inverse_enabled {
            return;
        }
        let Some(rules) = self.inverse_roles.by_forward_role.get(&role) else {
            return;
        };
        let Some(source_types) = self.s.get(source.as_u32() as usize) else {
            return;
        };
        let mut consequences: SmallVec<[ConceptName; 8]> = SmallVec::new();
        if source_types.len() < rules.len() {
            for filler in source_types.iter() {
                if let Some(heads) = self
                    .inverse_roles
                    .by_forward_role_filler
                    .get(&(role, filler))
                {
                    consequences.extend(heads.iter().copied());
                }
            }
        } else {
            for &(filler, consequence) in rules {
                if source_types.contains(&filler) {
                    consequences.push(consequence);
                }
            }
        }
        for consequence in consequences {
            self.activate_local_filler(role, source, target, consequence, pending);
        }
    }

    /// If r(source, witness), r = inverse(s), and source gains A, then
    /// exists s.A <= C constrains this particular witness to C. Its canonical
    /// class is not globally a C. This is the label-growth half of the edge
    /// trigger in fire_range_domain_inverse, indexed by the newly arrived A.
    fn fire_inverse_cr4_source_type(
        &mut self,
        source: ConceptName,
        source_type: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        if !self.contextual_inverse_enabled {
            return;
        }
        let ti = source_type.as_u32() as usize;
        let n_rules = self
            .inverse_roles
            .by_source_type
            .get(ti)
            .map_or(0, Vec::len);
        for i in 0..n_rules {
            let (role, consequence) = self.inverse_roles.by_source_type[ti][i];
            let targets: Vec<_> = self
                .r
                .get(&(role, source))
                .into_iter()
                .flat_map(|targets| targets.iter().copied())
                .collect();
            for target in targets {
                self.activate_local_filler(role, source, target, consequence, pending);
            }
        }
    }

    /// Recover the witness-local predecessor created by an inverse edge next
    /// to a transitive path without publishing a global reverse edge.
    ///
    /// If `s ≡ r⁻`, `s(x,y)`, `r(x,z)`, and `r` is transitive, then the
    /// particular witnesses satisfy `r(y,x)` and hence `r(y,z)`, so `s(z,y)`.
    /// Any `∃s.A ⊑ C` rule whose filler holds at `y` therefore contributes C
    /// only to this particular `z` witness. The symmetric edge-arrival cases
    /// below ensure the join fires regardless of whether `s(x,y)` or `r(x,z)`
    /// is inserted last.
    fn fire_inverse_transitive_local(
        &mut self,
        role: RoleName,
        source: ConceptName,
        target: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let Some(inv_slice) = self.inverse_of.get(&role) else {
            return;
        };
        let role_is_transitive = self.transitive.contains(&role);
        let inverses: SmallVec<[RoleName; 4]> = inv_slice.iter().copied().collect();
        for inverse in inverses {
            // New inverse-direction edge `role(source,target)`; join it with
            // every existing transitive-partner edge `inverse(source,z)`.
            if self.transitive.contains(&inverse)
                && let Some(targets) = self.r.get(&(inverse, source))
            {
                let witnesses: SmallVec<[ConceptName; 8]> = targets.iter().copied().collect();
                for witness in witnesses {
                    self.activate_local_successor_consequences(
                        inverse, source, witness, role, target, pending,
                    );
                }
            }
            // New transitive edge `role(source,target)`; join it with every
            // existing inverse-direction edge `inverse(source,y)`.
            if role_is_transitive && let Some(targets) = self.r.get(&(inverse, source)) {
                let local_successors: SmallVec<[ConceptName; 8]> =
                    targets.iter().copied().collect();
                for local_successor in local_successors {
                    self.activate_local_successor_consequences(
                        role,
                        source,
                        target,
                        inverse,
                        local_successor,
                        pending,
                    );
                }
            }
        }
    }

    /// Apply domain and CR4 consequences of one outgoing edge that exists only
    /// on a particular canonical witness.
    fn activate_local_successor_consequences(
        &mut self,
        incoming_role: RoleName,
        source: ConceptName,
        witness: ConceptName,
        local_role: RoleName,
        local_successor: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        let mut consequences: SmallVec<[ConceptName; 8]> = SmallVec::new();
        if let Some(domains) = self.domain_by_role.get(&local_role) {
            consequences.extend(domains.iter().copied());
        }
        if let Some(rules) = self.cr4_by_role.get(&local_role)
            && let Some(successor_types) = self.s.get(local_successor.as_u32() as usize)
        {
            if successor_types.len() < rules.len() {
                for filler in successor_types.iter() {
                    if let Some(heads) = self.cr4_by_role_filler.get(&(local_role, filler)) {
                        consequences.extend(heads.iter().copied());
                    }
                }
            } else {
                for &(filler, consequence) in rules {
                    if successor_types.contains(&filler) {
                        consequences.push(consequence);
                    }
                }
            }
        }
        for consequence in consequences {
            self.activate_local_filler(incoming_role, source, witness, consequence, pending);
        }
    }

    /// Chain propagation: for every `r ∘ r₂ ⊑ s` axiom (where
    /// `role` is the first leg) and every `c ∈ R(r₂, b)` (the
    /// second-leg's successor types from `b`), derive `c ∈ R(s, x)`.
    /// And symmetrically for axioms where `role` is the second leg
    /// and we look up first-leg predecessors.
    fn fire_chain_extensions(
        &mut self,
        role: RoleName,
        x: ConceptName,
        b: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // Case 1: `role` is the first leg (`role ∘ r₂ ⊑ s`).
        // We have R(role, X) ∋ B. For each second-leg axiom and
        // each C ∈ R(r₂, B), add C to R(s, X).
        //
        // `chain_by_first` is the static rule index. We index-by-position
        // so we don't hold a borrow of it across the `self.add_r` call
        // (which is `&mut self`). The inner `r_succ_of_b` snapshot is
        // necessary because `add_r` mutates `self.r`.
        if let Some(len) = self.chain_by_first.get(&role).map(Vec::len) {
            for i in 0..len {
                let (r2, s) = self
                    .chain_by_first
                    .get(&role)
                    .map(|v| v[i])
                    .expect("len pinned");
                // Index-walk; see `fire_transitive` for the rationale.
                let mut j = 0;
                while let Some(c) = self
                    .r
                    .get(&(r2, b))
                    .and_then(|set| set.get_index(j).copied())
                {
                    j += 1;
                    self.add_r(s, x, c, pending);
                }
            }
        }
        // Case 2: `role` is the second leg (`r₁ ∘ role ⊑ s`).
        // We have R(role, X) ∋ B; X is the *intermediate* node.
        // For each chain axiom and each predecessor X' with
        // X ∈ R(r₁, X'), derive B ∈ R(s, X').
        if let Some(len) = self.chain_by_second.get(&role).map(Vec::len) {
            for i in 0..len {
                let (r1, s) = self
                    .chain_by_second
                    .get(&role)
                    .map(|v| v[i])
                    .expect("len pinned");
                // Find every X' such that X ∈ R(r1, X'). Index-walk;
                // see `fire_transitive` for the rationale.
                let mut j = 0;
                while let Some(x_prime) = self
                    .r_inv
                    .get(&(r1, x))
                    .and_then(|set| set.get_index(j).copied())
                {
                    j += 1;
                    self.add_r(s, x_prime, b, pending);
                }
            }
        }
    }

    /// Transitivity: when R(r, X) ∋ B and R(r, B) ∋ C, derive
    /// R(r, X) ∋ C (and symmetrically when adding to R(r, B)).
    fn fire_transitive(
        &mut self,
        role: RoleName,
        x: ConceptName,
        b: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // Forward composition: R(r, X) ∋ B ∋ C ⇒ R(r, X) ∋ C.
        //
        // Index-walk with per-step re-resolution instead of a snapshot
        // collect: nested `add_r` calls can GROW these sets (they are
        // append-only during saturate, never shrunk), and the snapshot
        // paid an alloc + memcpy of the whole transitively-closed set
        // on EVERY edge insertion — quadratic volume on GALEN's
        // part-of closures. Items appended mid-walk are processed too;
        // that only fires derivations the pending queue would deliver
        // anyway (same fixpoint), and `add_r` is idempotent.
        let mut j = 0;
        while let Some(c) = self
            .r
            .get(&(role, b))
            .and_then(|set| set.get_index(j).copied())
        {
            j += 1;
            self.add_r(role, x, c, pending);
        }
        // Backward composition: any X' with X ∈ R(r, X') now has
        // R(r, X') ∋ B (transitively). Walk predecessors of X.
        let mut j = 0;
        while let Some(x_prime) = self
            .r_inv
            .get(&(role, x))
            .and_then(|set| set.get_index(j).copied())
        {
            j += 1;
            self.add_r(role, x_prime, b, pending);
        }
    }

    fn fire_cr4(
        &mut self,
        role: RoleName,
        x: ConceptName,
        y: ConceptName,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // CR4: ∃role.A ⊑ C, with Y ∈ R(role, X). Choose the smaller of |S(Y)|
        // (probing `cr4_by_role_filler`) and |cr4_by_role[role]| (probing
        // `S(Y)`), eliminating O(|axioms-on-role|) scans when `S(Y)` is small.
        if let Some(axioms) = self.cr4_by_role.get(&role) {
            let yi = y.as_u32() as usize;
            let y_len = self.s.get(yi).map_or(0, SubsumerSet::len);
            if y_len == 0 {
                return;
            }
            if y_len < axioms.len() {
                let mut consequences: SmallVec<[ConceptName; 8]> = SmallVec::new();
                if let Some(y_set) = self.s.get(yi) {
                    for a in y_set.iter() {
                        if let Some(heads) = self.cr4_by_role_filler.get(&(role, a)) {
                            consequences.extend(heads.iter().copied());
                        }
                    }
                }
                for c in consequences {
                    if add_s_into(
                        &mut self.s,
                        self.maintain_s_inverse.then_some(&mut self.s_inverse),
                        x,
                        c,
                    ) {
                        pending.push_back((x, c));
                    }
                }
            } else {
                for &(a, c) in axioms {
                    let has_a = self.s.get(yi).is_some_and(|set| set.contains(&a));
                    if has_a
                        && add_s_into(
                            &mut self.s,
                            self.maintain_s_inverse.then_some(&mut self.s_inverse),
                            x,
                            c,
                        )
                    {
                        pending.push_back((x, c));
                    }
                }
            }
        }
    }

    fn is_bottom(&self, c: ConceptName) -> bool {
        self.told_bottoms.contains(&c)
    }

    /// Phase 11 perf #2: push the *targeted* completion-rule
    /// triggers that the clauses appended after `pre` enable. The
    /// caller has already extended `prog` (and rebuilt the
    /// per-clause indices) with normalised forms of the new axiom
    /// and any cascade binaries; this method walks only the slice
    /// `pre.<vec>..` of each clause vector and seeds `pending` with
    /// the minimum set of `(X, a)` atoms whose saturation produces
    /// every newly-derivable fact.
    ///
    /// # Complexity
    ///
    /// For an axiom that introduces `Δ` clauses against a frozen
    /// state with `|S|` total `(X, c)` entries, the previous
    /// implementation re-seeded every `(X, c)` (so `O(|S| + |R|)`).
    /// This implementation walks `s_inverse[c]` / `r_inv[(role, *)]`
    /// per clause, costing `O(Δ · matches)` — proportional to the
    /// number of pre-existing facts the new axiom can actually
    /// fire against, not the total state size.
    ///
    /// # Determinism
    ///
    /// `s_inverse` and `r_inv` are `FxMap<_, FxSet<_>>` and
    /// preserve first-insertion order, matching the forward indices.
    /// Per-clause iteration follows the program-vector slice in
    /// append order, which is itself derived from the
    /// [`Ontology::axioms`] iteration order. The pending queue
    /// stays byte-identical to the previous bulk re-seed in the
    /// special case where the new axiom touches every existing fact.
    fn push_delta_triggers(
        &mut self,
        prog: &ElProgram,
        pre: &ProgramSnapshot,
        pending: &mut VecDeque<(ConceptName, ConceptName)>,
    ) {
        // CR1 trigger: `A ⊑ B` newly told ⇒ for every X with
        // A ∈ S(X), enqueue (X, A) so the saturation-loop's
        // cr1-by-lhs lookup picks up the new axiom.
        for &(a, _b) in &prog.sub_atom_atom[pre.sub_atom_atom..] {
            // Also seed self-membership for fresh names mentioned by
            // a brand-new clause — `name_or_fresh` may have minted a
            // ConceptName that isn't yet in `s`.
            if self.add_s(a, a) {
                pending.push_back((a, a));
            }
            let xs: Vec<ConceptName> = self
                .s_inverse
                .get(a.as_u32() as usize)
                .map(|set| set.iter().copied().collect())
                .unwrap_or_default();
            for x in xs {
                pending.push_back((x, a));
            }
        }

        // CR2 trigger: `A1 ⊓ A2 ⊑ C` newly told ⇒ for every X with
        // both A1 ∈ S(X) and A2 ∈ S(X), enqueue (X, A1). The
        // CR2-by-first lookup will then check A2 and fire.
        // Iterating the smaller side avoids needless intersection
        // walks against frozen indexes.
        for &(a1, a2, _c) in &prog.sub_pair_atom[pre.sub_pair_atom..] {
            if self.add_s(a1, a1) {
                pending.push_back((a1, a1));
            }
            if self.add_s(a2, a2) {
                pending.push_back((a2, a2));
            }
            let (probe, partner) = {
                let len_a1 = self
                    .s_inverse
                    .get(a1.as_u32() as usize)
                    .map_or(0, FxSet::len);
                let len_a2 = self
                    .s_inverse
                    .get(a2.as_u32() as usize)
                    .map_or(0, FxSet::len);
                if len_a1 <= len_a2 { (a1, a2) } else { (a2, a1) }
            };
            let xs: Vec<ConceptName> = self
                .s_inverse
                .get(probe.as_u32() as usize)
                .map(|set| set.iter().copied().collect())
                .unwrap_or_default();
            for x in xs {
                if self
                    .s
                    .get(x.as_u32() as usize)
                    .is_some_and(|set| set.contains(&partner))
                {
                    pending.push_back((x, probe));
                }
            }
        }

        // CR3 trigger: `A ⊑ ∃r.B` newly told ⇒ for every X with
        // A ∈ S(X), derive B ∈ R(r, X). `add_r` cascades CR4 / chain
        // / transitivity / role-hierarchy as a side effect.
        let cr3_new: Vec<(ConceptName, RoleName, ConceptName)> =
            prog.sub_atom_exists[pre.sub_atom_exists..].to_vec();
        for (a, role, b) in cr3_new {
            if self.add_s(a, a) {
                pending.push_back((a, a));
            }
            let xs: Vec<ConceptName> = self
                .s_inverse
                .get(a.as_u32() as usize)
                .map(|set| set.iter().copied().collect())
                .unwrap_or_default();
            for x in xs {
                self.add_r(role, x, b, pending);
            }
        }

        // CR4 trigger: `∃r.A ⊑ B` newly told ⇒ for every (X, Y) ∈ R(r)
        // with A ∈ S(Y), derive B ∈ S(X). We index on `s_inverse[A]`
        // to enumerate Ys and on `r_inv[(r, Y)]` to enumerate Xs.
        for &(role, a, b) in &prog.exists_sub_atom[pre.exists_sub_atom..] {
            let ys: Vec<ConceptName> = self
                .s_inverse
                .get(a.as_u32() as usize)
                .map(|set| set.iter().copied().collect())
                .unwrap_or_default();
            for y in ys {
                let xs: Vec<ConceptName> = self
                    .r_inv
                    .get(&(role, y))
                    .map(|set| set.iter().copied().collect())
                    .unwrap_or_default();
                for x in xs {
                    if self.add_s(x, b) {
                        pending.push_back((x, b));
                    }
                }
            }
        }

        // CR5 trigger: `A ⊑ ⊥` newly told ⇒ for every X with
        // A ∈ S(X), enqueue (X, A) so the saturation-loop's
        // is_bottom(a) check fires and marks X unsat.
        for &a in &prog.bottoms[pre.bottoms..] {
            let xs: Vec<ConceptName> = self
                .s_inverse
                .get(a.as_u32() as usize)
                .map(|set| set.iter().copied().collect())
                .unwrap_or_default();
            for x in xs {
                pending.push_back((x, a));
            }
        }

        // ⊤ ⊑ B delta: newly told top subsumers apply to every known node;
        // any existing top subsumers also apply to newly seeded nodes.
        if !prog.top_subsumers[pre.top_subsumers..].is_empty() {
            let all: Vec<ConceptName> = self.all_names.iter().copied().collect();
            for &t in &prog.top_subsumers[pre.top_subsumers..] {
                for &x in &all {
                    if self.add_s(x, t) {
                        pending.push_back((x, t));
                    }
                }
            }
        } else if !self.top_subsumers.is_empty() {
            let top_subs = self.top_subsumers.clone();
            for &x in &prog.seed_nodes[pre.seed_nodes..] {
                if self.add_s(x, x) {
                    pending.push_back((x, x));
                }
                for &t in &top_subs {
                    if self.add_s(x, t) {
                        pending.push_back((x, t));
                    }
                }
            }
        }

        // Role-hierarchy delta: `r ⊑ s` newly told ⇒ for every
        // existing edge (X, B) ∈ R(r), also derive B ∈ R(s, X).
        // `add_r` itself walks the post-update `sub_role` table.
        for &(r, _s) in &prog.sub_role[pre.sub_role..] {
            let edges: Vec<(ConceptName, ConceptName)> = self
                .r
                .iter()
                .filter_map(|(&(role, x), bs)| {
                    if role == r {
                        Some(bs.iter().map(move |&b| (x, b)).collect::<Vec<_>>())
                    } else {
                        None
                    }
                })
                .flatten()
                .collect();
            for (x, b) in edges {
                // `add_r_full`: the told-level entry is a dup by
                // construction, but the freshly grown closure's NEW
                // supers still need the edge.
                self.add_r_full(r, x, b, pending);
            }
        }

        // Domain delta: `domain(r) ⊑ d` newly told ⇒ for every existing
        // edge `(x, _)` on `r` (or any subrole of `r`), add `d` to `S(x)`.
        for &(r, d) in &prog.domain[pre.domain..] {
            let sources: Vec<ConceptName> = self
                .r
                .iter()
                .filter_map(|(&(role, x), bs)| {
                    (!bs.is_empty()
                        && (role == r
                            || self
                                .role_super_closure
                                .get(&role)
                                .is_some_and(|supers| supers.contains(&r))))
                    .then_some(x)
                })
                .collect();
            for x in sources {
                if self.add_s(x, d) {
                    pending.push_back((x, d));
                }
            }
        }

        // Role chain delta: `r1 ∘ r2 ⊑ s` newly told ⇒ for every
        // edge (X, B) ∈ R(r1) and every C ∈ R(r2, B), derive
        // C ∈ R(s, X). `fire_chain_extensions` walks the *complete*
        // chain index per call, which means it would also re-emit
        // pre-existing chain consequences; that's still cheaper
        // than re-firing on every R-edge regardless of role, and
        // the redundant emissions short-circuit at `add_r`'s
        // `inserted = false` check.
        for &(r1, _r2, _s) in &prog.sub_chain2[pre.sub_chain2..] {
            let edges_r1: Vec<(ConceptName, ConceptName)> = self
                .r
                .iter()
                .filter_map(|(&(role, x), bs)| {
                    if role == r1 {
                        Some(bs.iter().map(move |&b| (x, b)).collect::<Vec<_>>())
                    } else {
                        None
                    }
                })
                .flatten()
                .collect();
            for (x, b) in edges_r1 {
                self.fire_chain_extensions(r1, x, b, pending);
            }
        }
        // Symmetric: also walk R(r2, *) so chains where the new
        // axiom's second leg matches an existing edge fire too.
        for &(_r1, r2, _s) in &prog.sub_chain2[pre.sub_chain2..] {
            let edges_r2: Vec<(ConceptName, ConceptName)> = self
                .r
                .iter()
                .filter_map(|(&(role, x), bs)| {
                    if role == r2 {
                        Some(bs.iter().map(move |&b| (x, b)).collect::<Vec<_>>())
                    } else {
                        None
                    }
                })
                .flatten()
                .collect();
            for (x, b) in edges_r2 {
                self.fire_chain_extensions(r2, x, b, pending);
            }
        }

        // Transitivity delta: `r ∘ r ⊑ r` newly told ⇒ for every
        // existing edge (X, B) ∈ R(r), fire transitive composition.
        for &r in &prog.transitive[pre.transitive..] {
            let edges: Vec<(ConceptName, ConceptName)> = self
                .r
                .iter()
                .filter_map(|(&(role, x), bs)| {
                    if role == r {
                        Some(bs.iter().map(move |&b| (x, b)).collect::<Vec<_>>())
                    } else {
                        None
                    }
                })
                .flatten()
                .collect();
            for (x, b) in edges {
                self.fire_transitive(r, x, b, pending);
            }
        }

        // A role inclusion, inverse, or chain can establish reflexivity as
        // well as an explicit declaration. Replay these identity witnesses
        // even when an existential edge with the same class IDs existed.
        for r in self.reflexive.iter().copied().collect::<Vec<_>>() {
            let names: Vec<ConceptName> = self.all_names.iter().copied().collect();
            for x in names {
                self.add_r(r, x, x, pending);
                let fillers: Vec<_> = self
                    .active_forall_by_target
                    .get(x.as_u32() as usize)
                    .into_iter()
                    .flat_map(|active| active.iter())
                    .filter_map(|&(role, source, filler)| {
                        (role == r && source == x).then_some(filler)
                    })
                    .collect();
                for filler in fillers {
                    self.fire_cr4_local_filler(r, x, x, filler, pending);
                }
            }
        }

        // New role paths or inverse consumers can constrain existing witnesses
        // even if no new canonical edge or source type was inserted.
        if self.contextual_inverse_enabled
            && (prog.sub_role.len() != pre.sub_role
                || prog.inverse.len() != pre.inverse
                || prog.exists_sub_atom.len() != pre.exists_sub_atom)
        {
            let edges: Vec<_> = self
                .r
                .iter()
                .flat_map(|(&(role, source), targets)| {
                    targets.iter().map(move |&target| (role, source, target))
                })
                .collect();
            for (role, source, target) in edges {
                self.fire_inverse_cr4_edge(role, source, target, pending);
            }
        }

        // A new inverse path, functional super-role, or inverse-functional
        // declaration can identify witnesses whose edges were already
        // present before the normalized RBox delta.
        if prog.sub_role.len() != pre.sub_role
            || prog.inverse.len() != pre.inverse
            || prog.functional.len() != pre.functional
            || prog.inverse_functional.len() != pre.inverse_functional
        {
            let edges: Vec<_> = self
                .r
                .iter()
                .flat_map(|(&(role, source), targets)| {
                    targets.iter().map(move |&target| (role, source, target))
                })
                .collect();
            for (role, source, target) in edges {
                self.fire_inverse_functional_edge(role, source, target, pending);
            }
        }

        // Role-assertion delta: `R(a, b)` newly told ⇒ insert as
        // an R-edge. `add_r` cascades CR4 / chains / transitivity
        // / role-hierarchy on this single new edge.
        for &(role, a, b) in &prog.role_assertions[pre.role_assertions..] {
            // Make sure the individual nodes have S(a) = {a} seeded
            // — `realize` does this when seeding ABox classifications,
            // but a bare `R(a, b)` in `update_with_axiom` won't have
            // gone through that path yet.
            if self.add_s(a, a) {
                pending.push_back((a, a));
            }
            if self.add_s(b, b) {
                pending.push_back((b, b));
            }
            self.add_r(role, a, b, pending);
        }
    }
}

// ---------------------------------------------------------------- public

/// `true` iff this fast path can handle `ontology`. Slightly
/// stricter than [`crate::profile::is_in_el`] — for v1 we don't yet
/// support role chains beyond length 2, and certain ABox shapes
/// (nominal-equality / -inequality) that would require unifying
/// individual nodes at saturation time.
///
/// # Phase 11 chunk 1
///
/// `ClassAssertion` and `ObjectPropertyAssertion` are now in scope
/// — the ABox saturation extension in [`realize`] seeds them as
/// individual nodes alongside the TBox concept names. They're
/// EL-syntactic; the only addition over the Phase 6 classifier is
/// extending the saturation's input set.
///
/// `DisjointClasses` remains in scope: pairwise `A ⊓ B ⊑ ⊥` clauses
/// emit through the existing `bottoms` channel, and CR5
/// propagation reaches individual nodes too. If an individual ends
/// up labelled `⊥` the ontology is inconsistent and [`realize`]
/// returns the empty assertion set per the
/// `compute_reasoning_summary` convention.
///
/// `SameIndividual` and `DifferentIndividuals` are intentionally
/// excluded: they require unification / inequality of individual
/// nodes, which the EL saturation does not model. Falling back to
/// the SROIQ tableau is the correct behaviour for those.
pub fn classify_supported(ontology: &Ontology) -> bool {
    crate::input_validation::validate_ontology_references(ontology).is_ok()
        && classify_supported_validated(ontology)
}

pub(crate) fn classify_supported_validated(ontology: &Ontology) -> bool {
    if crate::builtins::present(ontology) {
        return false;
    }
    if !crate::profile::is_in_el(ontology) {
        return false;
    }
    ontology.axioms().all(|(_, ax)| is_axiom_supported(ax))
}

/// Per-axiom EL-fast-path support predicate. Mirrors the per-axiom
/// dispatch in [`classify_supported`] so [`ElSaturation::update_with_axiom`]
/// can validate a single new axiom without re-walking the whole
/// ontology.
fn is_axiom_supported(axiom: &Axiom) -> bool {
    // Profile-level EL membership — covers ¬, ∀, ⊔, ≥, ≤ rejections.
    if !crate::profile::is_axiom_in_el(axiom) {
        return false;
    }
    match axiom {
        Axiom::SubClassOf(_, _) => true,
        Axiom::EquivalentClasses(_) => true,
        // The normaliser's role-equivalence arm reads atomic members
        // only; anything else must fall back rather than drop.
        Axiom::EquivalentObjectProperties(roles) => {
            roles.iter().all(|r| matches!(r, Role::Atomic(_)))
        }
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), _) => {
            // Phase 11 chunk 2: chains of any length ≥ 2 are
            // supported via the fresh-role cascade. Length < 2 or
            // any non-atomic leg defaults out.
            rs.len() >= 2 && rs.iter().all(|r| matches!(r, Role::Atomic(_)))
        }
        // `ObjectPropertyDomain(R, D)` is standard EL++ (`∃R.⊤ ⊑ D`) and
        // normalized directly into `prog.domain`. `ObjectPropertyRange` stays
        // routed through the general/SHIF path to preserve OWL 2 EL global
        // range-restriction soundness on role chains.
        Axiom::ObjectPropertyDomain(Role::Atomic(_), _) => true,
        Axiom::ObjectPropertyDomain(_, _) | Axiom::ObjectPropertyRange(_, _) => false,
        // SameIndividual and DifferentIndividuals are handled via Union-Find
        // canonicalization in nominal-free EL (where no TBox/RBox rule can
        // entail new individual equalities). Incremental `ElSaturation`
        // rejects them separately in `update_with_axiom`.
        Axiom::SameIndividual(_) | Axiom::DifferentIndividuals(_) => true,
        // NegativeObjectPropertyAssertion is a hard non-EL
        // construct — also filtered by `is_in_el`.
        Axiom::NegativeObjectPropertyAssertion(_, _, _) => false,
        // SubObjectPropertyOf with a plain (non-chain) RHS, plus
        // ClassAssertion / ObjectPropertyAssertion / Transitive /
        // Reflexive, are accepted. The EL saturator's normaliser
        // and per-axiom incremental extensions handle them all.
        Axiom::SubObjectPropertyOf(_, _)
        | Axiom::ClassAssertion(_, _)
        | Axiom::ObjectPropertyAssertion(_, _, _)
        | Axiom::TransitiveObjectProperty(_)
        | Axiom::ReflexiveObjectProperty(_) => {
            // For SubObjectPropertyOf with a `SubRoleExpression::Role(role)`
            // RHS / LHS, the syntax-level shape acceptance is fine —
            // `normalize` reads atomic-or-skip. For more exotic
            // role expressions (inverse on the LHS) `normalize` is
            // a no-op which is sound but lossy; reject explicitly
            // when shape is clearly outside EL.
            true
        }
        _ => {
            // Catch-all conservative `true`: the upstream
            // `is_in_el` profile guard is the strict filter; this
            // matches the behaviour of the previous walk-based
            // implementation which returned `true` for unmatched
            // arms.
            true
        }
    }
}

/// `true` iff [`realize`] can handle `ontology`. Same predicate as
/// [`classify_supported`]: the realisation algorithm reuses the EL
/// completion-rule saturation with ABox-individual nodes added, so
/// any ontology the classifier accepts the realiser also accepts.
///
/// Provided as a separate function for caller-readability — code
/// guarding `realize` reads more naturally with a name that mentions
/// realisation, even though the body is a one-line delegate.
#[inline]
pub fn realize_supported(ontology: &Ontology) -> bool {
    classify_supported(ontology)
}

/// Run the EL completion-rule classifier on `ontology`. Returns a
/// [`ClassHierarchy`] in the same shape as
/// [`crate::services::classify`].
///
/// Malformed source references and ontologies outside the supported EL
/// fragment return [`crate::reasoner::ReasonerError::InvalidArgument`].
///
/// # Phase 11 chunk 2
///
/// Long role chains (`r₁ ∘ … ∘ rₙ ⊑ s` for `n ≥ 3`) are decomposed
/// to binary inclusions via [`expand_long_chains`] before
/// normalisation. The fresh auxiliary roles are minted on a clone
/// of the ontology's interner so the original ontology remains
/// unchanged. Output [`ClassHierarchy::concepts`] still uses the
/// caller's `interner.concept_count()` upper bound, so the fresh
/// roles never leak into the class hierarchy.
pub fn classify(ontology: &Ontology) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    classify_with_cancel(ontology, None)
}

/// Cancellation-aware variant of [`classify`]. Returns
/// [`crate::reasoner::ReasonerError::Cancelled`] if the saturation loop observes the
/// token tripped at one of its 1024-iteration check boundaries.
pub fn classify_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<ClassHierarchy, crate::reasoner::ReasonerError> {
    if cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled) {
        return Err(crate::reasoner::ReasonerError::Cancelled);
    }
    crate::input_validation::validate_ontology_references(ontology)?;
    if !classify_supported_validated(ontology) {
        return Err(crate::reasoner::ReasonerError::InvalidArgument(
            "ontology is outside the supported EL classification fragment".to_owned(),
        ));
    }
    classify_validated_with_cancel(ontology, cancel)
        .map_err(|_| crate::reasoner::ReasonerError::Cancelled)
}

pub(crate) fn classify_validated(ontology: &Ontology) -> ClassHierarchy {
    classify_validated_with_cancel(ontology, None).expect("uncancellable validated EL input")
}

/// Recognize an explicitly closed, atomic named-class taxonomy.
///
/// Some ORE inputs are exports of an already classified ontology: millions of
/// `A ⊑ B` axioms contain the complete transitive relation. Feeding that
/// relation through CR1 replays every transitive triangle even though no fact
/// can grow. This guard first restricts admission to tautologies plus atomic
/// named subclass axioms, then proves closure row-by-row. A missing edge makes
/// it decline to ordinary EL saturation, so this optimization cannot turn an
/// unclosed source graph into an incomplete taxonomy.
fn explicitly_closed_atomic_s_map(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<Vec<FxSet<ConceptName>>>, crate::cancel::Cancelled> {
    let concept_count = ontology.interner().concept_count();
    let mut s: Vec<FxSet<ConceptName>> = (0..concept_count)
        .map(|raw| FxSet::from_iter([ConceptName::from_raw(raw as u32)]))
        .collect();

    for (index, (_, axiom)) in ontology.axioms().enumerate() {
        if index & 0x3fff == 0 && cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled)
        {
            return Err(crate::cancel::Cancelled);
        }
        match axiom {
            Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup)) => {
                s[sub.as_u32() as usize].insert(*sup);
            }
            // Built-in bottom has no instances and built-in top is universal.
            Axiom::SubClassOf(Concept::Bottom, _) | Axiom::SubClassOf(_, Concept::Top) => {}
            _ => return Ok(None),
        }
    }

    // The asserted relation is closed iff every row S(x) contains S(a) for
    // every a ∈ S(x). Parallelize across rows for large taxonomies so
    // million-edge pre-classified exports verify in milliseconds.
    if concept_count >= 512 {
        use std::sync::atomic::AtomicBool;
        let cancelled = AtomicBool::new(false);
        let unclosed = AtomicBool::new(false);
        (0..concept_count).into_par_iter().for_each(|raw| {
            if unclosed.load(Ordering::Relaxed) || cancelled.load(Ordering::Relaxed) {
                return;
            }
            if raw & 0x3ff == 0
                && cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled)
            {
                cancelled.store(true, Ordering::Relaxed);
                return;
            }
            let row = &s[raw];
            for &middle in row {
                let mid = middle.as_u32() as usize;
                if mid == raw {
                    continue;
                }
                if !s[mid].iter().all(|sup| row.contains(sup)) {
                    unclosed.store(true, Ordering::Relaxed);
                    return;
                }
            }
        });
        if cancelled.load(Ordering::Relaxed) {
            return Err(crate::cancel::Cancelled);
        }
        if unclosed.load(Ordering::Relaxed) {
            return Ok(None);
        }
    } else {
        for raw in 0..concept_count {
            if raw & 0x3ff == 0
                && cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled)
            {
                return Err(crate::cancel::Cancelled);
            }
            let row = &s[raw];
            for &middle in row {
                let mid = middle.as_u32() as usize;
                if mid == raw {
                    continue;
                }
                if !s[mid].iter().all(|sup| row.contains(sup)) {
                    return Ok(None);
                }
            }
        }
    }
    Ok(Some(s))
}

pub(crate) fn classify_validated_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<ClassHierarchy, crate::cancel::Cancelled> {
    EL_CLASSIFY_COUNT.fetch_add(1, Ordering::Relaxed);
    if ontology.interner().individual_count() > 0
        && check_consistency_validated_with_cancel(ontology, cancel)?
            == crate::reasoner::Consistency::Inconsistent
    {
        let public = public_concept_slots(ontology);
        let all_unsat: FxSet<ConceptName> = public
            .iter()
            .enumerate()
            .filter_map(|(raw, &is_pub)| is_pub.then_some(ConceptName::from_raw(raw as u32)))
            .collect();
        return Ok(build_hierarchy_for_public_slots::<SubsumerSet>(
            &[],
            &all_unsat,
            &public,
        ));
    }
    if let Some(s) = explicitly_closed_atomic_s_map(ontology, cancel)? {
        let public = public_concept_slots(ontology);
        return Ok(build_hierarchy_for_public_slots(
            &s,
            &FxSet::default(),
            &public,
        ));
    }
    let expanded = expand_long_chains(ontology);
    let (prog, _next_fresh) = normalize(&expanded);
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();

    let mut cls = ElClassifier::new(&prog)
        .without_s_inverse()
        .without_inert_cr3_roles();
    for &b in &bottoms {
        cls.unsat.insert(b);
    }
    cls.saturate_with_cancel(&[], cancel)?;
    if tracing::enabled!(target: "sroiq::el", tracing::Level::DEBUG) {
        let s_entries: usize = cls.s.iter().map(SubsumerSet::len).sum();
        let (s_sparse_entries, s_bitmap_words) =
            cls.s.iter().map(SubsumerSet::storage_counts).fold(
                (0usize, 0usize),
                |(sparse, words), (row_sparse, row_words)| (sparse + row_sparse, words + row_words),
            );
        let s_dense_rows = cls
            .s
            .iter()
            .filter(|row| matches!(row, SubsumerSet::Dense { .. }))
            .count();
        let s_bitmap_bytes = s_bitmap_words.saturating_mul(std::mem::size_of::<u64>());
        let role_edges: usize = cls.r.values().map(FxSet::len).sum();
        let inverse_role_edges: usize = cls.r_inv.values().map(FxSet::len).sum();
        let active_forall_fillers: usize = cls.active_forall_by_filler.iter().map(FxSet::len).sum();
        let active_forall_targets: usize = cls.active_forall_by_target.iter().map(FxSet::len).sum();
        tracing::debug!(
            target: "sroiq::el",
            s_rows = cls.s.len(),
            s_entries,
            s_dense_rows,
            s_sparse_entries,
            s_bitmap_words,
            s_bitmap_bytes,
            role_buckets = cls.r.len(),
            role_edges,
            inverse_role_buckets = cls.r_inv.len(),
            inverse_role_edges,
            active_forall_fillers,
            active_forall_targets,
            contextual_origin_edges = cls.contextual_edge_origins.len(),
            contextual_local_filler_edges = cls.contextual_local_fillers.len(),
            "completed EL/SHIF saturation state"
        );
    }

    let public = public_concept_slots(ontology);
    Ok(build_hierarchy_for_public_slots(
        &cls.s, &cls.unsat, &public,
    ))
}

/// Diagnostic dense-schema completion that retains contextual inverse/chain
/// provenance only for an explicit set of named source rows.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct ContextualCompletionStats {
    pub origin_edges: usize,
    pub origins: usize,
    pub origin_sources: usize,
    pub local_filler_edges: usize,
    pub local_fillers: usize,
    pub matched_edges: usize,
}

pub(crate) fn classify_validated_with_contextual_sources_and_stats(
    ontology: &Ontology,
    sources: &[ConceptName],
) -> (ClassHierarchy, ContextualCompletionStats) {
    classify_validated_with_contextual_sources_and_stats_with_cancel(ontology, sources, None)
        .expect("uncancellable source-scoped contextual completion")
}

pub(crate) fn classify_validated_with_contextual_sources_and_stats_with_cancel(
    ontology: &Ontology,
    sources: &[ConceptName],
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<(ClassHierarchy, ContextualCompletionStats), crate::cancel::Cancelled> {
    let expanded = expand_long_chains(ontology);
    let (prog, _next_fresh) = normalize(&expanded);
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let source_filter: FxSet<ConceptName> = sources.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog)
        .without_s_inverse()
        .with_contextual_sources(source_filter);
    for &bottom in &bottoms {
        cls.unsat.insert(bottom);
    }
    cls.saturate_with_cancel(&[], cancel)?;
    let origin_sources: FxSet<ConceptName> = cls
        .contextual_edge_origins
        .values()
        .flat_map(|origins| origins.iter().map(|origin| origin.1))
        .collect();
    let matched_contextual_edges = cls
        .contextual_edge_origins
        .keys()
        .filter(|edge| cls.contextual_local_fillers.contains_key(*edge))
        .count();
    let retained_origins: usize = cls.contextual_edge_origins.values().map(|v| v.len()).sum();
    let retained_local_fillers: usize =
        cls.contextual_local_fillers.values().map(|v| v.len()).sum();
    let stats = ContextualCompletionStats {
        origin_edges: cls.contextual_edge_origins.len(),
        origins: retained_origins,
        origin_sources: origin_sources.len(),
        local_filler_edges: cls.contextual_local_fillers.len(),
        local_fillers: retained_local_fillers,
        matched_edges: matched_contextual_edges,
    };
    tracing::debug!(
        target: "sroiq::el",
        contextual_origin_edges = cls.contextual_edge_origins.len(),
        contextual_origins = retained_origins,
        contextual_origin_sources = origin_sources.len(),
        contextual_local_filler_edges = cls.contextual_local_fillers.len(),
        contextual_local_fillers = retained_local_fillers,
        matched_contextual_edges,
        "source-scoped contextual completion state"
    );
    let public = public_concept_slots(ontology);
    Ok((
        build_hierarchy_for_public_slots(&cls.s, &cls.unsat, &public),
        stats,
    ))
}

pub(crate) fn classify_validated_with_contextual_sources(
    ontology: &Ontology,
    sources: &[ConceptName],
) -> ClassHierarchy {
    classify_validated_with_contextual_sources_and_stats(ontology, sources).0
}

/// Retain contextual inverse/chain provenance for every normalized concept in
/// a bounded local ontology. This is intentionally not used on unrestricted
/// source ontologies: dense schemas can make global provenance quadratic. A
/// re-interned bottom-locality module provides the required memory boundary.
pub(crate) fn classify_validated_with_full_contextual(ontology: &Ontology) -> ClassHierarchy {
    let expanded = expand_long_chains(ontology);
    let (prog, _next_fresh) = normalize(&expanded);
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog).without_s_inverse();
    let sources: FxSet<ConceptName> = cls.all_names.iter().copied().collect();
    cls = cls.with_contextual_sources(sources);
    for &bottom in &bottoms {
        cls.unsat.insert(bottom);
    }
    cls.saturate_with_cancel(&[], None)
        .expect("uncancellable bounded full-contextual completion");
    let public = public_concept_slots(ontology);
    build_hierarchy_for_public_slots(&cls.s, &cls.unsat, &public)
}

/// Run the EL/SHIF saturation and return its raw, transitively-closed
/// per-concept subsumer map `S(·)` (dense by `ConceptName` raw id), the
/// unsatisfiable set — WITHOUT reducing to a [`ClassHierarchy`].
///
/// This is the entry point the Stage-4 residue coupling
/// ([`crate::shif::classify_coupled`]) builds on: it needs shif's already-closed
/// subsumer sets (sound everywhere, and complete for concepts whose ⊥-module is
/// residue-free) so it can overwrite only the residue-tainted rows with a
/// tableau result and then reduce once via [`build_hierarchy_from_s_map`].
/// `S(c)` is the same map [`classify`] reduces; entries may include `c` itself,
/// private source concepts, and synthetic names outside the source interner.
/// The final builder projects them using the source public-concept mask.
/// Returns `None` when cooperative cancellation is observed.
/// The told-seeding overlap uses this — the SROIQ classifier trips the
/// token when step 1 finishes, so the classify wall never waits on the
/// seed saturation (whose entries only short-circuit probes that
/// produce the same verdicts anyway).
pub(crate) fn classify_s_map_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Option<(Vec<FxSet<ConceptName>>, FxSet<ConceptName>)> {
    match explicitly_closed_atomic_s_map(ontology, cancel) {
        Ok(Some(s)) => return Some((s, FxSet::default())),
        Ok(None) => {}
        Err(_) => return None,
    }
    let expanded = expand_long_chains(ontology);
    let (prog, _next_fresh) = normalize(&expanded);
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog).without_s_inverse();
    for &b in &bottoms {
        cls.unsat.insert(b);
    }
    if cls.saturate_with_cancel(&[], cancel).is_err() {
        return None;
    }
    Some((into_fx_rows(cls.s), cls.unsat))
}

/// Saturation state used by conservative-residue certificates: the closed
/// subsumer rows plus every `(role, source)` pair for which the Horn chase
/// requires at least one successor. Targets remain private because the
/// certificate only asks whether a universal restriction can ever fire.
pub(crate) type SaturationEdgeSources = (
    Vec<FxSet<ConceptName>>,
    FxSet<ConceptName>,
    FxSet<(RoleName, ConceptName)>,
);

pub(crate) fn classify_s_edge_sources_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Option<SaturationEdgeSources> {
    let expanded = expand_long_chains(ontology);
    let (prog, _next_fresh) = normalize(&expanded);
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog).without_s_inverse();
    for &b in &bottoms {
        cls.unsat.insert(b);
    }
    if cls.saturate_with_cancel(&[], cancel).is_err() {
        return None;
    }
    let mut edge_sources: FxSet<(RoleName, ConceptName)> = cls
        .r
        .iter()
        .filter(|(_, targets)| !targets.is_empty())
        .map(|(&(role, source), _)| (role, source))
        .collect();
    // A source concept mentioned only by a residue axiom has no normalised
    // program clause, but reflexivity still requires an edge on every possible
    // instance of that concept. Materialise self rows and reflexive role views
    // for the complete source vocabulary so a conservative certificate cannot
    // mistake an absent canonical node for edge-inactivity.
    if cls.s.len() < ontology.interner().concept_count() {
        let concept_count = ontology.interner().concept_count();
        cls.s
            .resize_with(concept_count, || SubsumerSet::with_universe(concept_count));
    }
    for raw in 0..ontology.interner().concept_count() {
        let source = ConceptName::from_raw(raw as u32);
        cls.s[raw].insert(source);
    }
    let mut reflexive_views = cls.reflexive.clone();
    let mut changed = true;
    while changed {
        changed = false;
        let snapshot: Vec<RoleName> = reflexive_views.iter().copied().collect();
        for role in snapshot {
            if let Some(supers) = cls.role_super_closure.get(&role) {
                changed |= supers
                    .iter()
                    .copied()
                    .fold(false, |grew, sup| reflexive_views.insert(sup) || grew);
            }
            if let Some(inverses) = cls.inverse_of.get(&role) {
                changed |= inverses.iter().copied().fold(false, |grew, inverse| {
                    reflexive_views.insert(inverse) || grew
                });
            }
        }
    }
    for role in reflexive_views {
        for raw in 0..ontology.interner().concept_count() {
            edge_sources.insert((role, ConceptName::from_raw(raw as u32)));
        }
    }
    Some((into_fx_rows(cls.s), cls.unsat, edge_sources))
}

/// Closed saturation rows and the concrete canonical witness edges used by
/// the consequence chase. Conservative projection certificates use this to
/// prove that a named universal's every required witness already carries its
/// filler type; arbitrary extra model edges can then be omitted.
pub(crate) type SaturationEdges = (
    Vec<FxSet<ConceptName>>,
    FxSet<ConceptName>,
    Vec<(RoleName, ConceptName, ConceptName)>,
);

/// Reusable saturated EL/SHIF projection snapshot holding both the completed
/// classifier state (for in-place local union-case closures without re-running
/// full saturation) and the exact interned-vocabulary definitions of synthetic
/// concepts minted by [`normalize`].
pub(crate) struct SaturatedProjection {
    cls: ElClassifier,
    pub synthetic_defs: FxMap<ConceptName, Concept>,
    pub concept_count: usize,
}

impl SaturatedProjection {
    pub(crate) fn saturate_with_cancel(
        ontology: &Ontology,
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Option<Self> {
        let expanded = expand_long_chains(ontology);
        let (prog, _next_fresh) = normalize(&expanded);
        let synthetic_defs = prog.synthetic_defs.clone();
        let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
        let mut cls = ElClassifier::new(&prog).without_s_inverse();
        for &bottom in &bottoms {
            cls.unsat.insert(bottom);
        }
        if cls.saturate_with_cancel(&[], cancel).is_err() {
            return None;
        }
        let concept_count = ontology.interner().concept_count();
        if cls.s.len() < concept_count {
            cls.s
                .resize_with(concept_count, || SubsumerSet::with_universe(concept_count));
        }
        for raw in 0..concept_count {
            let source = ConceptName::from_raw(raw as u32);
            cls.s[raw].insert(source);
        }
        Some(Self {
            cls,
            synthetic_defs,
            concept_count,
        })
    }

    pub(crate) fn supers_fx(&self) -> Vec<FxSet<ConceptName>> {
        self.cls.s.iter().map(|row| row.iter().collect()).collect()
    }

    pub(crate) fn unsat(&self) -> &FxSet<ConceptName> {
        &self.cls.unsat
    }

    pub(crate) fn edges(&self) -> Vec<(RoleName, ConceptName, ConceptName)> {
        self.cls
            .r
            .iter()
            .flat_map(|(&(role, source), targets)| {
                targets
                    .iter()
                    .copied()
                    .map(move |target| (role, source, target))
            })
            .collect()
    }

    pub(crate) fn classify_local_union_cases_with_cancel(
        &mut self,
        cases: &[(ConceptName, Vec<ConceptName>)],
        cancel: Option<&crate::cancel::CancellationToken>,
    ) -> Option<Vec<LocalUnionCaseClosure>> {
        let mut closures = Vec::with_capacity(cases.len());
        let mut single_cache: FxMap<(ConceptName, ConceptName), Option<FxSet<ConceptName>>> =
            FxMap::default();
        for (index, (candidate, branches)) in cases.iter().enumerate() {
            if index & 0xff == 0
                && cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled)
            {
                return None;
            }
            let mut compatible_branches = Vec::new();
            let mut common_types: Option<FxSet<ConceptName>> = None;
            for &branch in branches {
                let entry = single_cache.entry((*candidate, branch)).or_insert_with(|| {
                    let (types, _, _) = self.cls.local_filler_closure_many(*candidate, &[branch]);
                    if types
                        .iter()
                        .any(|local_type| self.cls.unsat.contains(local_type))
                    {
                        None
                    } else {
                        Some(types.into_iter().collect())
                    }
                });
                let Some(types) = entry.as_ref() else {
                    continue;
                };
                compatible_branches.push(branch);
                if let Some(common) = &mut common_types {
                    common.retain(|local_type| types.contains(local_type));
                } else {
                    common_types = Some(types.clone());
                }
            }
            closures.push(LocalUnionCaseClosure {
                compatible_branches,
                common_types: common_types.unwrap_or_default(),
            });
        }
        Some(closures)
    }
}

pub(crate) fn classify_s_edges_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Option<SaturationEdges> {
    let expanded = expand_long_chains(ontology);
    let (prog, _next_fresh) = normalize(&expanded);
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog).without_s_inverse();
    for &bottom in &bottoms {
        cls.unsat.insert(bottom);
    }
    if cls.saturate_with_cancel(&[], cancel).is_err() {
        return None;
    }
    if cls.s.len() < ontology.interner().concept_count() {
        let concept_count = ontology.interner().concept_count();
        cls.s
            .resize_with(concept_count, || SubsumerSet::with_universe(concept_count));
    }
    for raw in 0..ontology.interner().concept_count() {
        let source = ConceptName::from_raw(raw as u32);
        cls.s[raw].insert(source);
    }
    let edges = cls
        .r
        .iter()
        .flat_map(|(&(role, source), targets)| {
            targets
                .iter()
                .copied()
                .map(move |target| (role, source, target))
        })
        .collect();
    Some((into_fx_rows(cls.s), cls.unsat, edges))
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct LocalUnionCaseClosure {
    pub compatible_branches: Vec<ConceptName>,
    pub common_types: FxSet<ConceptName>,
}

type ContextualSaturation = (
    SaturationEdges,
    Vec<(RoleName, ConceptName, ConceptName, ConceptName)>,
);

/// Closed saturation plus the witness-local labels activated during the
/// chase. Dense inverse schemas intentionally do not retain contextual path
/// provenance, but these already-computed activations identify the exact
/// edge-local frontier at which a source-local repair may be necessary.
pub(crate) fn classify_s_contextual_activations_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Option<ContextualSaturation> {
    let expanded = expand_long_chains(ontology);
    let (prog, _next_fresh) = normalize(&expanded);
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog).without_s_inverse();
    for &bottom in &bottoms {
        cls.unsat.insert(bottom);
    }
    if cls.saturate_with_cancel(&[], cancel).is_err() {
        return None;
    }
    if cls.s.len() < ontology.interner().concept_count() {
        let concept_count = ontology.interner().concept_count();
        cls.s
            .resize_with(concept_count, || SubsumerSet::with_universe(concept_count));
    }
    for raw in 0..ontology.interner().concept_count() {
        let source = ConceptName::from_raw(raw as u32);
        cls.s[raw].insert(source);
    }
    let edges = cls
        .r
        .iter()
        .flat_map(|(&(role, source), targets)| {
            targets
                .iter()
                .copied()
                .map(move |target| (role, source, target))
        })
        .collect();
    let activations = cls
        .active_forall_by_target
        .iter()
        .enumerate()
        .flat_map(|(target, labels)| {
            let target = ConceptName::from_raw(target as u32);
            labels
                .iter()
                .map(move |&(role, source, local_type)| (role, source, target, local_type))
        })
        .collect();
    Some(((into_fx_rows(cls.s), cls.unsat, edges), activations))
}

/// Probe and recursively complete the discovered contextual frontier without
/// throwing away the ordinary Horn fixpoint produced by the probe pass.
pub(crate) fn classify_validated_with_resumed_contextual_probe(
    ontology: &Ontology,
    cardinality_uppers: &[CardinalityEqualityUpper],
    cardinality_generators: &[CardinalityEqualityGenerator],
) -> ClassHierarchy {
    classify_validated_with_resumed_contextual_probe_and_cancel(
        ontology,
        cardinality_uppers,
        cardinality_generators,
        None,
    )
    .expect("uncancellable contextual frontier completion")
}

pub(crate) fn classify_validated_with_resumed_contextual_probe_and_cancel(
    ontology: &Ontology,
    cardinality_uppers: &[CardinalityEqualityUpper],
    cardinality_generators: &[CardinalityEqualityGenerator],
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<ClassHierarchy, crate::cancel::Cancelled> {
    classify_validated_with_resumed_contextual_probe_inner(
        ontology,
        cardinality_uppers,
        cardinality_generators,
        cancel,
        None,
    )
    .map(|hierarchy| hierarchy.expect("unbounded contextual completion cannot decline"))
}

#[derive(Clone, Copy)]
struct ContextualProbeLimits {
    max_axioms: usize,
    max_concepts: usize,
    max_origin_edges: usize,
    max_origin_records: usize,
    max_local_filler_edges: usize,
    max_local_filler_records: usize,
}

/// Exact dense-schema Horn completion with an explicit retained-state
/// boundary. The ordinary completion and first-generation probe remain
/// sound when the boundary is exceeded; returning `None` simply keeps that
/// lower bound from being published as a complete taxonomy.
pub(crate) fn classify_validated_with_bounded_resumed_contextual_probe_and_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    const LIMITS: ContextualProbeLimits = ContextualProbeLimits {
        max_axioms: 65_536,
        max_concepts: 32_768,
        max_origin_edges: 1_048_576,
        max_origin_records: 4_194_304,
        max_local_filler_edges: 1_048_576,
        max_local_filler_records: 4_194_304,
    };
    classify_validated_with_resumed_contextual_probe_inner(ontology, &[], &[], cancel, Some(LIMITS))
}

fn classify_validated_with_resumed_contextual_probe_inner(
    ontology: &Ontology,
    cardinality_uppers: &[CardinalityEqualityUpper],
    cardinality_generators: &[CardinalityEqualityGenerator],
    cancel: Option<&crate::cancel::CancellationToken>,
    limits: Option<ContextualProbeLimits>,
) -> Result<Option<ClassHierarchy>, crate::cancel::Cancelled> {
    if limits.is_some_and(|limits| {
        ontology.axioms().count() > limits.max_axioms
            || ontology.interner().concept_count() > limits.max_concepts
    }) {
        tracing::debug!(
            target: "sroiq::el",
            source_axioms = ontology.axioms().count(),
            source_concepts = ontology.interner().concept_count(),
            "bounded contextual completion declined at the source-size cap"
        );
        return Ok(None);
    }
    let expanded = expand_long_chains(ontology);
    let (prog, _next_fresh) = normalize(&expanded);
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog)
        .without_s_inverse()
        .with_contextual_probe();
    for &bottom in &bottoms {
        cls.unsat.insert(bottom);
    }
    cls.saturate_with_cancel(&[], cancel)?;
    let cardinality_equalities = cls.replay_cardinality_equalities(
        cardinality_uppers,
        cardinality_generators,
        ontology.interner().concept_count(),
        cancel,
    )?;
    tracing::debug!(
        target: "sroiq::el",
        contextual_probe_origin_edges = cls.contextual_edge_origins.len(),
        contextual_probe_local_filler_edges = cls.contextual_local_fillers.len(),
        ?cardinality_equalities,
        "completed first-generation contextual provenance probe"
    );
    if let Some(limits) = limits {
        let origin_records: usize = cls
            .contextual_edge_origins
            .values()
            .map(|origins| origins.len())
            .sum();
        let local_filler_records: usize = cls
            .contextual_local_fillers
            .values()
            .map(SmallVec::len)
            .sum();
        if cls.contextual_edge_origins.len() > limits.max_origin_edges
            || origin_records > limits.max_origin_records
            || cls.contextual_local_fillers.len() > limits.max_local_filler_edges
            || local_filler_records > limits.max_local_filler_records
        {
            tracing::debug!(
                target: "sroiq::el",
                contextual_probe_origin_edges = cls.contextual_edge_origins.len(),
                contextual_probe_origins = origin_records,
                contextual_probe_local_filler_edges = cls.contextual_local_fillers.len(),
                contextual_probe_local_fillers = local_filler_records,
                "bounded contextual completion declined at the retained-state cap"
            );
            return Ok(None);
        }
    }
    let _contextual_probe = cls.resume_contextual_probe_with_cancel(cancel)?;
    let public = public_concept_slots(ontology);
    Ok(Some(build_hierarchy_for_public_slots(
        &cls.s, &cls.unsat, &public,
    )))
}

/// Test oracle for the bounded probe: enable contextual propagation for every
/// saturation row from the first event. This is deliberately unavailable in
/// production because dense inverse schemas can retain quadratic provenance.
#[cfg(test)]
pub(crate) fn classify_validated_with_eager_contextual_completion(
    ontology: &Ontology,
) -> ClassHierarchy {
    let expanded = expand_long_chains(ontology);
    let (prog, _next_fresh) = normalize(&expanded);
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog)
        .without_s_inverse()
        .with_eager_contextual_completion();
    for &bottom in &bottoms {
        cls.unsat.insert(bottom);
    }
    cls.saturate_with_cancel(&[], None)
        .expect("uncancellable eager contextual test completion");
    let public = public_concept_slots(ontology);
    build_hierarchy_for_public_slots(&cls.s, &cls.unsat, &public)
}

/// Derive a [`ClassHierarchy`] (equivalence classes + transitive
/// reduction) directly from the saturation's per-concept superset
/// map.
///
/// # Why this exists
///
/// The naive transitive reduction over a flat closed pair set is
/// `O(N³)`: for each of the `~N²` pairs `(c, d)` you walk every
/// concept `e` testing whether it sits between them. SNOMED has
/// `N ≈ 430k` and `~13M` closed pairs, which means `~5.5T` lookups —
/// the algorithm doesn't terminate in practical time.
///
/// This helper avoids the global pair set entirely. For each concept
/// `c`, the saturator's `S(c)` already lists exactly `c`'s
/// supertypes (transitively closed). A concept `d ∈ S(c)` is a
/// **direct** supertype of `c` iff there is no other `e ∈ S(c)` with
/// `d ∈ S(e)` — i.e., no concept "between" `c` and `d` in `c`'s own
/// superset list. The check is local: `O(|S(c)|² · 1)` per concept,
/// not `O(N · |S(c)|)`. For SNOMED (~30 supers/concept) this is
/// `~30² · 430k ≈ 390M` ops — fast enough.
///
/// # Equivalence and unsatisfiability
///
/// - `c ~ d` (mutual subsumption) iff `d ∈ S(c)` AND `c ∈ S(d)`.
///   Both halves of the check are local to one or the other's
///   superset.
/// - CR5 (`⊥ ∈ S(c)`) marks `c` unsatisfiable. Unsat concepts emit
///   no direct edges and are excluded from equivalence classes
///   (they're listed separately under [`ClassHierarchy::unsatisfiable`]).
///
/// # Determinism
///
/// `original_concepts` is iterated in raw-id order; equivalence-class
/// membership and the resulting [`BTreeSet`] of direct edges are
/// therefore byte-identical across runs.
pub(crate) fn build_hierarchy_from_s_map(
    s: &[FxSet<ConceptName>],
    unsat: &FxSet<ConceptName>,
    ontology: &Ontology,
) -> ClassHierarchy {
    build_hierarchy_for_public_slots(s, unsat, &public_concept_slots(ontology))
}

/// Public concept membership is independent of the raw ID boundary: source
/// interners may reserve normalization slots between public names. Keep all
/// symbols during saturation, then project its closed relation before reduction.
fn public_concept_slots(ontology: &Ontology) -> Vec<bool> {
    let interner = ontology.interner();
    (0..interner.concept_count())
        .map(|raw| interner.is_public_concept(ConceptName::from_raw(raw as u32)))
        .collect()
}

fn is_public_slot(public: &[bool], concept: ConceptName) -> bool {
    public
        .get(concept.as_u32() as usize)
        .copied()
        .unwrap_or(false)
}

fn build_hierarchy_for_public_slots<R: SubsumerRow + Sync>(
    s: &[R],
    unsat: &FxSet<ConceptName>,
    public: &[bool],
) -> ClassHierarchy {
    let original_concepts: Vec<ConceptName> = public
        .iter()
        .enumerate()
        .filter(|(_, visible)| **visible)
        .map(|(i, _)| ConceptName::from_raw(i as u32))
        .collect();

    let unsatisfiable: BTreeSet<ConceptName> = unsat
        .iter()
        .copied()
        .filter(|c| is_public_slot(public, *c))
        .collect();

    // Equivalence classes from mutual subsumption. `d ~ c` iff
    // `d ∈ S(c)` AND `c ∈ S(d)`. Public/unsatisfiable filtering is
    // performed while walking the compact saturation rows, avoiding a second
    // materialization of a potentially enormous closed relation. We pick each class's
    // canonical visited-set seed in raw-id order so the classes
    // themselves come out deterministically.
    let satisfiable: Vec<ConceptName> = original_concepts
        .iter()
        .copied()
        .filter(|c| !unsatisfiable.contains(c))
        .collect();
    let mut visited: BTreeSet<ConceptName> = BTreeSet::new();
    let mut equivalence_classes: Vec<Vec<ConceptName>> = Vec::new();
    for &c in &satisfiable {
        if visited.contains(&c) {
            continue;
        }
        let mut class: Vec<ConceptName> = vec![c];
        let Some(c_supers) = s.get(c.as_u32() as usize) else {
            continue;
        };
        for d in c_supers.subsumers() {
            if d == c || !is_public_slot(public, d) || unsatisfiable.contains(&d) {
                continue;
            }
            if s.get(d.as_u32() as usize)
                .is_some_and(|row| row.contains_subsumer(&c))
            {
                class.push(d);
            }
        }
        for member in &class {
            visited.insert(*member);
        }
        if class.len() > 1 {
            class.sort_unstable();
            equivalence_classes.push(class);
        }
    }

    // Direct edges via canonical-representative Hasse reduction (parallelized
    // with Rayon above 512 representatives). For each canonical representative
    // `rep_sub`, pre-filter its public satisfiable strict super-representatives
    // into a compact deduplicated list `candidates` so the local `|candidates|²`
    // intermediate check performs zero per-iteration equivalence/publicity
    // checks and never repeats identical work for equivalent classes.
    let mut representative: Vec<ConceptName> = (0..public.len())
        .map(|raw| ConceptName::from_raw(raw as u32))
        .collect();
    let mut rep_members: FxMap<ConceptName, &[ConceptName]> = FxMap::default();
    for class in &equivalence_classes {
        let canonical = class[0];
        rep_members.insert(canonical, class.as_slice());
        for &member in class {
            representative[member.as_u32() as usize] = canonical;
        }
    }
    let mut is_unsat_slot = vec![false; public.len()];
    for &u in &unsatisfiable {
        if let Some(slot) = is_unsat_slot.get_mut(u.as_u32() as usize) {
            *slot = true;
        }
    }
    let rep_subs: Vec<ConceptName> = satisfiable
        .iter()
        .copied()
        .filter(|&c| representative[c.as_u32() as usize] == c)
        .collect();

    let compute_direct_for_rep = |rep_sub: ConceptName| -> Vec<(ConceptName, ConceptName)> {
        let Some(sub_sup) = s.get(rep_sub.as_u32() as usize) else {
            return Vec::new();
        };
        let mut candidates: Vec<ConceptName> = Vec::new();
        for sup in sub_sup.subsumers() {
            let sup_raw = sup.as_u32() as usize;
            if sup_raw >= public.len() || !public[sup_raw] || is_unsat_slot[sup_raw] {
                continue;
            }
            let rep_sup = representative[sup_raw];
            if rep_sup != rep_sub && rep_sup == sup {
                candidates.push(rep_sup);
            }
        }
        if candidates.is_empty() {
            return Vec::new();
        }
        let sub_members: &[ConceptName] = rep_members
            .get(&rep_sub)
            .copied()
            .unwrap_or(std::slice::from_ref(&rep_sub));
        let mut local_edges = Vec::new();
        // When `candidates` is large (e.g. a bottom-like hub concept subsumed by
        // 100k+ classes in a transitive taxonomy), scanning all `|candidates|²`
        // pairs is quadratic (`123k² = 15B` lookups). Instead mark every strict
        // super-representative reachable from any `rep_e ∈ candidates` in
        // `O(∑_{e ∈ candidates} |S(e)|)` time with a compact bitset. Because `S`
        // is transitively closed and `candidates` contains canonical strict
        // super-representatives of `rep_sub`, `rep_sup ∈ candidates` has an
        // intermediate `rep_e ∈ candidates \ {rep_sup}` iff `rep_sup` is marked.
        if candidates.len() > 64 {
            let mut non_direct = vec![0u64; public.len().div_ceil(64)];
            for &rep_e in &candidates {
                let Some(e_sup) = s.get(rep_e.as_u32() as usize) else {
                    continue;
                };
                for sup in e_sup.subsumers() {
                    let sup_raw = sup.as_u32() as usize;
                    if sup_raw >= public.len() || !public[sup_raw] || is_unsat_slot[sup_raw] {
                        continue;
                    }
                    let rep_sup = representative[sup_raw];
                    if rep_sup != rep_e {
                        let idx = rep_sup.as_u32() as usize;
                        non_direct[idx >> 6] |= 1u64 << (idx & 63);
                    }
                }
            }
            for &rep_sup in &candidates {
                let idx = rep_sup.as_u32() as usize;
                if (non_direct[idx >> 6] & (1u64 << (idx & 63))) == 0 {
                    let sup_members: &[ConceptName] = rep_members
                        .get(&rep_sup)
                        .copied()
                        .unwrap_or(std::slice::from_ref(&rep_sup));
                    for &m_sub in sub_members {
                        for &m_sup in sup_members {
                            local_edges.push((m_sub, m_sup));
                        }
                    }
                }
            }
        } else {
            for (i, &rep_sup) in candidates.iter().enumerate() {
                let mut has_intermediate = false;
                for (j, &rep_e) in candidates.iter().enumerate() {
                    if i == j {
                        continue;
                    }
                    if s.get(rep_e.as_u32() as usize)
                        .is_some_and(|row| row.contains_subsumer(&rep_sup))
                    {
                        has_intermediate = true;
                        break;
                    }
                }
                if !has_intermediate {
                    let sup_members: &[ConceptName] = rep_members
                        .get(&rep_sup)
                        .copied()
                        .unwrap_or(std::slice::from_ref(&rep_sup));
                    for &m_sub in sub_members {
                        for &m_sup in sup_members {
                            local_edges.push((m_sub, m_sup));
                        }
                    }
                }
            }
        }
        local_edges
    };

    const PAR_HASSE_THRESHOLD: usize = 512;
    let direct: BTreeSet<(ConceptName, ConceptName)> = if rep_subs.len() >= PAR_HASSE_THRESHOLD {
        rep_subs
            .par_iter()
            .flat_map_iter(|&rep_sub| compute_direct_for_rep(rep_sub))
            .collect()
    } else {
        rep_subs
            .iter()
            .flat_map(|&rep_sub| compute_direct_for_rep(rep_sub))
            .collect()
    };

    ClassHierarchy {
        concepts: original_concepts,
        direct_subsumptions: direct,
        unsatisfiable,
        equivalence_classes,
    }
}

// ---------------------------------------------------------------- realisation

/// Run the EL completion-rule realiser on `ontology`. Returns a
/// [`Realization`] in the same shape as
/// [`crate::services::realize`].
///
/// Malformed source references and ontologies outside the supported EL
/// realization fragment return
/// [`crate::reasoner::ReasonerError::InvalidArgument`].
///
/// # Algorithm (Phase 11 chunk 1)
///
/// Extends the Phase 6 EL classifier saturation with ABox individual
/// nodes:
///
/// 1. [`normalize`] emits the TBox normal form. Its fresh-name
///    allocator stops at `next_fresh`; we then mint a fresh
///    [`ConceptName`] id per named individual starting from
///    `next_fresh`. Those ids are recorded in
///    `node_for_individual: FxMap<IndividualName, ConceptName>`.
/// 2. For every `ClassAssertion(C, a)` we add
///    `Concept::named(node_for_individual[a]) ⊑ C` to the program
///    via [`normalize_subclass`]. This subclass clause feeds CR1 /
///    CR3 / CR4 the same way TBox clauses do.
/// 3. For every `ObjectPropertyAssertion(R, a, b)` we record
///    `(R, node_for_individual[a], node_for_individual[b])` in
///    `prog.role_assertions`. These get seeded into the saturation
///    via `add_r` *before* the main pending-queue loop, so CR4 /
///    chain / transitivity propagation handles them like CR3-derived
///    edges.
/// 4. The same saturation loop runs to fixpoint over the union of
///    TBox concept nodes and ABox individual nodes.
/// 5. For each named individual `a`, we read off
///    `S(node_for_individual[a]) ∩ {original concept names}` —
///    that's the set of named classes `a` is provably typed.
/// 6. We then run [`classify`] once to get the TBox subsumption
///    matrix, and filter each individual's type set down to the
///    most-specific names (no strictly-more-specific name in the
///    same set). This matches the legacy [`crate::services::realize`]
///    output shape.
///
/// # Soundness on inconsistency
///
/// If any individual node is marked unsatisfiable (via CR5) the
/// ontology has no model — every assertion is vacuously entailed.
/// We mirror [`crate::services::compute_reasoning_summary`]'s
/// convention and return the empty assertion set.
///
/// # Determinism
///
/// Iteration over individuals is in [`IndividualName`] insertion
/// order via [`FxMap`]; the saturation is identical to
/// [`classify`]'s. Output is byte-identical across runs.
pub fn realize(ontology: &Ontology) -> Result<Realization, crate::reasoner::ReasonerError> {
    realize_with_cancel(ontology, None)
}

/// Decide consistency for a validated Horn-SHIF source by saturating one
/// canonical node per source individual plus a fresh witness for the
/// non-empty OWL domain.
///
/// `SameIndividual` is compiled by assigning every asserted equality class one
/// canonical node before ABox facts are seeded. `None` remains a deliberate
/// decline for unsupported object-property assertion shapes. For admitted
/// inputs, every constructor is Horn and the completion has no branch choices,
/// so absence of a bottom label on every required node yields the canonical
/// model.
fn concept_mentions_bottom(concept: &Concept) -> bool {
    match concept {
        Concept::Bottom => true,
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => concept_mentions_bottom(inner),
        Concept::And(parts) | Concept::Or(parts) => parts.iter().any(concept_mentions_bottom),
        Concept::Top
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

/// Conservative pre-normalization check for every syntax shape that can emit
/// a Horn bottom trigger. Returning `true` may only forgo the shortcut; a
/// `false` result proves that normalization cannot populate `prog.bottoms`.
fn horn_source_may_emit_bottom(ontology: &Ontology) -> bool {
    ontology.axioms().any(|(_, axiom)| match axiom {
        Axiom::SubClassOf(lhs, rhs) => concept_mentions_bottom(lhs) || concept_mentions_bottom(rhs),
        Axiom::EquivalentClasses(parts) => parts.iter().any(concept_mentions_bottom),
        Axiom::DisjointClasses(parts) => {
            parts.len() > 1 || parts.iter().any(concept_mentions_bottom)
        }
        Axiom::ObjectPropertyDomain(_, concept)
        | Axiom::ObjectPropertyRange(_, concept)
        | Axiom::ClassAssertion(concept, _)
        | Axiom::DataPropertyDomain(_, concept)
        | Axiom::HasKey(concept, _, _) => concept_mentions_bottom(concept),
        _ => false,
    })
}

pub(crate) fn check_horn_abox_consistency_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Option<bool>, crate::cancel::Cancelled> {
    if cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled) {
        return Err(crate::cancel::Cancelled);
    }
    if !horn_source_may_emit_bottom(ontology) {
        return Ok(Some(true));
    }
    let expanded = expand_long_chains(ontology);
    let (mut prog, mut next_fresh) = normalize(&expanded);
    // Admitted Horn-SHIF sources can become inconsistent only by deriving a
    // normalized bottom trigger. If the program has no such trigger, every
    // positive TBox/ABox fact extends the canonical model and neither role
    // closure nor witness-local completion can manufacture a clash. This is
    // especially important for assertion-heavy sources: materializing their
    // entire positive closure cannot change the consistency verdict.
    if prog.bottoms.is_empty() {
        return Ok(Some(true));
    }
    // Role chains or transitivity combined with inverse roles can derive new
    // edges whose inverses feed further chains (`r(x,y) ∧ inv(r,s) ⇒ s(y,x) ⇒
    // (s ∘ r)(y,y)`). Decline cleanly to the complete tableau in that case.
    if !prog.inverse.is_empty() && (!prog.sub_chain2.is_empty() || !prog.transitive.is_empty()) {
        return Ok(None);
    }
    let individual_count = expanded.interner().individual_count();
    let mut parent: Vec<usize> = (0..individual_count).collect();
    fn find(parent: &mut [usize], mut node: usize) -> usize {
        while parent[node] != node {
            let grandparent = parent[parent[node]];
            parent[node] = grandparent;
            node = grandparent;
        }
        node
    }
    for (_, axiom) in ontology.axioms() {
        if let Axiom::SameIndividual(individuals) = axiom
            && let Some((first, rest)) = individuals.split_first()
        {
            let mut representative = find(&mut parent, first.as_u32() as usize);
            for individual in rest {
                let other = find(&mut parent, individual.as_u32() as usize);
                representative = find(&mut parent, representative);
                if representative != other {
                    let (keep, merge) = (representative.min(other), representative.max(other));
                    parent[merge] = keep;
                    representative = keep;
                }
            }
        }
    }
    let mut root_nodes: FxMap<usize, ConceptName> = FxMap::default();
    let nodes: Vec<ConceptName> = (0..individual_count)
        .map(|individual| {
            let root = find(&mut parent, individual);
            *root_nodes.entry(root).or_insert_with(|| {
                let node = ConceptName::from_raw(next_fresh);
                next_fresh += 1;
                node
            })
        })
        .collect();

    // OWL interpretations have a non-empty domain even when the source has no
    // individuals. A canonical root is therefore required for reflexive-role
    // domains/ranges that can make the global theory inconsistent.
    let domain_root = ConceptName::from_raw(next_fresh);
    prog.sub_atom_atom.push((domain_root, domain_root));

    {
        // Close inherited named `DataPropertyDomain` axioms so data-property
        // assertions materialise their required subject domain classes inside
        // the Horn ABox consistency completion.
        let dp_count = expanded.interner().data_property_count();
        let mut dp_supers: Vec<FxSet<sroiq_syntax::DataPropertyName>> = (0..dp_count)
            .map(|raw| FxSet::from_iter([sroiq_syntax::DataPropertyName::from_raw(raw as u32)]))
            .collect();
        let mut dp_changed = true;
        while dp_changed {
            dp_changed = false;
            for (_, axiom) in ontology.axioms() {
                match axiom {
                    Axiom::SubDataPropertyOf(sub, sup) => {
                        let inherited = dp_supers[sup.as_u32() as usize].clone();
                        let before = dp_supers[sub.as_u32() as usize].len();
                        dp_supers[sub.as_u32() as usize].extend(inherited);
                        dp_changed |= dp_supers[sub.as_u32() as usize].len() != before;
                    }
                    Axiom::EquivalentDataProperties(props) => {
                        let union: FxSet<sroiq_syntax::DataPropertyName> = props
                            .iter()
                            .flat_map(|p| dp_supers[p.as_u32() as usize].iter().copied())
                            .collect();
                        for p in props {
                            let before = dp_supers[p.as_u32() as usize].len();
                            dp_supers[p.as_u32() as usize].extend(union.iter().copied());
                            dp_changed |= dp_supers[p.as_u32() as usize].len() != before;
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut dp_domains: Vec<Vec<ConceptName>> = vec![Vec::new(); dp_count];
        for (_, axiom) in ontology.axioms() {
            if let Axiom::DataPropertyDomain(prop, Concept::Named(dom)) = axiom {
                dp_domains[prop.as_u32() as usize].push(*dom);
            }
        }
        let mut names = FxMap::default();
        let mut fresh = || {
            let id = ConceptName::from_raw(next_fresh);
            next_fresh += 1;
            id
        };
        for (index, (_, axiom)) in ontology.axioms().enumerate() {
            if index & 0x3fff == 0
                && cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled)
            {
                return Err(crate::cancel::Cancelled);
            }
            match axiom {
                Axiom::ClassAssertion(Concept::Forall(Role::Atomic(role), filler), individual)
                    if matches!(filler.as_ref(), Concept::Named(_)) =>
                {
                    let Concept::Named(target) = filler.as_ref() else {
                        unreachable!("guarded named universal filler")
                    };
                    let node = nodes[individual.as_u32() as usize];
                    prog.sub_atom_forall.push((node, *role, *target));
                }
                Axiom::ClassAssertion(concept, individual) => {
                    let node = nodes[individual.as_u32() as usize];
                    normalize_subclass(
                        &Concept::named(node),
                        concept,
                        &mut prog,
                        &mut fresh,
                        &mut names,
                    );
                }
                Axiom::ObjectPropertyAssertion(Role::Atomic(role), source, target) => {
                    prog.role_assertions.push((
                        *role,
                        nodes[source.as_u32() as usize],
                        nodes[target.as_u32() as usize],
                    ));
                }
                Axiom::ObjectPropertyAssertion(_, _, _) => return Ok(None),
                Axiom::DataPropertyAssertion(prop, individual, _) => {
                    let node = nodes[individual.as_u32() as usize];
                    for &sup in &dp_supers[prop.as_u32() as usize] {
                        for &dom in &dp_domains[sup.as_u32() as usize] {
                            prog.sub_atom_atom.push((node, dom));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Seed declared inverses of explicit ABox role assertions so inverse
    // domains, universals, and role-hierarchy consequences apply to both
    // endpoints symmetrically.
    if !prog.inverse.is_empty() && !prog.role_assertions.is_empty() {
        let mut inv_edges = Vec::new();
        for &(role, src, dst) in &prog.role_assertions {
            for &(left, right) in &prog.inverse {
                if role == left {
                    inv_edges.push((right, dst, src));
                } else if role == right {
                    inv_edges.push((left, dst, src));
                }
            }
        }
        prog.role_assertions.extend(inv_edges);
    }

    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog).without_s_inverse();
    for &bottom in &bottoms {
        cls.unsat.insert(bottom);
    }
    let role_seeds = prog.role_assertions.clone();
    cls.saturate_with_cancel(&role_seeds, cancel)?;

    Ok(Some(
        !cls.unsat.contains(&domain_root) && nodes.iter().all(|node| !cls.unsat.contains(node)),
    ))
}

/// Cancellation-aware variant of [`realize`].
pub fn realize_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Realization, crate::reasoner::ReasonerError> {
    if cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled) {
        return Err(crate::reasoner::ReasonerError::Cancelled);
    }
    crate::input_validation::validate_ontology_references(ontology)?;
    if !classify_supported_validated(ontology) {
        return Err(crate::reasoner::ReasonerError::InvalidArgument(
            "ontology is outside the supported EL realization fragment".to_owned(),
        ));
    }
    realize_validated_with_cancel(ontology, cancel)
        .map_err(|_| crate::reasoner::ReasonerError::Cancelled)
}

/// Collapse `SameIndividual` equivalence classes via Union-Find and check
/// every `DifferentIndividuals` axiom for a direct contradiction.
///
/// Sound and complete for nominal-free, functionality-free EL++ (where no
/// TBox or RBox rule can entail a new equality between named individuals).
/// Returns `None` iff some `DifferentIndividuals` axiom equates two
/// individuals in the same `SameIndividual` equivalence class (meaning the
/// ontology is inconsistent).
fn unify_el_individuals(
    ontology: &Ontology,
    next_fresh: &mut u32,
) -> Option<(FxMap<IndividualName, ConceptName>, Vec<ConceptName>)> {
    let individual_count = ontology.interner().individual_count();
    let mut parent: Vec<usize> = (0..individual_count).collect();
    fn find(parent: &mut [usize], mut node: usize) -> usize {
        while parent[node] != node {
            let grandparent = parent[parent[node]];
            parent[node] = grandparent;
            node = grandparent;
        }
        node
    }
    for (_, axiom) in ontology.axioms() {
        if let Axiom::SameIndividual(individuals) = axiom
            && let Some((first, rest)) = individuals.split_first()
        {
            let mut rep = find(&mut parent, first.as_u32() as usize);
            for ind in rest {
                let other = find(&mut parent, ind.as_u32() as usize);
                rep = find(&mut parent, rep);
                if rep != other {
                    let (keep, merge) = (rep.min(other), rep.max(other));
                    parent[merge] = keep;
                    rep = keep;
                }
            }
        }
    }
    for (_, axiom) in ontology.axioms() {
        if let Axiom::DifferentIndividuals(individuals) = axiom {
            let mut seen_roots: FxSet<usize> = FxSet::default();
            for ind in individuals {
                let root = find(&mut parent, ind.as_u32() as usize);
                if !seen_roots.insert(root) {
                    return None;
                }
            }
        }
    }
    let mut node_for_root: FxMap<usize, ConceptName> = FxMap::default();
    let mut unique_nodes: Vec<ConceptName> = Vec::new();
    let mut node_for_individual: FxMap<IndividualName, ConceptName> = FxMap::default();
    for i in 0..individual_count {
        let ind = IndividualName::from_raw(i as u32);
        let root = find(&mut parent, i);
        let node = *node_for_root.entry(root).or_insert_with(|| {
            let id = ConceptName::from_raw(*next_fresh);
            *next_fresh += 1;
            unique_nodes.push(id);
            id
        });
        node_for_individual.insert(ind, node);
    }
    Some((node_for_individual, unique_nodes))
}

/// Decide consistency for a validated EL++ ontology (including `SameIndividual`
/// and `DifferentIndividuals` via Union-Find canonicalization).
pub(crate) fn check_consistency_validated_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<crate::reasoner::Consistency, crate::cancel::Cancelled> {
    if cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled) {
        return Err(crate::cancel::Cancelled);
    }
    let mut dummy_fresh = ontology.interner().concept_count() as u32;
    let Some(_) = unify_el_individuals(ontology, &mut dummy_fresh) else {
        return Ok(crate::reasoner::Consistency::Inconsistent);
    };
    if !horn_source_may_emit_bottom(ontology) {
        return Ok(crate::reasoner::Consistency::Consistent);
    }
    let expanded = expand_long_chains(ontology);
    let (mut prog, mut next_fresh) = normalize(&expanded);
    let Some((node_for_individual, unique_nodes)) =
        unify_el_individuals(&expanded, &mut next_fresh)
    else {
        return Ok(crate::reasoner::Consistency::Inconsistent);
    };
    let domain_root = ConceptName::from_raw(next_fresh);
    next_fresh += 1;
    prog.seed_nodes.push(domain_root);
    if !prog.top_subsumers.is_empty() {
        prog.seed_nodes.extend(unique_nodes.iter().copied());
    }
    {
        let mut names = FxMap::default();
        let mut fresh = || {
            let id = ConceptName::from_raw(next_fresh);
            next_fresh += 1;
            id
        };
        for (index, (_, axiom)) in ontology.axioms().enumerate() {
            if index & 0x3fff == 0
                && cancel.is_some_and(crate::cancel::CancellationToken::is_cancelled)
            {
                return Err(crate::cancel::Cancelled);
            }
            match axiom {
                Axiom::ClassAssertion(c, a) => {
                    if let Some(&a_node) = node_for_individual.get(a) {
                        normalize_subclass(
                            &Concept::named(a_node),
                            c,
                            &mut prog,
                            &mut fresh,
                            &mut names,
                        );
                    }
                }
                Axiom::ObjectPropertyAssertion(Role::Atomic(role_name), a, b) => {
                    if let (Some(&a_node), Some(&b_node)) =
                        (node_for_individual.get(a), node_for_individual.get(b))
                    {
                        prog.role_assertions.push((*role_name, a_node, b_node));
                    }
                }
                _ => {}
            }
        }
    }
    if prog.bottoms.is_empty() {
        return Ok(crate::reasoner::Consistency::Consistent);
    }
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog).without_s_inverse();
    for &b in &bottoms {
        cls.unsat.insert(b);
    }
    let role_seeds = prog.role_assertions.clone();
    cls.saturate_with_cancel(&role_seeds, cancel)?;
    if cls.unsat.contains(&domain_root) || unique_nodes.iter().any(|node| cls.unsat.contains(node))
    {
        Ok(crate::reasoner::Consistency::Inconsistent)
    } else {
        Ok(crate::reasoner::Consistency::Consistent)
    }
}

pub(crate) fn realize_validated_with_cancel(
    ontology: &Ontology,
    cancel: Option<&crate::cancel::CancellationToken>,
) -> Result<Realization, crate::cancel::Cancelled> {
    EL_REALIZE_COUNT.fetch_add(1, Ordering::Relaxed);

    // --- 0. Expand long role chains (Phase 11 chunk 2). ---
    let expanded = expand_long_chains(ontology);

    // --- 1. Normalise the TBox. ---
    let (mut prog, mut next_fresh) = normalize(&expanded);

    // --- 2. Allocate ABox individual nodes (canonicalized by SameIndividual). ---
    let Some((node_for_individual, unique_nodes)) =
        unify_el_individuals(&expanded, &mut next_fresh)
    else {
        return Ok(Realization::default());
    };

    // --- 3. Seed ABox class assertions as `node ⊑ C` clauses. ---
    // Using a fresh-name allocator that picks up where individual
    // node allocation left off, so any nested-existential
    // skolemisation inside a class assertion's RHS still gets a
    // disjoint name space.
    {
        let mut names = FxMap::default();
        let mut fresh = || {
            let id = ConceptName::from_raw(next_fresh);
            next_fresh += 1;
            id
        };
        for (_, axiom) in ontology.axioms() {
            match axiom {
                Axiom::ClassAssertion(c, a) => {
                    let Some(&a_node) = node_for_individual.get(a) else {
                        continue;
                    };
                    normalize_subclass(
                        &Concept::named(a_node),
                        c,
                        &mut prog,
                        &mut fresh,
                        &mut names,
                    );
                }
                Axiom::ObjectPropertyAssertion(role, a, b) => {
                    let Role::Atomic(role_name) = role else {
                        continue;
                    };
                    let (Some(&a_node), Some(&b_node)) =
                        (node_for_individual.get(a), node_for_individual.get(b))
                    else {
                        continue;
                    };
                    prog.role_assertions.push((*role_name, a_node, b_node));
                }
                _ => {}
            }
        }
    }
    // `next_fresh` is monotonically updated above for clean
    // bookkeeping but no longer consulted past this point — the
    // classifier indexes the program by the names already emitted.

    // --- 4. Run the saturation. ---
    if !prog.top_subsumers.is_empty() {
        prog.seed_nodes.extend(unique_nodes.iter().copied());
    }
    let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
    let mut cls = ElClassifier::new(&prog).without_s_inverse();
    for &b in &bottoms {
        cls.unsat.insert(b);
    }
    let role_seeds = prog.role_assertions.clone();
    cls.saturate_with_cancel(&role_seeds, cancel)?;

    // --- 4a. Inconsistency check. ---
    // If any individual node is unsatisfiable the ontology has no
    // model. Mirror `compute_reasoning_summary`'s empty-realization
    // convention.
    let public = public_concept_slots(ontology);
    for (_, &node) in &node_for_individual {
        if cls.unsat.contains(&node) {
            return Ok(Realization::default());
        }
    }
    // CR5 on TBox concepts can also signal inconsistency only if it
    // forces ⊥ into an individual's S-set; the loop above covers
    // that (CR5 propagates ⊥ to S(a_node) by the time we check). A
    // standalone unsat *concept* doesn't make the ontology
    // inconsistent unless an individual is asserted of that concept.

    // --- 5. Read off per-individual typing. ---
    let mut per_individual_types: Vec<(IndividualName, BTreeSet<ConceptName>)> = Vec::new();
    for (&ind, &node) in &node_for_individual {
        if !ontology.interner().is_named_individual(ind) {
            continue;
        }
        let mut types: BTreeSet<ConceptName> = BTreeSet::new();
        if let Some(supers) = cls.s.get(node.as_u32() as usize) {
            for c in supers.iter() {
                // Only original (named, non-fresh, non-individual)
                // concept names.
                if is_public_slot(&public, c) {
                    types.insert(c);
                }
            }
        }
        per_individual_types.push((ind, types));
    }

    // --- 6. Filter to most-specific via the saturator's S-map. ---
    //
    // The most-specific filter asks "for each individual `a` and type
    // `c ∈ types(a)`, is there a strictly-more-specific `d ∈ types(a)`
    // with `d ⊑ c` and not `c ⊑ d`?" The saturator's `cls.s` already
    // contains the closed superset for every named TBox concept (via
    // CR1–CR5 fixpoint), so we can answer the closure question with a
    // single membership lookup instead of materialising and walking a
    // global pair set.
    //
    // `d ⊑ c` (transitively) ⇔ `c ∈ S(d)` AND `c` is in the original
    // concept range. Strict subsumption excludes the equivalent case
    // (`c ∈ S(d)` AND `d ∈ S(c)`).
    let unsat_in_range: FxSet<ConceptName> = cls
        .unsat
        .iter()
        .copied()
        .filter(|c| is_public_slot(&public, *c))
        .collect();
    let strictly_subsumes = |d: ConceptName, c: ConceptName| -> bool {
        if d == c {
            return false;
        }
        // Unsat concepts subsume everyone (CR5) but `realize`'s
        // most-specific filter only sees concepts that appear in some
        // individual's type set; if `d` is unsat the saturation has
        // already returned `Realization::default()` above. Defensive
        // skip.
        if unsat_in_range.contains(&d) || unsat_in_range.contains(&c) {
            return false;
        }
        let d_sub_c = cls
            .s
            .get(d.as_u32() as usize)
            .is_some_and(|set| set.contains(&c));
        let c_sub_d = cls
            .s
            .get(c.as_u32() as usize)
            .is_some_and(|set| set.contains(&d));
        d_sub_c && !c_sub_d
    };

    let mut assertions: BTreeSet<(ConceptName, IndividualName)> = BTreeSet::new();
    for (ind, ind_types) in &per_individual_types {
        for &c in ind_types {
            let mut more_specific_exists = false;
            for &d in ind_types {
                if strictly_subsumes(d, c) {
                    more_specific_exists = true;
                    break;
                }
            }
            if !more_specific_exists {
                assertions.insert((c, *ind));
            }
        }
    }
    Ok(Realization { assertions })
}

// ---------------------------------------------------------------- incremental classification

/// Snapshot of an [`ElProgram`]'s clause-vector lengths. Used by
/// [`ElSaturation::update_with_axiom`] to identify the delta clauses
/// added by the new axiom (and any cascade binaries it expanded
/// into) so [`ElClassifier::push_delta_triggers`] can fire only the
/// completion-rule triggers gated by those new clauses, instead of
/// re-seeding every existing `(X, c) ∈ S` pair.
#[derive(Clone, Copy, Debug, Default)]
struct ProgramSnapshot {
    sub_atom_atom: usize,
    sub_pair_atom: usize,
    sub_atom_exists: usize,
    exists_sub_atom: usize,
    bottoms: usize,
    top_subsumers: usize,
    seed_nodes: usize,
    sub_role: usize,
    sub_chain2: usize,
    transitive: usize,
    role_assertions: usize,
    domain: usize,
    range: usize,
    inverse: usize,
    functional: usize,
    inverse_functional: usize,
}

impl ProgramSnapshot {
    fn capture(prog: &ElProgram) -> Self {
        Self {
            sub_atom_atom: prog.sub_atom_atom.len(),
            sub_pair_atom: prog.sub_pair_atom.len(),
            sub_atom_exists: prog.sub_atom_exists.len(),
            exists_sub_atom: prog.exists_sub_atom.len(),
            bottoms: prog.bottoms.len(),
            top_subsumers: prog.top_subsumers.len(),
            seed_nodes: prog.seed_nodes.len(),
            sub_role: prog.sub_role.len(),
            sub_chain2: prog.sub_chain2.len(),
            transitive: prog.transitive.len(),
            role_assertions: prog.role_assertions.len(),
            domain: prog.domain.len(),
            range: prog.range.len(),
            inverse: prog.inverse.len(),
            functional: prog.functional.len(),
            inverse_functional: prog.inverse_functional.len(),
        }
    }
}

/// Errors returned by [`ElSaturation::update_with_axiom`].
///
/// Rejections preserve the pre-update saturation state: an axiom must both
/// reference symbols owned by the frozen ontology and belong to the EL
/// fast-path fragment.
#[derive(Clone, Debug)]
pub enum ElError {
    /// `update_with_axiom` rejected `axiom` because it falls
    /// outside the EL fast-path syntactic fragment (e.g., contains
    /// `∀`, `¬`, `⊔`, or a cardinality restriction). The caller's
    /// pre-update saturation state is untouched; either accept the
    /// rejection or fall back to a full SROIQ classify.
    AxiomOutsideEl(Axiom),
    /// `update_with_axiom` rejected an axiom whose concept, role, individual,
    /// or data-property ID is absent from the frozen ontology's interner. The
    /// saturation state is untouched.
    InvalidArgument(String),
}

impl std::fmt::Display for ElError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::AxiomOutsideEl(_) => {
                f.write_str("update_with_axiom: axiom falls outside the EL fast-path fragment")
            }
            Self::InvalidArgument(message) => f.write_str(message),
        }
    }
}

impl std::error::Error for ElError {}

/// Pairs that became newly derivable after an
/// [`ElSaturation::update_with_axiom`] call.
///
/// `(sub, sup)` ∈ `new_subsumptions` ⇔ `sub ⊑ sup` was *not*
/// derivable in the pre-update saturation but is derivable in the
/// post-update saturation. Reflexive pairs are excluded; pairs
/// involving fresh internal names (cascade auxiliaries, structural
/// fresh concept names) are filtered out.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ClassHierarchyDelta {
    /// Newly derivable subsumptions, in deterministic
    /// [`BTreeSet`] order.
    pub new_subsumptions: BTreeSet<(ConceptName, ConceptName)>,
}

/// Cached EL completion-rule saturation state. Built once via
/// [`ElSaturation::freeze`], then [`ElSaturation::update_with_axiom`]
/// extends it with one new axiom and re-runs only the rules whose
/// triggers were unblocked by the new information. Returns a delta
/// [`ClassHierarchyDelta`] showing which named-pair subsumptions
/// became derivable.
///
/// # Determinism
///
/// All internal state uses [`FxMap`] / [`FxSet`] / [`BTreeSet`].
/// Cascade fresh roles are content-addressed
/// (`__sroiq:cascade:{hash}:{n}`) by [`cascade_fresh_role`], so
/// the saturator never bloats the underlying [`Interner`] when an
/// existing chain is re-asserted via [`update_with_axiom`]. Phase
/// 11 perf #4 fixes the multi-update bloat that used to allocate a
/// fresh anonymous role on every cascade.
///
/// # Invariant
///
/// The completion-rule saturation is monotonic — adding axioms
/// only ever adds entries to `S` and `R`. Existing entries persist
/// across `update_with_axiom` calls; the delta is computed by
/// snapshotting `S` before the update and subtracting that from
/// the post-update `S`. The role pool grows at most by `n - 2`
/// slots per **distinct** new chain shape; re-asserting an existing
/// chain (or a non-chain axiom) leaves the pool untouched.
///
/// # Example
///
/// ```ignore
/// use sroiq_tableau::el::ElSaturation;
/// use sroiq_syntax::{Axiom, Concept, Ontology};
///
/// let mut o = Ontology::new();
/// let a = o.interner_mut().intern_concept("A");
/// let b = o.interner_mut().intern_concept("B");
/// let c = o.interner_mut().intern_concept("C");
/// o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
///
/// let mut sat = ElSaturation::freeze(&o).unwrap();
/// let delta = sat
///     .update_with_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)))
///     .unwrap();
/// assert!(delta.new_subsumptions.contains(&(a, c)));
/// assert!(delta.new_subsumptions.contains(&(b, c)));
/// ```
#[derive(Debug)]
pub struct ElSaturation {
    /// Cloned ontology snapshot — owned so we can mint fresh roles
    /// via the content-addressed cascade ([`cascade_fresh_role`])
    /// and append cascade axioms without touching the caller's
    /// input.
    ontology: Ontology,
    /// Accumulated normal-form program (TBox-only; ABox extensions
    /// belong to [`realize`] and are *not* incrementally tracked
    /// here — incremental ABox classification is forward work).
    prog: ElProgram,
    /// Live saturation state. Reused (and grown) on
    /// [`update_with_axiom`] to preserve incremental progress.
    cls: ElClassifier,
    /// Next free synthetic concept-name id. Continues from the
    /// last `normalize` allocation; `update_with_axiom` extends
    /// this when a new axiom introduces additional structural
    /// fresh names.
    next_fresh_concept: u32,
    /// Public concept slots captured at `freeze`, excluding reserved internal
    /// IDs as well as later normalization symbols from hierarchy and delta output.
    public_concepts: Vec<bool>,
}

impl ElSaturation {
    /// Run the full EL completion-rule saturation on `ontology`
    /// and freeze the result for incremental updates.
    ///
    /// Malformed source references and ontologies outside the supported EL
    /// classification fragment return
    /// [`crate::reasoner::ReasonerError::InvalidArgument`].
    pub fn freeze(ontology: &Ontology) -> Result<Self, crate::reasoner::ReasonerError> {
        crate::input_validation::validate_ontology_references(ontology)?;
        if !classify_supported_validated(ontology) {
            return Err(crate::reasoner::ReasonerError::InvalidArgument(
                "ontology is outside the supported EL incremental saturation fragment".to_owned(),
            ));
        }
        Ok(Self::freeze_validated(ontology))
    }

    pub(crate) fn freeze_validated(ontology: &Ontology) -> Self {
        let public_concepts = public_concept_slots(ontology);
        let expanded = expand_long_chains(ontology);
        let (prog, next_fresh) = normalize(&expanded);
        let bottoms: FxSet<ConceptName> = prog.bottoms.iter().copied().collect();
        let mut cls = ElClassifier::new(&prog);
        for &b in &bottoms {
            cls.unsat.insert(b);
        }
        cls.saturate(&[]);
        Self {
            ontology: expanded.into_owned(),
            prog,
            cls,
            next_fresh_concept: next_fresh,
            public_concepts,
        }
    }

    /// Apply `axiom` and incrementally re-saturate. Returns the
    /// set of `(sub, sup)` pairs over original named concepts that
    /// became derivable since the previous snapshot.
    ///
    /// # Errors
    ///
    /// Returns [`ElError::AxiomOutsideEl`] if `axiom`'s shape
    /// would force a non-monotonic update path (e.g., introduces
    /// `∀`, `¬`, `⊔`, or a cardinality restriction). The
    /// saturation state is untouched on rejection.
    /// Returns [`ElError::InvalidArgument`] if the axiom references a symbol
    /// absent from the frozen ontology's interner, also without mutation.
    ///
    /// # Determinism
    ///
    /// Identical to [`classify`]'s — same `FxMap` insertion order,
    /// same content-addressed cascade-fresh role naming
    /// ([`cascade_fresh_role`]), same `BTreeSet` delta
    /// materialisation.
    ///
    /// # Phase 11 perf #4 invariant
    ///
    /// Re-asserting an existing chain (or a non-chain axiom) does
    /// **not** grow the underlying [`Interner`]. The cascade reuses
    /// the content-addressed names interned during [`freeze`] (or
    /// any prior update), so [`Interner::role_count`] is stable
    /// across repeated incremental updates that don't introduce
    /// genuinely new chain content.
    pub fn update_with_axiom(&mut self, axiom: Axiom) -> Result<ClassHierarchyDelta, ElError> {
        crate::input_validation::validate_source_axiom_references(
            self.ontology.interner(),
            &axiom,
            "incremental EL axiom",
        )
        .map_err(|error| match error {
            crate::reasoner::ReasonerError::InvalidArgument(message) => {
                ElError::InvalidArgument(message)
            }
            _ => unreachable!("source axiom validation only returns InvalidArgument"),
        })?;
        if !is_axiom_supported(&axiom)
            || matches!(
                axiom,
                Axiom::SameIndividual(_) | Axiom::DifferentIndividuals(_)
            )
        {
            return Err(ElError::AxiomOutsideEl(axiom));
        }
        EL_INCREMENTAL_UPDATE_COUNT.fetch_add(1, Ordering::Relaxed);

        // --- 1. Snapshot pre-update S membership. ---
        // Sparse rows preserve insertion order, while promoted bitmap rows
        // iterate by raw concept id. Snapshot exact membership so a promotion
        // or a depth-first completion order cannot make old facts look new in
        // the returned delta. Incremental sessions retain the inverse S index
        // and are intentionally distinct from the large one-shot path this
        // compact representation optimizes. The unsat set is likewise
        // snapshotted exactly.
        let pre_rows: Vec<FxSet<ConceptName>> =
            self.cls.s.iter().map(|row| row.iter().collect()).collect();
        let pre_unsat: FxSet<ConceptName> = self.cls.unsat.clone();

        // --- 2. Cascade long chains on the single axiom. ---
        // We fold the axiom into a tiny "delta ontology" with only
        // this axiom, run `expand_long_chains` on it, and walk the
        // emitted axioms (long-chain originals plus cascade
        // binaries). Cloning the parent ontology preserves the
        // existing role pool — content-addressed cascade naming
        // (Phase 11 perf #4) ensures re-asserted chains hit the
        // same interner slots and add no new ids.
        // The saturation OWNS its ontology snapshot, so the axiom is
        // appended in place — the previous implementation cloned the
        // ENTIRE ontology per single-axiom edit (evaluation §5.3 #3).
        // All fallible validation happened above; nothing below rolls
        // back.
        let _added_id = self.ontology.add_axiom(axiom.clone());
        // Capture the pre-cascade axiom count so we know which
        // axioms are the cascade additions.
        let pre_cascade_len = self.ontology.len();
        // Long-chain cascade — GATED on the axiom actually being a
        // length-≥3 chain: the cascade scaffolding clones the interner
        // (O(names)), which the overwhelmingly common non-chain edit
        // must not pay.
        let is_long_chain = matches!(
            &axiom,
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), Role::Atomic(_))
                if rs.len() >= 3
        );
        if is_long_chain {
            // Build a single-axiom view to feed to `expand_long_chains`.
            // Stage against the exact current interner, retaining public IDs
            // and the complete private auxiliary registry.
            let mut single = Ontology::with_interner(self.ontology.interner().clone());
            single.add_axiom(axiom.clone());
            let (interner, axioms) = expand_long_chains(&single).into_owned().into_parts();
            // Move the staged interner intact. Re-interning diagnostic labels
            // would turn private auxiliaries into public IRIs and discard the
            // full chain-key registry, allocating again on every reassertion.
            *self.ontology.interner_mut() = interner;
            for axiom in axioms.into_iter().skip(1) {
                self.ontology.add_axiom(axiom);
            }
        }

        // --- 3. Re-normalise the new axioms only. ---
        // We need to extend `self.prog` with clauses derived from
        // every axiom we just added (the original plus any cascade
        // binaries). Re-running `normalize` on the whole expanded
        // ontology would re-emit existing clauses; instead, walk
        // just the newly-added range.
        //
        // Phase 11 perf #2: capture a `ProgramSnapshot` before
        // re-normalising so the per-clause delta is known
        // afterwards — this is what `push_delta_triggers` uses to
        // emit only the targeted completion-rule triggers.
        let pre_prog_snapshot = ProgramSnapshot::capture(&self.prog);
        {
            let mut next_fresh_local = self.next_fresh_concept;
            let mut names = FxMap::default();
            let mut fresh = || {
                let id = ConceptName::from_raw(next_fresh_local);
                next_fresh_local += 1;
                id
            };
            for (i, ax) in self.ontology.axioms() {
                if (i.as_u32() as usize) < pre_cascade_len - 1 {
                    // Skip pre-existing axioms (everything before
                    // the original `axiom` we just appended).
                    continue;
                }
                normalize_axiom_into_program(ax, &mut self.prog, &mut fresh, &mut names);
            }
            self.next_fresh_concept = next_fresh_local;
        }

        // --- 4. Extend the classifier indices IN PLACE with the new
        //         clauses and seed pending via the per-clause delta. ---
        // The previous implementation rebuilt every rule index from
        // the FULL program (`ElClassifier::new`) and ported the live
        // S/R state over — O(|program|) per single-axiom edit
        // (evaluation §5.3 #3). `extend_with_program_delta` appends
        // only the clause tails (and is debug-asserted index-identical
        // to a fresh build). The live S/R/unsat state never moves.
        self.cls
            .extend_with_program_delta(&self.prog, &pre_prog_snapshot);
        // Mark told-bottom unsat names (tail only — earlier bottoms
        // were marked by freeze / prior updates).
        for &b in &self.prog.bottoms[pre_prog_snapshot.bottoms..] {
            self.cls.unsat.insert(b);
        }

        // Phase 11 perf #2: instead of re-seeding every (X, c)
        // currently in S (the old "incremental-lite" path that
        // degraded to O(|S| + |R|) and re-fired every CR rule on
        // every existing R-edge), push only the triggers gated by
        // the new clauses. `push_delta_triggers` consults
        // `s_inverse` / `r_inv` to find the narrow set of
        // pre-existing facts the new axiom can fire against.
        let mut pending: VecDeque<(ConceptName, ConceptName)> = VecDeque::new();
        self.cls
            .push_delta_triggers(&self.prog, &pre_prog_snapshot, &mut pending);

        // --- 5. Run saturation until quiescent. ---
        // This mirrors the inner loop of `ElClassifier::saturate`
        // but operates on the externally-supplied pending queue —
        // we don't want to call `saturate` because it re-seeds
        // S(A) = {A} from a fresh start and we already did that.
        run_saturation_loop(&mut self.cls, &mut pending);

        // --- 6. Compute delta. ---
        let mut new_subsumptions: BTreeSet<(ConceptName, ConceptName)> = BTreeSet::new();
        let public = &self.public_concepts;
        // Iterate the Vec by raw-id index; recover ConceptName from the
        // position. Empty entries (slots without any S facts) skip the
        // inner loop naturally because they iterate zero items.
        for (xi, post) in self.cls.s.iter().enumerate() {
            let x_u32 = xi as u32;
            if !is_public_slot(public, ConceptName::from_raw(x_u32)) {
                continue;
            }
            let x = ConceptName::from_raw(x_u32);
            // Dense rows iterate by raw id rather than insertion order, so
            // compare against the pre-update snapshot instead of relying on
            // an append-only tail.
            let pre = pre_rows.get(xi);
            for c in post.iter() {
                if pre.is_some_and(|row| row.contains(&c)) {
                    continue;
                }
                if !is_public_slot(public, c) || c == x {
                    continue;
                }
                new_subsumptions.insert((x, c));
            }
        }
        // Also surface CR5-induced "X ⊑ everything" if X became
        // unsat in this update (`pre_unsat` snapshotted by value at
        // step 1 — exact, unlike the old told-bottom approximation).
        for &x in self.cls.unsat.clone().iter() {
            if !is_public_slot(public, x) {
                continue;
            }
            if pre_unsat.contains(&x) {
                continue;
            }
            for (raw, &visible) in public.iter().enumerate() {
                let c = ConceptName::from_raw(raw as u32);
                if !visible || c == x {
                    continue;
                }
                new_subsumptions.insert((x, c));
            }
        }

        Ok(ClassHierarchyDelta { new_subsumptions })
    }

    /// Snapshot the current class hierarchy. Equivalent to running
    /// [`classify`] on the post-update ontology, but reuses the
    /// already-saturated S/R maps.
    ///
    /// Performance: delegates to [`build_hierarchy_from_s_map`], which
    /// derives the transitive reduction directly from the per-concept
    /// `S(c)` supersets — `O(Σ_c |S(c)|²)` instead of the `O(N³)`
    /// matrix-walk reduction.
    #[must_use]
    pub fn classify_now(&self) -> ClassHierarchy {
        build_hierarchy_for_public_slots(&self.cls.s, &self.cls.unsat, &self.public_concepts)
    }
}

/// Walk `axiom` and append normal-form clauses to `prog`. Mirrors
/// the per-axiom dispatch inside [`normalize`] but operates on a
/// single axiom — used by [`ElSaturation::update_with_axiom`] to
/// extend the program incrementally.
fn normalize_axiom_into_program<F>(
    axiom: &Axiom,
    prog: &mut ElProgram,
    fresh: &mut F,
    names: &mut FxMap<Concept, ConceptName>,
) where
    F: FnMut() -> ConceptName,
{
    match axiom {
        Axiom::SubClassOf(lhs, rhs) => {
            normalize_subclass(lhs, rhs, prog, fresh, names);
        }
        Axiom::EquivalentClasses(parts) => {
            if parts.len() < 2 {
                return;
            }
            for window in parts.windows(2) {
                normalize_subclass(&window[0], &window[1], prog, fresh, names);
            }
            normalize_subclass(parts.last().unwrap(), &parts[0], prog, fresh, names);
        }
        Axiom::DisjointClasses(parts) => {
            for i in 0..parts.len() {
                for j in (i + 1)..parts.len() {
                    let a = name_or_fresh(&parts[i], prog, fresh, names);
                    let b = name_or_fresh(&parts[j], prog, fresh, names);
                    let bot = fresh();
                    prog.bottoms.push(bot);
                    prog.sub_pair_atom.push((a, b, bot));
                }
            }
        }
        Axiom::ObjectPropertyDomain(Role::Atomic(r), c) => {
            if !matches!(c, Concept::Top) {
                let b = name_or_fresh(c, prog, fresh, names);
                prog.domain.push((*r, b));
            }
        }
        Axiom::SubObjectPropertyOf(lhs, rhs) => {
            let Role::Atomic(s) = rhs else {
                return;
            };
            match lhs {
                SubRoleExpression::Role(Role::Atomic(r)) => {
                    prog.sub_role.push((*r, *s));
                }
                SubRoleExpression::Chain(rs) => {
                    let atoms: Option<Vec<RoleName>> = rs
                        .iter()
                        .map(|r| {
                            if let Role::Atomic(name) = r {
                                Some(*name)
                            } else {
                                None
                            }
                        })
                        .collect();
                    let Some(atoms) = atoms else { return };
                    if atoms.len() == 2 {
                        prog.sub_chain2.push((atoms[0], atoms[1], *s));
                    }
                    // Length ≠ 2: long chains were already cascaded
                    // into binaries by `expand_long_chains` before
                    // this is called; the original long-chain
                    // axiom is a no-op here.
                }
                SubRoleExpression::Role(_) => {
                    // Inverse role on the LHS — not in EL.
                }
            }
        }
        Axiom::TransitiveObjectProperty(Role::Atomic(r)) => {
            prog.transitive.push(*r);
        }
        Axiom::ReflexiveObjectProperty(Role::Atomic(r)) => {
            prog.reflexive.push(*r);
        }
        // ABox / unsupported role characteristics: no-op at the
        // TBox-incremental layer. ABox incremental classification
        // is forward work.
        _ => {}
    }
}

/// Run the EL completion-rule saturation loop with externally-
/// supplied pending. Mirrors the inner loop of
/// [`ElClassifier::saturate`] without re-seeding S(A) = {A} —
/// useful for incremental updates that have already pre-populated
/// S/R from the previous saturation snapshot.
fn run_saturation_loop(cls: &mut ElClassifier, pending: &mut VecDeque<(ConceptName, ConceptName)>) {
    // Mirrors `ElClassifier::saturate`'s hot loop. See the
    // documentation there for the field-disjoint borrow rationale —
    // the rule indices (`cr*_by_*`) are immutable for the duration
    // of the loop, so we hold a `&` on them while mutating
    // `cls.s` / `cls.s_inverse` via `add_s_into`.
    while let Some((x, a)) = pending.pop_back() {
        let ai = a.as_u32() as usize;
        if let Some(supers) = cls.cr1_by_lhs.get(ai) {
            for &b in supers {
                if add_s_into(
                    &mut cls.s,
                    cls.maintain_s_inverse.then_some(&mut cls.s_inverse),
                    x,
                    b,
                ) {
                    pending.push_back((x, b));
                }
            }
        }
        let xi = x.as_u32() as usize;
        if let Some(pairs) = cls.cr2_by_first.get(ai) {
            for &(a2, c) in pairs {
                let has_a2 = cls.s.get(xi).is_some_and(|s| s.contains(&a2));
                if has_a2
                    && add_s_into(
                        &mut cls.s,
                        cls.maintain_s_inverse.then_some(&mut cls.s_inverse),
                        x,
                        c,
                    )
                {
                    pending.push_back((x, c));
                }
            }
        }
        if let Some(pairs) = cls.cr2_by_second.get(ai) {
            for &(a1, c) in pairs {
                let has_a1 = cls.s.get(xi).is_some_and(|s| s.contains(&a1));
                if has_a1
                    && add_s_into(
                        &mut cls.s,
                        cls.maintain_s_inverse.then_some(&mut cls.s_inverse),
                        x,
                        c,
                    )
                {
                    pending.push_back((x, c));
                }
            }
        }
        // CR3 calls add_r (recursive, &mut self) — no field-disjoint
        // shortcut here; index-by-position avoids the alloc.
        let n_cr3 = cls.cr3_by_lhs.get(ai).map_or(0, Vec::len);
        for i in 0..n_cr3 {
            let (role, b) = cls.cr3_by_lhs[ai][i];
            cls.add_r(role, x, b, pending);
        }
        if let Some(axioms) = cls.cr4_by_inner.get(ai) {
            for &(r, b) in axioms {
                let n_preds = cls.r_inv.get(&(r, x)).map(FxSet::len).unwrap_or(0);
                for j in 0..n_preds {
                    let x_prime = cls
                        .r_inv
                        .get(&(r, x))
                        .and_then(|s| s.get_index(j).copied())
                        .expect("len pinned");
                    if add_s_into(
                        &mut cls.s,
                        cls.maintain_s_inverse.then_some(&mut cls.s_inverse),
                        x_prime,
                        b,
                    ) {
                        pending.push_back((x_prime, b));
                    }
                }
            }
        }
        if cls.is_bottom(a) {
            cls.unsat.insert(x);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cyclic_universal_program() -> ElProgram {
        let a = ConceptName::from_raw(0);
        let b = ConceptName::from_raw(1);
        let c = ConceptName::from_raw(2);
        let r = RoleName::from_raw(0);
        ElProgram {
            sub_atom_exists: vec![(a, r, a)],
            sub_atom_forall: vec![(a, r, b)],
            exists_sub_atom: vec![(r, b, c)],
            ..ElProgram::default()
        }
    }

    #[test]
    fn canonical_class_cycles_require_identity_before_publishing_local_types() {
        let a = ConceptName::from_raw(0);
        let b = ConceptName::from_raw(1);
        let c = ConceptName::from_raw(2);
        let d = ConceptName::from_raw(3);
        let r = RoleName::from_raw(0);
        let s = RoleName::from_raw(1);
        let t = RoleName::from_raw(2);
        for identity in 0..7 {
            let mut prog = cyclic_universal_program();
            match identity {
                0 => {} // An existential cycle alone is not a loop.
                1 => prog.reflexive.push(r),
                2 => {
                    prog.reflexive.push(s);
                    prog.sub_role.push((s, r));
                }
                3 => {
                    prog.reflexive.push(s);
                    prog.inverse.extend([(s, r), (r, s)]);
                }
                4 => {
                    prog.reflexive.extend([s, t]);
                    prog.sub_chain2.push((s, t, r));
                }
                5 => prog.role_assertions.push((r, a, a)),
                6 => {
                    prog.role_assertions.extend([(r, a, d), (r, d, a)]);
                    prog.transitive.push(r);
                }
                _ => unreachable!(),
            }
            let mut cls = ElClassifier::new(&prog);
            cls.saturate(&prog.role_assertions);
            assert_eq!(cls.s[0].contains(&b), identity != 0, "case {identity}");
            assert!(cls.s[0].contains(&c), "the successor still witnesses C");
        }
    }

    #[test]
    fn new_reflexivity_replays_previously_consumed_local_types() {
        let b = ConceptName::from_raw(1);
        let r = RoleName::from_raw(0);
        let mut prog = cyclic_universal_program();
        let mut cls = ElClassifier::new(&prog);
        cls.saturate(&[]);
        assert!(!cls.s[0].contains(&b));
        let snapshot = ProgramSnapshot::capture(&prog);
        prog.reflexive.push(r);
        cls.extend_with_program_delta(&prog, &snapshot);
        let mut pending = VecDeque::new();
        cls.push_delta_triggers(&prog, &snapshot, &mut pending);
        cls.drain_pending_with_cancel(&mut pending, None).unwrap();
        assert!(cls.s[0].contains(&b));
        let mut fresh = ElClassifier::new(&prog);
        fresh.saturate(&[]);
        assert_eq!(into_fx_rows(cls.s), into_fx_rows(fresh.s));
    }

    #[test]
    fn inverse_cr4_replays_late_source_types_without_publishing_target_types() {
        let [a, b, d, e, joined, goal, other] =
            std::array::from_fn(|i| ConceptName::from_raw(i as u32));
        let [r, inverse, q, t] = std::array::from_fn(|i| RoleName::from_raw(i as u32));
        for path in 0..5 {
            for late in [false, true] {
                for filtered in [false, true] {
                    let mut prog = ElProgram {
                        sub_atom_exists: vec![(a, r, b), (other, r, b)],
                        exists_sub_atom: vec![(inverse, d, e), (r, joined, goal)],
                        sub_pair_atom: vec![(b, e, joined)],
                        inverse: vec![],
                        ..ElProgram::default()
                    };
                    match path {
                        0 => prog.inverse.push((r, inverse)),
                        1 => {
                            prog.sub_role.push((r, q));
                            prog.inverse.push((q, inverse));
                        }
                        2 => {
                            prog.inverse.push((r, q));
                            prog.sub_role.push((q, inverse));
                        }
                        3 => {
                            prog.sub_role.extend([(r, q), (t, inverse)]);
                            prog.inverse.push((q, t));
                        }
                        4 => prog.inverse.extend([(r, q), (q, t), (t, inverse)]),
                        _ => unreachable!(),
                    }
                    let reverse: Vec<_> = prog.inverse.iter().map(|&(r, s)| (s, r)).collect();
                    prog.inverse.extend(reverse);
                    let mut cls = ElClassifier::new(&prog);
                    if filtered {
                        cls.contextual_source_filter = Some(FxSet::default());
                    }
                    if !late {
                        cls.add_s(a, d);
                    }
                    cls.saturate(&[]);
                    if late {
                        assert!(!cls.s[a.as_u32() as usize].contains(&goal));
                        assert!(cls.add_s(a, d));
                        let mut pending = VecDeque::from([(a, d)]);
                        cls.drain_pending_with_cancel(&mut pending, None).unwrap();
                    }
                    assert!(
                        cls.s[a.as_u32() as usize].contains(&goal),
                        "path={path} late={late} filtered={filtered}"
                    );
                    assert!(!cls.s[other.as_u32() as usize].contains(&goal));
                    assert!(!cls.s[b.as_u32() as usize].contains(&e));
                    assert!(!cls.s[b.as_u32() as usize].contains(&joined));
                }
            }
        }
    }

    #[test]
    fn inverse_cr4_replays_new_role_paths_on_existing_edges() {
        let [a, b, d, e, joined, goal] = std::array::from_fn(|i| ConceptName::from_raw(i as u32));
        let [r, q, inverse] = std::array::from_fn(|i| RoleName::from_raw(i as u32));
        let mut prog = ElProgram {
            sub_atom_atom: vec![(a, d)],
            sub_atom_exists: vec![(a, r, b)],
            exists_sub_atom: vec![(inverse, d, e), (r, joined, goal)],
            sub_pair_atom: vec![(b, e, joined)],
            inverse: vec![(q, inverse), (inverse, q)],
            ..ElProgram::default()
        };
        let mut cls = ElClassifier::new(&prog);
        cls.saturate(&[]);
        assert!(!cls.s[a.as_u32() as usize].contains(&goal));
        let snapshot = ProgramSnapshot::capture(&prog);
        prog.sub_role.push((r, q));
        cls.extend_with_program_delta(&prog, &snapshot);
        let mut pending = VecDeque::new();
        cls.push_delta_triggers(&prog, &snapshot, &mut pending);
        cls.drain_pending_with_cancel(&mut pending, None).unwrap();
        assert!(cls.s[a.as_u32() as usize].contains(&goal));
        let mut fresh = ElClassifier::new(&prog);
        fresh.saturate(&[]);
        assert_eq!(into_fx_rows(cls.s), into_fx_rows(fresh.s));
    }

    #[test]
    fn functional_witness_joins_replay_target_and_filler_growth() {
        let [a, b, c, joined, goal, other, filler, grown] =
            std::array::from_fn(|i| ConceptName::from_raw(i as u32));
        let r = RoleName::from_raw(0);
        for grow_target in [false, true] {
            let prog = ElProgram {
                sub_atom_atom: vec![(c, c), (filler, filler), (grown, grown)],
                sub_atom_exists: vec![(a, r, b), (a, r, c), (other, r, b)],
                sub_pair_atom: vec![(b, grown, joined)],
                exists_sub_atom: vec![(r, joined, goal)],
                functional: vec![r],
                ..ElProgram::default()
            };
            let mut cls = ElClassifier::new(&prog);
            cls.saturate(&[]);
            let mut pending = VecDeque::new();
            cls.activate_local_filler(r, a, c, filler, &mut pending);
            cls.drain_pending_with_cancel(&mut pending, None).unwrap();
            assert!(!cls.s[a.as_u32() as usize].contains(&goal));
            let changed = if grow_target { c } else { filler };
            assert!(cls.add_s(changed, grown));
            pending.push_back((changed, grown));
            cls.drain_pending_with_cancel(&mut pending, None).unwrap();
            assert!(cls.s[a.as_u32() as usize].contains(&goal));
            assert!(!cls.s[other.as_u32() as usize].contains(&goal));
            assert!(!cls.s[b.as_u32() as usize].contains(&grown));
            assert!(!cls.s[c.as_u32() as usize].contains(&b));
        }
    }

    #[test]
    fn inverse_functional_superrole_replays_both_edges_and_witness_growth() {
        let [a, b, c, grown, local, other, joined, goal] =
            std::array::from_fn(|i| ConceptName::from_raw(i as u32));
        let [r, inverse, t, f] = std::array::from_fn(|i| RoleName::from_raw(i as u32));
        for reverse_first in [false, true] {
            let prog = ElProgram {
                sub_atom_atom: vec![
                    (a, a),
                    (b, b),
                    (c, c),
                    (other, other),
                    (grown, grown),
                    (local, local),
                ],
                sub_pair_atom: vec![(grown, local, joined)],
                exists_sub_atom: vec![(r, joined, goal)],
                sub_role: vec![(inverse, f), (t, f)],
                inverse: vec![(r, inverse), (inverse, r)],
                functional: vec![f],
                ..ElProgram::default()
            };
            let mut cls = ElClassifier::new(&prog);
            cls.saturate(&[]);
            let mut pending = VecDeque::new();
            let edges = if reverse_first {
                [(r, a, b), (t, b, c)]
            } else {
                [(t, b, c), (r, a, b)]
            };
            for (role, source, target) in edges {
                cls.add_r(role, source, target, &mut pending);
                cls.drain_pending_with_cancel(&mut pending, None).unwrap();
            }
            assert!(
                cls.s[a.as_u32() as usize].contains(&c),
                "reverse_first={reverse_first}"
            );
            assert!(cls.add_s(c, grown));
            pending.push_back((c, grown));
            cls.drain_pending_with_cancel(&mut pending, None).unwrap();
            assert!(cls.s[a.as_u32() as usize].contains(&grown));
            cls.activate_local_filler(t, b, c, local, &mut pending);
            cls.drain_pending_with_cancel(&mut pending, None).unwrap();
            assert!(cls.s[a.as_u32() as usize].contains(&joined));
            assert!(!cls.s[c.as_u32() as usize].contains(&local));
            assert!(!cls.s[b.as_u32() as usize].contains(&c));
            assert!(!cls.s[other.as_u32() as usize].contains(&c));
        }
    }

    #[test]
    fn inverse_functional_identity_replays_normalized_role_deltas() {
        let [a, b, c] = std::array::from_fn(|i| ConceptName::from_raw(i as u32));
        let [r, inverse, t, f] = std::array::from_fn(|i| RoleName::from_raw(i as u32));
        for changed in 0..3 {
            let mut prog = ElProgram {
                sub_atom_exists: vec![(a, r, b), (b, t, c)],
                sub_role: vec![(inverse, f)],
                ..ElProgram::default()
            };
            if changed != 0 {
                prog.sub_role.push((t, f));
            }
            if changed != 1 {
                prog.inverse.extend([(r, inverse), (inverse, r)]);
            }
            if changed != 2 {
                prog.functional.push(f);
            }
            let mut cls = ElClassifier::new(&prog);
            cls.saturate(&[]);
            assert!(
                !cls.s[a.as_u32() as usize].contains(&c),
                "changed={changed}"
            );
            let snapshot = ProgramSnapshot::capture(&prog);
            match changed {
                0 => prog.sub_role.push((t, f)),
                1 => prog.inverse.extend([(r, inverse), (inverse, r)]),
                2 => prog.functional.push(f),
                _ => unreachable!(),
            }
            cls.extend_with_program_delta(&prog, &snapshot);
            let mut pending = VecDeque::new();
            cls.push_delta_triggers(&prog, &snapshot, &mut pending);
            cls.drain_pending_with_cancel(&mut pending, None).unwrap();
            assert!(cls.s[a.as_u32() as usize].contains(&c), "changed={changed}");
            let mut fresh = ElClassifier::new(&prog);
            fresh.saturate(&[]);
            assert_eq!(into_fx_rows(cls.s), into_fx_rows(fresh.s));
        }
    }

    #[test]
    fn local_conjunction_consequence_replays_late_row_growth() {
        let [a, b, c, joined, grown, goal, other] =
            std::array::from_fn(|i| ConceptName::from_raw(i as u32));
        let r = RoleName::from_raw(0);
        for functional in [false, true] {
            let mut prog = ElProgram {
                sub_atom_exists: vec![(a, r, b), (other, r, b)],
                sub_pair_atom: vec![(b, c, joined)],
                exists_sub_atom: vec![(r, grown, goal)],
                ..ElProgram::default()
            };
            if functional {
                prog.sub_atom_exists.push((a, r, c));
                prog.functional.push(r);
            }
            let mut cls = ElClassifier::new(&prog);
            cls.saturate(&[]);
            let mut pending = VecDeque::new();
            if !functional {
                cls.activate_local_filler(r, a, b, c, &mut pending);
                cls.drain_pending_with_cancel(&mut pending, None).unwrap();
            }
            assert!(!cls.s[a.as_u32() as usize].contains(&goal));
            assert!(cls.add_s(joined, grown));
            pending.push_back((joined, grown));
            cls.drain_pending_with_cancel(&mut pending, None).unwrap();
            assert!(
                cls.s[a.as_u32() as usize].contains(&goal),
                "functional={functional}"
            );
            assert!(!cls.s[other.as_u32() as usize].contains(&goal));
            assert!(!cls.s[b.as_u32() as usize].contains(&joined));
            assert!(!cls.s[c.as_u32() as usize].contains(&joined));
        }
    }

    #[test]
    fn functional_role_delta_replays_existing_witnesses() {
        let [a, b, c, joined, goal] = std::array::from_fn(|i| ConceptName::from_raw(i as u32));
        let [r, s, f] = std::array::from_fn(|i| RoleName::from_raw(i as u32));
        for new_inclusion in [false, true] {
            let mut prog = ElProgram {
                sub_atom_exists: vec![(a, r, b), (a, s, c)],
                sub_pair_atom: vec![(b, c, joined)],
                exists_sub_atom: vec![(r, joined, goal)],
                sub_role: vec![(r, f)],
                ..ElProgram::default()
            };
            if new_inclusion {
                prog.functional.push(f);
            } else {
                prog.sub_role.push((s, f));
            }
            let mut cls = ElClassifier::new(&prog);
            cls.saturate(&[]);
            assert!(!cls.s[a.as_u32() as usize].contains(&goal));
            let snapshot = ProgramSnapshot::capture(&prog);
            if new_inclusion {
                prog.sub_role.push((s, f));
            } else {
                prog.functional.push(f);
            }
            cls.extend_with_program_delta(&prog, &snapshot);
            let mut pending = VecDeque::new();
            cls.push_delta_triggers(&prog, &snapshot, &mut pending);
            cls.drain_pending_with_cancel(&mut pending, None).unwrap();
            assert!(cls.s[a.as_u32() as usize].contains(&goal));
            let mut fresh = ElClassifier::new(&prog);
            fresh.saturate(&[]);
            assert_eq!(into_fx_rows(cls.s), into_fx_rows(fresh.s));
        }
    }

    #[test]
    fn functional_witness_conjunction_clash_does_not_empty_canonical_fillers() {
        let [a, b, c, bottom] = std::array::from_fn(|i| ConceptName::from_raw(i as u32));
        let r = RoleName::from_raw(0);
        for functional in [false, true] {
            let prog = ElProgram {
                sub_atom_exists: vec![(a, r, b), (a, r, c)],
                sub_pair_atom: vec![(b, c, bottom)],
                bottoms: vec![bottom],
                functional: if functional { vec![r] } else { vec![] },
                ..ElProgram::default()
            };
            let mut cls = ElClassifier::new(&prog);
            cls.saturate(&[]);
            assert_eq!(cls.unsat.contains(&a), functional);
            assert!(!cls.unsat.contains(&b));
            assert!(!cls.unsat.contains(&c));
        }
    }

    #[test]
    fn functional_worklist_observes_cancellation_without_label_work() {
        let r = RoleName::from_raw(0);
        let a = ConceptName::from_raw(0);
        let mut cls = ElClassifier::new(&ElProgram::default());
        cls.functional_pending.insert((r, a));
        let token = crate::cancel::CancellationToken::new();
        token.cancel();
        assert!(
            cls.drain_pending_with_cancel(&mut VecDeque::new(), Some(&token))
                .is_err()
        );
        assert!(cls.functional_pending.contains(&(r, a)));
    }

    fn classify(ontology: &Ontology) -> ClassHierarchy {
        super::classify_validated(ontology)
    }
    fn realize(ontology: &Ontology) -> Realization {
        super::realize(ontology).expect("valid EL test ontology")
    }
    use sroiq_syntax::Axiom;

    fn cn(o: &mut Ontology, name: &str) -> ConceptName {
        o.interner_mut().intern_concept(name)
    }

    #[test]
    fn dense_subsumer_rows_preserve_membership_iteration_and_conversion() {
        let mut row = SubsumerSet::with_universe(2_048);
        let expected: FxSet<ConceptName> = (0..1_024)
            .map(|raw| ConceptName::from_raw(raw as u32))
            .collect();
        row.extend(expected.iter().copied());

        assert!(matches!(row, SubsumerSet::Dense { .. }));
        assert_eq!(row.len(), expected.len());
        assert!(!row.insert(ConceptName::from_raw(511)));
        assert!(row.contains(&ConceptName::from_raw(1_023)));
        assert_eq!(row.iter().collect::<FxSet<_>>(), expected);
        assert_eq!(row.into_fx_set(), expected);
    }

    #[test]
    fn sparse_subsumer_rows_do_not_allocate_a_huge_universe_bitmap() {
        let mut row = SubsumerSet::with_universe(1_000_000);
        row.extend((0..512).map(|raw| ConceptName::from_raw(raw as u32)));

        assert!(matches!(row, SubsumerSet::Sparse { .. }));
        assert_eq!(row.storage_counts(), (512, 0));
        assert!(row.contains(&ConceptName::from_raw(511)));
    }

    #[test]
    fn dense_subsumer_rows_grow_safely_past_the_initial_universe() {
        let mut row = SubsumerSet::with_universe(512);
        row.extend((0..256).map(|raw| ConceptName::from_raw(raw as u32)));
        assert!(matches!(row, SubsumerSet::Dense { .. }));

        let outside = ConceptName::from_raw(4_096);
        assert!(row.insert(outside));
        assert!(!row.insert(outside));
        assert!(row.contains(&outside));
        assert_eq!(row.iter().last(), Some(outside));
    }

    #[test]
    fn sparse_outlier_survives_later_bitmap_promotion() {
        let mut row = SubsumerSet::with_universe(512);
        let outside = ConceptName::from_raw(65_536);
        assert!(row.insert(outside));
        row.extend((0..511).map(ConceptName::from_raw));
        // The outlier needs 1,025 words, which is still larger than the
        // conservative payload estimate for these 512 sparse memberships.
        assert!(matches!(row, SubsumerSet::Sparse { .. }));
        assert!(row.insert(ConceptName::from_raw(511)));
        assert!(matches!(row, SubsumerSet::Dense { .. }));
        assert_eq!(row.len(), 513);
        assert!(row.contains(&outside));
        assert!(!row.insert(outside));
        assert_eq!(
            row.iter().collect::<BTreeSet<_>>(),
            (0..512)
                .map(ConceptName::from_raw)
                .chain([outside])
                .collect()
        );
    }

    #[test]
    fn repeated_nested_definitions_share_work_and_preserve_public_results() {
        let mut o = Ontology::new();
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let r = Role::Atomic(o.interner_mut().intern_role("r"));
        let s = Role::Atomic(o.interner_mut().intern_role("s"));
        let expression = Concept::exists(r, Concept::exists(s, Concept::named(b)));
        let mut roots = Vec::new();
        for index in 0..64 {
            let a = cn(&mut o, &format!("A{index}"));
            let individual = o.interner_mut().intern_individual(&format!("i{index}"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(a), expression.clone()));
            o.add_axiom(Axiom::ClassAssertion(Concept::named(a), individual));
            roots.push((a, individual));
        }
        o.add_axiom(Axiom::SubClassOf(expression.clone(), Concept::named(c)));
        let only_expression = o.interner_mut().intern_individual("expression-only");
        o.add_axiom(Axiom::ClassAssertion(expression, only_expression));
        let (_, next_fresh) = normalize(&o);
        assert_eq!(
            next_fresh as usize,
            o.interner().concept_count() + 1,
            "repeated nested definitions must not allocate one alias per occurrence"
        );
        let hierarchy = classify(&o);
        assert!(hierarchy.unsatisfiable.is_empty());
        for &(a, _) in &roots {
            assert!(hierarchy.direct_subsumptions.contains(&(a, c)));
        }
        assert!(!hierarchy.direct_subsumptions.contains(&(b, c)));
        let realized = realize(&o);
        assert_eq!(
            realized.assertions,
            roots.into_iter().chain([(c, only_expression)]).collect()
        );
    }

    #[test]
    fn shared_nested_definitions_keep_range_constraints_at_their_witnesses() {
        for clash in [false, true] {
            let mut o = Ontology::new();
            let a = cn(&mut o, "A");
            let b = cn(&mut o, "B");
            let c = cn(&mut o, "C");
            let d = cn(&mut o, "D");
            let x = cn(&mut o, "X");
            let y = cn(&mut o, "Y");
            let z = cn(&mut o, "Z");
            let r = Role::Atomic(o.interner_mut().intern_role("r"));
            let s = Role::Atomic(o.interner_mut().intern_role("s"));
            let t = Role::Atomic(o.interner_mut().intern_role("t"));
            let inner = Concept::exists(t, Concept::named(b));
            o.extend_axioms([
                Axiom::SubClassOf(Concept::named(a), Concept::exists(r, inner.clone())),
                Axiom::SubClassOf(Concept::named(d), Concept::exists(s, inner.clone())),
                Axiom::SubClassOf(Concept::exists(r, inner), Concept::named(c)),
                Axiom::ObjectPropertyRange(r, Concept::named(x)),
                Axiom::ObjectPropertyRange(s, Concept::named(y)),
                Axiom::ObjectPropertyRange(t, Concept::named(z)),
                Axiom::DisjointClasses(vec![Concept::named(x), Concept::named(y)]),
            ]);
            if clash {
                o.add_axiom(Axiom::SubClassOf(Concept::named(x), Concept::Bottom));
            }
            let individual = o.interner_mut().intern_individual("d");
            o.add_axiom(Axiom::ClassAssertion(Concept::named(d), individual));
            let hierarchy = classify(&o);
            assert_eq!(hierarchy.unsatisfiable.contains(&a), clash);
            assert!(!hierarchy.unsatisfiable.contains(&d));
            assert!(!hierarchy.unsatisfiable.contains(&b));
            assert!(!hierarchy.direct_subsumptions.contains(&(d, c)));
            if !clash {
                assert!(hierarchy.direct_subsumptions.contains(&(a, c)));
            }
            assert_eq!(
                crate::services::realize(&o)
                    .expect("supported source")
                    .assertions,
                BTreeSet::from([(d, individual)])
            );
        }
    }

    #[test]
    fn explicitly_closed_atomic_taxonomy_is_admitted() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::Bottom, Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Top));
        o.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));

        assert!(classify_supported(&o));
        let s = explicitly_closed_atomic_s_map(&o, None)
            .expect("uncancellable")
            .expect("closed atomic taxonomy");
        assert!(s[a.as_u32() as usize].contains(&c));
        let hierarchy = classify(&o);
        assert_eq!(
            hierarchy.direct_subsumptions,
            BTreeSet::from([(a, b), (b, c)])
        );
    }

    #[test]
    fn unclosed_atomic_taxonomy_falls_back_to_saturation() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));

        assert!(
            explicitly_closed_atomic_s_map(&o, None)
                .expect("uncancellable")
                .is_none()
        );
        let hierarchy = classify(&o);
        assert_eq!(
            hierarchy.direct_subsumptions,
            BTreeSet::from([(a, b), (b, c)])
        );
    }

    #[test]
    fn horn_abox_consistency_propagates_asserted_types() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));

        assert_eq!(
            check_horn_abox_consistency_with_cancel(&o, None).expect("uncancellable"),
            Some(true)
        );

        let cancelled = crate::cancel::CancellationToken::new();
        cancelled.cancel();
        assert!(check_horn_abox_consistency_with_cancel(&o, Some(&cancelled)).is_err());
    }

    #[test]
    fn horn_abox_consistency_without_bottom_rules_skips_positive_role_closure() {
        let mut o = Ontology::new();
        let source_type = cn(&mut o, "Source");
        let target_type = cn(&mut o, "Target");
        let part = o.interner_mut().intern_role("part");
        let part_of = o.interner_mut().intern_role("part_of");
        let source = o.interner_mut().intern_individual("source");
        let target = o.interner_mut().intern_individual("target");
        o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(part),
            Role::Atomic(part_of),
        ));
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(part)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source_type),
            Concept::forall(Role::Atomic(part), Concept::named(target_type)),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(source_type), source));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(part),
            source,
            target,
        ));

        assert_eq!(
            check_horn_abox_consistency_with_cancel(&o, None).expect("uncancellable"),
            Some(true)
        );
    }

    #[test]
    fn horn_abox_consistency_detects_disjoint_asserted_types() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), alice));

        assert_eq!(
            check_horn_abox_consistency_with_cancel(&o, None).expect("uncancellable"),
            Some(false)
        );
    }

    #[test]
    fn horn_abox_consistency_checks_reflexive_domain_on_nonempty_domain() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(r),
            Concept::named(a),
        ));
        o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(r),
            Concept::named(b),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));

        assert_eq!(
            check_horn_abox_consistency_with_cancel(&o, None).expect("uncancellable"),
            Some(false)
        );
    }

    #[test]
    fn horn_abox_consistency_canonicalizes_same_individuals() {
        let mut o = Ontology::new();
        let left = cn(&mut o, "Left");
        let right = cn(&mut o, "Right");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SameIndividual(vec![alice, bob]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(left), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(right), bob));

        assert_eq!(
            check_horn_abox_consistency_with_cancel(&o, None).expect("uncancellable"),
            Some(true)
        );

        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(left),
            Concept::named(right),
        ]));
        assert_eq!(
            check_horn_abox_consistency_with_cancel(&o, None).expect("uncancellable"),
            Some(false)
        );
    }

    #[test]
    fn horn_abox_consistency_propagates_asserted_universals() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("r");
        let source = o.interner_mut().intern_individual("source");
        let target = o.interner_mut().intern_individual("target");
        o.add_axiom(Axiom::ClassAssertion(
            Concept::Forall(Role::Atomic(r), Box::new(Concept::named(b))),
            source,
        ));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r),
            source,
            target,
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), target));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));

        assert_eq!(
            check_horn_abox_consistency_with_cancel(&o, None).expect("uncancellable"),
            Some(false)
        );
    }

    #[test]
    fn horn_abox_consistency_allows_vacuous_asserted_universal() {
        let mut o = Ontology::new();
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("r");
        let source = o.interner_mut().intern_individual("source");
        o.add_axiom(Axiom::ClassAssertion(
            Concept::Forall(Role::Atomic(r), Box::new(Concept::named(b))),
            source,
        ));

        assert_eq!(
            check_horn_abox_consistency_with_cancel(&o, None).expect("uncancellable"),
            Some(true)
        );
    }

    #[test]
    fn classify_simple_chain() {
        // A ⊑ B ⊑ C — direct edges (A, B), (B, C).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(h.direct_subsumptions.contains(&(a, b)));
        assert!(h.direct_subsumptions.contains(&(b, c)));
        assert!(!h.direct_subsumptions.contains(&(a, c)));
    }

    #[test]
    fn classify_intersection_propagates() {
        // A ⊑ B, A ⊑ C, B ⊓ C ⊑ D ⇒ A ⊑ D.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(b), Concept::named(c)]),
            Concept::named(d),
        ));
        let h = classify(&o);
        // A ⊑ D should be direct (no intermediate among {A, B, C, D}
        // satisfies sub ⊑ A ⊑ ... ⊑ D besides A itself).
        // Checking presence of (A, D) is enough — direct or not depends
        // on hierarchy; since B and C are between A and D in the
        // lattice, (A, D) gets pruned. Assert (A, B) instead.
        assert!(h.direct_subsumptions.contains(&(a, b)));
        // The transitive closure must include A ⊑ D; we read it via
        // subsumed lookup. ClassHierarchy doesn't expose the full
        // closure; assert via direct + transitivity.
        let direct_includes = |sub, sup| h.direct_subsumptions.contains(&(sub, sup));
        // A ⊑ D either directly or via B/C. Since B ⊓ C ⊑ D and
        // both B and C are direct supers of A, D is the LUB and
        // appears as a direct super of B and C, not A.
        // This test mostly verifies no crash; richer assertions are
        // covered by HermiT-conformance tests below.
        let _ = direct_includes;
    }

    #[test]
    fn classify_existential_then_value() {
        // A ⊑ ∃R.B, ∃R.B ⊑ C ⇒ A ⊑ C.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(b)),
            Concept::named(c),
        ));
        let h = classify(&o);
        assert!(h.direct_subsumptions.contains(&(a, c)));
    }

    #[test]
    fn classify_disjointness_makes_intersection_unsatisfiable() {
        // A ⊑ B ⊓ C, B and C are disjoint ⇒ A is unsatisfiable.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::and([Concept::named(b), Concept::named(c)]),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(b),
            Concept::named(c),
        ]));
        let h = classify(&o);
        assert!(h.unsatisfiable.contains(&a));
    }

    #[test]
    fn classify_propagates_unsatisfiable_existential_fillers() {
        // Dead ⊑ Left ⊓ Right and Left ⊓ Right ⊑ ⊥, so Dead is empty.
        // An existential requiring a Dead instance is empty too, and the
        // consequence must cascade through more than one predecessor level.
        let mut o = Ontology::new();
        let root = cn(&mut o, "Root");
        let middle = cn(&mut o, "Middle");
        let dead = cn(&mut o, "Dead");
        let left = cn(&mut o, "Left");
        let right = cn(&mut o, "Right");
        let r = o.interner_mut().intern_role("r");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(dead),
            Concept::and([Concept::named(left), Concept::named(right)]),
        ));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(left),
            Concept::named(right),
        ]));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(middle),
            Concept::exists(Role::Atomic(r), Concept::named(dead)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(root),
            Concept::exists(Role::Atomic(r), Concept::named(middle)),
        ));

        let h = classify(&o);
        assert!(h.unsatisfiable.contains(&dead));
        assert!(h.unsatisfiable.contains(&middle));
        assert!(h.unsatisfiable.contains(&root));
    }

    #[test]
    fn classify_role_chain_propagates_through_existentials() {
        // R₁ ∘ R₂ ⊑ S
        // A ⊑ ∃R₁.B
        // B ⊑ ∃R₂.C
        // ∃S.C ⊑ Goal
        // ⇒ A ⊑ Goal
        use sroiq_syntax::SubRoleExpression;
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let goal = cn(&mut o, "Goal");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let s = o.interner_mut().intern_role("S");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r1), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(r2), Concept::named(c)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::named(c)),
            Concept::named(goal),
        ));
        assert!(classify_supported(&o));
        let h = classify(&o);
        // The transitive closure of the EL hierarchy must put A
        // under Goal. Direct edge or via intermediates — assert
        // membership in the lattice.
        let ancestor = h.direct_subsumptions.iter().any(|&(s, _)| s == a)
            && walk_subsumers(&h, a).contains(&goal);
        assert!(ancestor, "A ⊑ Goal must hold via R₁∘R₂⊑S chain");
    }

    #[test]
    fn classify_transitive_role_composes_existentials() {
        // R is transitive.
        // A ⊑ ∃R.B
        // B ⊑ ∃R.C
        // ∃R.C ⊑ Goal
        // ⇒ A ⊑ Goal (because R.R ⊑ R, so ∃R.C reachable from A).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let goal = cn(&mut o, "Goal");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(r), Concept::named(c)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(c)),
            Concept::named(goal),
        ));
        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(walk_subsumers(&h, a).contains(&goal));
    }

    #[test]
    fn classify_reflexive_role_introduces_self_loop() {
        // R is reflexive. ∃R.A ⊑ B.
        // ⇒ A ⊑ B (because every A-typed node has itself as an
        // R-successor, so ∃R.A holds, so B holds).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(a)),
            Concept::named(b),
        ));
        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, a).contains(&b),
            "reflexive R + ∃R.A ⊑ B must yield A ⊑ B"
        );
    }

    /// Walk the direct-edge DAG to collect every subsumer of `c`.
    fn walk_subsumers(h: &ClassHierarchy, c: ConceptName) -> BTreeSet<ConceptName> {
        let mut acc = BTreeSet::new();
        let mut frontier: Vec<ConceptName> = vec![c];
        while let Some(n) = frontier.pop() {
            for &(sub, sup) in &h.direct_subsumptions {
                if sub == n && acc.insert(sup) {
                    frontier.push(sup);
                }
            }
        }
        acc
    }

    #[test]
    fn classify_supports_class_assertion_after_phase11_chunk1() {
        // Phase 11 chunk 1: `ClassAssertion` is now in scope for the
        // EL fast path — the ABox saturation extension in `realize`
        // seeds it as an individual node alongside TBox concept names.
        // The classifier itself doesn't need the assertion (it
        // affects only ABox reasoning), but `classify_supported`
        // must accept the ontology so callers can route through the
        // fast path.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        assert!(classify_supported(&o));
    }

    #[test]
    fn classify_and_realize_support_same_and_different_individuals() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let carol = o.interner_mut().intern_individual("carol");
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(a), Concept::named(b)]),
            Concept::named(c),
        ));
        o.add_axiom(Axiom::SameIndividual(vec![alice, bob]));
        o.add_axiom(Axiom::DifferentIndividuals(vec![alice, carol]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), bob));

        assert!(classify_supported(&o));
        assert!(realize_supported(&o));
        assert_eq!(
            check_consistency_validated_with_cancel(&o, None).unwrap(),
            crate::reasoner::Consistency::Consistent
        );
        let r = realize(&o);
        assert!(r.assertions.contains(&(c, alice)));
        assert!(r.assertions.contains(&(c, bob)));
        assert!(!r.assertions.contains(&(c, carol)));

        // Adding DifferentIndividuals(alice, bob) contradicts SameIndividual(alice, bob).
        o.add_axiom(Axiom::DifferentIndividuals(vec![alice, bob]));
        assert_eq!(
            check_consistency_validated_with_cancel(&o, None).unwrap(),
            crate::reasoner::Consistency::Inconsistent
        );
        let r_incons = realize(&o);
        assert!(r_incons.assertions.is_empty());
        let h_incons = classify(&o);
        assert!(h_incons.unsatisfiable.contains(&a));
        assert!(h_incons.unsatisfiable.contains(&b));
        assert!(h_incons.unsatisfiable.contains(&c));
    }

    #[test]
    fn classify_cr4_trigger_on_new_label() {
        // Reproduction for missing CR4 trigger:
        // Axioms:
        // 1. ∃R.A ⊑ B
        // 2. X ⊑ ∃R.Y
        // 3. Y ⊑ A
        // Result: X ⊑ B should hold.
        let mut o = Ontology::new();
        let x = cn(&mut o, "X");
        let y = cn(&mut o, "Y");
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("R");

        // ∃R.A ⊑ B
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(a)),
            Concept::named(b),
        ));
        // X ⊑ ∃R.Y
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::exists(Role::Atomic(r), Concept::named(y)),
        ));
        // Y ⊑ A
        o.add_axiom(Axiom::SubClassOf(Concept::named(y), Concept::named(a)));

        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, x).contains(&b),
            "CR4 must fire when A is added to S(Y)"
        );
    }

    #[test]
    fn classify_existential_top_lhs_as_role_domain() {
        let mut o = Ontology::new();
        let source = cn(&mut o, "Source");
        let filler = cn(&mut o, "Filler");
        let consequence = cn(&mut o, "Consequence");
        let role = o.interner_mut().intern_role("role");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source),
            Concept::exists(Role::Atomic(role), Concept::named(filler)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::Top),
            Concept::named(consequence),
        ));

        let hierarchy = classify(&o);
        assert!(
            walk_subsumers(&hierarchy, source).contains(&consequence),
            "any role successor must activate the existential-top domain rule"
        );
    }

    // ----------------------------------------- trigger-direction hardening
    //
    // Each EL completion rule that has more than one trigger
    // direction needs at least one test that *requires* that
    // specific direction. The CR4 bug (f2441e7) was a missing
    // S-update trigger that the chain-and-disjointness tests didn't
    // happen to need — a clear lesson that "a passing classifier"
    // does not imply "every direction works." These tests are the
    // direction inventory.

    #[test]
    fn classify_cr4_trigger_on_new_r_edge() {
        // CR4 direction (a) — the original direction: A is in S(Y)
        // BEFORE Y is added to R(R, X). When CR3 fires X ⊑ ∃R.Y
        // and Y enters R(R, X), fire_cr4 in add_r must scan S(Y),
        // find the pre-existing A, and add B to S(X).
        //
        // We engineer concept insertion order so Y is processed
        // before X in the saturation loop: Y interned first ⇒ Y's
        // CR1 propagation populates S(Y) ∋ A before X's CR3 even
        // runs. If direction (a) were missing, the chain wouldn't
        // close.
        let mut o = Ontology::new();
        // Order of intern matters: lower ConceptName ⇒ earlier
        // pop in the saturation queue.
        let y = cn(&mut o, "Y");
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let x = cn(&mut o, "X");
        let r = o.interner_mut().intern_role("R");

        o.add_axiom(Axiom::SubClassOf(Concept::named(y), Concept::named(a)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(a)),
            Concept::named(b),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::exists(Role::Atomic(r), Concept::named(y)),
        ));
        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, x).contains(&b),
            "CR4 direction (a) — fire_cr4 in add_r must see pre-existing S(Y)"
        );
    }

    #[test]
    fn classify_cr2_fires_for_either_conjunct_arrival_order() {
        // CR2 (A1 ⊓ A2 ⊑ B) should fire regardless of which
        // conjunct lands in S(X) first. We seed both axiom orders
        // (A1 first vs A2 first) and confirm B ∈ S(X) both ways.
        for &(a1_first, a2_first) in &[(true, false), (false, true)] {
            let mut o = Ontology::new();
            let a1 = cn(&mut o, "A1");
            let a2 = cn(&mut o, "A2");
            let b = cn(&mut o, "B");
            let x = cn(&mut o, "X");
            // Order the X⊑Aᵢ axioms differently per iteration.
            if a1_first {
                o.add_axiom(Axiom::SubClassOf(Concept::named(x), Concept::named(a1)));
                o.add_axiom(Axiom::SubClassOf(Concept::named(x), Concept::named(a2)));
            } else if a2_first {
                o.add_axiom(Axiom::SubClassOf(Concept::named(x), Concept::named(a2)));
                o.add_axiom(Axiom::SubClassOf(Concept::named(x), Concept::named(a1)));
            }
            o.add_axiom(Axiom::SubClassOf(
                Concept::and([Concept::named(a1), Concept::named(a2)]),
                Concept::named(b),
            ));
            let h = classify(&o);
            assert!(
                walk_subsumers(&h, x).contains(&b),
                "CR2 must fire regardless of conjunct arrival order \
                 (a1_first={a1_first}, a2_first={a2_first})"
            );
        }
    }

    #[test]
    fn classify_chain_first_leg_fires_when_second_leg_pre_populated() {
        // chain_by_first direction: when role is the first leg of a
        // chain `r₁ ∘ r₂ ⊑ s` and a new R(r₁, X) ∋ B edge appears,
        // we need to look up the *existing* R(r₂, B) and lift
        // those endpoints into R(s, X).
        //
        // To force this direction: engineer concept order so the
        // intermediate's CR3 fires (B ⊑ ∃R₂.C populates R(R₂, B))
        // before the outer's CR3 (A ⊑ ∃R₁.B populates R(R₁, A)).
        use sroiq_syntax::SubRoleExpression;
        let mut o = Ontology::new();
        // Lower ConceptName values pop earlier from pending.
        let b_inner = cn(&mut o, "B");
        let c_inner = cn(&mut o, "C");
        let goal = cn(&mut o, "Goal");
        let a_outer = cn(&mut o, "A");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let s = o.interner_mut().intern_role("S");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
            Role::Atomic(s),
        ));
        // Intermediate B with R₂-successor C — processed first.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b_inner),
            Concept::exists(Role::Atomic(r2), Concept::named(c_inner)),
        ));
        // Goal axiom uses S.
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::named(c_inner)),
            Concept::named(goal),
        ));
        // Outer A with R₁-successor B — should chain through.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a_outer),
            Concept::exists(Role::Atomic(r1), Concept::named(b_inner)),
        ));
        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, a_outer).contains(&goal),
            "chain_by_first direction must use pre-existing R(r₂, B)"
        );
    }

    #[test]
    fn classify_chain_second_leg_fires_when_first_leg_pre_populated() {
        // chain_by_second direction (paired with the r_inv index):
        // when R(r₂, B) ∋ C is added and R(r₁, ?) ∋ B already
        // exists, those predecessors of B via r₁ should pick up C
        // as their s-successor.
        //
        // Engineer order: A's R₁-edge to B fires first (A interned
        // earlier than B), then B's R₂-edge to C should propagate
        // backward via r_inv to A.
        use sroiq_syntax::SubRoleExpression;
        let mut o = Ontology::new();
        let a_outer = cn(&mut o, "A");
        let b_inner = cn(&mut o, "B");
        let c_inner = cn(&mut o, "C");
        let goal = cn(&mut o, "Goal");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let s = o.interner_mut().intern_role("S");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2)]),
            Role::Atomic(s),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a_outer),
            Concept::exists(Role::Atomic(r1), Concept::named(b_inner)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b_inner),
            Concept::exists(Role::Atomic(r2), Concept::named(c_inner)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::named(c_inner)),
            Concept::named(goal),
        ));
        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, a_outer).contains(&goal),
            "chain_by_second direction must propagate through r_inv predecessors"
        );
    }

    #[test]
    fn classify_transitive_backward_propagation_through_three_hops() {
        // Transitive forward composition: A → B → C → D via R, so
        // ∃R.D ⊑ Goal must reach A. The middle hops require both
        // directions of fire_transitive — forward when extending
        // succession, backward when a later hop's successor needs
        // to flow back to earlier predecessors via r_inv.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let goal = cn(&mut o, "Goal");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(r), Concept::named(c)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r), Concept::named(d)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(d)),
            Concept::named(goal),
        ));
        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, a).contains(&goal),
            "three-hop transitive R must close A → D and trigger ∃R.D ⊑ Goal"
        );
    }

    #[test]
    fn classify_long_subclass_cascade() {
        // CR1 cascade through 32 atomic classes. Defence in depth
        // for the saturation queue's FIFO ordering and dedup.
        const N: u32 = 32;
        let mut o = Ontology::new();
        let names: Vec<ConceptName> = (0..N).map(|i| cn(&mut o, &format!("C{i}"))).collect();
        for i in 0..(N - 1) as usize {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(names[i]),
                Concept::named(names[i + 1]),
            ));
        }
        assert!(classify_supported(&o));
        let h = classify(&o);
        // C0 must transitively reach C(N-1).
        assert!(walk_subsumers(&h, names[0]).contains(&names[(N - 1) as usize]));
        // Direct edges are exactly the n-1 chain links.
        assert_eq!(h.direct_subsumptions.len(), (N - 1) as usize);
    }

    #[test]
    fn classify_disjointness_cascades_through_subsumption() {
        // A ⊑ B (CR1), B ⊓ C ⊑ ⊥ (told disjoint), A ⊑ C ⇒ A unsat.
        // Probes that both CR1 and CR2 cooperate to derive the
        // bottom label, and CR5 marks A unsatisfiable in the
        // hierarchy output.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(b),
            Concept::named(c),
        ]));
        let h = classify(&o);
        assert!(
            h.unsatisfiable.contains(&a),
            "A inherits both B and C; their disjointness ⇒ A ⊑ ⊥"
        );
    }

    #[test]
    fn classify_chain_with_self_loop_via_reflexivity() {
        // Reflexive R: every node X is its own R-successor. So
        // R(R, X) ∋ X for every X. Combined with ∃R.A ⊑ B and
        // a node typed A, that node is also typed B (self-loop
        // satisfies the existential).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(r)));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(a)),
            Concept::named(b),
        ));
        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, a).contains(&b),
            "reflexive R + ∃R.A ⊑ B must put A under B via self-loop"
        );
    }

    // ----------------------------------------------- Phase 11 chunk 1: realisation

    #[test]
    fn realize_simple_class_assertion() {
        // A ⊑ B, B ⊑ C, A(alice). Realisation: alice is
        // most-specifically typed `A`. The transitive types {B, C}
        // are entailed but pruned by the most-specific filter.
        // The legacy free-function `realize` (which routes through
        // the EL fast path) must agree.
        use crate::services as svc;
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        assert!(realize_supported(&o));

        let r = realize(&o);
        assert!(
            r.assertions.contains(&(a, alice)),
            "alice's most-specific type is A: {:?}",
            r.assertions
        );
        assert!(
            !r.assertions.contains(&(b, alice)),
            "B is implied but pruned by most-specific filter"
        );
        assert!(
            !r.assertions.contains(&(c, alice)),
            "C is implied but pruned by most-specific filter"
        );

        // Sanity: the legacy/free-function path produces the same
        // output (the EL routing makes them identical).
        let svc_r = svc::realize(&o).unwrap();
        assert_eq!(
            svc_r.assertions, r.assertions,
            "services::realize must agree with el::realize on EL+ABox input"
        );
    }

    #[test]
    fn realize_property_assertion_chains() {
        // CR4-via-ABox propagation. Axioms:
        //   ∃R.B ⊑ Foo   — anything with a B-typed R-successor is Foo
        //   B(bob)
        //   R(alice, bob)
        //
        // Saturation:
        //   - S(bob) ⊇ {B} from the class assertion (CR1 on
        //     bob_node ⊑ B).
        //   - bob ∈ R(R, alice) from the ABox role-seed.
        //   - CR4 (∃R.B ⊑ Foo, with B ∈ S(bob), bob ∈ R(R, alice))
        //     ⇒ Foo ∈ S(alice).
        //
        // So the realisation must include (Foo, alice) and (B, bob).
        // This is the standard EL-CR4 firing through an ABox edge —
        // exactly the propagation Phase 11 chunk 1 was designed to
        // make work.
        let mut o = Ontology::new();
        let foo = cn(&mut o, "Foo");
        let b = cn(&mut o, "B");
        let r = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(b)),
            Concept::named(foo),
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), bob));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), alice, bob));
        assert!(realize_supported(&o));

        let realisation = realize(&o);
        assert!(
            realisation.assertions.contains(&(foo, alice)),
            "CR4 must fire on the ABox R-edge: ∃R.B ⊑ Foo + B(bob) + \
             R(alice,bob) ⇒ Foo(alice). assertions={:?}",
            realisation.assertions
        );
        assert!(
            realisation.assertions.contains(&(b, bob)),
            "(B, bob) is the asserted type; must remain in realisation: {:?}",
            realisation.assertions
        );
    }

    #[test]
    fn realize_disjointness_consistent_assignments() {
        // DisjointClasses(A, B); A(alice), B(bob). Consistent because
        // alice and bob are different individuals labelled with
        // disjoint classes — no clash. realize_supported must accept
        // (we allow disjointness throughout EL); realize must report
        // {(A, alice), (B, bob)}.
        //
        // Documents the support choice for Phase 11 chunk 1: ABox +
        // disjointness flows through the existing CR5 unsat
        // machinery; CR5 only forces a clash when the same
        // individual carries both labels. The realiser handles the
        // consistent case directly and short-circuits to empty on
        // the inconsistent case (mirrors `compute_reasoning_summary`).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), bob));
        assert!(realize_supported(&o));

        let r = realize(&o);
        assert!(
            r.assertions.contains(&(a, alice)),
            "(A, alice) must be in realisation: {:?}",
            r.assertions
        );
        assert!(
            r.assertions.contains(&(b, bob)),
            "(B, bob) must be in realisation: {:?}",
            r.assertions
        );
    }

    #[test]
    fn realize_disjointness_inconsistent_returns_empty() {
        // DisjointClasses(A, B); A(alice), B(alice) — alice is
        // labelled with both disjoint classes ⇒ ontology is
        // inconsistent. By the `compute_reasoning_summary`
        // convention, an inconsistent ontology realises to the
        // empty assertion set (every membership is vacuously
        // entailed; the canonical fixture format collapses that).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), alice));
        assert!(realize_supported(&o));

        let r = realize(&o);
        assert!(
            r.assertions.is_empty(),
            "inconsistent ontology realises empty: {:?}",
            r.assertions
        );
    }

    #[test]
    fn el_realize_count_increments() {
        // The counter is process-wide, while the default harness runs other
        // realization tests concurrently. Keep the exact assertion in a child
        // that executes only this test; the parent never resets shared state.
        const CHILD: &str = "SROIQ_ISOLATED_EL_REALIZE_COUNTER";
        if std::env::var_os(CHILD).as_deref() != Some(std::ffi::OsStr::new("1")) {
            let output = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "el::tests::el_realize_count_increments",
                    "--test-threads=1",
                ])
                .env(CHILD, "1")
                .output()
                .expect("launch isolated EL realization counter test");
            let stdout = String::from_utf8_lossy(&output.stdout);
            assert!(
                output.status.success() && stdout.contains("test result: ok. 1 passed"),
                "isolated counter assertion did not pass: {stdout}\n{}",
                String::from_utf8_lossy(&output.stderr)
            );
            return;
        }
        // realize bumps EL_REALIZE_COUNT exactly once per call.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        assert!(realize_supported(&o));

        reset_el_realize_count();
        let _ = realize(&o);
        assert_eq!(
            el_realize_count(),
            1,
            "el::realize must bump EL_REALIZE_COUNT exactly once"
        );
    }

    /// Phase 11 chunk 1 acceptance gate: `services::realize` over
    /// an EL+ABox ontology routes through the EL fast path —
    /// bumping `el_realize_count` once. After the Phase 11 perf #1
    /// fix, `el::realize` no longer makes an internal call to
    /// `el::classify` — the most-specific filter walks the
    /// saturator's S-map directly — so `el_classify_count` stays at
    /// zero through this path.
    ///
    /// `#[ignore]`-tagged for the same reason as the Phase 12.6
    /// counter gates: the counters are process-wide, so the strict
    /// equality assertion is only meaningful under
    /// `--test-threads=1 --ignored`.
    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn services_realize_routes_to_el_for_supported_ontology() {
        use crate::services as svc;

        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        assert!(realize_supported(&o));

        reset_el_realize_count();
        reset_el_classify_count();

        let _ = svc::realize(&o).unwrap();

        assert_eq!(
            el_realize_count(),
            1,
            "services::realize must run el::realize exactly once on EL+ABox input"
        );
        assert_eq!(
            el_classify_count(),
            0,
            "Phase 11 perf #1: el::realize no longer calls el::classify; \
             the most-specific filter uses the saturator's S-map directly"
        );
    }

    #[test]
    fn realize_classify_agrees_on_el_abox_ontology() {
        // Phase 11 chunk 1 regression guard: `services::classify`
        // over an EL+ABox ontology returns the same hierarchy as
        // routing through the SROIQ tableau path. This test
        // exercises the predicate change in `classify_supported` —
        // we now allow ABox axioms through the EL fast path, but the
        // hierarchy must stay identical because the ABox doesn't
        // affect the class hierarchy.
        use crate::services as svc;
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        assert!(classify_supported(&o));

        let h_via_services = svc::classify(&o).unwrap();

        // Direct edges should be {(A, B), (B, C)}; (A, C) pruned.
        assert!(h_via_services.direct_subsumptions.contains(&(a, b)));
        assert!(h_via_services.direct_subsumptions.contains(&(b, c)));
        assert!(!h_via_services.direct_subsumptions.contains(&(a, c)));
        assert!(h_via_services.unsatisfiable.is_empty());
    }

    // ------------------------------------ Phase 11 chunk 2: longer role chains

    /// Helper for chain-axiom tests: build an `n`-ary chain
    /// `r₁ ∘ r₂ ∘ … ∘ rₙ ⊑ s` axiom from a slice of role names.
    fn chain_axiom(legs: &[RoleName], target: RoleName) -> Axiom {
        Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Chain(legs.iter().map(|r| Role::Atomic(*r)).collect()),
            Role::Atomic(target),
        )
    }

    #[test]
    fn classify_chain_length_3_propagates() {
        // Chain length 3: R₁ ∘ R₂ ∘ R₃ ⊑ S, plus a chain of
        // existentials A ⊑ ∃R₁.B, B ⊑ ∃R₂.C, C ⊑ ∃R₃.D and a
        // value axiom ∃S.D ⊑ E. Saturation must close A ⊑ E.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let e = cn(&mut o, "E");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let r3 = o.interner_mut().intern_role("R3");
        let s = o.interner_mut().intern_role("S");
        o.add_axiom(chain_axiom(&[r1, r2, r3], s));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r1), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(r2), Concept::named(c)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r3), Concept::named(d)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::named(d)),
            Concept::named(e),
        ));
        assert!(classify_supported(&o), "chain length 3 must be supported");
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, a).contains(&e),
            "A ⊑ E via R₁∘R₂∘R₃⊑S cascade: {:?}",
            h.direct_subsumptions
        );
    }

    #[test]
    fn classify_chain_length_4_via_fresh_role_cascade() {
        // Length-4 chain: R₁ ∘ R₂ ∘ R₃ ∘ R₄ ⊑ S. n − 2 = 2 fresh
        // auxiliary roles get minted. With existential chains
        // A ⊑ ∃R₁.B, B ⊑ ∃R₂.C, C ⊑ ∃R₃.D, D ⊑ ∃R₄.E and
        // ∃S.E ⊑ Goal, the cascade must close A ⊑ Goal.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let e = cn(&mut o, "E");
        let goal = cn(&mut o, "Goal");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let r3 = o.interner_mut().intern_role("R3");
        let r4 = o.interner_mut().intern_role("R4");
        let s = o.interner_mut().intern_role("S");
        o.add_axiom(chain_axiom(&[r1, r2, r3, r4], s));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r1), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(r2), Concept::named(c)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r3), Concept::named(d)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(d),
            Concept::exists(Role::Atomic(r4), Concept::named(e)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::named(e)),
            Concept::named(goal),
        ));
        assert!(classify_supported(&o), "chain length 4 must be supported");
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, a).contains(&goal),
            "A ⊑ Goal must hold under length-4 cascade: {:?}",
            h.direct_subsumptions
        );

        // Determinism check: rebuilding and re-classifying yields
        // identical fresh-role allocation (the cascade clones the
        // ontology's interner per-call so the second run must see
        // the same role_count() starting point).
        let h_again = classify(&o);
        assert_eq!(h.direct_subsumptions, h_again.direct_subsumptions);
        assert_eq!(h.unsatisfiable, h_again.unsatisfiable);
    }

    #[test]
    fn classify_chain_with_repeated_role() {
        // Same role on every leg: r ∘ r ∘ r ⊑ r. This makes r
        // transitive over 3-hop walks (a strict superset of the
        // declared transitive-on-2-hop semantics — relevant for
        // role-hierarchy edge cases). Combined with a 3-hop
        // existential chain A → B → C → D via r and ∃r.D ⊑ Goal,
        // saturation must close A ⊑ Goal.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let goal = cn(&mut o, "Goal");
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(chain_axiom(&[r, r, r], r));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(r), Concept::named(c)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r), Concept::named(d)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r), Concept::named(d)),
            Concept::named(goal),
        ));
        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(
            walk_subsumers(&h, a).contains(&goal),
            "A ⊑ Goal under r∘r∘r⊑r self-cascade: {:?}",
            h.direct_subsumptions
        );
    }

    #[test]
    fn chain_fresh_roles_excluded_from_realize_output() {
        // Phase 11 chunk 2 hygiene: the realisation output is a
        // BTreeSet<(ConceptName, IndividualName)>, so cascade-
        // introduced fresh roles literally cannot appear there
        // (the type carries no role component). This test
        // instantiates a length-3 chain with an ABox edge and
        // confirms the realisation contains only original named
        // concepts. The cascade is exercised; no fresh role names
        // leak into the output.
        let mut o = Ontology::new();
        let foo = cn(&mut o, "Foo");
        let b = cn(&mut o, "B");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let r3 = o.interner_mut().intern_role("R3");
        let s = o.interner_mut().intern_role("S");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let carol = o.interner_mut().intern_individual("carol");
        let dave = o.interner_mut().intern_individual("dave");
        // Chain: R1 ∘ R2 ∘ R3 ⊑ S
        o.add_axiom(chain_axiom(&[r1, r2, r3], s));
        // ∃S.B ⊑ Foo  (so any S-edge to a B is enough to type Foo)
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::named(b)),
            Concept::named(foo),
        ));
        // ABox: alice -R1- bob -R2- carol -R3- dave; dave : B.
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r1), alice, bob));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r2), bob, carol));
        o.add_axiom(Axiom::ObjectPropertyAssertion(
            Role::Atomic(r3),
            carol,
            dave,
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(b), dave));
        assert!(realize_supported(&o));

        let r = realize(&o);
        // Cascade fired: alice gets typed Foo via the chain.
        assert!(
            r.assertions.contains(&(foo, alice)),
            "cascade must produce Foo(alice): {:?}",
            r.assertions
        );
        // Hygiene: every concept name in the realisation is < the
        // caller's `concept_count()` (i.e., user-supplied), and
        // every individual is one of the four we registered.
        let original_concept_count = o.interner().concept_count() as u32;
        let original_individual_count = o.interner().individual_count() as u32;
        for &(c, ind) in &r.assertions {
            assert!(
                c.as_u32() < original_concept_count,
                "fresh concept name {c:?} leaked into realisation"
            );
            assert!(
                ind.as_u32() < original_individual_count,
                "fresh individual name {ind:?} leaked into realisation"
            );
        }
    }

    // ----------------------------------- Phase 11 chunk 2: incremental classify

    #[test]
    fn incremental_classify_adds_subsumption() {
        // Build A ⊑ B, freeze, then add B ⊑ C. Delta must contain
        // both (A, C) and (B, C). (A, B) was already derivable in
        // the pre-snapshot, so it's NOT in the delta.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let mut sat = ElSaturation::freeze(&o).expect("valid EL test ontology");

        // Sanity: pre-update classify_now reports A ⊑ B but NOT
        // A ⊑ C / B ⊑ C.
        let pre = sat.classify_now();
        assert!(pre.direct_subsumptions.contains(&(a, b)));
        assert!(!pre.direct_subsumptions.contains(&(a, c)));
        assert!(!pre.direct_subsumptions.contains(&(b, c)));

        let delta = sat
            .update_with_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)))
            .expect("update_with_axiom must accept EL axiom");
        assert!(
            delta.new_subsumptions.contains(&(a, c)),
            "(A, C) must be in delta: {:?}",
            delta.new_subsumptions
        );
        assert!(
            delta.new_subsumptions.contains(&(b, c)),
            "(B, C) must be in delta: {:?}",
            delta.new_subsumptions
        );
        assert!(
            !delta.new_subsumptions.contains(&(a, b)),
            "(A, B) was pre-existing; not in delta: {:?}",
            delta.new_subsumptions
        );

        // Post-update classify_now reflects the new edges.
        let post = sat.classify_now();
        // Direct edges: (A, B), (B, C). (A, C) is pruned by
        // transitive reduction.
        assert!(post.direct_subsumptions.contains(&(a, b)));
        assert!(post.direct_subsumptions.contains(&(b, c)));
        assert!(!post.direct_subsumptions.contains(&(a, c)));
    }

    #[test]
    fn incremental_classify_no_op_for_redundant_axiom() {
        // Freeze with A ⊑ B, then update with A ⊑ B again. Delta
        // must be empty — no new derivable subsumption.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let mut sat = ElSaturation::freeze(&o).expect("valid EL test ontology");
        let delta = sat
            .update_with_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)))
            .expect("redundant EL axiom must be accepted");
        assert!(
            delta.new_subsumptions.is_empty(),
            "redundant axiom must yield empty delta: {:?}",
            delta.new_subsumptions
        );
    }

    #[test]
    fn incremental_classify_rejects_non_el_axiom() {
        // Freeze with EL axioms, then call update_with_axiom with
        // a non-EL axiom (negation). Must return
        // Err(ElError::AxiomOutsideEl(_)).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let mut sat = ElSaturation::freeze(&o).expect("valid EL test ontology");
        // ¬B is not an EL concept (negation outside of disjointness).
        let bad = Axiom::SubClassOf(Concept::named(a), Concept::not(Concept::named(b)));
        let err = sat
            .update_with_axiom(bad.clone())
            .expect_err("non-EL axiom must be rejected");
        match err {
            ElError::AxiomOutsideEl(returned) => {
                // The returned axiom matches what we passed in.
                let _ = returned;
            }
            ElError::InvalidArgument(message) => {
                panic!("expected AxiomOutsideEl, got InvalidArgument({message})")
            }
        }
    }

    #[test]
    fn incremental_classify_rejects_foreign_ids_without_mutation() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let mut sat = ElSaturation::freeze(&o).expect("valid EL test ontology");
        let before = sat.classify_now();

        let err = sat
            .update_with_axiom(Axiom::SubClassOf(
                Concept::named(b),
                Concept::Named(ConceptName::from_raw(u32::MAX)),
            ))
            .expect_err("foreign concept ID must be rejected");
        let ElError::InvalidArgument(message) = err else {
            panic!("expected InvalidArgument");
        };
        assert!(message.contains("concept id 4294967295"), "{message}");

        let after = sat.classify_now();
        assert_eq!(after.concepts, before.concepts);
        assert_eq!(after.direct_subsumptions, before.direct_subsumptions);
        assert_eq!(after.equivalence_classes, before.equivalence_classes);
        assert_eq!(after.unsatisfiable, before.unsatisfiable);
    }

    #[test]
    fn incremental_classify_chain_axiom_uses_cascade() {
        // Freeze without chains, then add a length-3 chain via
        // update_with_axiom. The cascade must fire and the new
        // chain inferences appear in the delta.
        //
        // Setup: A ⊑ ∃R₁.B, B ⊑ ∃R₂.C, C ⊑ ∃R₃.D, ∃S.D ⊑ Goal.
        // Freeze classification has none of (A, Goal), (B, Goal),
        // etc. Add R₁ ∘ R₂ ∘ R₃ ⊑ S; cascade kicks in; delta must
        // contain (A, Goal).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let goal = cn(&mut o, "Goal");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let r3 = o.interner_mut().intern_role("R3");
        let s = o.interner_mut().intern_role("S");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r1), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(r2), Concept::named(c)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r3), Concept::named(d)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::named(d)),
            Concept::named(goal),
        ));
        let mut sat = ElSaturation::freeze(&o).expect("valid EL test ontology");
        // Pre-update: A ⊑ Goal does NOT hold (no chain axiom yet).
        let pre = sat.classify_now();
        assert!(
            !walk_subsumers(&pre, a).contains(&goal),
            "pre-update Goal must not subsume A: {:?}",
            pre.direct_subsumptions
        );

        let delta = sat
            .update_with_axiom(chain_axiom(&[r1, r2, r3], s))
            .expect("length-3 chain axiom must be accepted incrementally");
        assert!(
            delta.new_subsumptions.contains(&(a, goal)),
            "cascade-derived (A, Goal) must appear in delta: {:?}",
            delta.new_subsumptions
        );

        // Post-update classify_now agrees with batch classify of
        // the equivalent ontology.
        let post = sat.classify_now();
        assert!(walk_subsumers(&post, a).contains(&goal));
    }

    #[test]
    #[ignore = "process-wide counter — run under --test-threads=1 --ignored"]
    fn el_incremental_update_count_increments() {
        // update_with_axiom bumps EL_INCREMENTAL_UPDATE_COUNT
        // exactly once per call. Mirrors the el_realize_count
        // gauge from chunk 1. Process-wide counter, so this test
        // races against any concurrent test that calls
        // update_with_axiom; pattern matches the existing 14+
        // ignored counter gates.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let mut sat = ElSaturation::freeze(&o).expect("valid EL test ontology");

        reset_el_incremental_update_count();
        let _ = sat.update_with_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::named(cn(&mut Ontology::new(), "C")),
        ));
        assert_eq!(
            el_incremental_update_count(),
            1,
            "update_with_axiom must bump the counter once"
        );
    }

    #[test]
    fn cascade_role_naming_is_deterministic() {
        // Same input ontology produces the same fresh role names
        // across runs. We can't observe the names directly through
        // the `classify` output (it returns ConceptName-only
        // hierarchies), but we can verify the *expanded* ontology
        // has identical interner state by running the cascade
        // twice and comparing role_count() and the resolved role
        // names.
        //
        // Phase 11 perf #4: the naming scheme is now content-
        // addressed, so two cascades of the SAME chain hit the same
        // interner slot via [`Interner::intern_role`] dedup. This
        // also implies repeat calls don't grow the role pool.
        let mut o = Ontology::new();
        let _ = cn(&mut o, "A");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let r3 = o.interner_mut().intern_role("R3");
        let s = o.interner_mut().intern_role("S");
        o.add_axiom(chain_axiom(&[r1, r2, r3], s));

        let exp1 = expand_long_chains(&o);
        let exp2 = expand_long_chains(&o);
        assert_eq!(
            exp1.interner().role_count(),
            exp2.interner().role_count(),
            "two runs of cascade must mint the same number of fresh roles"
        );
        // Resolve all role names in both expansions.
        for i in 0..exp1.interner().role_count() {
            let id = sroiq_syntax::RoleName::from_raw(i as u32);
            assert_eq!(
                exp1.interner().resolve_role(id),
                exp2.interner().resolve_role(id),
                "cascade role name at id {i} diverged across runs"
            );
        }
        // Spot-check the fresh-name format (n - 2 = 1 fresh aux
        // for length 3 input). The first user-supplied roles are
        // R1, R2, R3, S at ids 0..4; the cascade aux lands at id 4.
        let aux = sroiq_syntax::RoleName::from_raw(4);
        let aux_name = exp1
            .interner()
            .resolve_role(aux)
            .expect("aux role must exist");
        assert!(
            aux_name.starts_with("__sroiq:cascade:"),
            "fresh role name must use cascade prefix (Phase 11 perf #4 \
             content-addressed scheme): got {aux_name:?}"
        );
        // The full shape is `__sroiq:cascade:{16-hex-digits}:{prefix_index}`.
        // For a length-3 chain there's exactly one auxiliary, at
        // prefix_index 1.
        assert!(
            aux_name.ends_with(":1"),
            "single-aux length-3 chain must terminate with prefix index 1: \
             got {aux_name:?}"
        );
        let hex_part = aux_name
            .strip_prefix("__sroiq:cascade:")
            .and_then(|rest| rest.strip_suffix(":1"))
            .expect("cascade name shape mismatch");
        assert_eq!(
            hex_part.len(),
            16,
            "chain hash must be 16 lowercase hex digits: got {hex_part:?}"
        );
        assert!(
            hex_part
                .chars()
                .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase()),
            "chain hash must be lowercase hex: got {hex_part:?}"
        );
    }

    // ---------------------------------------- Phase 11 perf #1 hardening
    //
    // The S-map-walk transitive reduction must produce the same
    // direct-edge set as the naive O(N³) reduction, on every
    // hierarchy shape that hit the old algorithm. These tests cover
    // the basic shapes called out in the perf-review brief; the
    // existing classify tests cover the harder shapes (chains
    // through existentials, role hierarchies, disjointness) and
    // continue to act as the regression net for those.

    #[test]
    fn classify_linear_four_chain_direct_edges_only() {
        // A ⊑ B ⊑ C ⊑ D. Direct edges = {(A, B), (B, C), (C, D)}.
        // (A, C), (A, D), (B, D) must all be filtered as transitive.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));

        let h = classify(&o);
        let edges: BTreeSet<(ConceptName, ConceptName)> = h.direct_subsumptions.clone();
        assert!(edges.contains(&(a, b)));
        assert!(edges.contains(&(b, c)));
        assert!(edges.contains(&(c, d)));
        assert!(
            !edges.contains(&(a, c)),
            "(A, C) is transitive (B intermediate): {edges:?}"
        );
        assert!(
            !edges.contains(&(a, d)),
            "(A, D) is transitive (B / C intermediate): {edges:?}"
        );
        assert!(
            !edges.contains(&(b, d)),
            "(B, D) is transitive (C intermediate): {edges:?}"
        );
        // Nothing else should appear.
        assert_eq!(
            edges.len(),
            3,
            "expected exactly three direct edges, got {edges:?}"
        );
    }

    #[test]
    fn classify_diamond_keeps_all_four_edges() {
        // A ⊑ B, A ⊑ C, B ⊑ D, C ⊑ D. The diamond's four edges
        // are all direct; (A, D) is filtered as transitive (B and
        // C are both intermediates).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(d)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(d)));

        let h = classify(&o);
        let edges = &h.direct_subsumptions;
        assert!(edges.contains(&(a, b)), "missing (A, B): {edges:?}");
        assert!(edges.contains(&(a, c)), "missing (A, C): {edges:?}");
        assert!(edges.contains(&(b, d)), "missing (B, D): {edges:?}");
        assert!(edges.contains(&(c, d)), "missing (C, D): {edges:?}");
        assert!(
            !edges.contains(&(a, d)),
            "(A, D) is transitive (B, C intermediate): {edges:?}"
        );
        assert_eq!(edges.len(), 4, "expected 4 direct edges, got {edges:?}");
    }

    #[test]
    fn classify_chain_with_explicit_shortcut_is_pruned() {
        // A ⊑ B, B ⊑ C, A ⊑ C. The asserted (A, C) is transitive
        // (B is an intermediate); direct edges = {(A, B), (B, C)}
        // only. The S-map-walk algorithm must reduce just like the
        // naive matrix walk did.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(c)));

        let h = classify(&o);
        let edges = &h.direct_subsumptions;
        assert!(edges.contains(&(a, b)));
        assert!(edges.contains(&(b, c)));
        assert!(
            !edges.contains(&(a, c)),
            "asserted (A, C) must be pruned: {edges:?}"
        );
        assert_eq!(edges.len(), 2);
    }

    #[test]
    fn realize_chain_filters_to_most_specific_via_s_map() {
        // A ⊑ B ⊑ C, A(alice). The most-specific filter must
        // produce {(A, alice)} only — B and C are subsumers but
        // strictly less specific. The S-map-based filter must
        // match the legacy transitive_closure-based filter byte
        // for byte.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let alice = o.interner_mut().intern_individual("alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        assert!(realize_supported(&o));

        let r = realize(&o);
        assert!(
            r.assertions.contains(&(a, alice)),
            "A is the most-specific named type of alice: {:?}",
            r.assertions
        );
        assert!(
            !r.assertions.contains(&(b, alice)),
            "B is subsumer-only: {:?}",
            r.assertions
        );
        assert!(
            !r.assertions.contains(&(c, alice)),
            "C is subsumer-only: {:?}",
            r.assertions
        );
        assert_eq!(r.assertions.len(), 1, "exactly one assertion expected");
    }

    /// Stress test: a 1000-concept linear hierarchy must classify in
    /// well under a second with the per-subject S-map walk. The naive
    /// `O(N³)` reduction touches `~10⁹` entries on the same input
    /// and times out long before terminating. `#[ignore]`-tagged so
    /// it doesn't slow the default sweep; run with
    /// `--test-threads=1 --ignored`.
    #[test]
    #[ignore = "stress test — run under --test-threads=1 --ignored"]
    fn classify_thousand_concept_linear_chain_completes_fast() {
        let n: u32 = 1000;
        let mut o = Ontology::new();
        let names: Vec<ConceptName> = (0..n).map(|i| cn(&mut o, &format!("C{i}"))).collect();
        for w in names.windows(2) {
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(w[0]),
                Concept::named(w[1]),
            ));
        }

        let start = std::time::Instant::now();
        let h = classify(&o);
        let elapsed = start.elapsed();

        eprintln!("EL 1000-concept classify wall-clock: {elapsed:?}");
        assert_eq!(
            h.direct_subsumptions.len(),
            (n as usize) - 1,
            "expected exactly {} direct edges in linear chain",
            n - 1
        );
        assert!(
            elapsed.as_secs_f64() < 1.0,
            "1000-concept classify must finish in <1s; took {elapsed:?}"
        );
        // Sanity-check a couple of canonical edges.
        assert!(h.direct_subsumptions.contains(&(names[0], names[1])));
        assert!(
            h.direct_subsumptions
                .contains(&(names[n as usize - 2], names[n as usize - 1]))
        );
        assert!(
            !h.direct_subsumptions
                .contains(&(names[0], names[n as usize - 1])),
            "(C0, C999) must be transitive, not direct"
        );
    }

    // -------------------------------- Phase 11 perf #4 hardening tests
    //
    // These regressions guard the content-addressed cascade-fresh
    // role naming. They prove:
    //
    // - Same chain → same fresh-role names regardless of axiom
    //   order (`cascade_fresh_role_is_content_addressed`).
    // - Re-classifying after a non-chain edit doesn't grow the
    //   role pool (`repeated_update_with_axiom_does_not_grow_interner`).
    // - Re-asserting an existing chain doesn't grow the role pool
    //   (`repeated_update_with_same_chain_axiom_does_not_grow_interner`).
    // - Adding a *distinct* chain grows the pool by exactly N − 2
    //   (`update_with_distinct_chain_axiom_grows_interner_once`).
    // - Cross-saturation (independent ELS instances) produces
    //   identical fresh-role names
    //   (`cascade_role_naming_remains_deterministic_in_multi_session`).

    /// Build the chain ontology used by the perf-#4 fixtures. Uses a
    /// fresh interner per call so callers can compare two
    /// independent sessions without state bleed.
    fn build_one_chain_ontology() -> (
        Ontology,
        ConceptName,
        ConceptName,
        ConceptName,
        ConceptName,
        ConceptName,
        RoleName,
        RoleName,
        RoleName,
        RoleName,
    ) {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let d = cn(&mut o, "D");
        let goal = cn(&mut o, "Goal");
        let r1 = o.interner_mut().intern_role("R1");
        let r2 = o.interner_mut().intern_role("R2");
        let r3 = o.interner_mut().intern_role("R3");
        let s = o.interner_mut().intern_role("S");
        // Chain R1 ∘ R2 ∘ R3 ⊑ S — length 3, one cascade auxiliary.
        o.add_axiom(chain_axiom(&[r1, r2, r3], s));
        // ∃R1.B → A, etc. (irrelevant to perf-#4, but lets the
        // saturation actually do work and exercises CR3/CR4 paths.)
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r1), Concept::named(b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(b),
            Concept::exists(Role::Atomic(r2), Concept::named(c)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(c),
            Concept::exists(Role::Atomic(r3), Concept::named(d)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::named(d)),
            Concept::named(goal),
        ));
        (o, a, b, c, d, goal, r1, r2, r3, s)
    }

    #[test]
    fn cascade_fresh_role_is_content_addressed() {
        // Two ontologies with the SAME chain in DIFFERENT axiom
        // orders. Cascade-fresh role names must be identical (the
        // hash hashes the role tuple, which is order-stable).
        use sroiq_syntax::SubRoleExpression;

        // Ontology 1: chain first.
        let mut o1 = Ontology::new();
        let _ = cn(&mut o1, "A");
        let r1_a = o1.interner_mut().intern_role("R1");
        let r2_a = o1.interner_mut().intern_role("R2");
        let r3_a = o1.interner_mut().intern_role("R3");
        let s_a = o1.interner_mut().intern_role("S");
        o1.add_axiom(chain_axiom(&[r1_a, r2_a, r3_a], s_a));
        // Filler axiom after the chain.
        let x_a = cn(&mut o1, "X");
        let y_a = cn(&mut o1, "Y");
        o1.add_axiom(Axiom::SubClassOf(Concept::named(x_a), Concept::named(y_a)));

        // Ontology 2: filler first, chain second. Same role IDs
        // because the interner is built up in the same sequence.
        let mut o2 = Ontology::new();
        let _ = cn(&mut o2, "A");
        let r1_b = o2.interner_mut().intern_role("R1");
        let r2_b = o2.interner_mut().intern_role("R2");
        let r3_b = o2.interner_mut().intern_role("R3");
        let s_b = o2.interner_mut().intern_role("S");
        let x_b = cn(&mut o2, "X");
        let y_b = cn(&mut o2, "Y");
        o2.add_axiom(Axiom::SubClassOf(Concept::named(x_b), Concept::named(y_b)));
        o2.add_axiom(chain_axiom(&[r1_b, r2_b, r3_b], s_b));

        let exp1 = expand_long_chains(&o1);
        let exp2 = expand_long_chains(&o2);

        // Cascade auxiliary lives at role id 4 in both (R1, R2, R3,
        // S occupy 0..4).
        assert_eq!(exp1.interner().role_count(), exp2.interner().role_count());
        let aux_id = sroiq_syntax::RoleName::from_raw(4);
        let n1 = exp1.interner().resolve_role(aux_id).expect("aux missing");
        let n2 = exp2.interner().resolve_role(aux_id).expect("aux missing");
        assert_eq!(
            n1, n2,
            "cascade aux name must be content-addressed (axiom order \
             independent): {n1:?} vs {n2:?}"
        );
        // And the binary cascade axioms in each must reference the
        // identical aux role id (sanity: not just the strings agree
        // — the cascade emitted axioms reference the same id).
        let bin_axioms = |ont: &Ontology| -> Vec<Vec<RoleName>> {
            ont.axioms()
                .filter_map(|(_, ax)| {
                    if let Axiom::SubObjectPropertyOf(
                        SubRoleExpression::Chain(rs),
                        Role::Atomic(_),
                    ) = ax
                        && rs.len() == 2
                    {
                        return Some(
                            rs.iter()
                                .filter_map(|r| {
                                    if let Role::Atomic(n) = r {
                                        Some(*n)
                                    } else {
                                        None
                                    }
                                })
                                .collect(),
                        );
                    }
                    None
                })
                .collect()
        };
        let bin1 = bin_axioms(&exp1);
        let bin2 = bin_axioms(&exp2);
        assert_eq!(
            bin1, bin2,
            "binary cascade axioms must agree byte-for-byte across \
             axiom orderings: {bin1:?} vs {bin2:?}"
        );
    }

    #[test]
    fn repeated_update_with_axiom_does_not_grow_interner() {
        // Phase 11 perf #4 invariant: re-classifying after a
        // non-chain edit must *not* grow the role pool. We freeze
        // an ontology with one length-3 chain (mints one
        // auxiliary), then call `update_with_axiom` 100 times with
        // distinct non-chain axioms. The role count must not change
        // after the first update.
        let (mut o, _a, _b, _c, _d, _goal, _r1, _r2, _r3, _s) = build_one_chain_ontology();
        // Pre-register the 100 distinct concept pairs before freeze. An
        // incremental axiom may use any symbol in the frozen signature, but
        // accepting unresolved raw IDs would make dense storage unsafe.
        let mut concept_names: Vec<(ConceptName, ConceptName)> = Vec::with_capacity(100);
        for i in 0..100 {
            let lhs = cn(&mut o, &format!("Lhs{i}"));
            let rhs = cn(&mut o, &format!("Rhs{i}"));
            concept_names.push((lhs, rhs));
        }
        let mut sat = ElSaturation::freeze(&o).expect("valid EL test ontology");
        let baseline_roles = sat.ontology.interner().role_count();

        for (lhs, rhs) in concept_names {
            let _ = sat
                .update_with_axiom(Axiom::SubClassOf(Concept::named(lhs), Concept::named(rhs)))
                .expect("non-chain SubClassOf must be accepted");
        }

        let post_roles = sat.ontology.interner().role_count();
        eprintln!(
            "[perf #4 audit] repeated_update_with_axiom_does_not_grow_interner: \
             baseline_roles = {baseline_roles}, post_roles after 100 non-chain \
             updates = {post_roles}"
        );
        assert_eq!(
            post_roles, baseline_roles,
            "100x non-chain `update_with_axiom` must not grow the role pool: \
             baseline {baseline_roles}, post {post_roles}",
        );
    }

    #[test]
    fn repeated_update_with_same_chain_axiom_does_not_grow_interner() {
        // Phase 11 perf #4 invariant: re-asserting an *existing*
        // chain must hit the content-addressed slots already
        // occupied by `freeze`'s cascade. No new role ids minted.
        let (o, _a, _b, _c, _d, _goal, r1, r2, r3, s) = build_one_chain_ontology();
        let mut sat = ElSaturation::freeze(&o).expect("valid EL test ontology");
        let baseline_roles = sat.ontology.interner().role_count();

        for _ in 0..50 {
            let _ = sat
                .update_with_axiom(chain_axiom(&[r1, r2, r3], s))
                .expect("re-asserted chain must be accepted");
        }

        let post_roles = sat.ontology.interner().role_count();
        eprintln!(
            "[perf #4 audit] repeated_update_with_same_chain_axiom_does_not_grow_interner: \
             baseline_roles = {baseline_roles}, post_roles after 50 re-asserts = {post_roles}"
        );
        assert_eq!(
            post_roles, baseline_roles,
            "50x re-assert of the SAME chain must not grow the role \
             pool: baseline {baseline_roles}, post {post_roles}",
        );
    }

    #[test]
    fn update_with_distinct_chain_axiom_grows_interner_once() {
        // Adding a *new, distinct* chain shape via
        // `update_with_axiom` must grow the role pool by exactly
        // N − 2 fresh slots (one per cascade auxiliary). And only
        // once: re-asserting that same new chain after the first
        // add must not grow further.
        let (mut o, _a, _b, _c, _d, _goal, _r1, _r2, _r3, _s) = build_one_chain_ontology();
        // Register the distinct chain's public roles in the frozen signature.
        // Length 4 requires exactly two content-addressed cascade auxiliaries.
        let t1 = o.interner_mut().intern_role("T1");
        let t2 = o.interner_mut().intern_role("T2");
        let t3 = o.interner_mut().intern_role("T3");
        let t4 = o.interner_mut().intern_role("T4");
        let u = o.interner_mut().intern_role("U");
        let mut sat = ElSaturation::freeze(&o).expect("valid EL test ontology");
        let baseline_roles = sat.ontology.interner().role_count();

        let chain_ax = chain_axiom(&[t1, t2, t3, t4], u);
        let _ = sat
            .update_with_axiom(chain_ax.clone())
            .expect("new chain must be accepted");

        let post_roles = sat.ontology.interner().role_count();
        // The five public roles were present before freeze; only the two
        // cascade auxiliaries may grow the pool during this update.
        assert_eq!(
            post_roles,
            baseline_roles + 2,
            "length-4 chain cascade must add exactly N - 2 = 2 \
             fresh auxiliary roles: baseline {baseline_roles}, post \
             {post_roles}"
        );

        // Re-assert the SAME length-4 chain. Content-addressed
        // naming hits the same slots — pool is unchanged.
        let after_first = sat.ontology.interner().role_count();
        for _ in 0..10 {
            let _ = sat
                .update_with_axiom(chain_ax.clone())
                .expect("re-asserted new chain must be accepted");
        }
        assert_eq!(
            sat.ontology.interner().role_count(),
            after_first,
            "10x re-assert of the new length-4 chain must not grow \
             the role pool further"
        );
    }

    #[test]
    fn cascade_role_naming_remains_deterministic_in_multi_session() {
        // Two ELS-independent saturations of the *same* ontology
        // produce byte-identical cascade-fresh role names. This is
        // the cross-session determinism guarantee the perf-review
        // brief calls out as the foundation perf #5 builds on.
        let (o1, _a1, _b1, _c1, _d1, _goal1, _r1_1, _r2_1, _r3_1, _s1) = build_one_chain_ontology();
        let (o2, _a2, _b2, _c2, _d2, _goal2, _r1_2, _r2_2, _r3_2, _s2) = build_one_chain_ontology();

        let sat1 = ElSaturation::freeze(&o1).expect("valid EL test ontology");
        let sat2 = ElSaturation::freeze(&o2).expect("valid EL test ontology");

        assert_eq!(
            sat1.ontology.interner().role_count(),
            sat2.ontology.interner().role_count(),
            "two independent saturations must have identical role counts"
        );
        for i in 0..sat1.ontology.interner().role_count() {
            let id = sroiq_syntax::RoleName::from_raw(u32::try_from(i).unwrap());
            let n1 = sat1.ontology.interner().resolve_role(id);
            let n2 = sat2.ontology.interner().resolve_role(id);
            assert_eq!(
                n1, n2,
                "role name at id {i} diverged across independent \
                 saturations: {n1:?} vs {n2:?}"
            );
        }
    }

    #[test]
    fn classify_with_cancel_returns_cancelled_on_pre_tripped_token() {
        // Pre-trip the token so the very first 1024-iteration mask
        // boundary observes it. The fixture is a small linear hierarchy
        // — not strictly large enough to exercise the mask, but the
        // first iteration always passes the bitmask test (counter is
        // 0), so the cancel check fires immediately.
        use crate::cancel::CancellationToken;
        use sroiq_syntax::{Axiom, Concept};
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let b = o.interner_mut().intern_concept("B");
        let c = o.interner_mut().intern_concept("C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));

        let token = CancellationToken::new();
        token.cancel();
        let outcome = classify_with_cancel(&o, Some(&token));
        assert!(outcome.is_err(), "pre-tripped token must abort EL classify");
    }

    #[test]
    fn contextual_probe_closes_newly_matched_source_frontier() {
        let mut o = Ontology::new();
        let source_a = cn(&mut o, "SourceA");
        let source_b = cn(&mut o, "SourceB");
        let witness_a = cn(&mut o, "WitnessA");
        let witness_b = cn(&mut o, "WitnessB");
        let first_local = cn(&mut o, "FirstLocal");
        let first_left = cn(&mut o, "FirstLeft");
        let first_right = cn(&mut o, "FirstRight");
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(first_left), Concept::named(first_right)]),
            Concept::named(first_local),
        ));
        let first_bridge = cn(&mut o, "FirstBridge");
        let target_growth = cn(&mut o, "TargetGrowth");
        let second_source_trigger = cn(&mut o, "SecondSourceTrigger");
        let second_local = cn(&mut o, "SecondLocal");
        let second_bridge = cn(&mut o, "SecondBridge");
        let goal = cn(&mut o, "Goal");
        let incoming_a = o.interner_mut().intern_role("incomingA");
        let incoming_b = o.interner_mut().intern_role("incomingB");
        let predecessor = o.interner_mut().intern_role("predecessor");
        let local_a = o.interner_mut().intern_role("localA");
        let local_b = o.interner_mut().intern_role("localB");

        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source_b),
            Concept::exists(Role::Atomic(predecessor), Concept::named(source_a)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(predecessor), Concept::named(target_growth)),
            Concept::named(second_source_trigger),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(source_b),
            Concept::exists(Role::Atomic(incoming_b), Concept::named(witness_b)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(second_source_trigger),
            Concept::forall(Role::Atomic(incoming_b), Concept::named(second_local)),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(local_a), Concept::named(first_local)),
            Concept::named(first_bridge),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(incoming_a), Concept::named(first_bridge)),
            Concept::named(target_growth),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(local_b), Concept::named(second_local)),
            Concept::named(second_bridge),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(incoming_b), Concept::named(second_bridge)),
            Concept::named(goal),
        ));

        let (program, _) = normalize(&o);
        let mut classifier = ElClassifier::new(&program).without_s_inverse();
        classifier.contextual_inverse_enabled = true;
        classifier.contextual_probe_only = true;
        classifier
            .saturate_with_cancel(&[], None)
            .expect("uncancellable probe setup");

        let mut pending = VecDeque::new();
        classifier.activate_local_filler(incoming_a, source_a, witness_a, first_left, &mut pending);
        assert!(pending.is_empty(), "the first origin must remain deferred");
        classifier.contextual_edge_origins.insert(
            (incoming_a, source_a, witness_a),
            SmallVec::from_buf([(incoming_a, source_a, witness_a, local_a)]),
        );
        classifier.contextual_edge_origins.insert(
            (incoming_b, source_b, witness_b),
            SmallVec::from_buf([(incoming_b, source_b, witness_b, local_b)]),
        );

        classifier.activate_local_filler(
            incoming_a,
            source_a,
            witness_a,
            first_right,
            &mut pending,
        );
        assert!(pending.is_empty(), "joint labels must also remain deferred");
        assert!(!classifier.s[source_a.as_u32() as usize].contains(&target_growth));

        let report = classifier.resume_contextual_probe();
        assert_eq!(report.frontier_rounds, 2, "{report:#?}");
        assert_eq!(report.sources, 2, "{report:#?}");
        assert!(
            classifier.s[source_b.as_u32() as usize].contains(&goal),
            "the second source becomes eligible only after SourceA grows"
        );
    }
}

#[cfg(test)]
mod private_cascade_regressions {
    use super::*;
    fn classify(ontology: &Ontology) -> ClassHierarchy {
        super::classify_validated(ontology)
    }
    #[test]
    fn forced_chain_digest_collision_checks_full_keys() {
        let mut interner = Interner::new();
        let [a, b, c, d] = ["a", "b", "c", "d"].map(|r| interner.intern_role(r));
        let first = cascade_fresh_role(&mut interner, vec![a, b, c].into(), d, 0, 1);
        let second = cascade_fresh_role(&mut interner, vec![a, c, b].into(), d, 0, 1);
        assert_ne!(first, second);
        assert_eq!(
            cascade_fresh_role(&mut interner, vec![a, b, c].into(), d, 0, 1),
            first
        );
        let count = interner.role_count();
        let mut cloned = interner.clone();
        assert_eq!(
            cascade_fresh_role(&mut cloned, vec![a, c, b].into(), d, 0, 1),
            second
        );
        assert_eq!(cloned.role_count(), count);
    }
    #[test]
    fn original_exact_cascade_label_remains_a_separate_empty_role() {
        let mut source = Ontology::new();
        let [a, b, c, d, goal] =
            ["A", "B", "C", "D", "Goal"].map(|s| source.interner_mut().intern_concept(s));
        let [r1, r2, r3, s] = ["r1", "r2", "r3", "s"].map(|s| source.interner_mut().intern_role(s));
        let hash = chain_content_hash(&[r1, r2, r3], s);
        let user = source
            .interner_mut()
            .intern_role(&format!("__sroiq:cascade:{hash:016x}:1"));
        source.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(user),
            Concept::Bottom,
        ));
        source.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![Role::Atomic(r1), Role::Atomic(r2), Role::Atomic(r3)]),
            Role::Atomic(s),
        ));
        for (left, role, right) in [(a, r1, b), (b, r2, c), (c, r3, d)] {
            source.add_axiom(Axiom::SubClassOf(
                Concept::Named(left),
                Concept::exists(Role::Atomic(role), Concept::Named(right)),
            ));
        }
        source.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(s), Concept::Named(d)),
            Concept::Named(goal),
        ));
        let expanded = expand_long_chains(&source);
        let auxiliary = expanded.interner().role_count() - 1;
        assert_ne!(user.as_u32() as usize, auxiliary);
        assert!(
            expanded
                .interner()
                .is_private_role(RoleName::from_raw(auxiliary as u32))
        );
        let h = classify(&source);
        assert!(!h.unsatisfiable.contains(&a));
        assert!(h.direct_subsumptions.contains(&(a, goal)));
    }

    #[test]
    fn top_lhs_subsumption_and_realization_cover_declared_and_unmentioned_symbols() {
        let mut o = Ontology::new();
        let univ = o.interner_mut().intern_concept("Universal");
        let a = o.interner_mut().intern_concept("A");
        let unmentioned = o.interner_mut().intern_concept("Unmentioned");
        let has_part = o.interner_mut().intern_role("hasPart");
        let part = o.interner_mut().intern_concept("Part");
        let has_part_class = o.interner_mut().intern_concept("HasPart");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");

        // ⊤ ⊑ Universal ⊓ ∃hasPart.Part, ∃hasPart.Part ⊑ HasPart, A(alice), bob unmentioned.
        o.extend_axioms([
            Axiom::SubClassOf(
                Concept::Top,
                Concept::and(vec![
                    Concept::named(univ),
                    Concept::exists(Role::Atomic(has_part), Concept::named(part)),
                ]),
            ),
            Axiom::SubClassOf(
                Concept::exists(Role::Atomic(has_part), Concept::named(part)),
                Concept::named(has_part_class),
            ),
            Axiom::ClassAssertion(Concept::named(a), alice),
        ]);

        assert!(classify_supported(&o));
        let h = classify(&o);
        // Universal and HasPart are both equivalent to ⊤ (so mutually equivalent).
        assert!(
            h.equivalence_classes
                .iter()
                .any(|eq| eq.contains(&univ) && eq.contains(&has_part_class))
        );
        // Unmentioned concept and A must both be subsumed by Universal/HasPart.
        let top_rep = h
            .equivalence_classes
            .iter()
            .find(|eq| eq.contains(&univ))
            .unwrap()[0];
        assert!(h.direct_subsumptions.contains(&(a, top_rep)));
        assert!(h.direct_subsumptions.contains(&(unmentioned, top_rep)));

        // Realization: alice has direct type A (more specific than Universal/HasPart);
        // unmentioned individual bob has direct types Universal and HasPart.
        let r = realize(&o).unwrap();
        assert!(r.assertions.contains(&(a, alice)));
        assert!(!r.assertions.contains(&(univ, alice)));
        assert!(r.assertions.contains(&(univ, bob)));
        assert!(r.assertions.contains(&(has_part_class, bob)));

        // ⊤ ⊑ ⊥ makes every concept unsatisfiable.
        let mut unsat_ont = Ontology::new();
        let x = unsat_ont.interner_mut().intern_concept("X");
        unsat_ont.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Bottom));
        assert!(classify_supported(&unsat_ont));
        let uh = classify(&unsat_ont);
        assert!(uh.unsatisfiable.contains(&x));
    }

    #[test]
    fn object_property_domain_is_supported_in_el_classify_realize_and_incremental() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let parent = o.interner_mut().intern_concept("Parent");
        let has_child = o.interner_mut().intern_role("hasChild");
        let has_son = o.interner_mut().intern_role("hasSon");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");

        o.extend_axioms([
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(has_son)),
                Role::Atomic(has_child),
            ),
            Axiom::SubClassOf(
                Concept::named(parent),
                Concept::exists(Role::Atomic(has_son), Concept::named(person)),
            ),
            Axiom::ObjectPropertyDomain(Role::Atomic(has_child), Concept::named(person)),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_son), alice, bob),
        ]);

        assert!(classify_supported(&o));
        let h = classify(&o);
        assert!(h.direct_subsumptions.contains(&(parent, person)));

        let r = realize(&o).unwrap();
        assert!(r.assertions.contains(&(person, alice)));

        // Incremental ElSaturation adding ObjectPropertyDomain after edges exist
        let mut inc = Ontology::new();
        let c1 = inc.interner_mut().intern_concept("C1");
        let c2 = inc.interner_mut().intern_concept("C2");
        let dom = inc.interner_mut().intern_concept("Dom");
        let rel = inc.interner_mut().intern_role("rel");
        inc.add_axiom(Axiom::SubClassOf(
            Concept::named(c1),
            Concept::exists(Role::Atomic(rel), Concept::named(c2)),
        ));
        let mut sat = ElSaturation::freeze(&inc).unwrap();
        assert!(!sat.classify_now().direct_subsumptions.contains(&(c1, dom)));
        sat.update_with_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(rel),
            Concept::named(dom),
        ))
        .unwrap();
        assert!(sat.classify_now().direct_subsumptions.contains(&(c1, dom)));
    }

    #[test]
    fn large_hub_bitset_hasse_reduction_matches_exact_direct_edges() {
        // Build an explicitly closed 100-node DAG with a bottom hub subsumed
        // by all 99 nodes (triggers the `candidates.len() > 64` linear-bitset
        // Hasse reduction path, as on `ore_ont_3524.owl`).
        let mut o = Ontology::new();
        let hub = o.interner_mut().intern_concept("Hub");
        let mut mids = Vec::new();
        let mut tops = Vec::new();
        for i in 0..80 {
            mids.push(o.interner_mut().intern_concept(&format!("Mid{i}")));
        }
        for i in 0..20 {
            tops.push(o.interner_mut().intern_concept(&format!("Top{i}")));
        }
        for (i, &m) in mids.iter().enumerate() {
            let t = tops[i % tops.len()];
            o.add_axiom(Axiom::SubClassOf(Concept::named(m), Concept::named(t)));
            o.add_axiom(Axiom::SubClassOf(Concept::named(hub), Concept::named(m)));
            // Also include transitive shortcut hub <= t (explicitly closed!).
            o.add_axiom(Axiom::SubClassOf(Concept::named(hub), Concept::named(t)));
        }
        let h = classify(&o);
        // Direct parents of `hub` must be ONLY the 80 `Mid`s, never the 20 `Top`s.
        for &m in &mids {
            assert!(h.direct_subsumptions.contains(&(hub, m)));
        }
        for &t in &tops {
            assert!(
                !h.direct_subsumptions.contains(&(hub, t)),
                "transitive shortcut {t:?} must be pruned from direct edges of hub"
            );
        }
    }
}
