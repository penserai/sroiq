//! RBox compilation for the SROIQ reasoner.
//!
//! Phase 2 (PLAN §3) — turn the role-axiom subset of an [`Ontology`] into:
//!
//! 1. An **equivalence closure** ([`EquivalenceTable`]) over roles,
//!    induced by `EquivalentObjectProperties`, `InverseObjectProperties`,
//!    and `SymmetricObjectProperty`. Equivalence-class quotienting is the
//!    precondition for the regularity check — without it, the cyclic
//!    constraint implied by `R ≡ S` looks like a regularity violation.
//! 2. A **regularity verdict** ([`check_regularity`]) — does the
//!    quotiented role hierarchy admit a strict partial order ≺ such that
//!    every RIA `w ⊑ R` is ≺-regular for `R`? SROIQ requires this for
//!    decidability (Horrocks/Kutz/Sattler 2006).
//! 3. *(Phase 2 chunk 3+)* The **simple-role set** — roles that are
//!    guaranteed to never be inferred from a chain or transitivity, and
//!    so can appear in number restrictions, `Self`, `Irreflexive`,
//!    `Asymmetric`, and `Disjoint`.
//! 4. *(Phase 2 chunk 4+)* **Role automata** — per-role NFAs accepting
//!    all role chains that imply the role's extension. Determinised via
//!    Brzozowski over the alphabet `RoleName ⊎ RoleName⁻` per ADR 0001.
//! 5. *(Phase 2 chunk 4+)* **Super-role closure** — reflexive-transitive
//!    closure of role inclusion, for the trivial-RIA fast path.
//!
//! This crate owns (1)–(5) as data; the actual *enforcement* of simple-
//! role discipline lives in `sroiq_normalize::validate_simple_roles` per
//! ADR 0001.
//!
//! [`Ontology`]: sroiq_syntax::Ontology

pub mod automata;
pub mod closure;
pub mod dfa;
pub mod equivalence;
pub mod provenance;
pub mod regularity;
pub mod simple_roles;

pub use automata::{Nfa, RoleAutomata, StateId, Symbol};
pub use closure::SuperRoleClosure;
pub use dfa::{Dfa, RoleDfas, brzozowski};
pub use equivalence::EquivalenceTable;
pub use provenance::{ProvenanceLimit, RoleProvenance};
pub use regularity::{RegularityError, RoleGraph, check_regularity};
pub use simple_roles::SimpleRoles;

use sroiq_syntax::{Axiom, AxiomId, Ontology, Role};

/// Result of compiling the RBox of an ontology.
///
/// Holds the equivalence closure, the regularity-verified role graph, the
/// simple-role classification, and the per-role NFAs. As later chunks land
/// this struct grows fields for the determinised DFAs and the super-role
/// closure.
#[derive(Default, Debug, Clone)]
pub struct CompiledRBox {
    /// Equivalence closure over roles.
    pub equivalence: EquivalenceTable,
    /// Role-precedence graph over equivalence-class representatives.
    /// Already passed `check_regularity` — no non-trivial SCCs.
    pub graph: RoleGraph,
    /// Simple-role classification: which roles can appear in number
    /// restrictions, `Self`, irreflexivity / asymmetry / disjointness.
    pub simple_roles: SimpleRoles,
    /// Per-role NFAs over the alphabet `RoleName ⊎ RoleName⁻`. Each role
    /// has its own `(start, accept)` pair in a shared state pool.
    pub automata: RoleAutomata,
    /// Per-role minimal DFAs (Brzozowski-determinised from
    /// [`automata`](Self::automata)). The matching engine queries these
    /// for O(chain length) chain acceptance with no backtracking.
    pub dfas: RoleDfas,
    /// Reflexive-transitive closure of role inclusion. Trivial-RIA fast
    /// path for the matching engine.
    pub closure: SuperRoleClosure,
    /// Original-role derivations for concrete words accepted by an automaton.
    /// Unlike minimized DFA states, these preserve the supporting RBox IDs.
    pub provenance: RoleProvenance,
}

impl CompiledRBox {
    /// Convenience: ask whether `r` is simple, canonicalising via the
    /// equivalence table internally.
    pub fn is_simple(&self, r: Role) -> bool {
        self.simple_roles.is_simple(r, &self.equivalence)
    }
}

/// Compile an ontology's RBox: build the equivalence closure, then the
/// quotiented role graph, then run the regularity check, then compute the
/// simple-role set, then construct the per-role NFAs. Returns the
/// completed structures or the first regularity violation encountered.
///
/// The simple-role analysis and NFA construction both run **after** the
/// regularity check so that non-regular chains can't pollute their
/// results unsoundly (per the verified-feedback note alongside ADR 0001).
pub fn compile_rbox(ontology: &Ontology) -> Result<CompiledRBox, RegularityError> {
    // Pre-filter role-relevant axioms once. Each rbox pass below walks
    // the axiom slice; for ABox-heavy ontologies (OWL2Bench-DL: 2.2M
    // axioms at 50univ but only ~3% are role-related) the filtered
    // slice is ~30x smaller. Five passes × that reduction = the
    // dominant remaining slack in `compile`.
    //
    // Need `(AxiomId, &Axiom)` because [`check_regularity`] (called via
    // RoleGraph) wants the originating axiom id for diagnostics.
    let role_axioms: Vec<(AxiomId, &Axiom)> = ontology
        .axioms()
        .filter(|(_, a)| is_role_relevant_axiom(a))
        .collect();

    // Empty role-axiom fast path: every downstream pass would just
    // produce its `Default::default()`, so skip the rayon::join /
    // EquivalenceTable build entirely. Saves ~150-300µs of rayon
    // scheduling overhead at small ontology sizes — the dominant
    // cost in compile when there are no role axioms.
    if role_axioms.is_empty() {
        return Ok(CompiledRBox::default());
    }

    let equivalence = EquivalenceTable::from_role_axioms(&role_axioms);
    let provenance = RoleProvenance::from_role_axioms(&role_axioms);

    // Trivial-RBox fast path: when no axiom carries chain or
    // transitivity information, every role's accepted-chain language
    // collapses to its singleton sub-role set. The minimal DFA per
    // role is a 2-state machine; we can build it directly from the
    // canonical inclusion graph and skip the full Brzozowski
    // determinisation pipeline (which dominates compile time on
    // small RBoxes — at twin-50 it accounts for ~65% of rbox cost).
    //
    // The fast path is taken below `RBOX_PARALLEL_THRESHOLD` axioms
    // only, mirroring the sequential regime — at scale Brzozowski's
    // cost is amortised across many roles and the rayon-overlapped
    // path is already efficient enough.
    if role_axioms.len() < RBOX_PARALLEL_THRESHOLD && is_trivial_rbox(&role_axioms) {
        let graph = RoleGraph::from_role_axioms(&role_axioms, &equivalence)?;
        check_regularity(&graph)?;
        // Trivial RBoxes have no Trans / no chains, so nothing is
        // non-simple — the simple-role analysis would just iterate
        // the empty seed set and finish. Skip it entirely.
        let simple_roles = SimpleRoles::default();
        let automata = RoleAutomata::from_role_axioms(&role_axioms, &equivalence);
        let closure = SuperRoleClosure::from_role_axioms(&role_axioms, &equivalence);
        let dfas = RoleDfas::build_trivial(&role_axioms, &equivalence);
        return Ok(CompiledRBox {
            equivalence,
            graph,
            simple_roles,
            automata,
            dfas,
            closure,
            provenance,
        });
    }

    // Two `rayon::join`s schedule across threads — at large RBoxes
    // (>= `RBOX_PARALLEL_THRESHOLD` role-relevant axioms) they save
    // wall-clock by overlapping the regularity graph build with the
    // automata/closure construction. At small sizes each pass is
    // sub-microsecond and the join overhead (closure setup, worker
    // wake, barrier) dominates. Run sequentially below the threshold.
    let (graph, automata, closure, simple_roles, dfas) = if role_axioms.len()
        < RBOX_PARALLEL_THRESHOLD
    {
        let graph = RoleGraph::from_role_axioms(&role_axioms, &equivalence)?;
        check_regularity(&graph)?;
        let automata = RoleAutomata::from_role_axioms(&role_axioms, &equivalence);
        let closure = SuperRoleClosure::from_role_axioms(&role_axioms, &equivalence);
        let simple_roles = SimpleRoles::from_role_axioms(&role_axioms, &equivalence, &graph);
        let dfas = RoleDfas::build_lazy(std::sync::Arc::new(automata.clone()));
        (graph, automata, closure, simple_roles, dfas)
    } else {
        let phases = std::env::var("SROIQ_RBOX_PHASES").is_ok();
        let ((graph_res, (automata, t_aut)), (closure, t_clo)) = rayon::join(
            || {
                rayon::join(
                    || RoleGraph::from_role_axioms(&role_axioms, &equivalence),
                    || {
                        let t = std::time::Instant::now();
                        (
                            RoleAutomata::from_role_axioms(&role_axioms, &equivalence),
                            t.elapsed(),
                        )
                    },
                )
            },
            || {
                let t = std::time::Instant::now();
                (
                    SuperRoleClosure::from_role_axioms(&role_axioms, &equivalence),
                    t.elapsed(),
                )
            },
        );
        let graph = graph_res?;
        check_regularity(&graph)?;
        let ((simple_roles, t_simple), (dfas, t_dfas)) = rayon::join(
            || {
                let t = std::time::Instant::now();
                (
                    SimpleRoles::from_role_axioms(&role_axioms, &equivalence, &graph),
                    t.elapsed(),
                )
            },
            || {
                let t = std::time::Instant::now();
                (
                    RoleDfas::build_lazy(std::sync::Arc::new(automata.clone())),
                    t.elapsed(),
                )
            },
        );
        if phases {
            eprintln!(
                "rbox phases (role_axioms={}): automata={t_aut:?} closure={t_clo:?} simple={t_simple:?} dfas={t_dfas:?}",
                role_axioms.len()
            );
        }
        (graph, automata, closure, simple_roles, dfas)
    };

    Ok(CompiledRBox {
        equivalence,
        graph,
        simple_roles,
        automata,
        dfas,
        closure,
        provenance,
    })
}

/// Threshold for switching from sequential to `rayon::join` scheduling
/// inside [`compile_rbox`]. Below this many role-relevant axioms, each
/// pass takes sub-microsecond time and rayon's per-join overhead
/// (~50-150µs in the cold case) eats more wall-clock than it saves.
/// Above the threshold the regularity graph + automata constructions
/// each do enough work that overlapping them claws back real
/// parallelism. The threshold is picked from the per-twin compile
/// breakdown: at ~512 role axioms sequential and parallel are within a
/// few percent; below that sequential wins.
const RBOX_PARALLEL_THRESHOLD: usize = 512;

/// Predicate: is this RBox **trivial** — i.e., does it lack the two
/// constructs that force the full role-automata + Brzozowski pipeline?
///
/// A trivial RBox has:
///
/// - No role chains (`SubObjectPropertyOf(Chain(...), _)`).
/// - No transitivity (`TransitiveObjectProperty`).
///
/// Under those conditions every role's accepted-chain language is the
/// singleton set `{[Y] : Y ⊑* X}` — one symbol consumed, one accept
/// reached. The minimal DFA has two states; building it via
/// [`RoleDfas::build_trivial`] is O(roles² + edges) work over canonical
/// roles, against Brzozowski's `subset(reverse(subset(reverse(NFA))))`
/// cost which compounds across the per-role state pool.
///
/// Other axiom shapes — equivalence, inverses, symmetry/asymmetry,
/// reflexivity/irreflexivity, functional/inverse-functional,
/// disjointness, domain/range — all stay safely on the trivial path:
/// none of them changes the chain language, only the inclusion graph,
/// the equivalence quotient, or the role characteristic flags.
fn is_trivial_rbox(role_axioms: &[(AxiomId, &Axiom)]) -> bool {
    !role_axioms.iter().any(|(_, a)| {
        matches!(
            a,
            Axiom::TransitiveObjectProperty(_)
                | Axiom::SubObjectPropertyOf(sroiq_syntax::SubRoleExpression::Chain(_), _)
        )
    })
}

/// Predicate: does this axiom shape carry information that any rbox
/// pass cares about? Anything else is ABox / pure-TBox and can be
/// skipped wholesale by the role-side compiler.
fn is_role_relevant_axiom(axiom: &Axiom) -> bool {
    matches!(
        axiom,
        Axiom::SubObjectPropertyOf(..)
            | Axiom::EquivalentObjectProperties(_)
            | Axiom::InverseObjectProperties(..)
            | Axiom::SymmetricObjectProperty(_)
            | Axiom::AsymmetricObjectProperty(_)
            | Axiom::IrreflexiveObjectProperty(_)
            | Axiom::ReflexiveObjectProperty(_)
            | Axiom::TransitiveObjectProperty(_)
            | Axiom::FunctionalObjectProperty(_)
            | Axiom::InverseFunctionalObjectProperty(_)
            | Axiom::DisjointObjectProperties(_)
            | Axiom::ObjectPropertyDomain(..)
            | Axiom::ObjectPropertyRange(..)
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{Axiom, Role, RoleName, SubRoleExpression};

    fn r(name: RoleName) -> Role {
        Role::Atomic(name)
    }
    fn intern(o: &mut Ontology, s: &str) -> RoleName {
        o.interner_mut().intern_role(s)
    }

    #[test]
    fn empty_ontology_compiles() {
        let o = Ontology::new();
        let c = compile_rbox(&o).unwrap();
        assert!(c.equivalence.is_empty());
        assert_eq!(c.graph.node_count(), 0);
    }

    #[test]
    fn equivalent_roles_collapse_constraint_cycle() {
        // R ≡ S would normally be cyclic (R ⊑ S, S ⊑ R), but quotienting
        // collapses both into a no-op constraint.
        let mut o = Ontology::new();
        let a = intern(&mut o, "R");
        let b = intern(&mut o, "S");
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        // Add explicit pairwise inclusions too — should still pass.
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(b),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(b)),
            r(a),
        ));
        let c = compile_rbox(&o).unwrap();
        assert!(c.equivalence.equivalent(r(a), r(b)));
        assert_eq!(c.graph.edge_count(), 0);
    }

    #[test]
    fn mutual_inclusions_unify_existing_equivalence_classes() {
        // A ≡ B, C ≡ D, A ⊑ C and D ⊑ B jointly imply equality of
        // all four role extensions. This is ordinary equivalence, not a
        // forbidden strict-order cycle.
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        let c = intern(&mut o, "C");
        let d = intern(&mut o, "D");
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(c), r(d)]));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            r(c),
        ));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(d)),
            r(b),
        ));
        let compiled = compile_rbox(&o).unwrap();
        for role in [r(b), r(c), r(d)] {
            assert!(compiled.equivalence.equivalent(r(a), role));
            assert!(
                compiled
                    .equivalence
                    .equivalent(r(a).invert(), role.invert())
            );
        }
        assert_eq!(compiled.graph.edge_count(), 0);
    }

    #[test]
    fn equivalence_canonicalizes_chain_to_trans_pattern() {
        // A ≡ B, then `B ∘ A ⊑ A` canonicalizes to `[A] ∘ [A] ⊑ [A]` —
        // the trans-style, allowed.
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::EquivalentObjectProperties(vec![r(a), r(b)]));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![r(b), r(a)]),
            r(a),
        ));
        compile_rbox(&o).unwrap();
    }

    #[test]
    fn symmetric_role_compiles() {
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        o.add_axiom(Axiom::SymmetricObjectProperty(r(a)));
        let c = compile_rbox(&o).unwrap();
        assert!(c.equivalence.equivalent(r(a), Role::Inverse(a)));
    }

    #[test]
    fn inverse_axiom_canonicalizes_inclusion_constraints() {
        // Inverse(A, B) means A ≡ B⁻ and A⁻ ≡ B. So `A ⊑ B⁻` should be
        // a trivial inclusion under canonicalization.
        let mut o = Ontology::new();
        let a = intern(&mut o, "A");
        let b = intern(&mut o, "B");
        o.add_axiom(Axiom::InverseObjectProperties(r(a), r(b)));
        o.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(r(a)),
            Role::Inverse(b),
        ));
        let c = compile_rbox(&o).unwrap();
        assert_eq!(c.graph.edge_count(), 0);
    }
}
