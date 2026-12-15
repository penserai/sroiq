//! Proof DAG (PLAN §5).
//!
//! Every fact derived by the tableau records a [`ProofNode`] capturing
//! *what* was concluded, *why* (the [`Justification`]), and the
//! [`DependencySet`] under which it holds. The DAG is **append-only
//! within a session**: backjumps drop references but never delete nodes,
//! so explanation queries always see a self-consistent history.
//!
//! ## First-derivation-wins
//!
//! PLAN §1.4 fixes the multi-derivation policy: the first proof recorded
//! for a fact is its canonical justification. Re-derivations during the
//! same run are dropped at the [`crate::engine::Tableau::assert_ground`]
//! chokepoint by consulting the `GroundIndex` before allocating a new
//! [`ProofNodeId`].
//!
//! ## Phase 3 scope
//!
//! Today's [`Justification`] variants cover Phase 3 needs: asserted from
//! input axioms, hyper-resolution from clause firings, existential
//! introduction, automaton-driven ∀ propagation, and a reflexivity
//! sentinel for trivial equalities. Phase 4 will add `DisjunctChoice`,
//! `AtMostMerge`, and `NiRule` (PLAN §5.1).

use slotmap::SlotMap;
use smallvec::SmallVec;
use sroiq_syntax::{
    AxiomId, ClauseId, ConceptName, DependencySet, FxMap, FxSet, IndividualName, NodeId, Polarity,
    ProofNodeId, Role,
};

/// A single node in the proof DAG.
#[derive(Clone, Debug)]
pub struct ProofNode {
    pub conclusion: ProofConclusion,
    pub justification: Justification,
    pub deps: DependencySet,
    /// Search depth at which this node was derived. Used for proof
    /// rendering and minimal-justification finding (Phase 6).
    pub depth: u16,
}

impl ProofNode {
    /// Nested proof/dependency records owned by this node, excluding the node
    /// itself (which is governed by the proof-node ceiling). Large clause,
    /// branch, automaton, and certificate support vectors must also contribute
    /// to the request-wide retained-work ceiling.
    #[must_use]
    pub fn retained_support_record_count(&self) -> usize {
        let (dependencies, conclusion_records, justification_records) =
            self.retained_support_record_counts();
        dependencies
            .saturating_add(conclusion_records)
            .saturating_add(justification_records)
    }

    /// Break down nested proof support for resource diagnostics. Keeping this
    /// separate from the admission total makes pathological dependency growth
    /// distinguishable from large clash or justification vectors without
    /// changing the guard's accounting contract.
    #[must_use]
    pub fn retained_support_record_counts(&self) -> (usize, usize, usize) {
        let conclusion_records = match &self.conclusion {
            ProofConclusion::Clash { witnesses, .. } => witnesses.len(),
            _ => 0,
        };
        let justification_records = match &self.justification {
            Justification::IdentityMerge { premises } => premises.len(),
            Justification::AtMostMerge { premises }
            | Justification::RoleAbsorption { premises, .. }
            | Justification::HyperResolution { premises, .. }
            | Justification::NogoodReplay { premises, .. }
            | Justification::KeyEquality { premises, .. } => premises.len(),
            Justification::BranchExhaustion {
                premises, failures, ..
            } => premises.len().saturating_add(failures.len()),
            Justification::JointDataConstraints {
                source_axioms,
                premises,
                ..
            } => source_axioms.len().saturating_add(premises.len()),
            Justification::DataWitnessRejection { failures, .. } => failures.len(),
            Justification::NominalConstraintRefutation { source_axioms }
            | Justification::UnaryClassConstraintRefutation { source_axioms } => {
                source_axioms.len()
            }
            Justification::AutomatonStep {
                edges,
                source_axioms,
                ..
            } => edges.len().saturating_add(source_axioms.len()),
            _ => 0,
        };
        (self.deps.len(), conclusion_records, justification_records)
    }
}

/// What this proof node concludes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofConclusion {
    Concept {
        n: NodeId,
        c: ConceptName,
        polarity: Polarity,
    },
    Edge {
        from: NodeId,
        to: NodeId,
        role: Role,
    },
    SelfRole {
        n: NodeId,
        r: Role,
        polarity: Polarity,
    },
    Nominal {
        n: NodeId,
        o: IndividualName,
        polarity: Polarity,
    },
    Equality {
        a: NodeId,
        b: NodeId,
    },
    DataProperty {
        from: NodeId,
        p: sroiq_syntax::DataPropertyName,
        to: sroiq_syntax::LiteralId,
    },
    /// A concrete candidate value was rejected after its ordinary tableau
    /// consequences closed the current branch.  This is provenance for a
    /// symbolic data-domain exclusion, not a negative data-property fact.
    DataValueExclusion {
        from: NodeId,
        p: sroiq_syntax::DataPropertyName,
        value: sroiq_syntax::datatype::Literal,
    },
    /// A persistent symbolic data relation was induced by an independently
    /// proved concrete fact and a static property axiom. It is not a ground
    /// assertion and must never be reused as a matcher premise.
    SymbolicDataConstraint {
        from: NodeId,
        p: sroiq_syntax::DataPropertyName,
        /// `Some(v)` identifies a negative data assertion's excluded value.
        /// `None` is a relation such as functionality or disjointness.
        value: Option<sroiq_syntax::datatype::Literal>,
    },
    /// Every model of the retained data constraints gives two named subjects
    /// at least one common value for this key property.
    SymbolicKeyWitness {
        a: NodeId,
        b: NodeId,
        p: sroiq_syntax::DataPropertyName,
    },
    Clash {
        kind: ClashKind,
        witnesses: SmallVec<[ProofNodeId; 2]>,
    },
}

/// Why this proof node was derived.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Justification {
    /// Direct assertion from an input axiom (loader path).
    Asserted { axiom: AxiomId },
    /// R⁻(x,y) and R(y,x) denote the same relation, without an RBox axiom.
    InverseRoleExpansion { premise: ProofNodeId },
    /// Materialize R(x,x) from the positive self restriction at x.
    SelfRoleExpansion { premise: ProofNodeId },
    /// A role loop R(x,x) establishes Self(R) and Self(inverse(R)) at x.
    SelfRoleIntroduction { premise: ProofNodeId },
    /// A node carrying {a} denotes a; retain the nominal membership proof.
    NominalEquality { premise: ProofNodeId },
    /// A role fact follows from a prior fact and one inclusion, equivalence,
    /// inverse-property, or symmetry axiom. Repeated steps retain the path.
    PropertyInclusion {
        source_axiom: AxiomId,
        premise: ProofNodeId,
    },
    /// A two-link role chain (including transitivity) applied to both
    /// established edges. Current edge proofs retain any endpoint equality.
    RoleChain {
        source_axiom: AxiomId,
        first: ProofNodeId,
        second: ProofNodeId,
    },
    /// Functionality or inverse functionality equates two endpoints only
    /// under the two edge premises. Both can depend on earlier merge choices.
    FunctionalEquality {
        source_axiom: AxiomId,
        first: ProofNodeId,
        second: ProofNodeId,
    },
    /// Join two identity components using the new equality and the proof
    /// roots of their earlier merges. This keeps provenance linear in merges.
    IdentityMerge {
        premises: SmallVec<[ProofNodeId; 3]>,
    },
    /// An at-most restriction forces the remaining admissible equality.
    /// Retain the restriction, counted edge/filler evidence and inequalities
    /// excluding other pairs so migration carries the full equality cause.
    AtMostMerge {
        premises: SmallVec<[ProofNodeId; 4]>,
    },
    /// An absorbed domain/range or existential-LHS axiom applied to an
    /// established edge and, when required, its filler membership. These
    /// premises retain both source evidence and branch/equality dependencies.
    RoleAbsorption {
        source_axiom: AxiomId,
        premises: SmallVec<[ProofNodeId; 4]>,
    },
    /// `{a} ⊑ C` applied to the current representative of a. The nominal
    /// premise carries any equality needed to identify that representative.
    NominalAbsorption {
        source_axiom: AxiomId,
        premise: ProofNodeId,
    },
    /// Hyper-resolution from a [DL-clause](sroiq_syntax::DlClause) firing.
    HyperResolution {
        clause: ClauseId,
        premises: SmallVec<[ProofNodeId; 4]>,
    },
    /// Every alternative of a disjunctive obligation has failed. Retain the
    /// obligation's source and the earlier closed alternatives, whose facts
    /// were removed from the tableau but remain in the append-only proof DAG.
    BranchExhaustion {
        clause: ClauseId,
        premises: SmallVec<[ProofNodeId; 4]>,
        failures: Vec<ProofNodeId>,
    },
    /// A previously closed branch context was replayed after the same ground
    /// choices reappeared. The source clash remains in the append-only proof
    /// graph; `premises` independently re-establish every literal in the
    /// current tableau before the replay is accepted.
    NogoodReplay {
        source: ProofNodeId,
        premises: SmallVec<[ProofNodeId; 4]>,
    },
    /// Key equality derived from two class memberships and shared
    /// object/data values, retaining all branch-dependent witnesses.
    KeyEquality {
        source_axiom: AxiomId,
        premises: SmallVec<[ProofNodeId; 4]>,
    },
    /// A joint concrete-domain derivation. A model choice is a witness only;
    /// it must not be exposed as an entailed concrete value.
    JointDataConstraints {
        source_axioms: Vec<AxiomId>,
        premises: SmallVec<[ProofNodeId; 4]>,
        model_choice: bool,
    },
    /// A sampled concrete witness was ruled out by a closed tableau branch.
    /// The retained failure proofs make the symbolic exclusion independently
    /// auditable after the chosen data-property atom has been backjumped.
    DataWitnessRejection {
        candidate: ProofNodeId,
        failures: Vec<ProofNodeId>,
    },
    /// Exact refutation of the finite equality clauses induced by nominals.
    NominalConstraintRefutation { source_axioms: Vec<AxiomId> },
    /// Exact bounded-DPLL refutation of named-class constraints for one object.
    UnaryClassConstraintRefutation { source_axioms: Vec<AxiomId> },
    /// A source-verified unconditional empty-class lemma closes a membership.
    /// Its source IDs are original IDs, while the membership uses normal
    /// executable proof provenance and can depend on a selected branch.
    PopulationEmpty {
        certificate: std::sync::Arc<crate::population::certificate::VerifiedEmpty>,
        membership: ProofNodeId,
    },
    /// A checked source lower bound contradicts a live universal exclusion.
    /// Both local premises retain their branch and merge dependencies.
    SuccessorCoverClash {
        certificate: std::sync::Arc<crate::population::cover::Verified>,
        membership: ProofNodeId,
        exclusion: ProofNodeId,
    },
    /// Exact source-verified finite fibre/divisibility contradiction.
    PopulationDivisibility {
        certificate: std::sync::Arc<crate::population::fibres::certificate::Verified>,
    },
    /// Fresh denial contradicted by an independently checked original-source
    /// implication. The certificate is sealed; the denial is a real query axiom.
    CheckedImplicationClash {
        certificate: std::sync::Arc<crate::implication::ImplicationCertificate>,
        denial: AxiomId,
    },
    /// ∃-rule: introduced because the triggering concept implied an
    /// `∃R.A` and the ABox lacked a witness.
    ExistentialIntro {
        on_node: NodeId,
        triggering: ProofNodeId,
    },
    /// ≥-rule: introduced as part of an `≥n R.A` expansion.
    AtLeastIntro {
        on_node: NodeId,
        triggering: ProofNodeId,
        successor_index: u32,
    },
    /// ∀-rule: the concrete edge path entails the restriction's original
    /// role by the cited RBox axioms. Every consumed edge is retained, as
    /// well as role inclusions hidden by automaton minimization/quotienting.
    AutomatonStep {
        forall: ProofNodeId,
        edges: Vec<ProofNodeId>,
        source_axioms: Vec<AxiomId>,
    },
    /// Trivial equality `n ≈ n`. Sentinel `ProofNodeId::null` is
    /// emitted by the matcher for these.
    Reflexivity,
    /// Phase 13 int.3 binary slice — `B(n)` was derived because
    /// `A(n)` holds and an absorbed direct binary subsumption
    /// `A ⊑ B` (recorded in
    /// [`sroiq_normalize::AbsorptionResult::binary_supers`])
    /// applies. Replaces the Horn clause `A(x) → B(x)` that the
    /// clausifier no longer emits for absorbed axioms. Transitive
    /// chains `A ⊑ B ⊑ C` cite each step separately as the
    /// propagation recurses through `fire_matcher_for`.
    AbsorptionPropagation {
        /// The proof of `A(n)` that triggered the propagation.
        parent: ProofNodeId,
        /// The asserted concept (`A`).
        sub: ConceptName,
        /// The propagated super (`B`).
        sup: ConceptName,
        /// Source axiom that introduced the direct edge `A ⊑ B`.
        /// Cited by `collect_axioms` so explanations attribute
        /// absorbed-binary derivations to the user-supplied axiom
        /// rather than disappearing into the absorption pass.
        source_axiom: AxiomId,
    },
    /// Phase 13/7 — `⊥(n)` was derived because `A(n)` and `B(n)`
    /// both hold and an absorbed disjointness pair (`A ⊓ B ⊑ ⊥` /
    /// `DisjointClasses(…, A, …, B, …)`) covers them. Replaces the
    /// 2-body Horn clash clause `body=[A(x), B(x)] head=[]` that the
    /// clausifier no longer emits when the pair is absorbed.
    DisjointnessAbsorption {
        /// Proof of `A(n)` (the concept that just landed and triggered
        /// the disjointness check).
        a_proof: ProofNodeId,
        /// Proof of `B(n)` (the partner already in the index).
        b_proof: ProofNodeId,
        /// Source axiom that declared `A` and `B` disjoint. Cited by
        /// `collect_axioms` so explanations attribute the clash to the
        /// user-supplied disjointness axiom.
        source_axiom: AxiomId,
    },
    /// Phase 13/8 — `⊥(from, to)` was derived because both `R(from,
    /// to)` and `S(from, to)` hold for an absorbed disjoint role
    /// pair (`DisjointObjectProperties(…, R, …, S, …)`). Closes the
    /// gap left by the clausifier silently passing through
    /// `DisjointObjectProperties` axioms (the SROIQ tableau had no
    /// matcher clause for these — only the RL/QL fast paths did).
    DisjointRoleProperties {
        /// Proof of `R(from, to)` (the new edge that triggered the
        /// disjointness check).
        r_proof: ProofNodeId,
        /// Proof of `S(from, to)` (the partner edge already in the
        /// abox).
        s_proof: ProofNodeId,
        /// Source axiom that declared `R` and `S` disjoint.
        source_axiom: AxiomId,
    },
    /// Phase 13/9 — `⊥` was derived because
    /// `NegativeObjectPropertyAssertion(R, a, b)` holds and an edge
    /// `R(canonical(a), canonical(b))` was asserted. Replaces the
    /// matcher path that was missing (the clausifier silently passed
    /// negative role assertions through, so before this work the full
    /// SROIQ tableau answered Consistent on
    /// `NegativeObjectPropertyAssertion(R, a, b) +
    /// ObjectPropertyAssertion(R, a, b)`).
    NegativeRoleAssertionClash {
        /// Proof of `R(canonical(a), canonical(b))` (the asserted
        /// edge that triggered the clash).
        edge_proof: ProofNodeId,
        /// Source axiom that declared `¬R(a, b)`.
        source_axiom: AxiomId,
    },
    /// Phase 13/10 — `⊥` was derived because `R(n, n)` was asserted
    /// and `IrreflexiveObjectProperty(R)` holds. Closes another
    /// silently-passed-through axiom on the SROIQ tableau path.
    IrreflexivityViolation {
        /// Proof of the self-loop edge `R(n, n)`.
        edge_proof: ProofNodeId,
        /// Source axiom that declared `R` irreflexive.
        source_axiom: AxiomId,
    },
    /// Phase 13/10 — `⊥` was derived because both `R(a, b)` and
    /// `R(b, a)` hold (with `a ≠ b`) and `AsymmetricObjectProperty(R)`
    /// declares `R` asymmetric.
    AsymmetryViolation {
        /// Proof of the new edge that triggered the check.
        forward_proof: ProofNodeId,
        /// Proof of the inverted-direction edge already in the abox.
        backward_proof: ProofNodeId,
        /// Source axiom that declared `R` asymmetric.
        source_axiom: AxiomId,
    },
    /// NI-rule round (2026-06) — a fact re-homed onto a merge survivor.
    /// `original` proves the same fact at the absorbed node; the new
    /// node's deps additionally union the merge CAUSE's deps so CDBJ
    /// can blame the branch whose `Equal` choice produced the merge
    /// (without this, a migration-induced clash looked unconditional
    /// and the ≤/NI branch alternatives were never retried).
    MergeMigration {
        /// Proof of the fact at the absorbed node.
        original: ProofNodeId,
        /// Equality proof, when the merge was driven by an asserted atom.
        cause: Option<ProofNodeId>,
    },
}

/// Kinds of clash the calculus can detect.
#[derive(Clone, Eq, PartialEq, Debug)]
pub enum ClashKind {
    /// `±A(n)` and `∓A(n)` both hold.
    ConceptPolarity,
    /// `±{a}(n)` and `∓{a}(n)` both hold.
    NominalPolarity,
    /// `±∃R.Self(n)` and `∓∃R.Self(n)` both hold.
    SelfPolarity,
    /// `⊥(n)` was asserted.
    Bottom,
    /// Two distinct nominals were merged (NI-rule clash, Phase 4+).
    DistinctNominalsMerged,
    /// Phase 10 chunk 6 — literal value violates a datatype constraint
    /// (e.g. `∀P.D(n)` holds but `P(n, v)` is asserted and `v ∉ D`).
    Datatype {
        property: sroiq_syntax::DataPropertyName,
        violator: sroiq_syntax::datatype::Literal,
    },

    /// Phase 10 chunk 7B (verdict honesty) — datatype checker raised
    /// an error during evaluation (unsupported datatype, malformed
    /// lexical past the structural-validity check, etc.). Treated
    /// specially by the verdict computation: a saturation whose only
    /// clashes are `CheckerError` ones returns
    /// `Consistency::Unknown` rather than `Inconsistent`.
    CheckerError(std::borrow::Cow<'static, str>),

    /// `≤0 R.C(n)` triggered by an existing R-successor.
    AtMostZero,
    /// Any other domain-specific clash; carries a description.
    /// `Cow` so static-str callers stay allocation-free while
    /// dynamic-message callers avoid the `Box::leak` workaround.
    Other(std::borrow::Cow<'static, str>),
}

/// Proof DAG. Append-only **within a single probe** (backjumps drop references
/// but never delete nodes, so conflict-directed backjumping can always read a
/// node's dependency set). The classify path, however, reuses ONE reasoner
/// across ~263K subsumption probes; left unbounded, the DAG accumulates every
/// probe's proof nodes forever (the GALEN 13 GB blowup). [`Self::checkpoint`] +
/// [`Self::reclaim_to`] let a probe-boundary reset reclaim exactly that probe's
/// additions — the proof DAG is never read across a reset (explanation APIs run
/// their own probe and read before resetting).
#[derive(Clone, Default, Debug)]
pub struct ProofGraph {
    nodes: SlotMap<ProofNodeId, ProofNode>,
    /// Live nodes in insertion order, so [`Self::reclaim_to`] can drop a
    /// suffix. Only ever appended (by [`Self::add`]) or truncated from the end
    /// (by `reclaim_to`); never reordered — so index N is the N-th node added
    /// since the last reclaim baseline.
    added: Vec<ProofNodeId>,
    retained_support_records: usize,
    retained_dependency_records: usize,
    /// Large dependency sets are immutable COW arrays. Canonicalize equal
    /// values so repeated derivations share one allocation. Resource admission
    /// still charges every logical dependency occurrence: storage sharing must
    /// not silently enlarge the established search boundary.
    canonical_large_dependencies: FxMap<DependencySet, usize>,
}

impl ProofGraph {
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocate a fresh proof node, returning its stable id.
    pub fn add(&mut self, mut node: ProofNode) -> ProofNodeId {
        let dependency_records = node.deps.len();
        if node.deps.len() > 4 {
            if let Some(canonical) = self
                .canonical_large_dependencies
                .get_key_value(&node.deps)
                .map(|(canonical, _)| canonical.clone())
            {
                node.deps = canonical.clone();
                let count = self
                    .canonical_large_dependencies
                    .get_mut(&canonical)
                    .expect("canonical dependency key disappeared");
                *count = count.saturating_add(1);
            } else {
                self.canonical_large_dependencies
                    .insert(node.deps.clone(), 1);
            }
        }
        let (_, conclusion_records, justification_records) = node.retained_support_record_counts();
        self.retained_dependency_records = self
            .retained_dependency_records
            .saturating_add(dependency_records);
        self.retained_support_records = self
            .retained_support_records
            .saturating_add(dependency_records)
            .saturating_add(conclusion_records)
            .saturating_add(justification_records);
        let id = self.nodes.insert(node);
        self.added.push(id);
        id
    }

    /// A reclaim baseline: the count of nodes added so far. Pair with
    /// [`Self::reclaim_to`] at a probe boundary.
    pub fn checkpoint(&self) -> usize {
        self.added.len()
    }

    /// Remove every node added after `checkpoint`, reclaiming their SlotMap
    /// slots, and return the removed ids so the caller can drop correlated
    /// `ProofNodeId`-keyed state (e.g. `forall_target`). MUST be called only at
    /// a reset boundary, AFTER the trail has backjumped away the atoms that
    /// referenced these proofs — so no live atom dereferences a reclaimed id.
    /// SlotMap bumps the slot generation on remove, so a reused slot yields a
    /// fresh id (stale refs resolve to `None`, never to a wrong node).
    pub fn reclaim_to(&mut self, checkpoint: usize) -> Vec<ProofNodeId> {
        if checkpoint >= self.added.len() {
            return Vec::new();
        }
        let removed = self.added.split_off(checkpoint);
        for &id in &removed {
            if let Some(node) = self.nodes.remove(id) {
                let dependency_records = node.deps.len();
                if node.deps.len() > 4 {
                    let remove = match self.canonical_large_dependencies.get_mut(&node.deps) {
                        Some(count) if *count > 1 => {
                            *count -= 1;
                            false
                        }
                        Some(_) => true,
                        None => {
                            debug_assert!(false, "canonical dependency accounting missing");
                            false
                        }
                    };
                    if remove {
                        self.canonical_large_dependencies.swap_remove(&node.deps);
                    }
                }
                let (_, conclusion_records, justification_records) =
                    node.retained_support_record_counts();
                self.retained_dependency_records = self
                    .retained_dependency_records
                    .checked_sub(dependency_records)
                    .expect("proof dependency accounting underflow");
                self.retained_support_records = self
                    .retained_support_records
                    .checked_sub(
                        dependency_records
                            .saturating_add(conclusion_records)
                            .saturating_add(justification_records),
                    )
                    .expect("proof support accounting underflow");
            }
        }
        removed
    }

    pub fn get(&self, id: ProofNodeId) -> Option<&ProofNode> {
        self.nodes.get(id)
    }

    /// Dependency set of `id`. Returns the empty set for the null
    /// sentinel (used by trivial reflexivity proofs in the matcher).
    pub fn deps_of(&self, id: ProofNodeId) -> DependencySet {
        match self.nodes.get(id) {
            Some(node) => node.deps.clone(),
            None => DependencySet::empty(),
        }
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Nested support records retained by all live proof nodes.
    #[must_use]
    pub fn retained_support_record_count(&self) -> usize {
        self.retained_support_records
    }

    /// Aggregate dependency, conclusion-witness, and justification support
    /// counts for diagnostics on a resource-halted probe.
    #[must_use]
    pub fn retained_support_record_counts(&self) -> (usize, usize, usize) {
        self.nodes.values().fold(
            (self.retained_dependency_records, 0_usize, 0_usize),
            |(deps, conclusions, justifications), node| {
                let (_, node_conclusions, node_justifications) =
                    node.retained_support_record_counts();
                (
                    deps,
                    conclusions.saturating_add(node_conclusions),
                    justifications.saturating_add(node_justifications),
                )
            },
        )
    }

    /// Number and aggregate logical width of distinct dependency sets. This is
    /// diagnostic evidence for deciding whether repeated support vectors can
    /// be canonicalized; it does not relax resource admission by itself.
    #[must_use]
    pub fn unique_dependency_set_counts(&self) -> (usize, usize) {
        let mut unique = FxSet::default();
        let mut records = 0_usize;
        for node in self.nodes.values() {
            if unique.insert(&node.deps) {
                records = records.saturating_add(node.deps.len());
            }
        }
        (unique.len(), records)
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (ProofNodeId, &ProofNode)> {
        self.nodes.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use slotmap::SlotMap;
    use sroiq_syntax::{AxiomId, ConceptName, NodeId};

    fn cn(id: u32) -> ConceptName {
        ConceptName::from_raw(id)
    }

    fn nodes() -> SlotMap<NodeId, ()> {
        SlotMap::with_key()
    }

    #[test]
    fn empty_graph_is_empty() {
        let g = ProofGraph::new();
        assert!(g.is_empty());
        assert_eq!(g.len(), 0);
    }

    #[test]
    fn add_returns_unique_ids() {
        let mut g = ProofGraph::new();
        let mut n = nodes();
        let alice = n.insert(());
        let p1 = g.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                n: alice,
                c: cn(0),
                polarity: Polarity::Pos,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
            deps: DependencySet::empty(),
            depth: 0,
        });
        let p2 = g.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                n: alice,
                c: cn(1),
                polarity: Polarity::Pos,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(1),
            },
            deps: DependencySet::empty(),
            depth: 0,
        });
        assert_ne!(p1, p2);
        assert_eq!(g.len(), 2);
    }

    #[test]
    fn get_returns_node_or_none() {
        let mut g = ProofGraph::new();
        let mut n = nodes();
        let alice = n.insert(());
        let id = g.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                n: alice,
                c: cn(0),
                polarity: Polarity::Pos,
            },
            justification: Justification::Asserted {
                axiom: AxiomId::from_raw(0),
            },
            deps: DependencySet::singleton(7),
            depth: 3,
        });
        let node = g.get(id).unwrap();
        assert_eq!(node.depth, 3);
        assert_eq!(node.deps.iter().collect::<Vec<_>>(), vec![7]);

        // Null sentinel returns None.
        let null_id = ProofNodeId::default();
        assert!(g.get(null_id).is_none());
    }

    #[test]
    fn deps_of_null_returns_empty() {
        let g = ProofGraph::new();
        assert!(g.deps_of(ProofNodeId::default()).is_empty());
    }

    #[test]
    fn iter_yields_all_nodes() {
        let mut g = ProofGraph::new();
        let mut n = nodes();
        let alice = n.insert(());
        for i in 0..3 {
            g.add(ProofNode {
                conclusion: ProofConclusion::Concept {
                    n: alice,
                    c: cn(i),
                    polarity: Polarity::Pos,
                },
                justification: Justification::Asserted {
                    axiom: AxiomId::from_raw(i),
                },
                deps: DependencySet::empty(),
                depth: 0,
            });
        }
        assert_eq!(g.iter().count(), 3);
    }

    #[test]
    fn retained_support_accounting_tracks_nested_records_and_reclaim() {
        let mut graph = ProofGraph::new();
        let checkpoint = graph.checkpoint();
        let proof = ProofNodeId::default();
        graph.add(ProofNode {
            conclusion: ProofConclusion::Clash {
                kind: ClashKind::Other("support accounting fixture".into()),
                witnesses: SmallVec::from_vec(vec![proof; 2]),
            },
            justification: Justification::BranchExhaustion {
                clause: ClauseId::from_raw(0),
                premises: SmallVec::from_vec(vec![proof; 5]),
                failures: vec![proof; 7],
            },
            deps: DependencySet::from_branches([1, 2, 3]),
            depth: 0,
        });

        assert_eq!(graph.retained_support_record_count(), 17);
        assert_eq!(graph.reclaim_to(checkpoint).len(), 1);
        assert_eq!(graph.retained_support_record_count(), 0);
    }

    #[test]
    fn equal_large_dependency_sets_are_canonicalized_but_logically_charged() {
        let mut graph = ProofGraph::new();
        let mut node_ids = nodes();
        let owner = node_ids.insert(());
        let first_checkpoint = graph.checkpoint();
        let dependencies = DependencySet::from_branches([1, 2, 3, 4, 5, 6]);
        graph.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                n: owner,
                c: cn(0),
                polarity: Polarity::Pos,
            },
            justification: Justification::Reflexivity,
            deps: dependencies.clone(),
            depth: 0,
        });
        let second_checkpoint = graph.checkpoint();
        graph.add(ProofNode {
            conclusion: ProofConclusion::Concept {
                n: owner,
                c: cn(1),
                polarity: Polarity::Pos,
            },
            justification: Justification::Reflexivity,
            deps: dependencies,
            depth: 0,
        });

        assert_eq!(graph.retained_support_record_count(), 12);
        assert_eq!(graph.retained_support_record_counts().0, 12);
        assert_eq!(graph.unique_dependency_set_counts(), (1, 6));
        assert_eq!(graph.reclaim_to(second_checkpoint).len(), 1);
        assert_eq!(graph.retained_support_record_count(), 6);
        assert_eq!(graph.reclaim_to(first_checkpoint).len(), 1);
        assert_eq!(graph.retained_support_record_count(), 0);
    }
}
