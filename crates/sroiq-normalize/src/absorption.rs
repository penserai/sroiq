//! Phase 13 — Advanced absorption (Hudek/Horrocks).
//!
//! [PLAN.md §13](../../../docs/design/sroiq-reasoner/PLAN.md): real
//! Hudek/Horrocks absorption. The v1 codebase has the simplest "move
//! negative head atoms to body" form ([`crate::clausify`]); v2 adds
//! the four standard absorption types so the clausified output stays
//! tight on real ontologies.
//!
//! This module hosts the recognition-and-categorisation pass.
//! [`AbsorptionPass::extract`] walks the ontology once, sorts each
//! absorbable axiom into a per-shape bucket, and returns an
//! [`AbsorptionResult`] that downstream consumers (clausifier,
//! tableau init) can use to skip clause emission and short-circuit
//! firing for the absorbed shapes.
//!
//! # Chunked rollout
//!
//! - **Chunk 1 (this commit)**: binary absorption — `A ⊑ X` where the
//!   left-hand side is a named class. Mirrors the existing
//!   `sroiq_tableau::told::ToldFacts` extraction but lives upstream
//!   in `sroiq-normalize` so the clausifier can consume it directly.
//! - **Chunk 2**: domain absorption — `∃R.⊤ ⊑ Domain` per role.
//! - **Chunk 3**: range absorption — `∃R⁻.⊤ ⊑ Range` per role.
//! - **Chunk 4**: nominal absorption — `{a} ⊑ X` seeds `X` on
//!   `node(a)` at init time.
//! - **Chunk 5**: priority-driven dispatch (nominal > role > range >
//!   binary > generic) plus a clausify-size benchmark vs the
//!   unabsorbed baseline.
//!
//! Each subsequent chunk extends [`AbsorptionResult`] with one more
//! field; the public API stays additive.

use std::collections::BTreeSet;

use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, DataPropertyName, FxMap, FxSet, IndividualName, Ontology,
    Role, RoleName, datatype::DataRange,
};

/// One HasKey axiom indexed by class — `(roles, data_props, axiom_id)`.
pub type ClassKeyAxiom = (Vec<Role>, Vec<DataPropertyName>, AxiomId);

/// HasKey axioms keyed by class.
pub type ClassKeyAxioms = Vec<ClassKeyAxiom>;

/// One HasKey axiom indexed by property — `(class, roles, data_props, axiom_id)`.
/// Stored under each role/data-property the axiom mentions so the reactive
/// hook can re-check all key conditions when a single edge fires.
pub type PropertyKeyAxiom = (ConceptName, Vec<Role>, Vec<DataPropertyName>, AxiomId);

/// HasKey axioms keyed by property.
pub type PropertyKeyAxioms = Vec<PropertyKeyAxiom>;

/// Source axiom, reserved name and IRI, and the equivalent key class expression.
pub type KeyClassDefinition = (AxiomId, ConceptName, String, Concept);

/// Right leg `(R2, [(S, AxiomId)])` of an absorbed length-2 chain `R1 ∘ R2 ⊑ S`.
pub type ChainRightLeg = (RoleName, Vec<(RoleName, AxiomId)>);

/// Categorised collection of axioms that have been recognised as
/// absorbable.
///
/// The chunk-1 cut populates only `binary_supers` (and the
/// `absorbed_axiom_ids` set tracking which axioms got absorbed).
/// Later chunks will fill in the empty fields without breaking the
/// public API.
#[derive(Clone, Debug, Default)]
pub struct AbsorptionResult {
    /// Fresh named equivalents for arbitrary key class expressions. Their
    /// definitions cite the original HasKey axiom and are reserved by the
    /// clausifier before any other normalization symbol is allocated.
    pub key_class_definitions: Vec<KeyClassDefinition>,
    /// `binary_supers[A]` is the set of named concepts `B` such that
    /// the ontology contains `A ⊑ B` (directly or via `A ⊑ X⊓…⊓B`).
    /// Equivalent to [`sroiq_tableau::told::ToldFacts::direct_supers`]
    /// but produced upstream in the normalize crate so clausification
    /// can consult it before emitting clauses. Closed transitively in
    /// [`Self::binary_closure`].
    pub binary_supers: FxMap<ConceptName, FxSet<ConceptName>>,

    /// Per-edge axiom attribution: `binary_supers_via[(A, B)]` is the
    /// [`AxiomId`] that justified the direct binary edge `A ⊑ B`.
    /// Populated alongside `binary_supers`. Phase 13 int.3-binary uses
    /// this so the proof DAG can cite the source axiom when an
    /// absorbed binary subsumption produces a derivation.
    ///
    /// For axioms that contribute multiple edges (e.g.
    /// `A ⊑ B ⊓ C ⊓ D` produces three direct edges), every edge is
    /// attributed to the same source axiom.
    pub binary_supers_via: FxMap<(ConceptName, ConceptName), AxiomId>,

    /// Transitive closure of [`Self::binary_supers`].
    pub binary_closure: FxMap<ConceptName, BTreeSet<ConceptName>>,

    /// Concepts directly told unsatisfiable: `A ⊑ ⊥` (or via `A ⊑ ⊥ ⊓
    /// X ⊓ …`). Joins `binary_supers` because nothing else can
    /// directly contradict a named concept.
    pub binary_unsat: BTreeSet<ConceptName>,

    /// Set of [`AxiomId`]s that have been absorbed and therefore
    /// don't need to flow through the generic clausifier path. Chunk 1
    /// populates this for every axiom the binary pass picked up; the
    /// clausifier consumes it via [`AbsorptionResult::absorbs`] to
    /// skip clause emission.
    pub absorbed_axiom_ids: BTreeSet<AxiomId>,

    /// `domain_of_role[R]` carries every concept `C` such that
    /// `ObjectPropertyDomain(R, C)` was absorbed (Phase 13/2). The
    /// tableau will inject `C` onto the source of any new `R`-edge.
    pub domain_of_role: FxMap<RoleName, Vec<Concept>>,

    /// Source of each absorbed atomic-role domain fact. Inverse-role
    /// ranges are routed here as equivalent domains. The first source
    /// wins when several axioms produce the same fact.
    pub domain_via: FxMap<(RoleName, Concept), AxiomId>,

    /// `range_of_role[R]` carries every concept `C` such that
    /// `ObjectPropertyRange(R, C)` was absorbed (Phase 13/3). The
    /// tableau will inject `C` onto the target of any new `R`-edge.
    pub range_of_role: FxMap<RoleName, Vec<Concept>>,

    /// Source of each absorbed atomic-role range fact, including
    /// inverse-role domains. Like [`Self::domain_via`], this retains
    /// the first source without changing the existing concept lists.
    pub range_via: FxMap<(RoleName, Concept), AxiomId>,

    /// `nominal_supers[a]` is the set of named concepts asserted via
    /// `{a} ⊑ C` (Phase 13/4). The tableau seeds `node(a)` with each
    /// at init time, skipping the per-axiom clause and matcher firing.
    pub nominal_supers: FxMap<IndividualName, BTreeSet<ConceptName>>,

    /// First source axiom for every named conjunct seeded by `{a} ⊑ C`.
    pub nominal_via: FxMap<(IndividualName, ConceptName), AxiomId>,

    /// Phase 13 chunk 6 — role absorption. `role_absorption[R]` is the
    /// list of `(trigger, target)` pairs from absorbed axioms of shape
    /// `∃R.trigger ⊑ target` (atomic R, atomic LHS-inner concept, named
    /// RHS-conjunct target). Rule: when `R(x, y)` holds AND `trigger(y)`
    /// holds, derive `target(x)`. The tableau fires this on edge add
    /// (checks the target node's labels) and on concept add (looks up
    /// inverse edges via `concept_role_triggers`).
    pub role_absorption: FxMap<RoleName, Vec<(ConceptName, ConceptName)>>,

    /// Source of `∃role.trigger ⊑ target`, with the role direction
    /// preserved. Every named RHS conjunct cites its original axiom.
    pub role_absorption_via: FxMap<(Role, ConceptName, ConceptName), AxiomId>,

    /// Reverse index of `role_absorption` keyed on the LHS-inner
    /// concept. `concept_role_triggers[trigger]` holds every
    /// `(R, target)` such that `∃R.trigger ⊑ target` was absorbed.
    /// Used by the concept-add reactive hook to fire role absorption
    /// when the trigger concept is asserted on a node (with the
    /// tableau then walking inverse edges to find the source node
    /// to receive `target`).
    pub concept_role_triggers: FxMap<ConceptName, Vec<(RoleName, ConceptName)>>,

    /// Phase 13 chunk 6 (follow-up) — inverse-role absorption.
    /// `role_absorption_inverse[R]` covers axioms of shape
    /// `∃R⁻.trigger ⊑ target` (atomic R, named LHS-inner trigger,
    /// named-conjunct RHS target). Rule: when `R(y, x)` holds AND
    /// `trigger(y)` holds, derive `target(x)`. Note the directional
    /// flip relative to `role_absorption`: the trigger lives on the
    /// edge **source**, the target lands on the **target** node.
    pub role_absorption_inverse: FxMap<RoleName, Vec<(ConceptName, ConceptName)>>,

    /// Reverse index of `role_absorption_inverse`.
    /// `concept_role_triggers_inverse[trigger]` holds every
    /// `(R, target)` such that `∃R⁻.trigger ⊑ target` was absorbed.
    /// Concept-add hook walks **outgoing** edges (R(trigger_node, x))
    /// to find each x receiving target.
    pub concept_role_triggers_inverse: FxMap<ConceptName, Vec<(RoleName, ConceptName)>>,

    /// Phase 13/7 — disjoint-concept pairs. Stores every pair
    /// `(a, b)` (with `a < b` by raw id, canonical order) such that
    /// the ontology contains either `DisjointClasses(…, A, …, B, …)`
    /// or `SubClassOf(A ⊓ B, ⊥)` over named concepts. The reactive
    /// hook fires `⊥(n)` when a positive-polarity assertion `B(n)`
    /// lands on a node that already holds `A(n)`. Replaces the
    /// 2-body Horn clash clause `body=[A(x), B(x)] head=[]` that the
    /// clausifier no longer emits when the pair is absorbed.
    pub disjoint_concept_pairs: BTreeSet<(ConceptName, ConceptName)>,

    /// Reverse index of `disjoint_concept_pairs` keyed on either side
    /// of the pair, for the per-concept reactive hook lookup.
    /// `disjoint_concept_partners[A]` holds every `B` such that
    /// `(A, B)` (or its canonical-ordered form `(B, A)`) appears in
    /// `disjoint_concept_pairs`.
    pub disjoint_concept_partners: FxMap<ConceptName, FxSet<ConceptName>>,

    /// Per-pair source-axiom attribution: which input axiom declared
    /// `A ⊓ B ⊑ ⊥`. Keyed on the canonical-ordered pair `(min, max)`.
    /// If multiple axioms declare the same pair (e.g. a redundant
    /// DisjointClasses + explicit SubClassOf), the first wins —
    /// every edge is attributed to a real source axiom in the
    /// ontology.
    pub disjoint_concept_pair_via: FxMap<(ConceptName, ConceptName), AxiomId>,

    /// Phase 13/8 — disjoint object-property pairs. Stores every
    /// pair `(R, S)` (canonical order by raw id, `R < S`) such that
    /// the ontology contains `DisjointObjectProperties(…, R, …, S, …)`
    /// over atomic roles. The reactive hook fires `⊥` when a new
    /// edge `S(from, to)` lands and an existing edge `R(from, to)`
    /// is in the abox (for any disjoint partner R of S). Closes a
    /// soundness-incompleteness gap on the SROIQ tableau path —
    /// the RL and QL fast paths already enforce `prp-pdw`, but the
    /// matcher had no equivalent until now.
    ///
    /// Restricted to atomic roles in line with RL's
    /// `classify_supported` predicate. Inverse-role disjointness
    /// (e.g., `Disjoint(R, S⁻)`) falls through to the generic clause
    /// path; rare in practice.
    pub disjoint_role_pairs: BTreeSet<(RoleName, RoleName)>,

    /// Reverse index of `disjoint_role_pairs` for the per-edge
    /// reactive hook lookup. `disjoint_role_partners[R]` holds every
    /// `S` such that `(R, S)` (or its canonical-ordered form
    /// `(S, R)`) appears in `disjoint_role_pairs`.
    pub disjoint_role_partners: FxMap<RoleName, FxSet<RoleName>>,

    /// Per-pair source-axiom attribution. First declaration wins.
    pub disjoint_role_pair_via: FxMap<(RoleName, RoleName), AxiomId>,

    /// Phase 13/9 — `NegativeObjectPropertyAssertion(R, a, b)` over
    /// atomic roles. Records the triple `(R, a, b)` plus its source
    /// axiom; the tableau hook on edge add fires `⊥` when an asserted
    /// edge `R(canonical(a), canonical(b))` matches. Closes a real
    /// soundness-incompleteness gap on the SROIQ tableau path — the
    /// clausifier silently passes these axioms through (deferred-to-
    /// Phase-2 arm), so before this work `NegativeObjectPropertyAssertion(R,
    /// a, b) + ObjectPropertyAssertion(R, a, b)` answered Consistent
    /// on full SROIQ even though RL/QL fast paths flagged it.
    ///
    /// Restricted to atomic roles (matches RL/QL coverage). Inverse-
    /// role negative assertions fall through to the generic clause
    /// path; rare in practice.
    pub negative_object_assertions: BTreeSet<(RoleName, IndividualName, IndividualName)>,

    /// Per-triple source-axiom attribution. First declaration wins.
    pub negative_object_assertion_via: FxMap<(RoleName, IndividualName, IndividualName), AxiomId>,

    /// Per-role bucket for the reactive edge-add hook.
    /// `negative_object_by_role[R]` lists every `(a, b, axiom)` such
    /// that `¬R(a, b)` was declared. The hook walks this on each new
    /// `R(from, to)` edge and clashes when the endpoints match.
    pub negative_object_by_role: FxMap<RoleName, Vec<(IndividualName, IndividualName, AxiomId)>>,

    /// Phase 13/10 — `IrreflexiveObjectProperty(R)` over atomic R.
    /// Map from role name to the source axiom (first declaration
    /// wins). Tableau hook fires `⊥` on edge add when `from == to`
    /// for an irreflexive role.
    ///
    /// Closes the gap left by the clausifier silently passing these
    /// through; RL covers them via its rule subset. SROIQ requires
    /// these roles to be simple (validated upstream by
    /// `validate_simple_roles`), so this hook only sees atomic
    /// declarations.
    pub irreflexive_roles: FxMap<RoleName, AxiomId>,

    /// Phase 13/10 — `AsymmetricObjectProperty(R)` over atomic R.
    /// Tableau hook fires `⊥` on edge add when the inverted-direction
    /// edge `R(to, from)` is already in the GroundIndex and the
    /// endpoints are distinct (asymmetric allows self-loops; only
    /// irreflexive forbids those).
    pub asymmetric_roles: FxMap<RoleName, AxiomId>,

    /// Phase 13/11 — `FunctionalObjectProperty(R)` over atomic R.
    /// Equivalent to `≤1 R.⊤` — the tableau hook merges sibling
    /// R-successors of the same source node when an edge add lands
    /// a second one.
    pub functional_roles: FxMap<RoleName, AxiomId>,

    /// Phase 13/11 — `InverseFunctionalObjectProperty(R)` over atomic
    /// R. Equivalent to `≤1 R⁻.⊤` — merges sibling R-predecessors of
    /// the same target node.
    pub inverse_functional_roles: FxMap<RoleName, AxiomId>,

    /// Phase 13/14 — cross-direction disjoint role pairs.
    /// `cross_disjoint_role_pairs[R]` lists every `(S, AxiomId)`
    /// such that `DisjointObjectProperties(R, S⁻)` (or any equivalent
    /// rewrite) was declared. Forbidden shape: `R(a, b) ∧ S(b, a)`
    /// — the two edges go in opposite directions between the same
    /// node pair. Distinct from chunk 8's `disjoint_role_partners`,
    /// which forbids same-direction co-occurrence.
    ///
    /// Stored bidirectionally: when `(R, S)` appears here, so does
    /// `(S, R)` — the forbidden shape is symmetric in role
    /// identity.
    pub cross_disjoint_role_pairs: FxMap<RoleName, Vec<(RoleName, AxiomId)>>,

    /// Phase 13/12 — `ReflexiveObjectProperty(R)` over atomic R.
    /// Unlike the clash-detecting characteristics of chunks 8-11,
    /// reflexivity is a DERIVATION rule: every node must carry
    /// `R(n, n)`. The tableau seeds self-loops on initial nodes and
    /// hooks fresh-node creation events (from ∃-rule / ≥-rule) to
    /// extend the rule to dynamically introduced individuals.
    pub reflexive_roles: FxMap<RoleName, AxiomId>,

    /// Phase 13/16 — `SymmetricObjectProperty(R)` over atomic R.
    /// The RBox already encodes `R ≡ R⁻` in the equivalence table,
    /// but the abox stores edges by raw Role with no equivalence
    /// canonicalisation. The tableau hook materialises the
    /// symmetric counterpart on every edge add (`R(a,b)` ⟹
    /// `R(b,a)`), so downstream exact-lookup hooks (asymmetric,
    /// disjoint-role, negative-role-assertion, etc.) see both
    /// directions.
    pub symmetric_roles: FxMap<RoleName, AxiomId>,

    /// Phase 13/17 — `InverseObjectProperties(R, S)` over atomic R, S.
    /// Encodes `R(a, b) ⟺ S(b, a)`. RBox already encodes the
    /// equivalence but the abox doesn't materialise. Stored
    /// bidirectionally: `inverse_role_pairs[R]` includes `(S, aid)`
    /// and `inverse_role_pairs[S]` includes `(R, aid)` so the hook
    /// fires symmetrically.
    pub inverse_role_pairs: FxMap<RoleName, Vec<(RoleName, AxiomId)>>,

    /// Phase 13/18 — direct role inclusions. `direct_role_supers[R]`
    /// lists `(S, AxiomId)` such that `SubObjectPropertyOf(R, S)`
    /// (or one direction of `EquivalentObjectProperties(...)`)
    /// declares `R ⊑ S`. RBox's `SuperRoleClosure` carries the
    /// transitive closure for matcher use, but the abox doesn't
    /// materialise super-role edges automatically. The tableau hook
    /// asserts `S(a, b)` whenever `R(a, b)` lands; the trail-walker
    /// re-fire then cascades through transitive chains.
    pub direct_role_supers: FxMap<RoleName, Vec<(RoleName, AxiomId)>>,

    // -------------------------------------- Phase 10 chunk 7 — data props
    /// `DataPropertyDomain(P, C)` — concepts to inject on the source of
    /// any new `P(n, v)` data fact.
    pub domain_of_data_property: FxMap<DataPropertyName, Vec<Concept>>,

    /// `DataPropertyRange(P, D)` — data ranges every value of `P` must
    /// satisfy. Reactive clash on insert if violated.
    pub range_of_data_property: FxMap<DataPropertyName, Vec<DataRange>>,

    /// `FunctionalDataProperty(P)` — clash if `P(n, v₁)` and `P(n, v₂)`
    /// hold for distinct values.
    pub functional_data_properties: FxSet<DataPropertyName>,

    /// `SubDataPropertyOf(P, Q)` — direct super-properties of `P`.
    /// `EquivalentDataProperties(P, Q)` is recorded as both directions.
    pub data_property_supers: FxMap<DataPropertyName, FxSet<DataPropertyName>>,
    /// Direct inclusions with the source axiom needed to explain propagation.
    pub direct_data_property_supers: FxMap<DataPropertyName, Vec<(DataPropertyName, AxiomId)>>,

    /// `DisjointDataProperties(P, Q, ...)` — pairwise disjoint pairs.
    /// Clash if both `P(n, v)` and `Q(n, v)` hold for the same `(n, v)`.
    pub disjoint_data_property_pairs: BTreeSet<(DataPropertyName, DataPropertyName)>,

    /// Phase 10 chunk 8 — `DatatypeDefinition(D, R)` table keyed by the
    /// custom datatype IRI. Consumed by callers that want to inline
    /// user-defined datatypes into freshly-encountered DataRanges
    /// (e.g. concept-embedded ones that don't pass through the
    /// absorption pre-pass). `range_of_data_property` is already
    /// resolved internally; this exposes the raw table.
    pub datatype_definitions: sroiq_syntax::FxMap<String, DataRange>,

    /// Phase 13/19 — length-2 property-chain inclusions.
    /// `(R1, R2)` keys to a list of super-roles `S` (and the source axiom)
    /// such that `R1 ∘ R2 ⊑ S`. The tableau hook materialises
    /// `S(a, c)` whenever both `R1(a, b)` and `R2(b, c)` are present.
    /// Atomic roles only; chains of length ≥3 stay in the DFA.
    pub chain_role_supers: FxMap<(RoleName, RoleName), Vec<(RoleName, AxiomId)>>,

    /// Roles that occur in either leg of an absorbed length-2 chain.
    /// Reactive edge hooks use this compact membership index to avoid
    /// scanning or polling cancellation for ontologies where the newly
    /// asserted role cannot participate in any materialised chain.
    pub chain_roles: FxSet<RoleName>,

    /// Pre-indexed left-leg lookup for [`chain_role_supers`](Self::chain_role_supers):
    /// maps `R1` to all `(R2, [(S, AxiomId)])` chains starting with `R1`,
    /// preserving insertion order.
    pub chain_role_supers_by_left: FxMap<RoleName, Vec<ChainRightLeg>>,

    /// Roles that occur as the right leg `R2` of an absorbed length-2 chain.
    pub chain_right_roles: FxSet<RoleName>,

    // -------------------------------------- Phase 9 — HasKey
    /// Pre-computed named-individual merges derived from `HasKey(C, OPE*, DPE*)`
    /// axioms together with the explicit ABox triples. Each pair `(a, b)`
    /// (with `a < b` canonical ordering) means: every `OPE_i` and `DPE_j`
    /// in the key has a witness shared by both individuals, both are
    /// asserted instances of `C`, and the OWL 2 direct semantics demands
    /// `a = b`. Seeded at tableau init via the SameIndividual machinery
    /// (chunk 15) — sound but incomplete: only fires on **explicit**
    /// assertions, not on inferred class membership / property edges.
    pub has_key_named_merges: BTreeSet<(IndividualName, IndividualName)>,

    /// Per-class index of `HasKey` axioms with named-class shapes:
    /// `class_name → Vec<(roles, data_props, axiom_id)>`. Used by the
    /// reactive HasKey hook in the tableau to fire on inferred class
    /// membership: when a node `n` newly becomes an instance of a key
    /// class, scan other named instances and re-evaluate the key
    /// condition.
    pub has_key_by_class: FxMap<ConceptName, ClassKeyAxioms>,

    /// Per-role index of `HasKey` axioms: every atomic role that
    /// appears (directly or via `Role::Inverse`) in any HasKey OPE
    /// list maps to the HasKey axioms it participates in. Used by
    /// the role-add reactive hook to fire HasKey when a key
    /// property's edge lands.
    pub has_key_by_role: FxMap<RoleName, PropertyKeyAxioms>,

    /// Per-data-property index of `HasKey` axioms: every data
    /// property that appears in any HasKey DPE list maps to the
    /// HasKey axioms it participates in. Used by the data-add
    /// reactive hook.
    pub has_key_by_data_property: FxMap<DataPropertyName, PropertyKeyAxioms>,
}

impl AbsorptionResult {
    /// HasKey axioms with the given class as their named LHS.
    /// Returns `(roles, data_props, axiom_id)` triples; empty when
    /// no HasKey targets `class`.
    #[must_use]
    pub fn has_key_axioms_for_class(
        &self,
        class: ConceptName,
    ) -> &[(Vec<Role>, Vec<DataPropertyName>, AxiomId)] {
        self.has_key_by_class
            .get(&class)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// HasKey axioms whose OPE list contains `role` (atomic or
    /// inverse). Returns `(class, roles, dprops, axiom_id)` tuples.
    #[must_use]
    pub fn has_key_axioms_for_role(
        &self,
        role: RoleName,
    ) -> &[(ConceptName, Vec<Role>, Vec<DataPropertyName>, AxiomId)] {
        self.has_key_by_role
            .get(&role)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// HasKey axioms whose DPE list contains `p`.
    #[must_use]
    pub fn has_key_axioms_for_data_property(
        &self,
        p: DataPropertyName,
    ) -> &[(ConceptName, Vec<Role>, Vec<DataPropertyName>, AxiomId)] {
        self.has_key_by_data_property
            .get(&p)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Phase 13/19 — length-2 chain super-roles.
    /// Returns the slice of `(super_role, axiom_id)` pairs for
    /// `(R1, R2)`. Empty if no `R1 ∘ R2 ⊑ S` axiom was absorbed.
    #[must_use]
    pub fn chain_role_supers_of(&self, r1: RoleName, r2: RoleName) -> &[(RoleName, AxiomId)] {
        self.chain_role_supers
            .get(&(r1, r2))
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }
}

impl AbsorptionResult {
    /// True iff `A ⊑ B` was identified as a direct binary edge during
    /// the binary-absorption pass. Used by the clausifier to skip
    /// Horn clauses for absorbed edges that are already handled by
    /// the tableau hook.
    #[must_use]
    pub fn is_binary_edge(&self, sub: ConceptName, sup: ConceptName) -> bool {
        self.binary_supers
            .get(&sub)
            .map(|set| set.contains(&sup))
            .unwrap_or(false)
    }

    /// True iff this axiom was absorbed and the clausifier may skip
    /// emitting clauses for it.
    #[must_use]
    pub fn absorbs(&self, axiom_id: AxiomId) -> bool {
        self.absorbed_axiom_ids.contains(&axiom_id)
    }

    /// True iff `sub ⊑ sup` is decidable from the absorbed binary
    /// table alone (reflexive + transitively closed). Mirrors
    /// [`sroiq_tableau::told::ToldFacts::is_told_subsumed`].
    #[must_use]
    pub fn binary_subsumed(&self, sub: ConceptName, sup: ConceptName) -> bool {
        if sub == sup {
            return true;
        }
        self.binary_closure
            .get(&sub)
            .map(|set| set.contains(&sup))
            .unwrap_or(false)
    }

    /// True iff `c` is directly absorbed as `c ⊑ ⊥`.
    #[must_use]
    pub fn binary_unsatisfiable(&self, c: ConceptName) -> bool {
        self.binary_unsat.contains(&c)
    }

    /// Concepts to inject on the source of any new `R`-edge under
    /// domain absorption (Phase 13/2). Empty iff `R` has no absorbed
    /// domain axioms.
    #[must_use]
    pub fn domain_of(&self, role: RoleName) -> &[Concept] {
        self.domain_of_role
            .get(&role)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Original source of an absorbed domain fact for an atomic role.
    #[must_use]
    pub fn domain_source(&self, role: RoleName, concept: &Concept) -> Option<AxiomId> {
        self.domain_via.get(&(role, concept.clone())).copied()
    }

    /// Direct binary supers of `c` (one-step subsumption — no
    /// transitive closure). Empty iff `c` has no absorbed binary
    /// edges. Phase 13 int.3-binary uses this to propagate one step
    /// at a time so each derivation cites the right source axiom.
    pub fn direct_binary_supers(&self, c: ConceptName) -> impl Iterator<Item = ConceptName> + '_ {
        self.binary_supers
            .get(&c)
            .into_iter()
            .flat_map(|set| set.iter().copied())
    }

    /// Source [`AxiomId`] that introduced the direct edge `sub ⊑ sup`
    /// during absorption recognition. Returns `None` if the edge
    /// isn't in the absorbed table.
    #[must_use]
    pub fn binary_edge_axiom(&self, sub: ConceptName, sup: ConceptName) -> Option<AxiomId> {
        self.binary_supers_via.get(&(sub, sup)).copied()
    }

    /// Concepts to inject on the target of any new `R`-edge under
    /// range absorption (Phase 13/3).
    #[must_use]
    pub fn range_of(&self, role: RoleName) -> &[Concept] {
        self.range_of_role
            .get(&role)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Original source of an absorbed range fact for an atomic role.
    #[must_use]
    pub fn range_source(&self, role: RoleName, concept: &Concept) -> Option<AxiomId> {
        self.range_via.get(&(role, concept.clone())).copied()
    }

    /// Named concepts to seed on `node(a)` at init time under nominal
    /// absorption (Phase 13/4).
    #[must_use]
    pub fn nominal_seeds(&self, individual: IndividualName) -> Option<&BTreeSet<ConceptName>> {
        self.nominal_supers.get(&individual)
    }

    /// Original source of a named nominal seed, including named conjuncts
    /// retained from an otherwise partially absorbable RHS.
    #[must_use]
    pub fn nominal_source(
        &self,
        individual: IndividualName,
        concept: ConceptName,
    ) -> Option<AxiomId> {
        self.nominal_via.get(&(individual, concept)).copied()
    }

    /// Phase 13/6 — role-absorption pairs for an atomic role `R`. Each
    /// `(trigger, target)` pair encodes "if `R(x, y)` and `trigger(y)`
    /// hold, derive `target(x)`". The tableau fires this on edge add
    /// (label-check on the target node) and on concept add (inverse-
    /// edge walk via [`Self::role_absorption_for_concept`]).
    #[must_use]
    pub fn role_absorption_for(&self, role: RoleName) -> &[(ConceptName, ConceptName)] {
        self.role_absorption
            .get(&role)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Original source of an atomic- or inverse-role absorption rule.
    #[must_use]
    pub fn role_absorption_source(
        &self,
        role: Role,
        trigger: ConceptName,
        target: ConceptName,
    ) -> Option<AxiomId> {
        self.role_absorption_via
            .get(&(role, trigger, target))
            .copied()
    }

    /// Phase 13/6 — reverse lookup. When `concept` lands on a node `y`,
    /// the tableau iterates these `(role, target)` pairs and, for
    /// each `x` such that `role(x, y)` holds, derives `target(x)`.
    #[must_use]
    pub fn role_absorption_for_concept(&self, concept: ConceptName) -> &[(RoleName, ConceptName)] {
        self.concept_role_triggers
            .get(&concept)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Phase 13/6 follow-up — inverse-role absorption pairs for an
    /// atomic role `R`. Each `(trigger, target)` encodes "if
    /// `R(y, x)` and `trigger(y)` hold, derive `target(x)`". Edge-
    /// add hook checks the **source** node's labels; concept-add
    /// hook walks **outgoing** edges via
    /// [`Self::role_absorption_inverse_for_concept`].
    #[must_use]
    pub fn role_absorption_inverse_for(&self, role: RoleName) -> &[(ConceptName, ConceptName)] {
        self.role_absorption_inverse
            .get(&role)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Phase 13/6 follow-up — reverse lookup for inverse-role
    /// absorption. When `concept` lands on `y`, iterate these
    /// `(role, target)` pairs and, for each `x` such that
    /// `role(y, x)` holds (outgoing edges from y), derive
    /// `target(x)`.
    #[must_use]
    pub fn role_absorption_inverse_for_concept(
        &self,
        concept: ConceptName,
    ) -> &[(RoleName, ConceptName)] {
        self.concept_role_triggers_inverse
            .get(&concept)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Phase 13/7 — every named concept that's been declared disjoint
    /// with `concept`. The reactive hook iterates this set on each
    /// positive concept assertion to detect immediate clashes.
    /// Returns `None` when `concept` has no absorbed disjointness
    /// partners (the common case — most concepts are in zero pairs).
    #[must_use]
    pub fn disjoint_partners_of(&self, concept: ConceptName) -> Option<&FxSet<ConceptName>> {
        self.disjoint_concept_partners.get(&concept)
    }

    /// Phase 13/7 — source axiom that declared `a` and `b` disjoint.
    /// Inputs may be in any order; the lookup canonicalises to the
    /// `(min, max)` pair. Returns `None` if the pair isn't in the
    /// absorbed table.
    #[must_use]
    pub fn disjoint_pair_axiom(&self, a: ConceptName, b: ConceptName) -> Option<AxiomId> {
        let pair = if a.as_u32() <= b.as_u32() {
            (a, b)
        } else {
            (b, a)
        };
        self.disjoint_concept_pair_via.get(&pair).copied()
    }

    /// Phase 13/7 — true iff the pair `(a, b)` (canonical-ordered
    /// internally) is in the absorbed disjointness set.
    #[must_use]
    pub fn is_disjoint_pair(&self, a: ConceptName, b: ConceptName) -> bool {
        let pair = if a.as_u32() <= b.as_u32() {
            (a, b)
        } else {
            (b, a)
        };
        self.disjoint_concept_pairs.contains(&pair)
    }

    /// Phase 13/8 — every atomic role declared disjoint with `r`.
    /// Returns `None` when `r` has no absorbed disjoint partners
    /// (the common case — most roles aren't in any disjointness
    /// declaration).
    #[must_use]
    pub fn disjoint_role_partners_of(&self, r: RoleName) -> Option<&FxSet<RoleName>> {
        self.disjoint_role_partners.get(&r)
    }

    /// Phase 13/8 — source axiom that declared `a` and `b` disjoint.
    /// Inputs may be in any order; canonicalised to `(min, max)`.
    #[must_use]
    pub fn disjoint_role_pair_axiom(&self, a: RoleName, b: RoleName) -> Option<AxiomId> {
        let pair = if a.as_u32() <= b.as_u32() {
            (a, b)
        } else {
            (b, a)
        };
        self.disjoint_role_pair_via.get(&pair).copied()
    }

    /// Phase 13/8 — true iff `(a, b)` is in the absorbed disjoint
    /// role-pair set (canonical-ordered internally).
    #[must_use]
    pub fn is_disjoint_role_pair(&self, a: RoleName, b: RoleName) -> bool {
        let pair = if a.as_u32() <= b.as_u32() {
            (a, b)
        } else {
            (b, a)
        };
        self.disjoint_role_pairs.contains(&pair)
    }

    /// Phase 13/9 — every `NegativeObjectPropertyAssertion(R, a, b)`
    /// triple and its source axiom. The tableau builds a NodeId-keyed
    /// table from these at session init time.
    pub fn negative_object_assertions_iter(
        &self,
    ) -> impl Iterator<Item = ((RoleName, IndividualName, IndividualName), AxiomId)> + '_ {
        self.negative_object_assertion_via
            .iter()
            .map(|(k, v)| (*k, *v))
    }

    /// Phase 13/9 — every `(a, b, axiom)` such that `¬R(a, b)` was
    /// declared. The tableau hook iterates this slice on each new
    /// `R(from, to)` edge and clashes when the endpoints match.
    /// Empty for roles with no negative-assertion declarations
    /// (the common case).
    #[must_use]
    pub fn negative_object_assertions_for(
        &self,
        role: RoleName,
    ) -> &[(IndividualName, IndividualName, AxiomId)] {
        self.negative_object_by_role
            .get(&role)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Phase 13/10 — source axiom that declared `R` irreflexive, if
    /// any. The tableau hook clashes on every self-loop edge for an
    /// irreflexive role.
    #[must_use]
    pub fn irreflexive_role_axiom(&self, role: RoleName) -> Option<AxiomId> {
        self.irreflexive_roles.get(&role).copied()
    }

    /// Phase 13/10 — source axiom that declared `R` asymmetric, if
    /// any. The tableau hook clashes on `R(from, to)` add when
    /// `R(to, from)` already holds and the endpoints are distinct.
    #[must_use]
    pub fn asymmetric_role_axiom(&self, role: RoleName) -> Option<AxiomId> {
        self.asymmetric_roles.get(&role).copied()
    }

    /// Phase 13/11 — source axiom that declared `R` functional, if
    /// any. Tableau hook merges sibling R-successors on edge add.
    #[must_use]
    pub fn functional_role_axiom(&self, role: RoleName) -> Option<AxiomId> {
        self.functional_roles.get(&role).copied()
    }

    /// Phase 13/11 — source axiom that declared `R` inverse-functional,
    /// if any. Tableau hook merges sibling R-predecessors on edge add.
    #[must_use]
    pub fn inverse_functional_role_axiom(&self, role: RoleName) -> Option<AxiomId> {
        self.inverse_functional_roles.get(&role).copied()
    }

    /// Phase 13/12 — every reflexive role and its source axiom. The
    /// tableau iterates this on every node introduction (seed +
    /// fresh blockable / nominal) to assert `R(n, n)`.
    pub fn reflexive_roles_iter(&self) -> impl Iterator<Item = (RoleName, AxiomId)> + '_ {
        self.reflexive_roles.iter().map(|(rn, aid)| (*rn, *aid))
    }

    /// Phase 13/14 — every cross-direction disjoint partner of `R`.
    /// Each `(S, AxiomId)` pair encodes "clash if `R(a, b)` and
    /// `S(b, a)` both hold". Empty for roles with no inverse-mixed
    /// disjointness declarations (the common case).
    #[must_use]
    pub fn cross_disjoint_role_partners_of(&self, role: RoleName) -> &[(RoleName, AxiomId)] {
        self.cross_disjoint_role_pairs
            .get(&role)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Phase 13/12 — true iff at least one role has been declared
    /// reflexive. Cheap pre-filter for the per-node hot path.
    #[must_use]
    pub fn has_reflexive_roles(&self) -> bool {
        !self.reflexive_roles.is_empty()
    }

    /// Phase 13/16 — source axiom that declared `R` symmetric. The
    /// tableau hook materialises the symmetric counterpart edge on
    /// each atomic-role edge add.
    #[must_use]
    pub fn symmetric_role_axiom(&self, role: RoleName) -> Option<AxiomId> {
        self.symmetric_roles.get(&role).copied()
    }

    /// Phase 13/17 — every role declared inverse to `R`, with source
    /// axiom. The tableau hook materialises `S(b, a)` whenever
    /// `R(a, b)` lands.
    #[must_use]
    pub fn inverse_role_partners_of(&self, role: RoleName) -> &[(RoleName, AxiomId)] {
        self.inverse_role_pairs
            .get(&role)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Phase 13/18 — every direct super-role of `R`, with source
    /// axiom. The tableau hook materialises `S(a, b)` whenever
    /// `R(a, b)` lands; transitive chains cascade via the trail
    /// walker re-fire.
    #[must_use]
    pub fn direct_role_supers_of(&self, role: RoleName) -> &[(RoleName, AxiomId)] {
        self.direct_role_supers
            .get(&role)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    // -------------------------------------- Phase 10 chunk 7 — data props
    /// Concepts to inject on the source individual of `P(n, v)` under
    /// `DataPropertyDomain(P, C)` absorption.
    #[must_use]
    pub fn domain_of_data(&self, p: DataPropertyName) -> &[Concept] {
        self.domain_of_data_property
            .get(&p)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Data ranges the value of `P` must satisfy under
    /// `DataPropertyRange(P, D)` absorption.
    #[must_use]
    pub fn range_of_data(&self, p: DataPropertyName) -> &[DataRange] {
        self.range_of_data_property
            .get(&p)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// True iff `P` was declared `FunctionalDataProperty`.
    #[must_use]
    pub fn is_functional_data(&self, p: DataPropertyName) -> bool {
        self.functional_data_properties.contains(&p)
    }

    /// Direct super data properties of `P` under `SubDataPropertyOf` /
    /// `EquivalentDataProperties` absorption. Empty iff `P` has no
    /// declared supers.
    pub fn data_property_supers_of(
        &self,
        p: DataPropertyName,
    ) -> impl Iterator<Item = DataPropertyName> + '_ {
        self.data_property_supers
            .get(&p)
            .into_iter()
            .flat_map(|set| set.iter().copied())
    }

    /// Direct superproperties and the source axiom for each derivation.
    #[must_use]
    pub fn direct_data_property_supers_of(
        &self,
        p: DataPropertyName,
    ) -> &[(DataPropertyName, AxiomId)] {
        self.direct_data_property_supers
            .get(&p)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// All disjoint data-property pairs (`(P, Q)` where any shared
    /// `(n, v)` is a clash).
    pub fn disjoint_data_pairs(
        &self,
    ) -> impl Iterator<Item = (DataPropertyName, DataPropertyName)> + '_ {
        self.disjoint_data_property_pairs.iter().copied()
    }
}

/// Cheap pre-scan over `Ontology::axioms()`. Records whether each
/// axiom shape that the absorption pass recognises is present at all,
/// so the per-shape post-processing can be skipped when the bit is
/// clear. The whole pre-scan is one linear walk emitting a fixed-size
/// struct of bools — measurably cheaper than running every collector
/// (and its O(|axioms|) inner loop) only to discover the result is
/// empty.
#[derive(Debug, Default, Clone, Copy)]
struct ShapePresence {
    /// Any of the axiom shapes the main extract loop matches against.
    /// When false, the entire absorption pass returns
    /// `AbsorptionResult::default()` immediately.
    has_absorbable: bool,
    /// Any `Axiom::HasKey(...)`. Gates the three HasKey collectors.
    has_key: bool,
    /// Any `Axiom::DatatypeDefinition(...)`. Gates the custom-datatype
    /// pre-resolution walk.
    has_datatype_definition: bool,
    /// Some inferred role edges are represented only by the RBox automata.
    /// Edge-triggered hooks alone cannot replace role-sensitive GCIs then.
    needs_role_path_clauses: bool,
}

impl ShapePresence {
    fn scan(ontology: &Ontology) -> Self {
        let mut p = Self::default();
        for (_, axiom) in ontology.axioms() {
            if !p.has_absorbable && is_absorbable_axiom(axiom) {
                p.has_absorbable = true;
            }
            match axiom {
                Axiom::HasKey(..) => p.has_key = true,
                Axiom::DatatypeDefinition(..) => p.has_datatype_definition = true,
                Axiom::SubObjectPropertyOf(sub, sup) => {
                    let materialized = match (sub, sup) {
                        // `SubObjectPropertyOf(R, owl:topObjectProperty)` is a
                        // semantic tautology and introduces no unmaterialized
                        // role-path edges.
                        (_, Role::Top) => true,
                        (
                            sroiq_syntax::SubRoleExpression::Role(Role::Atomic(_)),
                            Role::Atomic(_),
                        ) => true,
                        (sroiq_syntax::SubRoleExpression::Chain(parts), Role::Atomic(_)) => {
                            parts.len() == 2 && parts.iter().all(|r| matches!(r, Role::Atomic(_)))
                        }
                        _ => false,
                    };
                    p.needs_role_path_clauses |= !materialized;
                }
                Axiom::EquivalentObjectProperties(parts) => {
                    p.needs_role_path_clauses |=
                        parts.iter().any(|r| !matches!(r, Role::Atomic(_)));
                }
                Axiom::InverseObjectProperties(a, b) => {
                    p.needs_role_path_clauses |=
                        !matches!((a, b), (Role::Atomic(_), Role::Atomic(_)));
                }
                _ => {}
            }
            // The role-path completeness guard must see the entire RBox,
            // including axioms after keys and datatype definitions.
        }
        p
    }

    fn is_empty(&self) -> bool {
        !self.has_absorbable && !self.has_key && !self.has_datatype_definition
    }
}

/// Predicate: does this axiom shape feed any absorption result field?
/// Mirrors the match arms inside [`AbsorptionPass::extract`] — when
/// none of these shapes appear in the ontology, the main loop has
/// nothing to do and the whole pass collapses to a default-construct.
fn is_absorbable_axiom(axiom: &Axiom) -> bool {
    matches!(
        axiom,
        Axiom::SubClassOf(..)
            | Axiom::DisjointClasses(_)
            | Axiom::EquivalentClasses(_)
            | Axiom::ObjectPropertyDomain(..)
            | Axiom::ObjectPropertyRange(..)
            | Axiom::DataPropertyDomain(..)
            | Axiom::DataPropertyRange(..)
            | Axiom::FunctionalDataProperty(_)
            | Axiom::SubDataPropertyOf(..)
            | Axiom::EquivalentDataProperties(_)
            | Axiom::DisjointDataProperties(_)
            | Axiom::IrreflexiveObjectProperty(_)
            | Axiom::AsymmetricObjectProperty(_)
            | Axiom::FunctionalObjectProperty(_)
            | Axiom::InverseFunctionalObjectProperty(_)
            | Axiom::ReflexiveObjectProperty(_)
            | Axiom::SymmetricObjectProperty(_)
            | Axiom::TransitiveObjectProperty(_)
            | Axiom::SubObjectPropertyOf(..)
            | Axiom::EquivalentObjectProperties(_)
            | Axiom::InverseObjectProperties(..)
            | Axiom::NegativeObjectPropertyAssertion(..)
            | Axiom::DisjointObjectProperties(_)
    )
}

/// Walk-once absorption recognizer.
///
/// [`AbsorptionPass::extract`] is the only public entry point: it
/// consumes a borrow on the ontology, returns an
/// [`AbsorptionResult`], and never mutates state. Per-chunk recognition
/// helpers are private; consumers use the result struct.
///
/// # Priority order (Phase 13/5)
///
/// When an axiom is reachable by multiple absorption rules, the pass
/// picks the most specific applicable rule. The current priority is:
///
/// 1. **Nominal** — `{a} ⊑ X` always wins over generic binary
///    absorption when the LHS is a nominal, because seeding `node(a)`
///    at init time is strictly cheaper than running a Horn-style
///    `Nominal(a) → C` clause through the matcher.
/// 2. **Domain / range** — `ObjectPropertyDomain` / `ObjectPropertyRange`
///    are intrinsically per-role and can't conflict with the other
///    rules (different axiom shapes), so they sit at fixed priority.
/// 3. **Binary** — named-to-named subsumption (with intersection
///    splitting). Catches everything the nominal rule didn't.
/// 4. **Generic clause emission** — anything that didn't absorb falls
///    through to [`crate::clausify::Clausifier`].
///
/// **Role absorption** (`∀R.A ⊑ B` ⇄ `B ⊑ ∃R⁻.A`) is the one entry
/// from PLAN §13 that lands later: it requires query-direction-aware
/// clausification (which form is cheaper depends on whether the
/// classifier asks `B ⊑ ?` or `? ⊑ ∀R.A`). That's deferred to a
/// dedicated pass once Phase 13's integration with the clausifier
/// lands; for now the corresponding `∀`-headed axioms fall through
/// to the generic path.
#[derive(Debug)]
pub struct AbsorptionPass;

impl AbsorptionPass {
    /// Some entailed edges exist only in role automata, so ordinary positive
    /// matcher joins are not a complete recognizer for role restrictions.
    pub(crate) fn needs_role_path_clauses(ontology: &Ontology) -> bool {
        ShapePresence::scan(ontology).needs_role_path_clauses
    }

    /// Extract every chunk-1-recognisable absorption from `ontology`.
    pub fn extract(ontology: &Ontology) -> AbsorptionResult {
        // Pre-scan: classify every axiom into the shape buckets the
        // absorption pass cares about. The bitset lets us skip whole
        // post-processing passes (DatatypeDefinition pre-resolve, the
        // three HasKey collectors) when their shape is absent — for
        // small ontologies they were doing full O(|axioms|) walks just
        // to discover no axiom matches. The main loop also exits
        // early when *no* absorbable shape is present at all.
        let presence = ShapePresence::scan(ontology);
        if presence.is_empty() {
            return AbsorptionResult::default();
        }

        // Phase 10 chunk 8 — pre-resolve `DatatypeDefinition(D, R)` so
        // user-defined datatypes substitute through every data range.
        // Built once before the main absorption walk and consumed
        // inline whenever a `DataRange` is captured. Skip the walk
        // entirely when the ontology declares no custom datatypes
        // (the dominant case for non-OWL2-DL fixtures).
        let datatype_defs: sroiq_syntax::FxMap<String, sroiq_syntax::datatype::DataRange> =
            if presence.has_datatype_definition {
                let mut defs: sroiq_syntax::FxMap<String, sroiq_syntax::datatype::DataRange> =
                    sroiq_syntax::FxMap::default();
                for (_, axiom) in ontology.axioms() {
                    if let Axiom::DatatypeDefinition(dt, dr) = axiom
                        && let sroiq_syntax::datatype::Datatype::Custom(iri) = dt
                    {
                        defs.insert(iri.clone(), dr.clone());
                    }
                }
                defs
            } else {
                sroiq_syntax::FxMap::default()
            };
        let mut binary_supers: FxMap<ConceptName, FxSet<ConceptName>> = FxMap::default();
        let mut binary_supers_via: FxMap<(ConceptName, ConceptName), AxiomId> = FxMap::default();
        let mut binary_unsat: BTreeSet<ConceptName> = BTreeSet::new();
        let mut absorbed_axiom_ids: BTreeSet<AxiomId> = BTreeSet::new();
        let mut domain_of_role: FxMap<RoleName, Vec<Concept>> = FxMap::default();
        let mut domain_via: FxMap<(RoleName, Concept), AxiomId> = FxMap::default();
        let mut range_of_role: FxMap<RoleName, Vec<Concept>> = FxMap::default();
        let mut range_via: FxMap<(RoleName, Concept), AxiomId> = FxMap::default();
        let mut nominal_supers: FxMap<IndividualName, BTreeSet<ConceptName>> = FxMap::default();
        let mut nominal_via: FxMap<(IndividualName, ConceptName), AxiomId> = FxMap::default();
        let mut role_absorption: FxMap<RoleName, Vec<(ConceptName, ConceptName)>> =
            FxMap::default();
        let mut role_absorption_via: FxMap<(Role, ConceptName, ConceptName), AxiomId> =
            FxMap::default();
        let mut concept_role_triggers: FxMap<ConceptName, Vec<(RoleName, ConceptName)>> =
            FxMap::default();
        let mut role_absorption_inverse: FxMap<RoleName, Vec<(ConceptName, ConceptName)>> =
            FxMap::default();
        let mut concept_role_triggers_inverse: FxMap<ConceptName, Vec<(RoleName, ConceptName)>> =
            FxMap::default();
        let mut disjoint_concept_pairs: BTreeSet<(ConceptName, ConceptName)> = BTreeSet::new();
        let mut disjoint_concept_partners: FxMap<ConceptName, FxSet<ConceptName>> =
            FxMap::default();
        let mut disjoint_concept_pair_via: FxMap<(ConceptName, ConceptName), AxiomId> =
            FxMap::default();
        let mut disjoint_role_pairs: BTreeSet<(RoleName, RoleName)> = BTreeSet::new();
        let mut disjoint_role_partners: FxMap<RoleName, FxSet<RoleName>> = FxMap::default();
        let mut disjoint_role_pair_via: FxMap<(RoleName, RoleName), AxiomId> = FxMap::default();
        let mut negative_object_assertions: BTreeSet<(RoleName, IndividualName, IndividualName)> =
            BTreeSet::new();
        let mut negative_object_assertion_via: FxMap<
            (RoleName, IndividualName, IndividualName),
            AxiomId,
        > = FxMap::default();
        let mut negative_object_by_role: FxMap<
            RoleName,
            Vec<(IndividualName, IndividualName, AxiomId)>,
        > = FxMap::default();
        let mut irreflexive_roles: FxMap<RoleName, AxiomId> = FxMap::default();
        let mut asymmetric_roles: FxMap<RoleName, AxiomId> = FxMap::default();
        let mut functional_roles: FxMap<RoleName, AxiomId> = FxMap::default();
        let mut inverse_functional_roles: FxMap<RoleName, AxiomId> = FxMap::default();
        let mut reflexive_roles: FxMap<RoleName, AxiomId> = FxMap::default();
        let mut symmetric_roles: FxMap<RoleName, AxiomId> = FxMap::default();
        let mut inverse_role_pairs: FxMap<RoleName, Vec<(RoleName, AxiomId)>> = FxMap::default();
        let mut direct_role_supers: FxMap<RoleName, Vec<(RoleName, AxiomId)>> = FxMap::default();
        let mut cross_disjoint_role_pairs: FxMap<RoleName, Vec<(RoleName, AxiomId)>> =
            FxMap::default();
        let mut domain_of_data_property: FxMap<DataPropertyName, Vec<Concept>> = FxMap::default();
        let mut range_of_data_property: FxMap<DataPropertyName, Vec<DataRange>> = FxMap::default();
        let mut functional_data_properties: FxSet<DataPropertyName> = FxSet::default();
        let mut data_property_supers: FxMap<DataPropertyName, FxSet<DataPropertyName>> =
            FxMap::default();
        let mut direct_data_property_supers: FxMap<
            DataPropertyName,
            Vec<(DataPropertyName, AxiomId)>,
        > = FxMap::default();
        let mut disjoint_data_property_pairs: BTreeSet<(DataPropertyName, DataPropertyName)> =
            BTreeSet::new();
        let mut chain_role_supers: FxMap<(RoleName, RoleName), Vec<(RoleName, AxiomId)>> =
            FxMap::default();
        let mut chain_roles: FxSet<RoleName> = FxSet::default();

        for (aid, axiom) in ontology.axioms() {
            match axiom {
                Axiom::SubClassOf(lhs, rhs) => {
                    // Phase 13/4 — nominal absorption. `{a} ⊑ X`:
                    // every named conjunct of X seeds `node(a)`.
                    if let Concept::Nominal(ind) = lhs
                        && walk_nominal_rhs(rhs, *ind, aid, &mut nominal_supers, &mut nominal_via)
                    {
                        absorbed_axiom_ids.insert(aid);
                        continue;
                    }
                    // `∃R.⊤ ⊑ X` is exactly `Domain(R, X)`. Route the
                    // named RHS conjuncts through the existing proof-carrying
                    // domain hook instead of clausifying the axiom as an
                    // unconditional binary choice on every tableau node.
                    if let Concept::Exists(Role::Atomic(role_name), inner) = lhs
                        && matches!(inner.as_ref(), Concept::Top)
                        && let Some(targets) = collect_named_conjuncts(rhs)
                    {
                        for target in targets {
                            let concept = Concept::named(target);
                            domain_via
                                .entry((*role_name, concept.clone()))
                                .or_insert(aid);
                            domain_of_role.entry(*role_name).or_default().push(concept);
                        }
                        absorbed_axiom_ids.insert(aid);
                        continue;
                    }
                    // `∃R⁻.⊤ ⊑ X` is `Range(R, X)`.
                    if let Concept::Exists(Role::Inverse(role_name), inner) = lhs
                        && matches!(inner.as_ref(), Concept::Top)
                        && let Some(targets) = collect_named_conjuncts(rhs)
                    {
                        for target in targets {
                            let concept = Concept::named(target);
                            range_via
                                .entry((*role_name, concept.clone()))
                                .or_insert(aid);
                            range_of_role.entry(*role_name).or_default().push(concept);
                        }
                        absorbed_axiom_ids.insert(aid);
                        continue;
                    }
                    // Phase 13/6 — role absorption. `∃R.A ⊑ X` (atomic
                    // R, named A, named-conjunct X): when `R(x, y)`
                    // holds AND `A(y)` holds, derive each named
                    // conjunct of X on x.
                    if let Concept::Exists(Role::Atomic(role_name), inner) = lhs
                        && let Concept::Named(trigger) = inner.as_ref()
                        && let Some(targets) = collect_named_conjuncts(rhs)
                    {
                        for target in &targets {
                            role_absorption
                                .entry(*role_name)
                                .or_default()
                                .push((*trigger, *target));
                            role_absorption_via
                                .entry((Role::Atomic(*role_name), *trigger, *target))
                                .or_insert(aid);
                            concept_role_triggers
                                .entry(*trigger)
                                .or_default()
                                .push((*role_name, *target));
                        }
                        absorbed_axiom_ids.insert(aid);
                        continue;
                    }
                    // Phase 13/6 follow-up — inverse-role absorption.
                    // `∃R⁻.A ⊑ X`: when `R(y, x)` holds AND `A(y)`
                    // holds, derive each named conjunct of X on x.
                    // Direction flips from the atomic case: trigger
                    // lives on edge SOURCE, target lands on edge
                    // TARGET. Same mechanic, mirror tables.
                    if let Concept::Exists(Role::Inverse(role_name), inner) = lhs
                        && let Concept::Named(trigger) = inner.as_ref()
                        && let Some(targets) = collect_named_conjuncts(rhs)
                    {
                        for target in &targets {
                            role_absorption_inverse
                                .entry(*role_name)
                                .or_default()
                                .push((*trigger, *target));
                            role_absorption_via
                                .entry((Role::Inverse(*role_name), *trigger, *target))
                                .or_insert(aid);
                            concept_role_triggers_inverse
                                .entry(*trigger)
                                .or_default()
                                .push((*role_name, *target));
                        }
                        absorbed_axiom_ids.insert(aid);
                        continue;
                    }
                    // Phase 13/7 — disjointness absorption. Binary `A ⊓ B ⊑ ⊥`
                    // over two distinct named conjuncts is semantically equivalent
                    // to `DisjointClasses(A, B)` and is recorded for the reactive
                    // concept-add hook so the clausifier can skip the 2-body Horn
                    // clash clause.
                    //
                    // N-ary `A₁ ⊓ … ⊓ Aₙ ⊑ ⊥` with `n ≥ 3` distinct conjuncts is
                    // strictly weaker than pairwise disjointness (e.g., `A ⊓ B`
                    // may remain satisfiable when `A ⊓ B ⊓ C ⊑ ⊥`), so it MUST
                    // remain unabsorbed and flow through the clausifier as an
                    // n-body Horn clash clause. Duplicate-only `A ⊓ A ⊑ ⊥`
                    // simplifies to `A ⊑ ⊥` (`binary_unsat`).
                    if matches!(rhs, Concept::Bottom)
                        && let Some(mut named) = collect_named_intersection(lhs)
                    {
                        named.sort_unstable();
                        named.dedup();
                        if named.len() == 2 {
                            record_disjoint_pair(
                                named[0],
                                named[1],
                                aid,
                                &mut disjoint_concept_pairs,
                                &mut disjoint_concept_partners,
                                &mut disjoint_concept_pair_via,
                            );
                            absorbed_axiom_ids.insert(aid);
                            continue;
                        } else if named.len() == 1 && matches!(lhs, Concept::And(_)) {
                            binary_unsat.insert(named[0]);
                            absorbed_axiom_ids.insert(aid);
                            continue;
                        }
                    }
                    // Phase 13/1 — binary absorption.
                    if let Some(lhs_name) = atomic_concept(lhs)
                        && walk_binary_rhs(
                            rhs,
                            lhs_name,
                            aid,
                            &mut binary_supers,
                            &mut binary_supers_via,
                            &mut binary_unsat,
                        )
                    {
                        absorbed_axiom_ids.insert(aid);
                    }
                }
                // Phase 13/7 — `DisjointClasses(A1, …, An)` over named
                // concepts. Pairwise expansion into the absorbed table.
                // Falls through (NOT absorbed) if any part is non-named
                // — those need the clausifier's structural-transform
                // path to introduce fresh names for complex parts.
                Axiom::DisjointClasses(parts) => {
                    if let Some(named) =
                        parts.iter().map(atomic_concept).collect::<Option<Vec<_>>>()
                        && named.len() >= 2
                        // Substitution can identify two disjoint operands.
                        // DisjointClasses(B, B) means B is empty; the pair
                        // table deliberately omits self pairs. Keep such
                        // axioms on the general, source-attributed clause path.
                        && named.iter().copied().collect::<BTreeSet<_>>().len() == named.len()
                    {
                        for i in 0..named.len() {
                            for j in (i + 1)..named.len() {
                                record_disjoint_pair(
                                    named[i],
                                    named[j],
                                    aid,
                                    &mut disjoint_concept_pairs,
                                    &mut disjoint_concept_partners,
                                    &mut disjoint_concept_pair_via,
                                );
                            }
                        }
                        absorbed_axiom_ids.insert(aid);
                    }
                }
                Axiom::EquivalentClasses(parts) => {
                    let mut all_absorbed = true;
                    for (i, lhs) in parts.iter().enumerate() {
                        let Some(i_name) = atomic_concept(lhs) else {
                            all_absorbed = false;
                            continue;
                        };
                        for (j, rhs) in parts.iter().enumerate() {
                            if i == j {
                                continue;
                            }
                            if !walk_binary_rhs(
                                rhs,
                                i_name,
                                aid,
                                &mut binary_supers,
                                &mut binary_supers_via,
                                &mut binary_unsat,
                            ) {
                                all_absorbed = false;
                            }
                        }
                    }
                    if all_absorbed {
                        absorbed_axiom_ids.insert(aid);
                    }
                }
                // Phase 13/2 — domain absorption. Atomic-role domain
                // axioms are absorbed; complex role expressions fall
                // through to the generic clause path.
                //
                // Phase 13/19 — `Domain(R⁻, C)` ≡ `Range(R, C)`.
                // Rewrite the inverse-role variant by routing into
                // the range bucket; the chunk-3 hook then injects C
                // on edge targets via the equivalent semantics.
                Axiom::ObjectPropertyDomain(Role::Atomic(role_name), concept) => {
                    domain_via
                        .entry((*role_name, concept.clone()))
                        .or_insert(aid);
                    domain_of_role
                        .entry(*role_name)
                        .or_default()
                        .push(concept.clone());
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::ObjectPropertyDomain(Role::Inverse(role_name), concept) => {
                    range_via
                        .entry((*role_name, concept.clone()))
                        .or_insert(aid);
                    range_of_role
                        .entry(*role_name)
                        .or_default()
                        .push(concept.clone());
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/3 — range absorption.
                // Phase 13/19 — `Range(R⁻, C)` ≡ `Domain(R, C)`.
                Axiom::ObjectPropertyRange(Role::Atomic(role_name), concept) => {
                    range_via
                        .entry((*role_name, concept.clone()))
                        .or_insert(aid);
                    range_of_role
                        .entry(*role_name)
                        .or_default()
                        .push(concept.clone());
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::ObjectPropertyRange(Role::Inverse(role_name), concept) => {
                    domain_via
                        .entry((*role_name, concept.clone()))
                        .or_insert(aid);
                    domain_of_role
                        .entry(*role_name)
                        .or_default()
                        .push(concept.clone());
                    absorbed_axiom_ids.insert(aid);
                }

                // -------------------------- Phase 10 chunk 7 — data props
                Axiom::DataPropertyDomain(p, concept) => {
                    domain_of_data_property
                        .entry(*p)
                        .or_default()
                        .push(concept.clone());
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::DataPropertyRange(p, dr) => {
                    range_of_data_property
                        .entry(*p)
                        .or_default()
                        .push(dr.resolve_user_datatypes(&datatype_defs));
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::FunctionalDataProperty(p) => {
                    functional_data_properties.insert(*p);
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::SubDataPropertyOf(sub, sup) => {
                    data_property_supers.entry(*sub).or_default().insert(*sup);
                    direct_data_property_supers
                        .entry(*sub)
                        .or_default()
                        .push((*sup, aid));
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::EquivalentDataProperties(parts) => {
                    // Pairwise sub-property in both directions.
                    for (i, p_i) in parts.iter().enumerate() {
                        for (j, p_j) in parts.iter().enumerate() {
                            if i == j {
                                continue;
                            }
                            data_property_supers.entry(*p_i).or_default().insert(*p_j);
                            direct_data_property_supers
                                .entry(*p_i)
                                .or_default()
                                .push((*p_j, aid));
                        }
                    }
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::DisjointDataProperties(parts) => {
                    for (i, p_i) in parts.iter().enumerate() {
                        for p_j in parts.iter().skip(i + 1) {
                            // Order pair canonically so reactive lookups
                            // can normalise (a, b) and (b, a) the same way.
                            let pair = if p_i.as_u32() < p_j.as_u32() {
                                (*p_i, *p_j)
                            } else {
                                (*p_j, *p_i)
                            };
                            disjoint_data_property_pairs.insert(pair);
                        }
                    }
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/9 — `NegativeObjectPropertyAssertion(R, a, b)`
                // over atomic R. Records the triple plus source axiom;
                // tableau resolves to NodeIds at session init.
                //
                // Phase 13/9 follow-up: the inverse-role form
                // `¬R⁻(a, b)` is logically equivalent to `¬R(b, a)`,
                // so we rewrite during absorption — the per-role
                // bucket then catches the inverse case with no
                // additional tableau machinery. Source axiom still
                // cites the original inverse-role declaration.
                // Phase 13/10 — `IrreflexiveObjectProperty(R)` over
                // atomic R. The tableau hook clashes on every
                // self-loop edge for R. Inverse / Top role variants
                // fall through (rare; SROIQ requires simple roles
                // here, validated upstream).
                // Phase 13/10 + /13 — irreflexive(R) ≡ irreflexive(R⁻)
                // (the constraint is on whether R(x, x) can hold; R(x,x)
                // ⟺ R⁻(x,x), so both forms forbid self-loops via R's
                // edges). Atomic and inverse-role declarations both
                // store under the atomic role name.
                Axiom::IrreflexiveObjectProperty(Role::Atomic(rn))
                | Axiom::IrreflexiveObjectProperty(Role::Inverse(rn)) => {
                    irreflexive_roles.entry(*rn).or_insert(aid);
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/10 + /13 — asymmetric(R) ≡ asymmetric(R⁻).
                // R(a, b) ∧ R(b, a) is identical to R⁻(b, a) ∧ R⁻(a, b)
                // up to renaming, so both forms forbid the same shape.
                Axiom::AsymmetricObjectProperty(Role::Atomic(rn))
                | Axiom::AsymmetricObjectProperty(Role::Inverse(rn)) => {
                    asymmetric_roles.entry(*rn).or_insert(aid);
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/11 + /13 — Functional(R⁻) ≡ InverseFunctional(R)
                // (the constraint that any node has at most one R-target
                // when read in the inverse direction is exactly the
                // inverse-functional rule on R).
                Axiom::FunctionalObjectProperty(Role::Atomic(rn)) => {
                    functional_roles.entry(*rn).or_insert(aid);
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::FunctionalObjectProperty(Role::Inverse(rn)) => {
                    inverse_functional_roles.entry(*rn).or_insert(aid);
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/11 + /13 — InverseFunctional(R⁻) ≡ Functional(R).
                Axiom::InverseFunctionalObjectProperty(Role::Atomic(rn)) => {
                    inverse_functional_roles.entry(*rn).or_insert(aid);
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::InverseFunctionalObjectProperty(Role::Inverse(rn)) => {
                    functional_roles.entry(*rn).or_insert(aid);
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/12 + /13 — Reflexive(R) ≡ Reflexive(R⁻).
                // R(x, x) ⟺ R⁻(x, x), so the self-loop derivation for
                // both forms hits the same atomic role's edges.
                Axiom::ReflexiveObjectProperty(Role::Atomic(rn))
                | Axiom::ReflexiveObjectProperty(Role::Inverse(rn)) => {
                    reflexive_roles.entry(*rn).or_insert(aid);
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/16 — `SymmetricObjectProperty(R)` over
                // atomic R. The hook materialises `R(b, a)` whenever
                // `R(a, b)` lands. Inverse-role variant is identical
                // (R⁻ symmetric ⟺ R symmetric).
                Axiom::SymmetricObjectProperty(Role::Atomic(rn))
                | Axiom::SymmetricObjectProperty(Role::Inverse(rn)) => {
                    symmetric_roles.entry(*rn).or_insert(aid);
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/19 follow-up — `TransitiveObjectProperty(R)`
                // is a special case of the chain `R ∘ R ⊑ R`. Reuse
                // chunk-19's chain materialisation by registering the
                // chain entry. Inverse-role variant `Transitive(R⁻)`
                // is equivalent.
                Axiom::TransitiveObjectProperty(Role::Atomic(rn))
                | Axiom::TransitiveObjectProperty(Role::Inverse(rn)) => {
                    chain_roles.insert(*rn);
                    chain_role_supers
                        .entry((*rn, *rn))
                        .or_default()
                        .push((*rn, aid));
                    // Note: NOT marked as absorbed_axiom_ids — the role
                    // automaton still consumes the axiom for ∀-propagation.
                }
                // Phase 13/17 — `InverseObjectProperties(R, S)` over
                // atomic roles. Materialises `S(b, a)` whenever
                // `R(a, b)` lands. Stored bidirectionally. Mixed
                // atomic/inverse declarations fall through to the
                // generic clause path (rare; the canonical encoding
                // is two atomic roles).
                // Phase 13/18 — `SubObjectPropertyOf(R, S)` for atomic
                // `R` and `S` (i.e., not a chain). Cascading transitive
                // supers are derived by the trail walker re-firing the
                // hook on each newly-asserted edge.
                Axiom::SubObjectPropertyOf(
                    sroiq_syntax::SubRoleExpression::Role(Role::Atomic(sub_rn)),
                    Role::Atomic(sup_rn),
                ) => {
                    if sub_rn != sup_rn {
                        direct_role_supers
                            .entry(*sub_rn)
                            .or_default()
                            .push((*sup_rn, aid));
                    }
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/19 — length-2 chain `R1 ∘ R2 ⊑ S` over
                // atomic roles. Materialised reactively on every new
                // edge of `R1` or `R2`. Longer chains stay in the DFA;
                // length 2 is the dominant case for real ontologies
                // (uncle / grandparent / ancestor patterns).
                Axiom::SubObjectPropertyOf(
                    sroiq_syntax::SubRoleExpression::Chain(parts),
                    Role::Atomic(sup_rn),
                ) if parts.len() == 2 => {
                    if let (Role::Atomic(r1), Role::Atomic(r2)) = (parts[0], parts[1]) {
                        chain_roles.insert(r1);
                        chain_roles.insert(r2);
                        chain_role_supers
                            .entry((r1, r2))
                            .or_default()
                            .push((*sup_rn, aid));
                        // Note: not added to `absorbed_axiom_ids` — the
                        // role automaton still needs the axiom for
                        // ∀-propagation along the chain.
                    }
                }
                // Phase 13/18 — `EquivalentObjectProperties(R, S, …)`
                // over atomic roles. Pairwise `Ri ⊑ Rj` for every
                // distinct pair.
                Axiom::EquivalentObjectProperties(parts)
                    if parts.iter().all(|r| matches!(r, Role::Atomic(_))) =>
                {
                    let names: Vec<RoleName> = parts
                        .iter()
                        .filter_map(|r| match r {
                            Role::Atomic(rn) => Some(*rn),
                            _ => None,
                        })
                        .collect();
                    for i in 0..names.len() {
                        for j in 0..names.len() {
                            if i == j {
                                continue;
                            }
                            direct_role_supers
                                .entry(names[i])
                                .or_default()
                                .push((names[j], aid));
                        }
                    }
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::InverseObjectProperties(Role::Atomic(r_rn), Role::Atomic(s_rn)) => {
                    inverse_role_pairs
                        .entry(*r_rn)
                        .or_default()
                        .push((*s_rn, aid));
                    if r_rn != s_rn {
                        inverse_role_pairs
                            .entry(*s_rn)
                            .or_default()
                            .push((*r_rn, aid));
                    }
                    absorbed_axiom_ids.insert(aid);
                }
                Axiom::NegativeObjectPropertyAssertion(role, a, b) => {
                    let (rn, src, dst) = match role {
                        Role::Atomic(rn) => (*rn, *a, *b),
                        Role::Inverse(rn) => (*rn, *b, *a),
                        // `Role::Top` and any other variant fall
                        // through to the generic clause path.
                        _ => continue,
                    };
                    let triple = (rn, src, dst);
                    if negative_object_assertions.insert(triple) {
                        negative_object_assertion_via.insert(triple, aid);
                        negative_object_by_role
                            .entry(rn)
                            .or_default()
                            .push((src, dst, aid));
                    }
                    absorbed_axiom_ids.insert(aid);
                }
                // Phase 13/8 — `DisjointObjectProperties(R1, …, Rn)`
                // over atomic roles. Pairwise expansion into the
                // absorbed table; the tableau hook fires `⊥` on any
                // edge add that completes a disjoint pair on the same
                // (from, to). Inverse-role disjointness falls through
                // to the generic clause path (rare in practice; matches
                // the same restriction RL's `prp-pdw` enforces).
                Axiom::DisjointObjectProperties(parts) => {
                    // Phase 13/8 + /14: support mixed atomic / inverse
                    // parts. Track each part as `(rn, is_inverse)`.
                    if let Some(tagged) = parts
                        .iter()
                        .map(|r| match r {
                            Role::Atomic(rn) => Some((*rn, false)),
                            Role::Inverse(rn) => Some((*rn, true)),
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                        && tagged.len() >= 2
                    {
                        for i in 0..tagged.len() {
                            for j in (i + 1)..tagged.len() {
                                let (a, a_inv) = tagged[i];
                                let (b, b_inv) = tagged[j];
                                if a == b && a_inv == b_inv {
                                    continue;
                                }
                                if a_inv == b_inv {
                                    // Same direction: chunk 8 pair.
                                    let pair = if a.as_u32() < b.as_u32() {
                                        (a, b)
                                    } else {
                                        (b, a)
                                    };
                                    if disjoint_role_pairs.insert(pair) {
                                        disjoint_role_pair_via.insert(pair, aid);
                                    }
                                    disjoint_role_partners.entry(a).or_default().insert(b);
                                    disjoint_role_partners.entry(b).or_default().insert(a);
                                } else {
                                    // Mixed direction: chunk 14 pair.
                                    // Forbidden: `A(x, y) ∧ B(y, x)`
                                    // (where the role going in
                                    // a-direction and the role going
                                    // in b-direction collide). Stored
                                    // bidirectionally so the hook
                                    // fires from either edge.
                                    cross_disjoint_role_pairs
                                        .entry(a)
                                        .or_default()
                                        .push((b, aid));
                                    cross_disjoint_role_pairs
                                        .entry(b)
                                        .or_default()
                                        .push((a, aid));
                                }
                            }
                        }
                        absorbed_axiom_ids.insert(aid);
                    }
                }
                _ => {}
            }
        }

        let binary_closure = transitive_closure(&binary_supers);

        // HasKey post-processing makes three full ontology walks.
        // Each one is wasted work when the ontology declares no
        // HasKey axioms (the dominant case for fixtures that aren't
        // OWL2-DL identity-key tests). Pre-scanned bit gates the
        // entire HasKey-derived state to a single cheap branch.
        let (key_class_names, key_class_definitions) = if presence.has_key {
            name_key_classes(ontology)
        } else {
            (FxMap::default(), Vec::new())
        };
        let (has_key_named_merges, has_key_by_class, has_key_by_role, has_key_by_data_property) =
            if presence.has_key {
                let merges = compute_has_key_named_merges(ontology);
                let by_class = collect_has_key_by_class(ontology, &key_class_names);
                let (by_role, by_data) = collect_has_key_by_property(ontology, &key_class_names);
                (merges, by_class, by_role, by_data)
            } else {
                (
                    BTreeSet::new(),
                    FxMap::default(),
                    FxMap::default(),
                    FxMap::default(),
                )
            };

        if presence.needs_role_path_clauses {
            // Keep the fast hooks, but retain the equivalent general clauses.
            // A long or inverse chain can entail R(a,b) without materializing
            // that edge. Removing its domain/range or existential-LHS GCI
            // would then lose consequences and could report a false model.
            for (aid, axiom) in ontology.axioms() {
                if matches!(
                    axiom,
                    Axiom::ObjectPropertyDomain(..)
                        | Axiom::ObjectPropertyRange(..)
                        | Axiom::SubClassOf(Concept::Exists(..), _)
                ) {
                    absorbed_axiom_ids.remove(&aid);
                }
            }
        }

        let mut chain_role_supers_by_left: FxMap<RoleName, Vec<ChainRightLeg>> = FxMap::default();
        let mut chain_right_roles: FxSet<RoleName> = FxSet::default();
        for (&(r1, r2), supers) in &chain_role_supers {
            chain_role_supers_by_left
                .entry(r1)
                .or_default()
                .push((r2, supers.clone()));
            chain_right_roles.insert(r2);
        }

        AbsorptionResult {
            key_class_definitions,
            binary_supers,
            binary_supers_via,
            binary_closure,
            binary_unsat,
            absorbed_axiom_ids,
            domain_of_role,
            domain_via,
            range_of_role,
            range_via,
            nominal_supers,
            nominal_via,
            role_absorption,
            role_absorption_via,
            concept_role_triggers,
            role_absorption_inverse,
            concept_role_triggers_inverse,
            disjoint_concept_pairs,
            disjoint_concept_partners,
            disjoint_concept_pair_via,
            disjoint_role_pairs,
            disjoint_role_partners,
            disjoint_role_pair_via,
            negative_object_assertions,
            negative_object_assertion_via,
            negative_object_by_role,
            irreflexive_roles,
            asymmetric_roles,
            functional_roles,
            inverse_functional_roles,
            reflexive_roles,
            symmetric_roles,
            inverse_role_pairs,
            direct_role_supers,
            cross_disjoint_role_pairs,
            domain_of_data_property,
            range_of_data_property,
            functional_data_properties,
            data_property_supers,
            direct_data_property_supers,
            disjoint_data_property_pairs,
            chain_role_supers,
            chain_roles,
            chain_role_supers_by_left,
            chain_right_roles,
            has_key_named_merges,
            has_key_by_class,
            has_key_by_role,
            has_key_by_data_property,
            datatype_definitions: datatype_defs,
        }
    }
}

/// Assign collision-free internal names without changing the source ontology.
/// A key-bearing compilation reserves this exact suffix of the concept pool
/// before ordinary structural normalization, preserving existing public IDs.
fn name_key_classes(ontology: &Ontology) -> (FxMap<AxiomId, ConceptName>, Vec<KeyClassDefinition>) {
    let mut names = FxMap::default();
    let mut definitions = Vec::new();
    let mut interner = None;
    for (source, axiom) in ontology.axioms() {
        let Axiom::HasKey(class, _, _) = axiom else {
            continue;
        };
        let name = if let Concept::Named(name) = class {
            *name
        } else {
            let interner = interner.get_or_insert_with(|| ontology.interner().clone());
            let preferred = format!("__sroiq:concept:key:{}:0", source.as_u32());
            let name = interner.intern_private_concept(&preferred);
            let iri = interner
                .resolve_concept(name)
                .expect("new private class")
                .to_owned();
            definitions.push((source, name, iri, class.clone()));
            name
        };
        names.insert(source, name);
    }
    (names, definitions)
}

/// Collect HasKey axioms indexed by (a) atomic role that appears in
/// any OPE list, (b) data property in any DPE list. Each entry stores
/// the full axiom shape `(class, roles, dprops, axiom_id)` so the
/// reactive hook can re-check all key conditions when a single
/// triggering edge / data value lands.
fn collect_has_key_by_property(
    ontology: &Ontology,
    names: &FxMap<AxiomId, ConceptName>,
) -> (
    FxMap<RoleName, PropertyKeyAxioms>,
    FxMap<DataPropertyName, PropertyKeyAxioms>,
) {
    let mut by_role: FxMap<RoleName, PropertyKeyAxioms> = FxMap::default();
    let mut by_data: FxMap<DataPropertyName, PropertyKeyAxioms> = FxMap::default();
    for (aid, axiom) in ontology.axioms() {
        if let Axiom::HasKey(_, roles, dprops) = axiom {
            let c = names.get(&aid).expect("every key has a class name");
            for r in roles {
                let rn = match r {
                    Role::Atomic(rn) | Role::Inverse(rn) => *rn,
                    Role::Top => continue,
                };
                by_role
                    .entry(rn)
                    .or_default()
                    .push((*c, roles.clone(), dprops.clone(), aid));
            }
            for p in dprops {
                by_data
                    .entry(*p)
                    .or_default()
                    .push((*c, roles.clone(), dprops.clone(), aid));
            }
        }
    }
    (by_role, by_data)
}

/// Index each key by its original named class or a fresh equivalent whose
/// defining clauses are emitted by the clausifier with the key's provenance.
fn collect_has_key_by_class(
    ontology: &Ontology,
    names: &FxMap<AxiomId, ConceptName>,
) -> FxMap<ConceptName, ClassKeyAxioms> {
    let mut by_class: FxMap<ConceptName, ClassKeyAxioms> = FxMap::default();
    for (aid, axiom) in ontology.axioms() {
        if let Axiom::HasKey(_, roles, dprops) = axiom {
            let c = names.get(&aid).expect("every key has a class name");
            by_class
                .entry(*c)
                .or_default()
                .push((roles.clone(), dprops.clone(), aid));
        }
    }
    by_class
}

/// Pre-compute the set of named-individual merges implied by every
/// `HasKey(C, OPE*, DPE*)` axiom together with the explicit ABox
/// assertions in `ontology`. Sound but incomplete: only fires on
/// **explicit** triples — inferred class membership / property edges
/// produced by the tableau do not retroactively trigger HasKey.
///
/// For each HasKey axiom we:
///  1. Filter the candidate set to named individuals `a` with explicit
///     `ClassAssertion(Concept::named(C), a)`.
///  2. For each ordered pair `(a, b)` with `a < b` in canonical order:
///     - Each `OPE_i` must have a shared witness `y` such that the
///       explicit ABox contains both edges (handling inverse roles).
///     - Each `DPE_j` must have a shared literal value `v`.
///  3. Emit `(a, b)` as a merge candidate. The tableau seeds it as a
///     SameIndividual at init.
fn compute_has_key_named_merges(ontology: &Ontology) -> BTreeSet<(IndividualName, IndividualName)> {
    use sroiq_syntax::datatype::Literal;

    let mut merges: BTreeSet<(IndividualName, IndividualName)> = BTreeSet::new();

    let mut has_keys: Vec<(ConceptName, Vec<Role>, Vec<DataPropertyName>)> = Vec::new();
    let mut class_members: FxMap<ConceptName, BTreeSet<IndividualName>> = FxMap::default();
    let mut obj_assertions: FxMap<RoleName, BTreeSet<(IndividualName, IndividualName)>> =
        FxMap::default();
    // Literal does not implement Ord, so use a deterministic FxSet.
    let mut data_assertions: FxMap<DataPropertyName, FxSet<(IndividualName, Literal)>> =
        FxMap::default();

    for (_aid, axiom) in ontology.axioms() {
        match axiom {
            Axiom::HasKey(Concept::Named(c), roles, dprops) => {
                has_keys.push((*c, roles.clone(), dprops.clone()));
            }
            Axiom::ClassAssertion(Concept::Named(c), ind)
                if ontology.interner().is_named_individual(*ind) =>
            {
                class_members.entry(*c).or_default().insert(*ind);
            }
            Axiom::ObjectPropertyAssertion(Role::Atomic(r), a, b)
                if ontology.interner().is_named_individual(*a)
                    && ontology.interner().is_named_individual(*b) =>
            {
                obj_assertions.entry(*r).or_default().insert((*a, *b));
            }
            Axiom::ObjectPropertyAssertion(Role::Inverse(r), a, b)
                if ontology.interner().is_named_individual(*a)
                    && ontology.interner().is_named_individual(*b) =>
            {
                // R⁻(a, b) ≡ R(b, a).
                obj_assertions.entry(*r).or_default().insert((*b, *a));
            }
            Axiom::DataPropertyAssertion(p, a, v)
                if ontology.interner().is_named_individual(*a) =>
            {
                data_assertions
                    .entry(*p)
                    .or_default()
                    .insert((*a, v.clone()));
            }
            _ => {}
        }
    }

    for (c, roles, dprops) in &has_keys {
        let Some(members) = class_members.get(c) else {
            continue;
        };
        if members.len() < 2 {
            continue;
        }
        let inds: Vec<IndividualName> = members.iter().copied().collect();
        for i in 0..inds.len() {
            for j in (i + 1)..inds.len() {
                let (a, b) = (inds[i], inds[j]);
                if has_shared_witnesses(a, b, roles, dprops, &obj_assertions, &data_assertions) {
                    let pair = if a <= b { (a, b) } else { (b, a) };
                    merges.insert(pair);
                }
            }
        }
    }

    merges
}

fn has_shared_witnesses(
    a: IndividualName,
    b: IndividualName,
    roles: &[Role],
    dprops: &[DataPropertyName],
    obj_assertions: &FxMap<RoleName, BTreeSet<(IndividualName, IndividualName)>>,
    data_assertions: &FxMap<
        DataPropertyName,
        FxSet<(IndividualName, sroiq_syntax::datatype::Literal)>,
    >,
) -> bool {
    if roles.is_empty() && dprops.is_empty() {
        // Empty key: vacuously matches everything; HasKey would
        // collapse the whole class. Refuse to enforce — this
        // is almost certainly a modelling bug.
        return false;
    }
    for role in roles {
        let (rn, a_dir, b_dir) = match role {
            Role::Atomic(r) => (*r, true, true),
            Role::Inverse(r) => (*r, false, false),
            Role::Top => return false, // owl:topObjectProperty as a key is degenerate.
        };
        let Some(edges) = obj_assertions.get(&rn) else {
            return false;
        };
        let a_witnesses: BTreeSet<IndividualName> = edges
            .iter()
            .filter_map(|(s, t)| {
                let matches_a = if a_dir { *s == a } else { *t == a };
                if matches_a {
                    Some(if a_dir { *t } else { *s })
                } else {
                    None
                }
            })
            .collect();
        if a_witnesses.is_empty() {
            return false;
        }
        let mut shared = false;
        for (s, t) in edges {
            let b_other = if b_dir {
                (*s == b).then_some(*t)
            } else {
                (*t == b).then_some(*s)
            };
            if let Some(w) = b_other
                && a_witnesses.contains(&w)
            {
                shared = true;
                break;
            }
        }
        if !shared {
            return false;
        }
    }
    for p in dprops {
        let Some(values) = data_assertions.get(p) else {
            return false;
        };
        let a_values: Vec<&sroiq_syntax::datatype::Literal> = values
            .iter()
            .filter_map(|(ind, v)| (*ind == a).then_some(v))
            .collect();
        if a_values.is_empty() {
            return false;
        }
        let shared = values
            .iter()
            .any(|(ind, v)| *ind == b && a_values.contains(&v));
        if !shared {
            return false;
        }
    }
    true
}

/// Walk the RHS of an absorbed `∃R.A ⊑ X` axiom and return the named
/// conjuncts of `X`. Returns `None` if any non-named term appears
/// (intersection with a complex sub-concept) — in that case, role
/// absorption falls through to the generic clause path so soundness
/// isn't lost.
fn collect_named_conjuncts(rhs: &Concept) -> Option<Vec<ConceptName>> {
    fn go(c: &Concept, out: &mut Vec<ConceptName>) -> bool {
        match c {
            Concept::Named(n) => {
                out.push(*n);
                true
            }
            Concept::And(parts) => parts.iter().all(|p| go(p, out)),
            _ => false,
        }
    }
    let mut out = Vec::new();
    if go(rhs, &mut out) && !out.is_empty() {
        Some(out)
    } else {
        None
    }
}

/// Phase 13/4 — recurse on the RHS of a `{a} ⊑ X` axiom collecting
/// every named conjunct as a nominal seed for `a`. Returns `true` iff
/// the RHS is fully absorbable.
fn walk_nominal_rhs(
    rhs: &Concept,
    individual: IndividualName,
    source: AxiomId,
    seeds: &mut FxMap<IndividualName, BTreeSet<ConceptName>>,
    sources: &mut FxMap<(IndividualName, ConceptName), AxiomId>,
) -> bool {
    match rhs {
        Concept::Named(n) => {
            seeds.entry(individual).or_default().insert(*n);
            sources.entry((individual, *n)).or_insert(source);
            true
        }
        Concept::And(parts) => {
            let mut all = true;
            for p in parts {
                if !walk_nominal_rhs(p, individual, source, seeds, sources) {
                    all = false;
                }
            }
            all
        }
        Concept::Top => true,
        // Bottom on the RHS would mean `{a} ⊑ ⊥`, i.e. the ontology
        // is inconsistent. We don't try to absorb that — let the
        // generic clause path produce the clash with proper proof
        // attribution.
        _ => false,
    }
}

/// Pull a named concept off `c`, or `None` if it isn't named.
fn atomic_concept(c: &Concept) -> Option<ConceptName> {
    match c {
        Concept::Named(n) => Some(*n),
        _ => None,
    }
}

/// Recursive RHS walk for binary absorption. Returns `true` iff every
/// constituent of the RHS was absorbable (so the axiom doesn't need
/// to fall through to the generic clausifier). Each direct
/// `lhs_name → rhs_name` edge is attributed to `aid`.
fn walk_binary_rhs(
    rhs: &Concept,
    lhs_name: ConceptName,
    aid: AxiomId,
    direct: &mut FxMap<ConceptName, FxSet<ConceptName>>,
    direct_via: &mut FxMap<(ConceptName, ConceptName), AxiomId>,
    unsat: &mut BTreeSet<ConceptName>,
) -> bool {
    match rhs {
        Concept::Named(n) => {
            if direct.entry(lhs_name).or_default().insert(*n) {
                // First time we record this edge — attribute to `aid`.
                // If the same edge is contributed by another axiom
                // later, the first one keeps the citation. Proof
                // attribution still cites a real source axiom; this
                // is the deterministic choice.
                direct_via.insert((lhs_name, *n), aid);
            }
            true
        }
        Concept::And(parts) => {
            // The whole intersection is absorbable iff EVERY conjunct
            // is. A mixed `A ⊑ B ⊓ ∃R.C` produces a told-super B but
            // the existential still has to flow through clausify.
            let mut all = true;
            for p in parts {
                if !walk_binary_rhs(p, lhs_name, aid, direct, direct_via, unsat) {
                    all = false;
                }
            }
            all
        }
        Concept::Bottom => {
            unsat.insert(lhs_name);
            true
        }
        Concept::Top => {
            // `A ⊑ ⊤` is a tautology — fully absorbable; nothing to
            // emit at the clause level. Don't touch the tables.
            true
        }
        // Or, existentials, role restrictions, nominals — the
        // clausifier still has to handle these; not absorbable.
        _ => false,
    }
}

/// Collect every named conjunct of a (possibly-nested) `Concept::And`,
/// or treat a bare `Concept::Named` as a singleton list. Returns
/// `None` if any constituent is non-named — which keeps the
/// caller honest about all-named arity. Duplicates within a single
/// intersection (e.g., `A ⊓ A ⊑ ⊥`) are NOT deduplicated; the caller
/// canonicalises pairs.
fn collect_named_intersection(c: &Concept) -> Option<Vec<ConceptName>> {
    fn go(c: &Concept, out: &mut Vec<ConceptName>) -> bool {
        match c {
            Concept::Named(n) => {
                out.push(*n);
                true
            }
            Concept::And(parts) => parts.iter().all(|p| go(p, out)),
            _ => false,
        }
    }
    let mut names = Vec::new();
    if go(c, &mut names) && !names.is_empty() {
        Some(names)
    } else {
        None
    }
}

/// Insert one disjoint pair into the absorbed tables. Canonicalises
/// the pair to `(min, max)` by raw id; both directions populate
/// `disjoint_concept_partners` for symmetric reactive lookup. The
/// first source axiom wins per pair (later duplicates from redundant
/// `DisjointClasses` declarations are ignored — every recorded edge
/// still cites a real input axiom).
fn record_disjoint_pair(
    a: ConceptName,
    b: ConceptName,
    aid: AxiomId,
    pairs: &mut BTreeSet<(ConceptName, ConceptName)>,
    partners: &mut FxMap<ConceptName, FxSet<ConceptName>>,
    pair_via: &mut FxMap<(ConceptName, ConceptName), AxiomId>,
) {
    if a == b {
        // `A ⊓ A ⊑ ⊥` is `A ⊑ ⊥`; let the binary unsat path catch it
        // (the caller's `Concept::And` form may degenerate to a
        // self-pair under odd inputs). Don't pollute the disjoint
        // table with self-pairs — the reactive hook would never fire
        // (we skip self-comparison) but the storage is wasted.
        return;
    }
    let pair = if a.as_u32() < b.as_u32() {
        (a, b)
    } else {
        (b, a)
    };
    if pairs.insert(pair) {
        pair_via.insert(pair, aid);
    }
    partners.entry(a).or_default().insert(b);
    partners.entry(b).or_default().insert(a);
}

/// BFS-based transitive closure of `direct`.
fn transitive_closure(
    direct: &FxMap<ConceptName, FxSet<ConceptName>>,
) -> FxMap<ConceptName, BTreeSet<ConceptName>> {
    let mut closure: FxMap<ConceptName, BTreeSet<ConceptName>> = FxMap::default();
    for &start in direct.keys() {
        let mut reachable: BTreeSet<ConceptName> = BTreeSet::new();
        let mut frontier: Vec<ConceptName> = vec![start];
        while let Some(c) = frontier.pop() {
            if let Some(supers) = direct.get(&c) {
                for &s in supers {
                    if reachable.insert(s) && s != start {
                        frontier.push(s);
                    }
                }
            }
        }
        closure.insert(start, reachable);
    }
    closure
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{Axiom, Concept, Ontology, Role};

    fn cn(o: &mut Ontology, name: &str) -> ConceptName {
        o.interner_mut().intern_concept(name)
    }

    #[test]
    fn empty_ontology_has_no_absorbed_axioms() {
        let o = Ontology::new();
        let r = AbsorptionPass::extract(&o);
        assert!(r.binary_supers.is_empty());
        assert!(r.binary_unsat.is_empty());
        assert!(r.absorbed_axiom_ids.is_empty());
    }

    #[test]
    fn named_subclass_axiom_is_absorbed() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let aid = o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.binary_subsumed(a, b));
        assert!(r.absorbs(aid));
    }

    #[test]
    fn intersection_rhs_with_named_conjuncts_is_absorbed() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::and([Concept::named(b), Concept::named(c)]),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.binary_subsumed(a, b));
        assert!(r.binary_subsumed(a, c));
        assert!(r.absorbs(aid));
    }

    #[test]
    fn intersection_rhs_with_existential_is_not_fully_absorbed() {
        // `A ⊑ B ⊓ ∃R.C` — the named B gets a told-super, but the
        // existential still needs the clausifier. Whole axiom is NOT
        // marked absorbed.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::and([
                Concept::named(b),
                Concept::exists(Role::Atomic(r_role), Concept::named(c)),
            ]),
        ));
        let r = AbsorptionPass::extract(&o);
        // The named-to-named edge is still picked up.
        assert!(r.binary_subsumed(a, b));
        // But the axiom isn't absorbed in full.
        assert!(!r.absorbs(aid));
    }

    #[test]
    fn bottom_rhs_marks_unsatisfiable() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let aid = o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Bottom));
        let r = AbsorptionPass::extract(&o);
        assert!(r.binary_unsatisfiable(a));
        assert!(r.absorbs(aid));
    }

    #[test]
    fn top_rhs_is_tautology_and_absorbed() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let aid = o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::Top));
        let r = AbsorptionPass::extract(&o);
        // No told-super edge — A ⊑ ⊤ is vacuous.
        assert!(r.binary_supers.get(&a).is_none_or(|s| s.is_empty()));
        // Still marked absorbed because nothing useful needs to be
        // clausified.
        assert!(r.absorbs(aid));
    }

    #[test]
    fn role_absorption_recognises_exists_named_to_named() {
        // `∃R.A ⊑ B` — Phase 13/6 role absorption: the binary table
        // can't help (LHS is non-atomic), but role absorption picks
        // it up and stores `(A → B)` under role R, plus the reverse
        // index `(R, B)` under trigger A.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r_role), Concept::named(a)),
            Concept::named(b),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.role_absorption_for(r_role), &[(a, b)]);
        assert_eq!(r.role_absorption_for_concept(a), &[(r_role, b)]);
    }

    #[test]
    fn exists_top_subclass_is_absorbed_as_domain() {
        let mut o = Ontology::new();
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::Top),
            Concept::and([Concept::named(b), Concept::named(c)]),
        ));

        let result = AbsorptionPass::extract(&o);

        assert!(result.absorbs(aid));
        assert_eq!(
            result.domain_of(role),
            &[Concept::named(b), Concept::named(c)]
        );
        assert_eq!(result.domain_source(role, &Concept::named(b)), Some(aid));
        assert!(result.role_absorption_for(role).is_empty());
    }

    #[test]
    fn inverse_exists_top_subclass_is_absorbed_as_range() {
        let mut o = Ontology::new();
        let b = cn(&mut o, "B");
        let role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Inverse(role), Concept::Top),
            Concept::named(b),
        ));

        let result = AbsorptionPass::extract(&o);

        assert!(result.absorbs(aid));
        assert_eq!(result.range_of(role), &[Concept::named(b)]);
        assert_eq!(result.range_source(role, &Concept::named(b)), Some(aid));
        assert!(result.role_absorption_inverse_for(role).is_empty());
    }

    #[test]
    fn role_absorption_splits_intersection_rhs() {
        // `∃R.A ⊑ B ⊓ C` — split into two role-absorption rules.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(r_role), Concept::named(a)),
            Concept::and([Concept::named(b), Concept::named(c)]),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        let pairs = r.role_absorption_for(r_role);
        assert!(pairs.contains(&(a, b)));
        assert!(pairs.contains(&(a, c)));
        assert_eq!(pairs.len(), 2);
    }

    #[test]
    fn role_absorption_skips_complex_inner() {
        // `∃R.(A ⊓ B) ⊑ C` — inner is complex; role absorption
        // bows out and the axiom falls through to the generic
        // clause path.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::exists(
                Role::Atomic(r_role),
                Concept::and([Concept::named(a), Concept::named(b)]),
            ),
            Concept::named(c),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(!r.absorbs(aid));
    }

    #[test]
    fn role_absorption_inverse_recognises_exists_named_to_named() {
        // `∃R⁻.A ⊑ B` — inverse-role absorption.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Inverse(r_role), Concept::named(a)),
            Concept::named(b),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.role_absorption_inverse_for(r_role), &[(a, b)]);
        assert_eq!(r.role_absorption_inverse_for_concept(a), &[(r_role, b)]);
        // Cross-check: the atomic table is unaffected.
        assert!(r.role_absorption_for(r_role).is_empty());
        assert!(r.role_absorption_for_concept(a).is_empty());
    }

    #[test]
    fn role_absorption_sources_preserve_direction_conjuncts_and_first_source() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let role = o.interner_mut().intern_role("R");
        let atomic = o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::named(a)),
            Concept::and([Concept::named(b), Concept::named(c)]),
        ));
        let inverse = o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Inverse(role), Concept::named(a)),
            Concept::named(b),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::exists(Role::Atomic(role), Concept::named(a)),
            Concept::named(b),
        ));
        let result = AbsorptionPass::extract(&o);
        assert_eq!(
            result.role_absorption_source(Role::Atomic(role), a, b),
            Some(atomic)
        );
        assert_eq!(
            result.role_absorption_source(Role::Atomic(role), a, c),
            Some(atomic)
        );
        assert_eq!(
            result.role_absorption_source(Role::Inverse(role), a, b),
            Some(inverse)
        );
        assert_eq!(
            result.role_absorption_source(Role::Inverse(role), a, c),
            None
        );
        assert_eq!(result.role_absorption_source(Role::Top, a, b), None);
        // Attribution must not deduplicate the existing rule lists.
        assert_eq!(result.role_absorption_for(role).len(), 3);
        assert_eq!(result.role_absorption_inverse_for(role), &[(a, b)]);
    }

    #[test]
    fn equivalence_with_named_parts_is_fully_absorbed() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let aid = o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        let r = AbsorptionPass::extract(&o);
        assert!(r.binary_subsumed(a, b));
        assert!(r.binary_subsumed(b, a));
        assert!(r.absorbs(aid));
    }

    #[test]
    fn binary_closure_includes_transitive_supers() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.binary_subsumed(a, c));
    }

    #[test]
    fn reflexivity_holds_universally() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let r = AbsorptionPass::extract(&o);
        // Reflexive even when A doesn't appear in any axiom.
        assert!(r.binary_subsumed(a, a));
    }

    // ---------- Phase 13/2 — domain absorption ----------------------

    #[test]
    fn domain_axiom_is_absorbed_per_role() {
        let mut o = Ontology::new();
        let person = cn(&mut o, "Person");
        let has_friend = o.interner_mut().intern_role("hasFriend");
        let aid = o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Atomic(has_friend),
            Concept::named(person),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        let dom = r.domain_of(has_friend);
        assert_eq!(dom.len(), 1);
        assert!(matches!(dom[0], Concept::Named(_)));
    }

    #[test]
    fn inverse_role_domain_rewrites_to_range() {
        // Phase 13/19: `Domain(R⁻, C)` ≡ `Range(R, C)`. The
        // absorption pass routes inverse-role domain into the range
        // bucket so the existing chunk-3 hook injects C on edge
        // targets.
        let mut o = Ontology::new();
        let person = cn(&mut o, "Person");
        let has_friend = o.interner_mut().intern_role("hasFriend");
        let aid = o.add_axiom(Axiom::ObjectPropertyDomain(
            Role::Inverse(has_friend),
            Concept::named(person),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        // Stored under the range bucket of the atomic role.
        let range = r.range_of(has_friend);
        assert_eq!(range.len(), 1);
        assert!(matches!(range[0], Concept::Named(_)));
        // Domain bucket of the atomic role is empty.
        assert!(r.domain_of(has_friend).is_empty());
    }

    #[test]
    fn inverse_role_range_rewrites_to_domain() {
        // Mirror of the above: `Range(R⁻, C)` ≡ `Domain(R, C)`.
        let mut o = Ontology::new();
        let person = cn(&mut o, "Person");
        let has_friend = o.interner_mut().intern_role("hasFriend");
        let aid = o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Inverse(has_friend),
            Concept::named(person),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        let domain = r.domain_of(has_friend);
        assert_eq!(domain.len(), 1);
        assert!(matches!(domain[0], Concept::Named(_)));
        assert!(r.range_of(has_friend).is_empty());
    }

    #[test]
    fn domain_range_sources_follow_inverse_routing_and_keep_first_source() {
        let mut o = Ontology::new();
        let a = Concept::named(cn(&mut o, "A"));
        let b = Concept::named(cn(&mut o, "B"));
        let c = Concept::named(cn(&mut o, "C"));
        let d = Concept::named(cn(&mut o, "D"));
        let role = o.interner_mut().intern_role("R");
        let domain = o.add_axiom(Axiom::ObjectPropertyDomain(Role::Atomic(role), a.clone()));
        let inverse_range = o.add_axiom(Axiom::ObjectPropertyRange(Role::Inverse(role), b.clone()));
        let range = o.add_axiom(Axiom::ObjectPropertyRange(Role::Atomic(role), c.clone()));
        let inverse_domain =
            o.add_axiom(Axiom::ObjectPropertyDomain(Role::Inverse(role), d.clone()));
        // Equivalent later sources must not replace earlier provenance.
        o.add_axiom(Axiom::ObjectPropertyRange(Role::Inverse(role), a.clone()));
        o.add_axiom(Axiom::ObjectPropertyDomain(Role::Inverse(role), c.clone()));
        let result = AbsorptionPass::extract(&o);
        assert_eq!(result.domain_source(role, &a), Some(domain));
        assert_eq!(result.domain_source(role, &b), Some(inverse_range));
        assert_eq!(result.range_source(role, &c), Some(range));
        assert_eq!(result.range_source(role, &d), Some(inverse_domain));
        assert_eq!(result.domain_source(role, &c), None);
        assert_eq!(result.range_source(role, &a), None);
        assert_eq!(result.domain_of(role), &[a.clone(), b, a]);
        assert_eq!(result.range_of(role), &[c.clone(), d, c]);
    }

    // ---------- Phase 13/3 — range absorption -----------------------

    #[test]
    fn range_axiom_is_absorbed_per_role() {
        let mut o = Ontology::new();
        let cheese = cn(&mut o, "Cheese");
        let has_topping = o.interner_mut().intern_role("hasTopping");
        let aid = o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(has_topping),
            Concept::named(cheese),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.range_of(has_topping).len(), 1);
    }

    #[test]
    fn multiple_range_axioms_accumulate() {
        let mut o = Ontology::new();
        let cheese = cn(&mut o, "Cheese");
        let edible = cn(&mut o, "Edible");
        let has_topping = o.interner_mut().intern_role("hasTopping");
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(has_topping),
            Concept::named(cheese),
        ));
        o.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(has_topping),
            Concept::named(edible),
        ));
        let r = AbsorptionPass::extract(&o);
        assert_eq!(r.range_of(has_topping).len(), 2);
    }

    // ---------- Phase 13/4 — nominal absorption ---------------------

    #[test]
    fn nominal_subclass_axiom_is_absorbed() {
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let person = cn(&mut o, "Person");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::named(person),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        let seeds = r.nominal_seeds(alice).expect("seeds present");
        assert!(seeds.contains(&person));
    }

    #[test]
    fn nominal_subclass_with_intersection_collects_each_named_conjunct() {
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let person = cn(&mut o, "Person");
        let mortal = cn(&mut o, "Mortal");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::and([Concept::named(person), Concept::named(mortal)]),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        let seeds = r.nominal_seeds(alice).expect("seeds present");
        assert!(seeds.contains(&person));
        assert!(seeds.contains(&mortal));
    }

    #[test]
    fn nominal_sources_keep_first_source_and_partially_absorbed_conjuncts() {
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let person = cn(&mut o, "Person");
        let mortal = cn(&mut o, "Mortal");
        let researcher = cn(&mut o, "Researcher");
        let role = o.interner_mut().intern_role("R");
        let first = o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::and([Concept::named(person), Concept::named(mortal)]),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::named(person),
        ));
        let partial = o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::and([
                Concept::named(researcher),
                Concept::exists(Role::Atomic(role), Concept::named(person)),
            ]),
        ));
        let result = AbsorptionPass::extract(&o);
        assert!(result.absorbs(first));
        assert!(!result.absorbs(partial));
        assert_eq!(result.nominal_source(alice, person), Some(first));
        assert_eq!(result.nominal_source(alice, mortal), Some(first));
        assert_eq!(result.nominal_source(alice, researcher), Some(partial));
        assert_eq!(result.nominal_source(bob, person), None);
        assert!(result.nominal_seeds(alice).unwrap().contains(&researcher));
    }

    // ---------- Phase 13/5 — priority order -------------------------

    #[test]
    fn nominal_priority_wins_over_binary_when_lhs_is_nominal() {
        // `{a} ⊑ Person` could be absorbed via nominal seeds (better)
        // OR could fall through to a Horn clause `Nominal(a) → Person`
        // (worse). The nominal path must win.
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let person = cn(&mut o, "Person");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::named(person),
        ));
        let r = AbsorptionPass::extract(&o);
        // Nominal path took the axiom.
        assert!(r.absorbs(aid));
        assert!(r.nominal_seeds(alice).is_some_and(|s| s.contains(&person)));
        // Binary path did NOT also pick it up — nominals don't have
        // ConceptName ids, so binary_supers stays empty for this case.
        assert!(r.binary_supers.is_empty());
    }

    #[test]
    fn absorption_ratio_on_existentials_toy_has_at_least_some_absorbed_axioms() {
        // Sanity check on the workspace's existentials-toy: the
        // ontology has at least one ClassAssertion-shaped axiom that
        // can't absorb, plus several SubClassOf axioms with named
        // RHSs that can. The bench gate is "absorption recognises
        // SOMETHING on a real fixture" — we don't pin a specific
        // ratio because that would couple this test to the fixture
        // contents.
        let mut o = Ontology::new();
        let person = cn(&mut o, "Person");
        let mortal = cn(&mut o, "Mortal");
        let agent = cn(&mut o, "Agent");
        // 3 absorbable axioms.
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(mortal),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::named(agent),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(agent),
            Concept::named(mortal),
        ));
        // 1 non-absorbable axiom (existential RHS).
        let r_role = o.interner_mut().intern_role("knows");
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::exists(Role::Atomic(r_role), Concept::named(person)),
        ));

        let r = AbsorptionPass::extract(&o);
        let total = o.len();
        let absorbed = r.absorbed_axiom_ids.len();
        // 3 of 4 absorbable.
        assert_eq!(absorbed, 3, "expected 3 of {total} absorbed");
        let ratio = absorbed as f64 / total as f64;
        assert!(ratio > 0.5, "absorption ratio = {ratio}");
    }

    // ---------- Phase 13 int.3 — clause-count integration ----------

    #[test]
    fn clausifier_skip_drops_clauses_for_absorbed_axioms() {
        use crate::Clausifier;
        // Construct a tiny ontology with a mix of absorbable and
        // non-absorbable axioms, then compare the clause counts
        // produced with and without absorption guidance.
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let person = cn(&mut o, "Person");
        let mortal = cn(&mut o, "Mortal");
        let knows = o.interner_mut().intern_role("knows");
        // Three nominal-LHS axioms (absorbable; safe to skip).
        o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::named(person),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::named(mortal),
        ));
        o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::and([Concept::named(person), Concept::named(mortal)]),
        ));
        // One existential-RHS subclass (not absorbable).
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(person),
            Concept::exists(Role::Atomic(knows), Concept::named(person)),
        ));

        let absorption = AbsorptionPass::extract(&o);
        let baseline = Clausifier::clausify(o.clone()).clauses.len();
        let (with_skip, _) = Clausifier::clausify_with_state_and_absorption(o, Some(&absorption));
        let with_skip = with_skip.clauses.len();
        assert!(
            with_skip < baseline,
            "absorption-guided skip must drop at least one clause; \
             baseline={baseline}, with_skip={with_skip}"
        );
    }

    #[test]
    fn nominal_subclass_with_existential_rhs_is_not_absorbed() {
        let mut o = Ontology::new();
        let alice = o.interner_mut().intern_individual("alice");
        let person = cn(&mut o, "Person");
        let knows = o.interner_mut().intern_role("knows");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::nominal(alice),
            Concept::exists(Role::Atomic(knows), Concept::named(person)),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(!r.absorbs(aid));
        // No nominal seeds either — the recurse helper bails on
        // existentials.
        assert!(r.nominal_seeds(alice).is_none());
    }

    // ---------- Phase 13/7 — disjointness absorption ----------------

    #[test]
    fn disjoint_classes_with_named_pair_is_absorbed() {
        // `DisjointClasses(A, B)` with both parts named.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let aid = o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert!(r.is_disjoint_pair(a, b));
        assert!(r.is_disjoint_pair(b, a));
        assert_eq!(r.disjoint_pair_axiom(a, b), Some(aid));
        // Symmetric reverse-index lookup: each side reports the other
        // as a partner.
        assert_eq!(
            r.disjoint_partners_of(a)
                .map(|s| s.iter().copied().collect::<BTreeSet<_>>()),
            Some(BTreeSet::from([b]))
        );
        assert_eq!(
            r.disjoint_partners_of(b)
                .map(|s| s.iter().copied().collect::<BTreeSet<_>>()),
            Some(BTreeSet::from([a]))
        );
    }

    #[test]
    fn disjoint_classes_with_non_named_part_falls_through() {
        // `DisjointClasses(A, ∃R.X)` — second part is non-named, so
        // the absorption pass leaves it for the clausifier.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let x = cn(&mut o, "X");
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::exists(Role::Atomic(r_role), Concept::named(x)),
        ]));
        let r = AbsorptionPass::extract(&o);
        assert!(!r.absorbs(aid));
        assert!(r.disjoint_partners_of(a).is_none());
    }

    #[test]
    fn disjoint_classes_three_way_records_every_pair() {
        // `DisjointClasses(A, B, C)` ⟹ pairs (A,B), (A,C), (B,C).
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let aid = o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
            Concept::named(c),
        ]));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert!(r.is_disjoint_pair(a, b));
        assert!(r.is_disjoint_pair(a, c));
        assert!(r.is_disjoint_pair(b, c));
        // Each concept's partner set covers the other two.
        assert_eq!(r.disjoint_partners_of(a).unwrap().len(), 2);
        assert_eq!(r.disjoint_partners_of(b).unwrap().len(), 2);
        assert_eq!(r.disjoint_partners_of(c).unwrap().len(), 2);
    }

    #[test]
    fn subclass_of_named_intersection_to_bottom_is_absorbed() {
        // `A ⊓ B ⊑ ⊥` — direct disjointness via SubClassOf encoding.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(a), Concept::named(b)]),
            Concept::Bottom,
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert!(r.is_disjoint_pair(a, b));
    }

    #[test]
    fn subclass_of_ternary_named_intersection_to_bottom_is_not_absorbed_as_pairwise() {
        // `A ⊓ B ⊓ C ⊑ ⊥` does NOT entail pairwise disjointness (`A ⊓ B` stays
        // satisfiable), so it must NOT be absorbed into `disjoint_concept_pairs`.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(a), Concept::named(b), Concept::named(c)]),
            Concept::Bottom,
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(!r.absorbs(aid));
        assert!(!r.is_disjoint_pair(a, b));
        assert!(!r.is_disjoint_pair(a, c));
        assert!(!r.is_disjoint_pair(b, c));
    }

    #[test]
    fn subclass_of_intersection_with_complex_part_falls_through() {
        // `A ⊓ ∃R.X ⊑ ⊥` — second conjunct is complex, not absorbed.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let x = cn(&mut o, "X");
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SubClassOf(
            Concept::and([
                Concept::named(a),
                Concept::exists(Role::Atomic(r_role), Concept::named(x)),
            ]),
            Concept::Bottom,
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(!r.absorbs(aid));
        assert!(r.disjoint_partners_of(a).is_none());
    }

    #[test]
    fn redundant_disjointness_attributes_to_first_axiom() {
        // Both `DisjointClasses(A, B)` and the equivalent
        // `SubClassOf(A ⊓ B, ⊥)` are accepted; the per-pair source
        // attribution stays with the first declaration.
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let first_aid = o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
        ]));
        let second_aid = o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(a), Concept::named(b)]),
            Concept::Bottom,
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(first_aid));
        assert!(r.absorbs(second_aid));
        assert_eq!(r.disjoint_pair_axiom(a, b), Some(first_aid));
    }

    // ---------- Phase 13/8 — disjoint object-property absorption -----

    #[test]
    fn disjoint_object_properties_atomic_pair_is_absorbed() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let s_role = o.interner_mut().intern_role("S");
        let aid = o.add_axiom(Axiom::DisjointObjectProperties(vec![
            Role::Atomic(r_role),
            Role::Atomic(s_role),
        ]));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert!(r.is_disjoint_role_pair(r_role, s_role));
        assert!(r.is_disjoint_role_pair(s_role, r_role));
        assert_eq!(r.disjoint_role_pair_axiom(r_role, s_role), Some(aid));
        // Symmetric reverse-index lookup.
        assert_eq!(
            r.disjoint_role_partners_of(r_role)
                .map(|s| s.iter().copied().collect::<BTreeSet<_>>()),
            Some(BTreeSet::from([s_role]))
        );
        assert_eq!(
            r.disjoint_role_partners_of(s_role)
                .map(|s| s.iter().copied().collect::<BTreeSet<_>>()),
            Some(BTreeSet::from([r_role]))
        );
    }

    #[test]
    fn disjoint_object_properties_with_inverse_uses_cross_pair() {
        // Phase 13/14: `Disjoint(R, S⁻)` forbids `R(a, b) ∧ S(b, a)`.
        // Goes into the cross-direction table, not the same-direction
        // chunk-8 table.
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let s_role = o.interner_mut().intern_role("S");
        let aid = o.add_axiom(Axiom::DisjointObjectProperties(vec![
            Role::Atomic(r_role),
            Role::Inverse(s_role),
        ]));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        // Same-direction table is empty.
        assert!(r.disjoint_role_partners_of(r_role).is_none());
        // Cross-direction table has both directions of the pair.
        let r_cross = r.cross_disjoint_role_partners_of(r_role);
        assert_eq!(r_cross, &[(s_role, aid)]);
        let s_cross = r.cross_disjoint_role_partners_of(s_role);
        assert_eq!(s_cross, &[(r_role, aid)]);
    }

    #[test]
    fn disjoint_object_properties_three_way_records_every_pair() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let s_role = o.interner_mut().intern_role("S");
        let t_role = o.interner_mut().intern_role("T");
        let aid = o.add_axiom(Axiom::DisjointObjectProperties(vec![
            Role::Atomic(r_role),
            Role::Atomic(s_role),
            Role::Atomic(t_role),
        ]));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert!(r.is_disjoint_role_pair(r_role, s_role));
        assert!(r.is_disjoint_role_pair(r_role, t_role));
        assert!(r.is_disjoint_role_pair(s_role, t_role));
        assert_eq!(r.disjoint_role_partners_of(r_role).unwrap().len(), 2);
        assert_eq!(r.disjoint_role_partners_of(s_role).unwrap().len(), 2);
        assert_eq!(r.disjoint_role_partners_of(t_role).unwrap().len(), 2);
    }

    // ---------- Phase 13/9 — negative object-property assertion -----

    #[test]
    fn negative_object_property_assertion_is_absorbed() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let aid = o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(r_role),
            alice,
            bob,
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        let bucket = r.negative_object_assertions_for(r_role);
        assert_eq!(bucket, &[(alice, bob, aid)]);
    }

    #[test]
    fn negative_object_property_with_inverse_role_is_rewritten() {
        // Inverse-role negative assertion `¬R⁻(a, b)` rewrites to
        // `¬R(b, a)` during absorption — the existing per-role
        // bucket then catches the inverse case for free.
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let aid = o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Inverse(r_role),
            alice,
            bob,
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        // Stored as the rewritten `¬R(bob, alice)` triple.
        let bucket = r.negative_object_assertions_for(r_role);
        assert_eq!(bucket, &[(bob, alice, aid)]);
    }

    #[test]
    fn multiple_negative_assertions_accumulate_per_role() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let carol = o.interner_mut().intern_individual("carol");
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(r_role),
            alice,
            bob,
        ));
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(r_role),
            alice,
            carol,
        ));
        let r = AbsorptionPass::extract(&o);
        let bucket = r.negative_object_assertions_for(r_role);
        assert_eq!(bucket.len(), 2);
    }

    // ---------- Phase 13/10 — irreflexive / asymmetric --------------

    #[test]
    fn irreflexive_object_property_atomic_is_absorbed() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::IrreflexiveObjectProperty(Role::Atomic(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.irreflexive_role_axiom(r_role), Some(aid));
    }

    #[test]
    fn asymmetric_object_property_atomic_is_absorbed() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::AsymmetricObjectProperty(Role::Atomic(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.asymmetric_role_axiom(r_role), Some(aid));
    }

    #[test]
    fn irreflexive_object_property_inverse_is_rewritten_to_atomic() {
        // Phase 13/13: `Irreflexive(R⁻)` ≡ `Irreflexive(R)`. Stored
        // under the atomic role name with the original axiom id.
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::IrreflexiveObjectProperty(Role::Inverse(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.irreflexive_role_axiom(r_role), Some(aid));
    }

    // ---------- Phase 13/11 — functional / inverse-functional ------

    #[test]
    fn functional_object_property_atomic_is_absorbed() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.functional_role_axiom(r_role), Some(aid));
    }

    #[test]
    fn inverse_functional_object_property_atomic_is_absorbed() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.inverse_functional_role_axiom(r_role), Some(aid));
    }

    #[test]
    fn functional_inverse_is_rewritten_to_inverse_functional() {
        // Phase 13/13: `Functional(R⁻)` ≡ `InverseFunctional(R)`.
        // Stored under the inverse-functional bucket for the atomic
        // role name.
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::FunctionalObjectProperty(Role::Inverse(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.inverse_functional_role_axiom(r_role), Some(aid));
        // Not stored as functional — that would be wrong.
        assert_eq!(r.functional_role_axiom(r_role), None);
    }

    #[test]
    fn inverse_functional_inverse_is_rewritten_to_functional() {
        // Phase 13/13: `InverseFunctional(R⁻)` ≡ `Functional(R)`.
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Inverse(
            r_role,
        )));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.functional_role_axiom(r_role), Some(aid));
        assert_eq!(r.inverse_functional_role_axiom(r_role), None);
    }

    // ---------- Phase 13/12 — reflexive role self-loop --------------

    #[test]
    fn reflexive_object_property_atomic_is_absorbed() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert!(r.has_reflexive_roles());
        let collected: Vec<_> = r.reflexive_roles_iter().collect();
        assert_eq!(collected, vec![(r_role, aid)]);
    }

    #[test]
    fn symmetric_object_property_atomic_is_absorbed() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SymmetricObjectProperty(Role::Atomic(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.symmetric_role_axiom(r_role), Some(aid));
    }

    #[test]
    fn sub_object_property_of_atomic_is_absorbed() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let s_role = o.interner_mut().intern_role("S");
        let aid = o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(Role::Atomic(r_role)),
            Role::Atomic(s_role),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        let supers = r.direct_role_supers_of(r_role);
        assert_eq!(supers, &[(s_role, aid)]);
        // Non-symmetric — S has no super.
        assert!(r.direct_role_supers_of(s_role).is_empty());
    }

    #[test]
    fn equivalent_object_properties_records_both_directions() {
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let s_role = o.interner_mut().intern_role("S");
        let aid = o.add_axiom(Axiom::EquivalentObjectProperties(vec![
            Role::Atomic(r_role),
            Role::Atomic(s_role),
        ]));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.direct_role_supers_of(r_role), &[(s_role, aid)]);
        assert_eq!(r.direct_role_supers_of(s_role), &[(r_role, aid)]);
    }

    #[test]
    fn inverse_object_properties_pair_is_absorbed() {
        // Phase 13/17: `InverseObjectProperties(R, S)` records the
        // pair bidirectionally so the hook fires from either edge.
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let s_role = o.interner_mut().intern_role("S");
        let aid = o.add_axiom(Axiom::InverseObjectProperties(
            Role::Atomic(r_role),
            Role::Atomic(s_role),
        ));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        let r_partners = r.inverse_role_partners_of(r_role);
        assert_eq!(r_partners, &[(s_role, aid)]);
        let s_partners = r.inverse_role_partners_of(s_role);
        assert_eq!(s_partners, &[(r_role, aid)]);
    }

    #[test]
    fn symmetric_object_property_inverse_is_rewritten_to_atomic() {
        // Phase 13/13 + /16: Symmetric(R⁻) ≡ Symmetric(R). Stored
        // under the atomic role name.
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::SymmetricObjectProperty(Role::Inverse(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert_eq!(r.symmetric_role_axiom(r_role), Some(aid));
    }

    #[test]
    fn reflexive_object_property_inverse_is_rewritten_to_atomic() {
        // Phase 13/13: `Reflexive(R⁻)` ≡ `Reflexive(R)` (R(x,x) ⟺
        // R⁻(x,x)). Stored under the atomic role name.
        let mut o = Ontology::new();
        let r_role = o.interner_mut().intern_role("R");
        let aid = o.add_axiom(Axiom::ReflexiveObjectProperty(Role::Inverse(r_role)));
        let r = AbsorptionPass::extract(&o);
        assert!(r.absorbs(aid));
        assert!(r.has_reflexive_roles());
        let collected: Vec<_> = r.reflexive_roles_iter().collect();
        assert_eq!(collected, vec![(r_role, aid)]);
    }

    #[test]
    fn has_key_explicit_subset_emits_named_merge_pair() {
        // HasKey(C, R) + C(a) + C(b) + R(a, x) + R(b, x)  ⊢  a = b.
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let r_role = o.interner_mut().intern_role("R");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let x = o.interner_mut().intern_individual("x");
        o.add_axiom(Axiom::HasKey(
            Concept::named(c),
            vec![Role::Atomic(r_role)],
            vec![],
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), b));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r_role), a, x));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r_role), b, x));

        let result = AbsorptionPass::extract(&o);
        let canonical = if a <= b { (a, b) } else { (b, a) };
        assert!(result.has_key_named_merges.contains(&canonical));
    }

    #[test]
    fn has_key_data_property_subset_emits_merge() {
        // HasKey(C, [], P) with shared P-value triggers merge.
        use sroiq_syntax::datatype::Literal;
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let p = o.interner_mut().intern_data_property("ssn");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let lit = Literal::int_literal("12345");
        o.add_axiom(Axiom::HasKey(Concept::named(c), vec![], vec![p]));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), b));
        o.add_axiom(Axiom::DataPropertyAssertion(p, a, lit.clone()));
        o.add_axiom(Axiom::DataPropertyAssertion(p, b, lit));

        let result = AbsorptionPass::extract(&o);
        let canonical = if a <= b { (a, b) } else { (b, a) };
        assert!(result.has_key_named_merges.contains(&canonical));
    }

    #[test]
    fn has_key_no_shared_witness_does_not_merge() {
        // C(a) + C(b) + R(a, x) + R(b, y) — different witnesses, no
        // merge.
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let r_role = o.interner_mut().intern_role("R");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let x = o.interner_mut().intern_individual("x");
        let y = o.interner_mut().intern_individual("y");
        o.add_axiom(Axiom::HasKey(
            Concept::named(c),
            vec![Role::Atomic(r_role)],
            vec![],
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), b));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r_role), a, x));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r_role), b, y));

        let result = AbsorptionPass::extract(&o);
        assert!(result.has_key_named_merges.is_empty());
    }

    #[test]
    fn has_key_only_one_class_member_no_merge() {
        // No pair → no merge possible.
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let r_role = o.interner_mut().intern_role("R");
        let a = o.interner_mut().intern_individual("a");
        let x = o.interner_mut().intern_individual("x");
        o.add_axiom(Axiom::HasKey(
            Concept::named(c),
            vec![Role::Atomic(r_role)],
            vec![],
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r_role), a, x));

        let result = AbsorptionPass::extract(&o);
        assert!(result.has_key_named_merges.is_empty());
    }

    #[test]
    fn has_key_inverse_role_uses_shared_predecessor() {
        // HasKey(C, R⁻) means agreement on incoming R-edges:
        // R(x, a) ∧ R(x, b) ⊢ a = b for a, b ∈ C.
        let mut o = Ontology::new();
        let c = cn(&mut o, "C");
        let r_role = o.interner_mut().intern_role("R");
        let a = o.interner_mut().intern_individual("a");
        let b = o.interner_mut().intern_individual("b");
        let x = o.interner_mut().intern_individual("x");
        o.add_axiom(Axiom::HasKey(
            Concept::named(c),
            vec![Role::Inverse(r_role)],
            vec![],
        ));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), a));
        o.add_axiom(Axiom::ClassAssertion(Concept::named(c), b));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r_role), x, a));
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r_role), x, b));

        let result = AbsorptionPass::extract(&o);
        let canonical = if a <= b { (a, b) } else { (b, a) };
        assert!(result.has_key_named_merges.contains(&canonical));
    }

    #[test]
    fn tautological_top_superproperty_does_not_require_role_path_clauses() {
        let mut o = Ontology::new();
        let r = o.interner_mut().intern_role("R");
        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(Role::Atomic(r)),
            Role::Top,
        ));
        assert!(
            !AbsorptionPass::needs_role_path_clauses(&o),
            "SubObjectPropertyOf(R, owl:topObjectProperty) is a tautology"
        );

        o.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Role(Role::Top),
            Role::Atomic(r),
        ));
        assert!(
            AbsorptionPass::needs_role_path_clauses(&o),
            "SubObjectPropertyOf(owl:topObjectProperty, R) is non-tautological"
        );
    }
}
