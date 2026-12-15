//! Clausification: turn a normalised ontology into DL-clauses.
//!
//! Pipeline per axiom (PLAN §3, Phase 1):
//!
//! 1. NNF-normalise the axiom's concept positions.
//! 2. Convert the axiom into a "head expression" of the form `⊤ ⊑ E`.
//! 3. Run the structural transformer over `E` to flatten non-shallow
//!    subconcepts into fresh internal concept names.
//! 4. Emit one or more [`DlClause`]s. Top-level conjunctions split into
//!    multiple clauses; disjunctions become disjunctive head atoms.
//!
//! After every axiom is processed, definitional clauses are emitted for each
//! fresh name introduced by step 3. The forward direction of an existential
//! definition (`X ⊑ ∃R.A`) is intentionally **not** clausified — it is
//! handled by Phase 3+ tableau rules consulting the [`Definition`] table.
//!
//! # Output
//!
//! [`Clausification`] holds:
//! - the (possibly extended) interner,
//! - all DL-clauses,
//! - the definition table for fresh names,
//! - per-fresh-name source attribution for proofs.

use crate::absorption::AbsorptionResult;
use crate::nnf::{NnfError, simplify};
use crate::structural::{Definition, StructuralTransformer};
use smallvec::SmallVec;
use sroiq_syntax::{
    Atom, Axiom, AxiomId, ClauseId, Concept, ConceptName, DlClause, DlSafeRule, FxMap, FxSet,
    IndividualName, Interner, MAX_DL_SAFE_RULE_VARS, Ontology, Polarity, Role, Term,
};

/// Phase 13 int.3 — classify whether an axiom is safe to skip given
/// the int.2 tableau hooks that reproduce its derivations.
///
/// Returns `true` iff the clausifier may safely skip emitting clauses
/// for `axiom` because the absorption pass marked it absorbed AND the
/// tableau-side seeds (`seed_nominals` nominal injection,
/// `seed_unit_clauses` domain / range injection) reproduce the labels
/// at init / edge time.
///
/// Binary subsumption (`A ⊑ B` with named LHS) is NOT skipped here
/// even though `propagate_binary_closure` propagates the labels at
/// runtime: empirical conformance testing on the pizza fixture
/// (2026-05-04) showed that skipping binary clauses while keeping
/// the propagation hook on loses some derivations
/// (e.g. `AmericanHot ⊑ CheesyPizza` via the
/// `Mozz ⊑ CheeseTopping ⊓ ∃hT.Cheese` chain). Diagnosis is open;
/// in the meantime the hook + clauses run together (correct but
/// redundant) and the bench-driven 40% clause-reduction claim awaits
/// the missing-derivation root cause. See PLAN.md §13 int.3 binary
/// slice for the next-session debug plan.
fn safe_to_skip(axiom: &Axiom) -> bool {
    match axiom {
        // Nominal absorption: `{a} ⊑ X` produces seed labels at init
        // time via `seed_nominals`. Safe to drop the clause.
        Axiom::SubClassOf(Concept::Nominal(_), _) => true,
        // Phase 13/6 — role absorption: `∃R.A ⊑ X` (atomic R, named
        // inner) and the follow-up `∃R⁻.A ⊑ X` (inverse R). The
        // tableau fires both directions of each rule (edge-add hook
        // walks source / target labels per-direction; concept-add
        // hook walks incoming and outgoing edges) so the clause is
        // redundant. The companion `absorbed_axiom_ids` gate at the
        // call site ensures we only skip when the absorption pass
        // actually accepted this axiom and verified that the RBox hooks
        // materialize every inferred edge. Otherwise the general clause
        // remains available for role-automaton propagation. The wide
        // `Concept::Exists` shape match is OK because non-absorbed shapes (e.g.,
        // complex inner concept, nominal inner) won't be in the
        // skip set.
        Axiom::SubClassOf(Concept::Exists(Role::Atomic(_) | Role::Inverse(_), _), _) => true,
        // Phase 13/7 — disjointness absorption. Two shapes are
        // recognised by `AbsorptionPass`: `DisjointClasses(...)` over
        // named concepts, and direct `SubClassOf(A ⊓ B, ⊥)`. The
        // tableau's reactive concept-add hook fires `⊥` immediately
        // when the second member of a disjoint pair lands on a node
        // that already holds the first, so the 2-body Horn clash
        // clause `body=[A(x), B(x)] head=[]` is redundant. The wide
        // shape match here is OK because the `absorbed_axiom_ids`
        // gate at the call site only includes axioms the absorption
        // pass actually accepted.
        Axiom::DisjointClasses(_) => true,
        Axiom::SubClassOf(Concept::And(_), Concept::Bottom) => true,
        // Atomic domain / range fillers are reproduced directly by the
        // tableau's edge hook. Complex fillers need structural names and
        // disjunctive/quantified expansion, so keep those in the generic
        // clausifier as Top subclass restrictions (see `clausify_axiom`).
        Axiom::ObjectPropertyDomain(_, Concept::Named(_))
        | Axiom::ObjectPropertyRange(_, Concept::Named(_)) => true,
        // Phase 10 chunk 7 — data property axioms are handled by the
        // tableau-side absorption hooks (domain/range/functional/sub/
        // disjoint). Safe to drop; clausifier already produces no
        // clauses for them.
        Axiom::DataPropertyDomain(_, Concept::Named(_))
        | Axiom::DataPropertyRange(_, _)
        | Axiom::FunctionalDataProperty(_)
        | Axiom::SubDataPropertyOf(_, _)
        | Axiom::EquivalentDataProperties(_)
        | Axiom::DisjointDataProperties(_) => true,
        _ => false,
    }
}

/// Final output of clausification.
#[derive(Debug)]
pub struct Clausification {
    pub interner: Interner,
    pub clauses: Vec<DlClause>,
    pub definitions: FxMap<ConceptName, Definition>,
    pub definition_sources: FxMap<ConceptName, AxiomId>,
    /// First representation miss. Partial clauses cannot justify a verdict.
    pub normalization_error: Option<(AxiomId, NnfError)>,
}

impl Clausification {
    pub fn clause(&self, id: ClauseId) -> Option<&DlClause> {
        self.clauses.get(id.as_u32() as usize)
    }

    /// Tear off the clausifier's rebuildable state: the [`Interner`] and
    /// a partial [`StructuralTransformer`] (definitions + sources, but
    /// **without** the deduplication cache — the cache is dropped by
    /// the eager [`Clausifier::clausify`] path).
    ///
    /// # Cache caveat
    ///
    /// Without the cache, a `resume`d clausifier that re-encounters a
    /// complex subconcept (e.g. `∃R.A`) which the base ontology already
    /// flattened into a fresh name will mint a **different** fresh name
    /// for it. That's safe (sound and complete — fresh names are still
    /// monotonically increasing), but it means you do not get
    /// byte-identical behaviour to "clausify the union from scratch"
    /// when the augmentation shares non-literal subconcepts with the
    /// base.
    ///
    /// For the byte-identical property — and for Phase 12's
    /// `extend_with_augmentation` path — use
    /// [`Clausifier::clausify_with_state`], which preserves the full
    /// cache, instead.
    pub fn into_state(self) -> ClausifierState {
        let Self {
            interner,
            clauses: _,
            definitions,
            definition_sources,
            normalization_error,
        } = self;
        ClausifierState {
            normalization_error,
            interner,
            transformer: StructuralTransformer::from_parts(
                FxMap::default(),
                definitions,
                definition_sources,
            ),
        }
    }

    /// Like [`Clausification::into_state`] but borrows. Clones the
    /// interner and transformer state — `O(|interner| + |defs|)`.
    /// Same cache caveat as [`Self::into_state`].
    pub fn snapshot_state(&self) -> ClausifierState {
        ClausifierState {
            normalization_error: self.normalization_error,
            interner: self.interner.clone(),
            transformer: StructuralTransformer::from_parts(
                FxMap::default(),
                self.definitions.clone(),
                self.definition_sources.clone(),
            ),
        }
    }
}

/// Snapshot of the clausifier's mutable state — interner + structural
/// transformer (cache + definitions + sources). Phase 12 augmentation
/// path: tear this off a base [`Clausification`] (or pull it out of a
/// [`CompiledOntology`]'s internals) and feed it back to
/// [`Clausifier::resume`] to clausify additional axioms against the
/// same fresh-name space.
///
/// Cheap to clone (~`O(|cache| + |defs|)`); intended to be cloned
/// once per augmentation request, not per query.
#[derive(Clone, Debug)]
pub struct ClausifierState {
    pub interner: Interner,
    pub transformer: StructuralTransformer,
    pub normalization_error: Option<(AxiomId, NnfError)>,
}

impl ClausifierState {
    /// Construct a state from raw parts. Used by
    /// [`Clausifier::clausify_with_state`] to emit the full
    /// post-clausification snapshot (including cache).
    pub fn from_parts(interner: Interner, transformer: StructuralTransformer) -> Self {
        Self {
            interner,
            transformer,
            normalization_error: None,
        }
    }
}

/// Output of an incremental clausification ([`Clausifier::finish`]).
///
/// The clauses are ADDITIONAL — produced by axioms added since
/// [`Clausifier::resume`] / [`Clausifier::new`] was called. The
/// caller is expected to concatenate these onto the base clauses (or
/// onto the absorbed clauses, in the case of
/// `CompiledOntology::extend_with_augmentation`).
///
/// `definitions_added` is the DELTA: definitions newly minted while
/// clausifying the extension axioms. Existing base definitions are
/// NOT re-emitted.
///
/// `state` is the updated state — interner + transformer — so the
/// caller can chain further extensions.
#[derive(Debug)]
pub struct ClausifierExtension {
    pub clauses: Vec<DlClause>,
    pub definitions_added: FxMap<ConceptName, Definition>,
    pub definition_sources_added: FxMap<ConceptName, AxiomId>,
    pub state: ClausifierState,
}

/// Driver state for clausifying an ontology.
#[derive(Debug)]
pub struct Clausifier<'a> {
    interner: Interner,
    transformer: StructuralTransformer,
    clauses: Vec<DlClause>,
    /// Optional absorption result used to skip redundant binary Horn clauses.
    absorption: Option<&'a AbsorptionResult>,
    /// Number of definition entries present at construction time
    /// (after [`Self::new`] / [`Self::with_interner`] this is 0; after
    /// [`Self::resume`] it is the size of the resumed state's
    /// definition map). Used by [`Self::finish`] to compute the
    /// definitions delta.
    base_definition_count: usize,
    normalization_error: Option<(AxiomId, NnfError)>,
    /// Private concept asserted exactly for named source individuals. DL-safe
    /// rule variables carry this atom as an additional body guard.
    dl_safe_named_guard: Option<ConceptName>,
    /// Enabled only after inspecting a complete RBox. Streaming/resumed
    /// clausification retains contrapositives because later role axioms are
    /// not available to establish complete positive recognition.
    positive_recognition_enabled: bool,
}

impl Default for Clausifier<'_> {
    fn default() -> Self {
        Self::with_interner(Interner::new())
    }
}

impl<'a> Clausifier<'a> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_interner(interner: Interner) -> Self {
        Self {
            interner,
            transformer: StructuralTransformer::new(),
            clauses: Vec::new(),
            absorption: None,
            base_definition_count: 0,
            normalization_error: None,
            dl_safe_named_guard: None,
            positive_recognition_enabled: false,
        }
    }

    /// Set the absorption result for this clausifier session. Redundant
    /// binary Horn clauses will be skipped if they are already handled
    /// by the tableau-side propagation hook.
    pub fn with_absorption(mut self, absorption: &'a AbsorptionResult) -> Self {
        self.absorption = Some(absorption);
        // Reserve all key names before flattening any equivalent expression;
        // nested definitions may allocate further normalization symbols.
        for (_, expected, iri, _) in &absorption.key_class_definitions {
            assert_eq!(
                self.interner.intern_private_concept(iri),
                *expected,
                "key class vocabularies diverged"
            );
        }
        for (source, name, _, class) in &absorption.key_class_definitions {
            self.emit_inclusion(*source, &Concept::Named(*name), class);
            // Express the reverse direction as a universal disjunction.
            // In particular, a complement class needs C or Key, rather than
            // a negative body literal that is invisible to positive matching.
            self.clausify_axiom(
                *source,
                Axiom::SubClassOf(
                    Concept::Top,
                    Concept::Or(vec![Concept::not(class.clone()), Concept::Named(*name)]),
                ),
            );
        }
        self
    }

    /// Resume clausification from a previous state. The clauses
    /// produced from this point on (drained via [`Self::finish`]) are
    /// **additional** — the caller is responsible for concatenating
    /// them onto the base clauses.
    ///
    /// Phase 12 augmentation path: pull a [`ClausifierState`] off a
    /// base [`Clausification`] (via [`Clausification::into_state`] /
    /// [`Clausification::snapshot_state`]), feed it here, call
    /// [`Self::add_axiom`] for each augmentation axiom, then
    /// [`Self::finish`] to drain the delta.
    ///
    /// # Determinism
    ///
    /// Two `resume(state)` calls with the same `state` followed by the
    /// same axiom sequence produce identical output (same clauses,
    /// same fresh-name ids, same definition keys).
    pub fn resume(state: ClausifierState) -> Self {
        let ClausifierState {
            interner,
            transformer,
            normalization_error,
        } = state;
        let base_definition_count = transformer.definitions().len();
        Self {
            interner,
            transformer,
            clauses: Vec::new(),
            absorption: None,
            base_definition_count,
            normalization_error,
            dl_safe_named_guard: None,
            positive_recognition_enabled: false,
        }
    }

    /// Consume an ontology and produce its clausification.
    pub fn clausify(ontology: Ontology) -> Clausification {
        let positive_recognition_enabled =
            !crate::absorption::AbsorptionPass::needs_role_path_clauses(&ontology);
        let (interner, axioms) = ontology.into_parts();
        let mut driver = Self::with_interner(interner);
        driver.positive_recognition_enabled = positive_recognition_enabled;

        for (i, axiom) in axioms.into_iter().enumerate() {
            let axiom_id =
                AxiomId::from_raw(u32::try_from(i).expect("ontology overflow (> 2^32 axioms)"));
            driver.clausify_top_level(axiom_id, axiom);
        }

        driver.emit_definition_clauses(0);

        let (definitions, definition_sources) = driver.transformer.into_parts();
        Clausification {
            interner: driver.interner,
            clauses: driver.clauses,
            definitions,
            definition_sources,
            normalization_error: driver.normalization_error,
        }
    }

    /// Like [`Self::clausify`] but additionally returns the full
    /// post-clausification [`ClausifierState`] (including the
    /// transformer's cache). Phase 12's augmentation path uses this
    /// to feed the cache into [`Self::resume`] without losing the
    /// "already minted a fresh name for this concept" memoisation.
    pub fn clausify_with_state(ontology: Ontology) -> (Clausification, ClausifierState) {
        Self::clausify_with_state_and_absorption(ontology, None)
    }

    /// Phase 13 int.3 — clausify with optional absorption guidance.
    /// When `absorption` is `Some`, the per-axiom dispatch consults
    /// [`AbsorptionResult::absorbs`] and skips emitting clauses for
    /// axioms whose runtime derivations are already reproduced by
    /// the tableau-side hooks (nominal seeds, domain / range
    /// injection on edge assertion). The skip set is restricted by
    /// [`safe_to_skip`] — binary subsumption stays clausified
    /// because the concept-add propagation hook hasn't landed yet.
    ///
    /// Equivalent to [`Self::clausify_with_state`] when `absorption`
    /// is `None`.
    pub fn clausify_with_state_and_absorption(
        ontology: Ontology,
        absorption: Option<&'a AbsorptionResult>,
    ) -> (Clausification, ClausifierState) {
        Self::clausify_with_state_and_absorption_ref(&ontology, absorption)
    }

    /// Reference-taking variant — lets the caller keep ownership of
    /// the source ontology (and share it via `Arc` with the
    /// reasoner's `source_ontology` snapshot) while still feeding
    /// the clausifier the input axioms. The interner is cloned
    /// because the clausifier mutates it (fresh names from
    /// definitions); this is much cheaper than the previous deep
    /// copy of the axiom vec.
    pub fn clausify_with_state_and_absorption_ref(
        ontology: &Ontology,
        absorption: Option<&'a AbsorptionResult>,
    ) -> (Clausification, ClausifierState) {
        Self::clausify_with_prepared_definitions_ref(ontology, absorption, FxMap::default())
    }

    /// Compile shallow conservative extension records without inventing source
    /// axiom IDs. Original equation premises are carried by SourceOrigins.
    /// Every definition name and payload ID must belong to this ontology's
    /// interner; callers retain responsibility for conservative freshness.
    pub fn clausify_with_prepared_definitions_ref(
        ontology: &Ontology,
        absorption: Option<&'a AbsorptionResult>,
        definitions: FxMap<ConceptName, Definition>,
    ) -> (Clausification, ClausifierState) {
        let interner = ontology.interner().clone();
        let axioms = ontology.axioms_slice();
        let axiom_count = axioms.len();
        let mut driver = Self::with_interner(interner);
        driver.positive_recognition_enabled =
            !crate::absorption::AbsorptionPass::needs_role_path_clauses(ontology);
        let sources = definitions
            .keys()
            .map(|&name| (name, AxiomId::from_raw(u32::MAX)))
            .collect();
        driver.transformer =
            StructuralTransformer::from_parts(FxMap::default(), definitions, sources);
        // Preserve both defining directions and the existing complex-LHS
        // recognition clauses. A Definition table alone has only forward
        // forall/counting execution. All reconstructed trees here are shallow.
        let prepared: Vec<_> = driver
            .transformer
            .definitions()
            .iter()
            .map(|(&name, definition)| (name, definition.clone()))
            .collect();
        // Key IDs were reserved against the input interner. Complementary
        // wrappers may allocate more slots, so install absorption first.
        if let Some(a) = absorption {
            driver = driver.with_absorption(a);
        }
        for (name, definition) in prepared {
            let expression = definition_expression(&definition, &driver.interner);
            let wrapper = Concept::Named(name);
            let conservative = AxiomId::from_raw(u32::MAX);
            driver.emit_inclusion(conservative, &wrapper, &expression);
            driver.emit_inclusion(conservative, &expression, &wrapper);
        }
        driver.clauses.reserve(axiom_count);

        for (i, axiom) in axioms.iter().enumerate() {
            let axiom_id =
                AxiomId::from_raw(u32::try_from(i).expect("ontology overflow (> 2^32 axioms)"));
            // Data domains are absorbed with their original concept payload.
            // A skipped rewrite must not skip its representation check too.
            if let Axiom::DataPropertyDomain(_, c) = axiom
                && let Err(error) = crate::nnf::check_nnf(c)
            {
                driver.normalization_error.get_or_insert((axiom_id, error));
            }
            if let Some(a) = absorption
                && a.absorbs(axiom_id)
                && safe_to_skip(axiom)
            {
                continue;
            }
            // Fast paths: ABox-shape axioms whose clausification is
            // a single ground atom and that don't need `nnf_axiom`,
            // `flatten_head`, or any transformer mutation. OWL2Bench-
            // DL is 99.99% these; complex axioms hit the cloning
            // slow path below.
            //
            // Tried parallel emit with par_iter().collect() — the
            // 350MB Vec<DlClause> materialization is bound by
            // allocator throughput and exceeded the per-axiom
            // sequential cost. Sequential wins here.
            match axiom {
                Axiom::ClassAssertion(Concept::Named(c), ind) => {
                    let head = SmallVec::from_iter([Atom::Concept {
                        c: *c,
                        polarity: Polarity::Pos,
                        x: Term::Ind(*ind),
                    }]);
                    driver.push_clause(axiom_id, SmallVec::new(), head, 0);
                }
                Axiom::ObjectPropertyAssertion(r, a, b) => {
                    let head = SmallVec::from_iter([Atom::Role {
                        r: *r,
                        x: Term::Ind(*a),
                        y: Term::Ind(*b),
                    }]);
                    driver.push_clause(axiom_id, SmallVec::new(), head, 0);
                }
                other => {
                    driver.clausify_top_level(axiom_id, other.clone());
                }
            }
        }

        driver.emit_definition_clauses(0);

        let interner = driver.interner;
        let transformer = driver.transformer;
        let clauses = driver.clauses;

        // Snapshot the transformer state for chaining BEFORE we
        // decompose it into definitions/sources for the
        // Clausification result.
        let state = ClausifierState {
            normalization_error: driver.normalization_error,
            interner: interner.clone(),
            transformer: transformer.clone(),
        };

        let (definitions, definition_sources) = transformer.into_parts();
        let clausification = Clausification {
            interner,
            clauses,
            definitions,
            definition_sources,
            normalization_error: driver.normalization_error,
        };
        (clausification, state)
    }

    /// Clausify a single axiom into the running clause buffer.
    ///
    /// Definitional clauses for any fresh names introduced by this
    /// axiom are NOT emitted yet — they are deferred until
    /// [`Self::finish`] so the caller sees a clean delta against the
    /// resumed state.
    ///
    /// The axiom's source [`AxiomId`] is taken from `source` —
    /// the caller controls it (Phase 12 uses a synthetic id distinct
    /// from any real ontology axiom).
    pub fn add_axiom(&mut self, source: AxiomId, axiom: Axiom) {
        self.clausify_top_level(source, axiom);
    }

    /// Drain the accumulated extra clauses + the delta of definitions
    /// minted since [`Self::resume`] (or [`Self::new`]). Returns a
    /// [`ClausifierExtension`] suitable for the Phase 12
    /// `extend_with_augmentation` path.
    ///
    /// Definitions present in the resumed state are NOT re-emitted —
    /// only the new ones contribute to `clauses` and to
    /// `definitions_added`.
    pub fn finish(mut self) -> ClausifierExtension {
        // Emit definition clauses for fresh names introduced AFTER
        // resume. Existing base definitions skip emission.
        self.emit_definition_clauses(self.base_definition_count);

        // Compute the delta of definitions / sources by taking the
        // tail of the FxMap past the base count. FxMap is insertion-
        // ordered (IndexMap) so this is well-defined: every
        // newly-inserted entry sits past the snapshot length.
        let total_defs = self.transformer.definitions().len();
        let mut definitions_added: FxMap<ConceptName, Definition> = FxMap::default();
        let mut definition_sources_added: FxMap<ConceptName, AxiomId> = FxMap::default();
        if total_defs > self.base_definition_count {
            for i in self.base_definition_count..total_defs {
                if let Some((&name, def)) = self.transformer.definitions().get_index(i) {
                    definitions_added.insert(name, def.clone());
                }
                if let Some((&name, &src)) = self.transformer.sources().get_index(i) {
                    definition_sources_added.insert(name, src);
                }
            }
        }

        let state = ClausifierState {
            normalization_error: self.normalization_error,
            interner: self.interner,
            transformer: self.transformer,
        };
        ClausifierExtension {
            clauses: self.clauses,
            definitions_added,
            definition_sources_added,
            state,
        }
    }

    // -------------------------------------------------------------- axiom

    fn emit_ground_class_assertion(&mut self, source: AxiomId, c: Concept, ind: IndividualName) {
        match c {
            Concept::Top => {}
            Concept::Bottom => {
                // Inconsistent ABox fact.
                self.push_clause(source, SmallVec::new(), SmallVec::new(), 0);
            }
            Concept::Named(_) | Concept::Nominal(_) | Concept::HasSelf(_) | Concept::Not(_) => {
                // Flattening leaves nominal and self literals (including
                // their negations) intact, just as it leaves named classes.
                let head = SmallVec::from_iter([literal_to_atom(c, Term::Ind(ind))]);
                self.push_clause(source, SmallVec::new(), head, 0);
            }
            Concept::And(parts) => {
                for p in parts {
                    self.emit_ground_class_assertion(source, p, ind);
                }
            }
            Concept::Or(parts) => {
                let mut head = SmallVec::new();
                for p in parts {
                    match p {
                        Concept::Top => return,
                        Concept::Bottom => {}
                        other => head.push(literal_to_atom(other, Term::Ind(ind))),
                    }
                }
                self.push_clause(source, SmallVec::new(), head, 0);
            }
            _ => unreachable!("complex concept in flatten_head output: {:?}", c),
        }
    }

    /// Emit a top-level inclusion `lhs ⊑ rhs` (one edge of an equivalence, or a
    /// user `SubClassOf` GCI), plus — when the LHS is a *complex* (non-literal)
    /// concept without complete positive recognition — its contrapositive
    /// `¬rhs ⊑ ¬lhs` (the recognition direction a forward-only name lacks).
    ///
    /// # Termination
    ///
    /// Reached for ORIGINAL top-level axioms only, via TWO call sites:
    /// [`Self::clausify_top_level`] (a top-level `SubClassOf`) and the
    /// `EquivalentClasses` arm of [`Self::clausify_axiom`] (itself entered from
    /// `clausify_top_level` for an original `EquivalentClasses`). It is NEVER
    /// reached from a *decomposed* axiom. The call graph is a DAG, so it cannot
    /// loop:
    ///
    /// ```text
    /// clausify_top_level ─┐
    ///                     ├─► emit_inclusion ─► clausify_axiom(SubClassOf …) ─► emit_horn_axiom
    /// clausify_axiom ─────┘   (EquivalentClasses arm)
    /// ```
    ///
    /// The load-bearing invariant is NOT "only called from `clausify_top_level`"
    /// (the `EquivalentClasses` arm is a legitimate second caller); it is that
    /// `emit_inclusion` only ever hands `clausify_axiom` a `SubClassOf` axiom,
    /// and `clausify_axiom`'s `SubClassOf` arm routes to `emit_horn_axiom` —
    /// never back to `emit_inclusion`. Since `emit_inclusion` never produces an
    /// `EquivalentClasses`, the one back-edge (`EquivalentClasses` →
    /// `emit_inclusion`) can't close into a cycle. The contrapositive is thus
    /// re-clausified through `clausify_axiom` exactly once (it does NOT
    /// re-contrapose), so a both-complex GCI like `∀R.C ⊑ ∃S.E` emits exactly
    /// one contrapositive and terminates. Regression:
    /// `case_h_both_complex_gci_terminates` in
    /// `sroiq-tableau/tests/forall_propagation_repro.rs`.
    ///
    /// # Why the contrapositive is needed (completeness)
    ///
    /// `D ≡ φ` entails `¬D ≡ ¬φ`, but the saturation engine is a
    /// forward-only Horn matcher with exact-polarity clause firing and
    /// no contrapositive inference. So for `Sup ≡ ∀R.C`, asserting the
    /// negative occurrence `¬Sup` (as the named-subsumption probe does)
    /// fires nothing: the recognition direction `∀R.C ⊑ Sup` is non-Horn
    /// and was only ever emitted forward (`Sup → 73cda`, `73cda → Sup`,
    /// `73cda ∧ R → C`). No clause derives `∃R.¬C` from `¬Sup`, so a node
    /// that semantically satisfies `∀R.C` is never recognised as `Sup`
    /// and the `¬Sup` clash never closes.
    ///
    /// Re-clausifying `¬rhs ⊑ ¬lhs` repairs this: `nnf_axiom` pushes
    /// `¬∀R.C` into `∃R.¬C`, which the structural transformer turns into
    /// a normal `Definition::Exists` handled by the existing ∃ tableau
    /// rule, yielding the missing `¬Sup ⊑ ∃R.¬C` clause.
    ///
    /// # Soundness
    ///
    /// The emitted axiom is a logically-entailed contrapositive of an
    /// equivalence direction the clausifier already asserts — it adds no
    /// new models, only inferences the forward search was missing. It
    /// never asserts a positive consequent on an unwarranted successor
    /// (the dangerous `φ ⊑ D` over-fire): it only produces a *negative*
    /// witness for an *already-present* negative literal.
    ///
    /// # Minimality
    ///
    /// The contrapositive is skipped for literal antecedents and positive
    /// antecedents built from conjunction, disjunction and object existentials.
    /// Those definitions already recognize membership from live facts, including
    /// nested nominal and self fillers. Negation, universals, cardinalities and
    /// data restrictions keep the conservative path. Private definition names
    /// are followed so a Boolean wrapper cannot hide an incomplete recognizer.
    /// A complete RBox scan must also establish that role edges are materialized;
    /// automaton-only paths retain contrapositives, as does streaming augmentation.
    ///
    /// The cost is therefore NOT zero, but tightly bounded: **one extra
    /// inclusion per *complex-LHS* GCI** (plus the fresh definitional names its
    /// NNF transform introduces, e.g. `¬∀R.C = ∃R.¬C`) — linear in the axiom
    /// count, never a blowup. Named-LHS axioms (`A ⊑ …`) — the overwhelmingly
    /// common shape, since a `Named` concept is a literal ([`Concept::is_literal`]
    /// = atomic ∨ negative-atomic) — add exactly the forward clause and no
    /// contrapositive.
    fn emit_inclusion(&mut self, source: AxiomId, lhs: &Concept, rhs: &Concept) {
        if has_universal_guard(lhs, false, self.transformer.definitions()) && !rhs.is_literal() {
            // A universal antecedent can hold vacuously without an explicit
            // wrapper label. If the consequent is also complex, its wrapper
            // need not be explicitly negated either: the usual forward and
            // contrapositive guards can both remain absent. Internalize this
            // GCI as a positive NNF obligation on every object instead.
            self.clausify_axiom(
                source,
                Axiom::SubClassOf(
                    Concept::Top,
                    Concept::or([Concept::not(lhs.clone()), rhs.clone()]),
                ),
            );
            return;
        }
        self.clausify_axiom(source, Axiom::SubClassOf(lhs.clone(), rhs.clone()));
        // The contrapositive `¬rhs ⊑ ¬lhs` is emitted only when the LHS is
        // complex and lacks complete positive recognition. A complex
        // LHS like `∀R.C` gets a forward-only definitional name, so a node that
        // satisfies it positively is never labelled, and `φ ⊑ D` never fires.
        // The contrapositive supplies the missing route (`¬D ⊑ ¬φ`, e.g.
        // `¬D ⊑ ∃R.¬C`). A complex *RHS* needs no contrapositive: it occurs
        // positively (a head), handled by forward expansion, and `∃`/`⊓`/`⊔`
        // definitions already emit both directions — so emitting `¬rhs ⊑ ¬lhs`
        // there would only inflate the clause set (and `¬∃R.C = ∀R.¬C` would
        // just relocate the same forward-only gap).
        if !(lhs.is_literal()
            || self.positive_recognition_enabled
                && has_positive_recognition(lhs, self.transformer.definitions()))
        {
            self.clausify_axiom(
                source,
                Axiom::SubClassOf(Concept::not(rhs.clone()), Concept::not(lhs.clone())),
            );
        }
    }

    /// Top-level axiom entry. Identical to [`Self::clausify_axiom`] except it
    /// routes a `SubClassOf` GCI through [`Self::emit_inclusion`] so a complex
    /// side lacking positive recognition also gets its entailed contrapositive — the recognition
    /// direction the forward-only Horn engine otherwise lacks for a complex LHS
    /// (e.g. `∀R.C ⊑ D` needs `¬D ⊑ ∃R.¬C`). Recursive / decomposed SubClassOf
    /// inside `clausify_axiom` deliberately does NOT take this path.
    fn clausify_top_level(&mut self, source: AxiomId, axiom: Axiom) {
        match axiom {
            Axiom::SubClassOf(sub, sup) => self.emit_inclusion(source, &sub, &sup),
            other => self.clausify_axiom(source, other),
        }
    }

    fn emit_horn_axiom(&mut self, source: AxiomId, body: Concept, head: Concept) {
        // Phase 13 int.3 — if this is a purely binary subsumption
        // (A ⊑ B) and we have an absorption result, check if it's
        // already handled by the hook.
        if let Some(a) = self.absorption
            && let Some(sub) = body.as_named()
            && let Some(sup) = head.as_named()
            && a.is_binary_edge(sub, sup)
        {
            return;
        }

        // First distribute conjunctions in the consequent and disjunctions in
        // the antecedent. Each resulting implication has a single clausal
        // consequent and conjunctive antecedent.
        match (body, head) {
            // A ⊑ B ⊓ C  => A ⊑ B and A ⊑ C
            (body, Concept::And(parts)) => {
                for p in parts {
                    self.emit_horn_axiom(source, body.clone(), p);
                }
            }
            // A ⊔ B ⊑ C  => A ⊑ C and B ⊑ C
            (Concept::Or(parts), head) => {
                for p in parts {
                    self.emit_horn_axiom(source, p, head.clone());
                }
            }
            (body, head) => {
                let (body, head) = move_negative_body_literals(body, head);
                self.emit_normalized_horn_axiom(source, body, head);
            }
        }
    }

    fn emit_normalized_horn_axiom(&mut self, source: AxiomId, body: Concept, head: Concept) {
        match (body, head) {
            // A ⊑ Top (Tautology)
            (_, Concept::Top) => {}
            // Bottom ⊑ A (Tautology)
            (Concept::Bottom, _) => {}
            // Top ⊑ A (Universal)
            (Concept::Top, head) => {
                self.emit_top_implies(source, head);
            }
            // A ⊑ Bottom (Clash)
            (body, Concept::Bottom) => {
                let body_atoms = self.flatten_body_to_atoms(body);
                self.push_clause(source, body_atoms, SmallVec::new(), 1);
            }
            // Literal body / literal or disjunctive head.
            (body, head) => {
                let body_atoms = self.flatten_body_to_atoms(body);
                let head_atoms = self.flatten_head_to_atoms(head);
                self.push_clause(source, body_atoms, head_atoms, 1);
            }
        }
    }

    fn flatten_body_to_atoms(&self, c: Concept) -> SmallVec<[Atom; 1]> {
        match c {
            Concept::And(parts) => parts
                .into_iter()
                .map(|p| literal_to_atom(p, Term::Var(0)))
                .collect(),
            literal => SmallVec::from_iter([literal_to_atom(literal, Term::Var(0))]),
        }
    }

    fn emit_role_triggered_filler(
        &mut self,
        source: AxiomId,
        role: sroiq_syntax::RoleName,
        target_var: Term,
        concept: Concept,
    ) {
        let nnf = simplify(concept);
        let flat = self
            .transformer
            .flatten_head(nnf, source, &mut self.interner);
        self.emit_role_triggered_flat_head(source, role, target_var, flat);
    }

    fn emit_role_triggered_flat_head(
        &mut self,
        source: AxiomId,
        role: sroiq_syntax::RoleName,
        target_var: Term,
        head: Concept,
    ) {
        match head {
            Concept::Top => {}
            Concept::Bottom => {
                let body = SmallVec::from_iter([Atom::Role {
                    r: Role::Atomic(role),
                    x: Term::Var(0),
                    y: Term::Var(1),
                }]);
                self.push_clause(source, body, SmallVec::new(), 2);
            }
            Concept::And(parts) => {
                for p in parts {
                    self.emit_role_triggered_flat_head(source, role, target_var, p);
                }
            }
            Concept::Or(parts) => {
                let body = SmallVec::from_iter([Atom::Role {
                    r: Role::Atomic(role),
                    x: Term::Var(0),
                    y: Term::Var(1),
                }]);
                let head_atoms: SmallVec<[Atom; 1]> = parts
                    .into_iter()
                    .map(|p| literal_to_atom(p, target_var))
                    .collect();
                self.push_clause(source, body, head_atoms, 2);
            }
            literal => {
                let body = SmallVec::from_iter([Atom::Role {
                    r: Role::Atomic(role),
                    x: Term::Var(0),
                    y: Term::Var(1),
                }]);
                let head_atoms = SmallVec::from_iter([literal_to_atom(literal, target_var)]);
                self.push_clause(source, body, head_atoms, 2);
            }
        }
    }

    fn flatten_head_to_atoms(&self, c: Concept) -> SmallVec<[Atom; 1]> {
        match c {
            Concept::Or(parts) => parts
                .into_iter()
                .map(|p| literal_to_atom(p, Term::Var(0)))
                .collect(),
            literal => SmallVec::from_iter([literal_to_atom(literal, Term::Var(0))]),
        }
    }

    fn clausify_axiom(&mut self, source: AxiomId, axiom: Axiom) {
        if self.normalization_error.is_some() {
            return;
        }
        // Fast paths: ABox-shape axioms whose clausification is a
        // single ground atom and that don't need `nnf_axiom`,
        // `flatten_head`, or any transformer / interner mutation.
        // OWL2Bench-DL is 99.99% these — short-circuiting here
        // skips `nnf_axiom`'s allocator-heavy match-and-rebuild
        // walk and a re-dispatch into the main arm.
        match &axiom {
            Axiom::DlSafeRule(rule) => {
                self.emit_dl_safe_rule(source, rule.clone());
                return;
            }
            Axiom::ClassAssertion(Concept::Named(c), ind) => {
                let head = SmallVec::from_iter([Atom::Concept {
                    c: *c,
                    polarity: Polarity::Pos,
                    x: Term::Ind(*ind),
                }]);
                self.push_clause(source, SmallVec::new(), head, 0);
                return;
            }
            Axiom::ObjectPropertyAssertion(r, a, b) => {
                let head = SmallVec::from_iter([Atom::Role {
                    r: *r,
                    x: Term::Ind(*a),
                    y: Term::Ind(*b),
                }]);
                self.push_clause(source, SmallVec::new(), head, 0);
                return;
            }
            _ => {}
        }
        let normalized = match crate::nnf::nnf_axiom(axiom) {
            Ok(normalized) => normalized,
            Err(error) => {
                self.normalization_error = Some((source, error));
                return;
            }
        };
        match normalized {
            Axiom::SubClassOf(lhs, rhs) => {
                // C ⊑ D ⟺ C(x) → D(x).
                // Use flatten_body for the LHS so it becomes a literal (or
                // intersection thereof); flatten_head for the RHS.
                let body = self
                    .transformer
                    .flatten_body(simplify(lhs), source, &mut self.interner);
                let head = self
                    .transformer
                    .flatten_head(simplify(rhs), source, &mut self.interner);
                self.emit_horn_axiom(source, body, head);
            }
            Axiom::EquivalentClasses(parts) => {
                // Cycle of pairwise SubClassOf.
                if parts.len() >= 2 {
                    for window in parts.windows(2) {
                        self.emit_inclusion(source, &window[0], &window[1]);
                    }
                    self.emit_inclusion(source, parts.last().unwrap(), &parts[0]);
                }
            }
            Axiom::DisjointClasses(parts) => {
                // Pairwise: C_i ⊓ C_j ⊑ ⊥.
                for i in 0..parts.len() {
                    for j in (i + 1)..parts.len() {
                        let conj = Concept::and([parts[i].clone(), parts[j].clone()]);
                        self.clausify_axiom(source, Axiom::SubClassOf(conj, Concept::Bottom));
                    }
                }
            }
            Axiom::ClassAssertion(c, ind) => {
                // Query substitution can expose constants inside a Boolean
                // expression (e.g. negated >=0 under a disjunction). Fold them
                // before structural definitions expect literal-only operands.
                let nnf = simplify(c);
                let head = self
                    .transformer
                    .flatten_head(nnf, source, &mut self.interner);
                self.emit_ground_class_assertion(source, head, ind);
            }
            Axiom::ObjectPropertyAssertion(r, a, b) => {
                let head = SmallVec::from_iter([Atom::Role {
                    r,
                    x: Term::Ind(a),
                    y: Term::Ind(b),
                }]);
                self.push_clause(source, SmallVec::new(), head, 0);
            }
            Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
                // Augmentation has no absorption-table rebuild. Preserve the
                // denial as a ground class assertion: a : forall r.not({b}).
                // The ordinary nominal/forall rules then retain merge and
                // branch dependencies. Universal-role denials are impossible.
                let denial = if r == Role::Top {
                    Concept::Bottom
                } else {
                    Concept::Forall(r, Box::new(Concept::not(Concept::Nominal(b))))
                };
                self.clausify_axiom(source, Axiom::ClassAssertion(denial, a));
            }
            Axiom::SameIndividual(parts) => {
                // a₁ ≈ a₂, a₂ ≈ a₃, ... — chain of pairwise equalities.
                for window in parts.windows(2) {
                    let head = SmallVec::from_iter([Atom::Equal {
                        x: Term::Ind(window[0]),
                        y: Term::Ind(window[1]),
                    }]);
                    self.push_clause(source, SmallVec::new(), head, 0);
                }
            }
            Axiom::DifferentIndividuals(parts) => {
                // Pairwise: a_i ≈ a_j ⊑ ⊥. Encoded as clash clause.
                for i in 0..parts.len() {
                    for j in (i + 1)..parts.len() {
                        let body = SmallVec::from_iter([Atom::Equal {
                            x: Term::Ind(parts[i]),
                            y: Term::Ind(parts[j]),
                        }]);
                        self.push_clause(source, body, SmallVec::new(), 0);
                    }
                }
            }

            // Complex fillers and named fillers whose role paths are not
            // fully materialized by absorption reach this path. Express them as
            // GCIs so the structural transformer gives arbitrary SROIQ
            // fillers the same branching and expansion semantics as ordinary
            // class axioms:
            //
            //   Domain(R, C) == Top subclass forall inverse(R).C
            //   Range(R, C)  == Top subclass forall R.C
            //
            // `forall R.C` is attached to every node; it constrains exactly
            // the targets of outgoing R edges. Inverting R for a domain
            // constrains exactly the sources of those edges.
            Axiom::ObjectPropertyDomain(r, c) => {
                if self.positive_recognition_enabled {
                    match r {
                        Role::Atomic(rn) => {
                            self.emit_role_triggered_filler(source, rn, Term::Var(0), c);
                            return;
                        }
                        Role::Inverse(rn) => {
                            self.emit_role_triggered_filler(source, rn, Term::Var(1), c);
                            return;
                        }
                        _ => {}
                    }
                }
                self.clausify_axiom(
                    source,
                    Axiom::SubClassOf(Concept::Top, Concept::Forall(r.invert(), Box::new(c))),
                );
            }
            Axiom::ObjectPropertyRange(r, c) => {
                if self.positive_recognition_enabled {
                    match r {
                        Role::Atomic(rn) => {
                            self.emit_role_triggered_filler(source, rn, Term::Var(1), c);
                            return;
                        }
                        Role::Inverse(rn) => {
                            self.emit_role_triggered_filler(source, rn, Term::Var(0), c);
                            return;
                        }
                        _ => {}
                    }
                }
                self.clausify_axiom(
                    source,
                    Axiom::SubClassOf(Concept::Top, Concept::Forall(r, Box::new(c))),
                );
            }

            // RBox axioms: deferred to Phase 2 /
            // Phase 4. They pass through silently for now — the Definition
            // table records nothing for them, and downstream phases will
            // consult the original Ontology for RBox compilation.
            Axiom::SubObjectPropertyOf(..)
            | Axiom::EquivalentObjectProperties(..)
            | Axiom::DisjointObjectProperties(..)
            | Axiom::InverseObjectProperties(..)
            | Axiom::FunctionalObjectProperty(..)
            | Axiom::InverseFunctionalObjectProperty(..)
            | Axiom::ReflexiveObjectProperty(..)
            | Axiom::IrreflexiveObjectProperty(..)
            | Axiom::SymmetricObjectProperty(..)
            | Axiom::AsymmetricObjectProperty(..)
            | Axiom::TransitiveObjectProperty(..)
            | Axiom::HasKey(..) => {
                // Phase 2 / 4 will re-process these from the original Ontology.
                // HasKey: parse-only for now (no tableau enforcement).
            }

            // --- Datatypes (Phase 10 integration) -------------------------
            Axiom::DataPropertyAssertion(p, ind, val) => {
                let val_id = self.interner.intern_data_value(&val);
                let head = SmallVec::from_iter([Atom::DataProperty {
                    p,
                    x: Term::Ind(ind),
                    y: Term::Literal(val_id),
                }]);
                self.push_clause(source, SmallVec::new(), head, 0);
            }
            Axiom::NegativeDataPropertyAssertion(p, ind, val) => {
                // Negated data property assertion: record as a clash trigger.
                // Derive ⊥ if P(ind, val) already holds.
                let val_id = self.interner.intern_data_value(&val);
                let body = SmallVec::from_iter([Atom::DataProperty {
                    p,
                    x: Term::Ind(ind),
                    y: Term::Literal(val_id),
                }]);
                self.push_clause(source, body, SmallVec::new(), 0);
            }
            Axiom::DataPropertyDomain(p, c) => {
                // Named data-property domains are injected directly by tableau
                // absorption; complex domains (such as union domains) are
                // lowered via a fresh domain carrier `P(x0, x1) -> D(x0)` and
                // `D ⊑ C` so arbitrary OWL 2 concepts are clausified uniformly.
                let domain = self.interner.intern_anonymous_concept();
                let body = SmallVec::from_iter([Atom::DataProperty {
                    p,
                    x: Term::Var(0),
                    y: Term::Var(1),
                }]);
                let head = SmallVec::from_iter([Atom::Concept {
                    c: domain,
                    polarity: Polarity::Pos,
                    x: Term::Var(0),
                }]);
                self.push_clause(source, body, head, 2);
                self.clausify_axiom(source, Axiom::SubClassOf(Concept::Named(domain), c));
            }
            Axiom::DataPropertyRange(..)
            | Axiom::FunctionalDataProperty(..)
            | Axiom::SubDataPropertyOf(..)
            | Axiom::EquivalentDataProperties(..)
            | Axiom::DisjointDataProperties(..)
            | Axiom::DatatypeDefinition(..) => {
                // Phase 10 chunk 6 follow-up will add tableau support for these.
            }
            Axiom::DlSafeRule(..) => unreachable!("DL-safe rules are emitted before NNF"),
        }
    }

    /// Compile the positive DL-safe fragment into ordinary Horn DL-clauses.
    /// A conjunctive rule head means every atom follows, so emit one clause
    /// per head atom instead of a disjunctive multi-head clause.
    fn emit_dl_safe_rule(&mut self, source: AxiomId, rule: DlSafeRule) {
        assert!(
            (rule.num_vars as usize) <= MAX_DL_SAFE_RULE_VARS,
            "DL-safe rule exceeds the parser and matcher variable limit"
        );
        let guard = if let Some(guard) = self.dl_safe_named_guard {
            guard
        } else {
            let named = (0..self.interner.individual_count())
                .map(|raw| IndividualName::from_raw(raw as u32))
                .filter(|&individual| self.interner.is_named_individual(individual))
                .collect::<Vec<_>>();
            let guard = self
                .interner
                .intern_private_concept("__sroiq:dl-safe:named-individual");
            for individual in named {
                self.push_clause(
                    source,
                    SmallVec::new(),
                    SmallVec::from_iter([Atom::Concept {
                        c: guard,
                        polarity: Polarity::Pos,
                        x: Term::Ind(individual),
                    }]),
                    0,
                );
            }
            self.dl_safe_named_guard = Some(guard);
            guard
        };

        let mut body = SmallVec::<[Atom; 1]>::from_vec(rule.body);
        for var in 0..rule.num_vars {
            body.push(Atom::Concept {
                c: guard,
                polarity: Polarity::Pos,
                x: Term::Var(var),
            });
        }
        for head in rule.head {
            self.push_clause(
                source,
                body.clone(),
                SmallVec::from_iter([head]),
                rule.num_vars,
            );
        }
    }

    // -------------------------------------------------------------- ⊤ ⊑ E

    /// Emit clauses for `⊤ ⊑ shallow`. `shallow` must be the output of
    /// [`StructuralTransformer::flatten_head`] — an `And` of (possibly nested)
    /// disjunctions of literals.
    fn emit_top_implies(&mut self, source: AxiomId, shallow: Concept) {
        match shallow {
            Concept::Top => {
                // Tautology — drop.
            }
            Concept::Bottom => {
                // ⊤ ⊑ ⊥ is unsatisfiable. Empty-head clash clause.
                self.push_clause(source, SmallVec::new(), SmallVec::new(), 1);
            }
            Concept::And(parts) => {
                for part in parts {
                    self.emit_top_implies(source, part);
                }
            }
            Concept::Or(parts) => {
                let mut head: SmallVec<[Atom; 1]> = SmallVec::new();
                for part in parts {
                    match part {
                        // ⊤ as a disjunct makes the whole clause vacuous.
                        Concept::Top => return,
                        // ⊥ as a disjunct contributes nothing.
                        Concept::Bottom => continue,
                        other => {
                            head.push(literal_to_atom(other, Term::Var(0)));
                        }
                    }
                }
                if head.is_empty() {
                    // Or of all ⊥ → unsat clash.
                    self.push_clause(source, SmallVec::new(), SmallVec::new(), 1);
                } else {
                    self.push_clause(source, SmallVec::new(), head, 1);
                }
            }
            literal => {
                let head = SmallVec::from_iter([literal_to_atom(literal, Term::Var(0))]);
                self.push_clause(source, SmallVec::new(), head, 1);
            }
        }
    }

    // -------------------------------------------------------------- defs

    /// After all axioms are processed, emit clauses for the definitions
    /// recorded by the structural transformer.
    ///
    /// `start` is the index in the transformer's insertion-ordered
    /// definition map at which to begin emitting. The eager
    /// [`Self::clausify`] entry point passes 0 to emit clauses for
    /// every definition; the incremental [`Self::finish`] entry point
    /// passes [`Self::base_definition_count`] so only newly minted
    /// definitions are emitted. `FxMap` (`IndexMap`) iteration is
    /// insertion-ordered, so this is a stable boundary.
    fn emit_definition_clauses(&mut self, start: usize) {
        // Snapshot the keys so we don't borrow the transformer mutably while
        // iterating its definitions.
        let names: Vec<ConceptName> = self
            .transformer
            .definitions()
            .keys()
            .copied()
            .skip(start)
            .collect();
        for name in names {
            // Re-borrow per iteration to limit lifetime.
            let def = self.transformer.definitions().get(&name).cloned().unwrap();
            let source = self
                .transformer
                .sources()
                .get(&name)
                .copied()
                .unwrap_or(AxiomId::from_raw(0));
            self.emit_definition(source, name, &def);
        }
    }

    fn emit_definition(&mut self, source: AxiomId, name: ConceptName, def: &Definition) {
        let var0 = || Term::Var(0);
        let var1 = || Term::Var(1);
        let q = |pol| Atom::Concept {
            c: name,
            polarity: pol,
            x: var0(),
        };

        match def {
            // X ≡ A:  X ⊑ A and A ⊑ X — both expressible.
            Definition::Atomic(a) => {
                self.push_clause(
                    source,
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    SmallVec::from_iter([Atom::Concept {
                        c: *a,
                        polarity: Polarity::Pos,
                        x: var0(),
                    }]),
                    1,
                );
                self.push_clause(
                    source,
                    SmallVec::from_iter([Atom::Concept {
                        c: *a,
                        polarity: Polarity::Pos,
                        x: var0(),
                    }]),
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    1,
                );
            }
            // X ≡ ¬A:  X ⊑ ¬A and ¬A ⊑ X.
            Definition::NotAtomic(a) => {
                self.push_clause(
                    source,
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    SmallVec::from_iter([Atom::Concept {
                        c: *a,
                        polarity: Polarity::Neg,
                        x: var0(),
                    }]),
                    1,
                );
                self.push_clause(
                    source,
                    SmallVec::from_iter([Atom::Concept {
                        c: *a,
                        polarity: Polarity::Neg,
                        x: var0(),
                    }]),
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    1,
                );
            }
            // X ≡ {a}:  X ⊑ {a} and {a} ⊑ X.
            Definition::Nominal(o) => {
                self.push_clause(
                    source,
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    SmallVec::from_iter([Atom::Nominal {
                        o: *o,
                        polarity: Polarity::Pos,
                        x: var0(),
                    }]),
                    1,
                );
                self.push_clause(
                    source,
                    SmallVec::from_iter([Atom::Nominal {
                        o: *o,
                        polarity: Polarity::Pos,
                        x: var0(),
                    }]),
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    1,
                );
            }
            Definition::NotNominal(o) => {
                self.push_clause(
                    source,
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    SmallVec::from_iter([Atom::Nominal {
                        o: *o,
                        polarity: Polarity::Neg,
                        x: var0(),
                    }]),
                    1,
                );
                self.push_clause(
                    source,
                    SmallVec::from_iter([Atom::Nominal {
                        o: *o,
                        polarity: Polarity::Neg,
                        x: var0(),
                    }]),
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    1,
                );
            }
            // X ≡ ∃R.Self:  X ⊑ ∃R.Self and ∃R.Self ⊑ X.
            Definition::HasSelf(r) => {
                self.push_clause(
                    source,
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    SmallVec::from_iter([Atom::SelfRole {
                        r: *r,
                        polarity: Polarity::Pos,
                        x: var0(),
                    }]),
                    1,
                );
                self.push_clause(
                    source,
                    SmallVec::from_iter([Atom::SelfRole {
                        r: *r,
                        polarity: Polarity::Pos,
                        x: var0(),
                    }]),
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    1,
                );
            }
            Definition::NotHasSelf(r) => {
                self.push_clause(
                    source,
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    SmallVec::from_iter([Atom::SelfRole {
                        r: *r,
                        polarity: Polarity::Neg,
                        x: var0(),
                    }]),
                    1,
                );
                self.push_clause(
                    source,
                    SmallVec::from_iter([Atom::SelfRole {
                        r: *r,
                        polarity: Polarity::Neg,
                        x: var0(),
                    }]),
                    SmallVec::from_iter([q(Polarity::Pos)]),
                    1,
                );
            }
            // X ≡ A₁ ⊓ ... ⊓ Aₙ
            //   forward: X ⊑ A_i for each i (n clauses)
            //   backward: A₁ ⊓ ... ⊓ Aₙ ⊑ X (one clause)
            Definition::And(parts) => {
                for part in parts {
                    self.push_clause(
                        source,
                        SmallVec::from_iter([q(Polarity::Pos)]),
                        SmallVec::from_iter([literal_to_atom(part.clone(), var0())]),
                        1,
                    );
                }
                let body: SmallVec<[Atom; 1]> = parts
                    .iter()
                    .map(|p| literal_to_atom(p.clone(), var0()))
                    .collect();
                self.push_clause(source, body, SmallVec::from_iter([q(Polarity::Pos)]), 1);
            }
            // X ≡ A₁ ⊔ ... ⊔ Aₙ
            //   forward: X ⊑ A₁ ⊔ ... ⊔ Aₙ (one clause with n head atoms)
            //   backward: A_i ⊑ X for each i (n clauses)
            Definition::Or(parts) => {
                let head: SmallVec<[Atom; 1]> = parts
                    .iter()
                    .map(|p| literal_to_atom(p.clone(), var0()))
                    .collect();
                self.push_clause(source, SmallVec::from_iter([q(Polarity::Pos)]), head, 1);
                for part in parts {
                    self.push_clause(
                        source,
                        SmallVec::from_iter([literal_to_atom(part.clone(), var0())]),
                        SmallVec::from_iter([q(Polarity::Pos)]),
                        1,
                    );
                }
            }
            // X ≡ ∃R.A
            //   forward: X ⊑ ∃R.A — Phase 3 ∃-rule consults definition table.
            //   backward: R(x,y) ∧ A(y) → X(x) — DL-clause.
            //
            // Edge cases when the inner concept is `⊤` or `⊥`:
            //   * `∃R.⊤` is satisfied by ANY R-successor → backward
            //     clause is `R(x,y) → X(x)` (no inner predicate).
            //   * `∃R.⊥` is unsatisfiable (no node can satisfy ⊥) →
            //     X is unsatisfiable; emit `X(x) → ⊥`.
            Definition::Exists(r, inner) => match inner {
                Concept::Top => {
                    // R(x, y) → X(x).
                    let body = SmallVec::from_iter([Atom::Role {
                        r: *r,
                        x: var0(),
                        y: var1(),
                    }]);
                    self.push_clause(source, body, SmallVec::from_iter([q(Polarity::Pos)]), 2);
                }
                Concept::Bottom => {
                    // X(x) → ⊥ (clash clause). The forward
                    // direction (fire_existential creating an
                    // impossible successor) is suppressed by
                    // try_fire_rule: a Definition::Exists with a
                    // ⊥ target produces no asserted concept on
                    // the successor, so the ground clash from
                    // this clause fires immediately.
                    self.push_clause(
                        source,
                        SmallVec::from_iter([q(Polarity::Pos)]),
                        SmallVec::new(),
                        1,
                    );
                }
                _ => {
                    let body = SmallVec::from_iter([
                        Atom::Role {
                            r: *r,
                            x: var0(),
                            y: var1(),
                        },
                        literal_to_atom(inner.clone(), var1()),
                    ]);
                    self.push_clause(source, body, SmallVec::from_iter([q(Polarity::Pos)]), 2);
                }
            },
            // X ≡ ∀R.A
            //   forward: X(x) ∧ R(x,y) → A(y) — DL-clause.
            //   backward: ∀R.A ⊑ X — not directly clausifiable; deferred.
            //
            // Edge cases:
            //   * `∀R.⊤` is a tautology — emit nothing for the
            //     forward direction.
            //   * `∀R.⊥` forces X to have NO R-successors —
            //     `X(x) ∧ R(x, y) → ⊥` (clash clause on any
            //     R-edge from an X node).
            Definition::Forall(r, inner) => match inner {
                Concept::Top => {
                    // Tautology: drop.
                }
                Concept::Bottom => {
                    // X(x) ∧ R(x, y) → ⊥.
                    let body = SmallVec::from_iter([
                        q(Polarity::Pos),
                        Atom::Role {
                            r: *r,
                            x: var0(),
                            y: var1(),
                        },
                    ]);
                    self.push_clause(source, body, SmallVec::new(), 2);
                }
                _ => {
                    let body = SmallVec::from_iter([
                        q(Polarity::Pos),
                        Atom::Role {
                            r: *r,
                            x: var0(),
                            y: var1(),
                        },
                    ]);
                    let head = SmallVec::from_iter([literal_to_atom(inner.clone(), var1())]);
                    self.push_clause(source, body, head, 2);
                }
            },
            // ≥n R.A and ≤n R.A
            //   Both directions are non-clausal: the cardinality semantics
            //   are enforced by the Phase 3+ ≥-rule and ≤-rule consulting
            //   the definition table.
            Definition::AtLeast(_, _, _) | Definition::AtMost(_, _, _) => {
                // No DL-clauses emitted; entry stays in `definitions`.
            }

            // --- Datatypes (Phase 10 integration) -------------------------
            // All data-side restrictions are non-clausal for now. The
            // Phase 10 chunk 5 tableau rules will handle them via the
            // definition table.
            Definition::DataExists(..)
            | Definition::DataForall(..)
            | Definition::DataHasValue(..)
            | Definition::DataAtLeast(..)
            | Definition::DataAtMost(..) => {}
        }
    }

    // -------------------------------------------------------------- emit

    fn push_clause(
        &mut self,
        source: AxiomId,
        body: SmallVec<[Atom; 1]>,
        head: SmallVec<[Atom; 1]>,
        num_vars: u8,
    ) {
        // Normalise inverse-role atoms to stored orientation:
        // `R⁻(x, y)` IS `R(y, x)`. The matcher's subscription index and
        // edge lookups are keyed on the asserted (atomic) orientation,
        // so an un-normalised `Role { Inverse(r), … }` body atom could
        // never fire (and an inverse HEAD atom would store a phantom
        // edge under the Inverse key, invisible to every Atomic-gated
        // reactive hook) — `∀R⁻.B` over an asserted `R(a,b)` was
        // silently inert (EVALUATION_2026-06.md §2.1).
        let body = body.into_iter().map(normalize_role_atom).collect();
        let head = head.into_iter().map(normalize_role_atom).collect();
        let id = ClauseId::from_raw(
            u32::try_from(self.clauses.len()).expect("clause overflow (> 2^32 clauses)"),
        );
        self.clauses.push(DlClause {
            id,
            source_axiom: source,
            body,
            head,
            num_vars,
        });
    }
}

/// `R⁻(x, y)` ⇒ `R(y, x)`: rewrite inverse-role atoms into the stored
/// (atomic) edge orientation. Everything downstream — matcher
/// subscriptions, edge-proof lookups, reactive hooks — assumes it.
fn normalize_role_atom(atom: Atom) -> Atom {
    match atom {
        Atom::Role {
            r: Role::Inverse(n),
            x,
            y,
        } => Atom::Role {
            r: Role::Atomic(n),
            x: y,
            y: x,
        },
        other => other,
    }
}

/// Move primitive negative antecedents to the disjunctive consequent.
/// `(P ⊓ ¬N) ⊑ H` is equivalent to `P ⊑ N ⊔ H`. Leaving `¬N`
/// as a matcher prerequisite is incomplete under open-world semantics: for
/// example `¬C ⊑ C` must derive `C` without first assuming either polarity.
fn move_negative_body_literals(body: Concept, head: Concept) -> (Concept, Concept) {
    let parts = match body {
        Concept::And(parts) => parts,
        other => vec![other],
    };
    let mut positive_body = Vec::with_capacity(parts.len());
    let mut extra_head = Vec::new();
    for part in parts {
        match part {
            Concept::Not(inner) => extra_head.push(*inner),
            other => positive_body.push(other),
        }
    }
    if extra_head.is_empty() {
        return (simplify(Concept::and(positive_body)), head);
    }
    extra_head.push(head);
    (
        simplify(Concept::and(positive_body)),
        simplify(Concept::or(extra_head)),
    )
}

/// These antecedents have complete bottom-up recognition clauses. Their
/// contrapositives are redundant and turn ordinary positive joins into model
/// choices (for example, `B ∧ ∃R.C ⊑ A` also becomes `B ⊑ A ∨ ∀R.¬C`).
/// Restrict this test to constructors whose recognition is implemented by the
/// structural transformer and matcher; cardinalities, universals, negative
/// fillers, data restrictions and built-in roles retain the existing path.
fn has_positive_recognition(
    concept: &Concept,
    definitions: &FxMap<ConceptName, Definition>,
) -> bool {
    enum Pending<'a> {
        Concept(&'a Concept),
        Name(ConceptName),
    }
    let mut pending = vec![Pending::Concept(concept)];
    let mut seen = FxSet::default();
    while let Some(part) = pending.pop() {
        match part {
            Pending::Concept(concept) => match concept {
                Concept::Top | Concept::Bottom | Concept::Nominal(_) => {}
                Concept::Named(name) => pending.push(Pending::Name(*name)),
                Concept::HasSelf(Role::Atomic(_) | Role::Inverse(_)) => {}
                Concept::And(parts) | Concept::Or(parts) => {
                    pending.extend(parts.iter().map(Pending::Concept));
                }
                Concept::Exists(Role::Atomic(_) | Role::Inverse(_), filler) => {
                    pending.push(Pending::Concept(filler));
                }
                _ => return false,
            },
            Pending::Name(name) if seen.insert(name) => match definitions.get(&name) {
                None | Some(Definition::Nominal(_)) => {}
                Some(Definition::Atomic(name)) => pending.push(Pending::Name(*name)),
                Some(Definition::HasSelf(Role::Atomic(_) | Role::Inverse(_))) => {}
                Some(Definition::And(parts) | Definition::Or(parts)) => {
                    pending.extend(parts.iter().map(Pending::Concept));
                }
                Some(Definition::Exists(Role::Atomic(_) | Role::Inverse(_), filler)) => {
                    pending.push(Pending::Concept(filler));
                }
                _ => return false,
            },
            Pending::Name(_) => {}
        }
    }
    true
}

// ---------------------------------------------------------------- helpers

/// Translate a *literal* concept (atomic, primitive negation, nominal, self,
/// or their negations) into the corresponding clause atom over `x`.
///
/// Panics if `c` is not a literal. The structural transformer guarantees
/// this precondition for any concept it produces.
fn literal_to_atom(c: Concept, x: Term) -> Atom {
    match c {
        Concept::Named(name) => Atom::Concept {
            c: name,
            polarity: Polarity::Pos,
            x,
        },
        Concept::Not(inner) => match *inner {
            Concept::Named(name) => Atom::Concept {
                c: name,
                polarity: Polarity::Neg,
                x,
            },
            Concept::Nominal(o) => Atom::Nominal {
                o,
                polarity: Polarity::Neg,
                x,
            },
            Concept::HasSelf(r) => Atom::SelfRole {
                r: r.name().map(Role::Atomic).unwrap_or(r),
                polarity: Polarity::Neg,
                x,
            },
            other => {
                panic!("literal_to_atom called on Not({other:?}) — structural transform failed")
            }
        },
        Concept::Nominal(o) => Atom::Nominal {
            o,
            polarity: Polarity::Pos,
            x,
        },
        Concept::HasSelf(r) => Atom::SelfRole {
            // R(x,x) and inverse(R)(x,x) are the same fact.
            r: r.name().map(Role::Atomic).unwrap_or(r),
            polarity: Polarity::Pos,
            x,
        },
        Concept::Top | Concept::Bottom => {
            panic!("literal_to_atom called on Top/Bottom — caller must filter")
        }
        other => panic!("literal_to_atom called on non-literal {other:?}"),
    }
}

// ---------------------------------------------------------------------- tests

/// Reconstruct one constructor, never its recursively expanded RHS.
fn definition_expression(definition: &Definition, interner: &Interner) -> Concept {
    match definition {
        Definition::Atomic(n) => Concept::Named(*n),
        Definition::NotAtomic(n) => Concept::not(Concept::Named(*n)),
        Definition::Nominal(n) => Concept::Nominal(*n),
        Definition::NotNominal(n) => Concept::not(Concept::Nominal(*n)),
        Definition::HasSelf(r) => Concept::HasSelf(*r),
        Definition::NotHasSelf(r) => Concept::not(Concept::HasSelf(*r)),
        Definition::And(cs) => Concept::And(cs.clone()),
        Definition::Or(cs) => Concept::Or(cs.clone()),
        Definition::Exists(r, c) => Concept::exists(*r, c.clone()),
        Definition::Forall(r, c) => Concept::forall(*r, c.clone()),
        Definition::AtLeast(n, r, c) => Concept::at_least(*n, *r, c.clone()),
        Definition::AtMost(n, r, c) => Concept::at_most(*n, *r, c.clone()),
        Definition::DataExists(p, range) => Concept::DataSomeValuesFrom(*p, range.clone()),
        Definition::DataForall(p, range) => Concept::DataAllValuesFrom(*p, range.clone()),
        Definition::DataHasValue(p, value) => Concept::DataHasValue(
            *p,
            interner
                .resolve_literal(*value)
                .expect("prepared literal belongs to ontology")
                .clone(),
        ),
        Definition::DataAtLeast(n, p, range) => Concept::DataMinCardinality(*n, *p, range.clone()),
        Definition::DataAtMost(n, p, range) => Concept::DataMaxCardinality(*n, *p, range.clone()),
    }
}

/// Follow Boolean wrappers when checking for the vacuous-universal GCI case.
/// Memoized signed names avoid re-expanding a definition diamond. Role fillers
/// are not traversed: this matches the original syntactic recognition guard.
fn has_universal_guard(
    c: &Concept,
    negated: bool,
    definitions: &FxMap<ConceptName, Definition>,
) -> bool {
    let mut pending = vec![(c, negated)];
    let mut seen = FxSet::default();
    while let Some((c, negated)) = pending.pop() {
        match c {
            Concept::Not(c) => pending.push((c, !negated)),
            Concept::And(cs) | Concept::Or(cs) => pending.extend(cs.iter().map(|c| (c, negated))),
            Concept::Forall(..) | Concept::DataAllValuesFrom(..) if !negated => return true,
            Concept::Exists(..) | Concept::DataSomeValuesFrom(..) if negated => return true,
            Concept::Named(name) if seen.insert((*name, negated)) => match definitions.get(name) {
                Some(Definition::And(cs) | Definition::Or(cs)) => {
                    pending.extend(cs.iter().map(|c| (c, negated)))
                }
                Some(Definition::Forall(..) | Definition::DataForall(..)) if !negated => {
                    return true;
                }
                Some(Definition::Exists(..) | Definition::DataExists(..)) if negated => {
                    return true;
                }
                _ => (),
            },
            _ => (),
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{DataPropertyName, IndividualName, Role, RoleName};

    fn aid(n: u32) -> AxiomId {
        AxiomId::from_raw(n)
    }
    fn cn(o: &mut Ontology, name: &str) -> ConceptName {
        o.interner_mut().intern_concept(name)
    }
    fn rn(o: &mut Ontology, name: &str) -> RoleName {
        o.interner_mut().intern_role(name)
    }
    fn ind_iri(o: &mut Ontology, name: &str) -> IndividualName {
        o.interner_mut().intern_individual(name)
    }

    fn count_clauses_with_head_concept(c: &Clausification, name: ConceptName) -> usize {
        c.clauses
            .iter()
            .filter(|cl| {
                cl.head
                    .iter()
                    .any(|a| matches!(a, Atom::Concept { c: cn, polarity: Polarity::Pos, .. } if *cn == name))
            })
            .count()
    }

    #[test]
    fn subclassof_atomic_to_atomic_yields_horn_clause() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        // A ⊑ B
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));

        let result = Clausifier::clausify(o);
        // Expected clause: A(x) → B(x)
        assert_eq!(result.clauses.len(), 1);
        let cl = &result.clauses[0];
        assert_eq!(cl.body.len(), 1);
        assert_eq!(cl.head.len(), 1);
        assert_eq!(cl.num_vars, 1);
        assert!(matches!(
            &cl.body[0],
            Atom::Concept { c: cc, polarity: Polarity::Pos, x: Term::Var(0) } if *cc == a
        ));
        assert!(matches!(
            &cl.head[0],
            Atom::Concept { c: cc, polarity: Polarity::Pos, x: Term::Var(0) } if *cc == b
        ));
        assert_eq!(cl.source_axiom, aid(0));
    }

    #[test]
    fn nnf_pushes_negation_into_datarange() {
        use sroiq_syntax::datatype::{DataRange, Datatype};
        let p = DataPropertyName::from_raw(0);
        // ¬(∃p.Integer) ≡ ∀p.¬Integer
        let c = Concept::not(Concept::data_exists(
            p,
            DataRange::Datatype(Datatype::Integer),
        ));
        let n = crate::nnf::nnf(c).unwrap();
        assert!(matches!(
            n,
            Concept::DataAllValuesFrom(p2, dr) if p2 == p && matches!(dr, DataRange::Complement(_))
        ));
    }

    #[test]
    fn clausifier_skips_data_property_axioms() {
        use sroiq_syntax::datatype::DataRange;
        use sroiq_syntax::datatype::Datatype;
        let mut o = Ontology::new();
        let p = o.interner_mut().intern_data_property("p");
        // DataPropertyRange(p, Integer)
        o.add_axiom(Axiom::DataPropertyRange(
            p,
            DataRange::Datatype(Datatype::Integer),
        ));
        let result = Clausifier::clausify(o);
        // Should emit zero clauses (tableau-integration deferred to chunk 5).
        assert_eq!(result.clauses.len(), 0);
    }

    #[test]
    fn class_assertion_grounds_individual() {
        let mut o = Ontology::new();
        let pizza = cn(&mut o, "Pizza");
        let alice = ind_iri(&mut o, "alice");
        // Pizza(alice)
        o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), alice));

        let result = Clausifier::clausify(o);
        // Emitted as a ground unit fact: body=[], head=[Pizza(alice)].
        assert_eq!(result.clauses.len(), 1);
        let cl = &result.clauses[0];
        assert!(cl.body.is_empty());
        assert_eq!(cl.head.len(), 1);
        assert_eq!(cl.num_vars, 0);
        assert!(matches!(
            &cl.head[0],
            Atom::Concept { c: cc, polarity: Polarity::Pos, x: Term::Ind(ii) } if *cc == pizza && *ii == alice
        ));
    }

    #[test]
    fn role_assertion_emits_unit_role_clause() {
        let mut o = Ontology::new();
        let r = rn(&mut o, "hasTopping");
        let p = ind_iri(&mut o, "p");
        let t = ind_iri(&mut o, "t");
        o.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(r), p, t));

        let result = Clausifier::clausify(o);
        assert_eq!(result.clauses.len(), 1);
        let cl = &result.clauses[0];
        assert!(cl.body.is_empty());
        assert_eq!(cl.head.len(), 1);
        assert_eq!(cl.num_vars, 0);
        assert!(matches!(
            &cl.head[0],
            Atom::Role { r: rr, x: Term::Ind(xi), y: Term::Ind(yi) }
                if rr.name() == Some(r) && *xi == p && *yi == t
        ));
    }

    #[test]
    fn subclassof_with_existential_introduces_fresh_name() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let r = rn(&mut o, "R");
        // A ⊑ ∃R.B
        o.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        ));

        let result = Clausifier::clausify(o);

        // Definitions: one fresh name X with Definition::Exists(R, B).
        assert_eq!(result.definitions.len(), 1);
        let (&fresh, def) = result.definitions.iter().next().unwrap();
        assert!(matches!(def, Definition::Exists(role, inner)
            if role.name() == Some(r) && matches!(inner, Concept::Named(c) if *c == b)));

        // Clauses:
        //  - Original axiom: ⊤ ⊑ ¬A ⊔ X (body=[], head=[¬A(x), X(x)])
        //  - Definitional X ≡ ∃R.B backward direction: R(x,y) ∧ B(y) → X(x)
        // Total: 2 clauses.
        assert_eq!(result.clauses.len(), 2);

        // The original axiom yields a clause whose head positive atom is X.
        assert_eq!(count_clauses_with_head_concept(&result, fresh), 2);

        // Verify the existential definitional clause has body length 2 and
        // num_vars = 2.
        let def_clause = result
            .clauses
            .iter()
            .find(|c| c.body.len() == 2)
            .expect("definitional clause exists");
        assert_eq!(def_clause.num_vars, 2);
        assert!(
            def_clause
                .body
                .iter()
                .any(|a| matches!(a, Atom::Role { .. }))
        );
        assert!(def_clause.body.iter().any(|a| {
            matches!(a, Atom::Concept { c: cc, polarity: Polarity::Pos, x: Term::Var(1) } if *cc == b)
        }));
    }

    #[test]
    fn equivalent_classes_emits_pairwise_inclusions() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        // A ≡ B ≡ C
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(a),
            Concept::named(b),
            Concept::named(c),
        ]));
        let result = Clausifier::clausify(o);
        // A ⊑ B, B ⊑ C, C ⊑ A — three SubClassOf clauses. All sides are
        // literals, so no contrapositive complement is emitted (the
        // `emit_inclusion` minimality guard).
        assert_eq!(result.clauses.len(), 3);
    }

    #[test]
    fn positive_existential_inclusion_stays_horn() {
        let mut o = Ontology::new();
        let guard = cn(&mut o, "Guard");
        let filler = cn(&mut o, "Filler");
        let head = cn(&mut o, "Head");
        let role = Role::Atomic(rn(&mut o, "role"));
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([
                Concept::named(guard),
                Concept::exists(role, Concept::named(filler)),
            ]),
            Concept::named(head),
        ));
        let result = Clausifier::clausify(o);
        assert!(result.clauses.iter().all(|clause| clause.head.len() <= 1));
        assert!(result.clauses.iter().any(|clause| {
            clause
                .body
                .iter()
                .any(|atom| matches!(atom, Atom::Role { .. }))
        }));
    }

    #[test]
    fn recognition_follows_private_aliases_before_omitting_contrapositives() {
        let a = ConceptName::from_raw(0);
        let b = ConceptName::from_raw(1);
        let role = Role::Atomic(RoleName::from_raw(0));
        let body = Concept::and([Concept::named(a), Concept::Top]);
        let mut definitions = FxMap::default();
        definitions.insert(a, Definition::Atomic(b));
        for definition in [
            Definition::Forall(role, Concept::Top),
            Definition::AtMost(1, role, Concept::Top),
            Definition::NotAtomic(ConceptName::from_raw(2)),
            Definition::Exists(role, Concept::not(Concept::named(ConceptName::from_raw(2)))),
        ] {
            definitions.insert(b, definition);
            assert!(!has_positive_recognition(&body, &definitions));
        }
        definitions.insert(b, Definition::Exists(role, Concept::named(a)));
        assert!(has_positive_recognition(&body, &definitions));
    }

    #[test]
    fn positive_recognition_retains_contrapositives_for_unmaterialized_paths() {
        let mut ontology = Ontology::new();
        let filler = cn(&mut ontology, "Filler");
        let head = cn(&mut ontology, "Head");
        let role = Role::Atomic(rn(&mut ontology, "role"));
        ontology.add_axiom(Axiom::SubClassOf(
            Concept::exists(role, Concept::named(filler)),
            Concept::named(head),
        ));
        // The RBox declaration occurs after the inclusion: checking only the
        // axioms already streamed into the clausifier would miss this path.
        let path = (0..3)
            .map(|index| Role::Atomic(rn(&mut ontology, &format!("path{index}"))))
            .collect();
        ontology.add_axiom(Axiom::SubObjectPropertyOf(
            sroiq_syntax::SubRoleExpression::Chain(path),
            role,
        ));
        let result = Clausifier::clausify(ontology);
        assert!(result.clauses.iter().any(|clause| clause.head.len() > 1));
    }

    /// Completeness regression for the `Margherita ⊑ VegetarianPizza`
    /// incompleteness: `Sup ≡ ∀R.C` must emit the contrapositive
    /// `¬Sup ⊑ ∃R.¬C` so a negative occurrence of `Sup` spawns the
    /// clashing successor. A literal-only equivalence must NOT.
    #[test]
    fn equivalence_with_forall_body_emits_contrapositive_existential() {
        let mut o = Ontology::new();
        let sup = cn(&mut o, "Sup");
        let c = cn(&mut o, "C");
        let r = rn(&mut o, "R");
        // Sup ≡ ∀R.C
        o.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(sup),
            Concept::forall(Role::Atomic(r), Concept::named(c)),
        ]));
        let result = Clausifier::clausify(o);

        // The contrapositive `¬Sup ⊑ ¬∀R.C = ∃R.¬C` must produce a
        // fresh `∃R.¬C` definition (the witness the negative occurrence
        // of Sup needs). Without the fix, only the forward `∀R.C`
        // definition exists.
        let neg_exists = result.definitions.iter().find_map(|(name, def)| {
            matches!(
                def,
                Definition::Exists(_, Concept::Not(inner)) if matches!(**inner, Concept::Named(n) if n == c)
            )
            .then_some(*name)
        });
        assert!(
            neg_exists.is_some(),
            "Sup ≡ ∀R.C must emit a contrapositive ∃R.¬C definition; defs = {:?}",
            result.definitions.values().collect::<Vec<_>>()
        );

        // `¬Sup ⊑ X` is stored in proper clausal form `⊤ ⊑ Sup ⊔ X`.
        // A negative matcher prerequisite would be incomplete under open-world
        // semantics because neither polarity need be present initially.
        let neg_exists = neg_exists.unwrap();
        let has_contrapositive_clause = result.clauses.iter().any(|cl| {
            cl.body.is_empty()
                && cl.head.iter().any(|atom| {
                    matches!(
                        atom,
                        Atom::Concept { c, polarity: Polarity::Pos, .. } if *c == sup
                    )
                })
                && cl.head.iter().any(|atom| {
                    matches!(
                        atom,
                        Atom::Concept { c, polarity: Polarity::Pos, .. } if *c == neg_exists
                    )
                })
        });
        assert!(
            has_contrapositive_clause,
            "expected the clausal contrapositive ⊤ ⊑ Sup ⊔ ∃R.¬C"
        );
    }

    #[test]
    fn negative_antecedents_move_to_the_clause_head() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::SubClassOf(
            Concept::and([Concept::named(a), Concept::not(Concept::named(b))]),
            Concept::named(c),
        ));
        let result = Clausifier::clausify(o);
        assert!(result.clauses.iter().any(|clause| {
            clause.body.iter().any(|atom| {
                matches!(
                    atom,
                    Atom::Concept { c: name, polarity: Polarity::Pos, .. } if *name == a
                )
            }) && !clause.body.iter().any(|atom| {
                matches!(
                    atom,
                    Atom::Concept {
                        polarity: Polarity::Neg,
                        ..
                    }
                )
            }) && [b, c].into_iter().all(|expected| {
                clause.head.iter().any(|atom| {
                    matches!(
                        atom,
                        Atom::Concept { c: name, polarity: Polarity::Pos, .. } if *name == expected
                    )
                })
            })
        }));
    }

    #[test]
    fn disjoint_classes_yields_pairwise_clash_axioms() {
        let mut o = Ontology::new();
        let a = cn(&mut o, "A");
        let b = cn(&mut o, "B");
        let c = cn(&mut o, "C");
        o.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(a),
            Concept::named(b),
            Concept::named(c),
        ]));
        let result = Clausifier::clausify(o);
        // Three pairs (A∧B, A∧C, B∧C) → three "A ⊓ B ⊑ ⊥" style clauses.
        assert_eq!(result.clauses.len(), 3);
        for cl in &result.clauses {
            // Each clause has two positive-concept body atoms and empty head.
            assert_eq!(cl.body.len(), 2);
            assert!(cl.head.is_empty());
            for atom in &cl.body {
                assert!(matches!(
                    atom,
                    Atom::Concept {
                        polarity: Polarity::Pos,
                        ..
                    }
                ));
            }
        }
    }

    #[test]
    fn rbox_axioms_pass_through_silently() {
        let mut o = Ontology::new();
        let r = rn(&mut o, "R");
        o.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r)));
        let result = Clausifier::clausify(o);
        // No DL-clauses emitted for transitivity in Phase 1.
        assert_eq!(result.clauses.len(), 0);
        assert_eq!(result.definitions.len(), 0);
    }

    #[test]
    fn clause_ids_are_sequential() {
        let mut o = Ontology::new();
        for i in 0..5 {
            let n = cn(&mut o, &format!("C{i}"));
            o.add_axiom(Axiom::SubClassOf(Concept::named(n), Concept::Top));
        }
        let result = Clausifier::clausify(o);
        // ⊤ ⊑ ⊤ subgoals are tautologies and dropped, but ¬C ⊔ ⊤ is also a
        // tautology. So every axiom drops out — zero clauses.
        // (This documents the expected behaviour rather than testing IDs.)
        assert_eq!(result.clauses.len(), 0);
    }

    #[test]
    fn clausify_is_deterministic() {
        // Same input ontology → byte-identical clausification.
        let build = || {
            let mut o = Ontology::new();
            let a = cn(&mut o, "A");
            let b = cn(&mut o, "B");
            let r = rn(&mut o, "R");
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(a),
                Concept::exists(Role::Atomic(r), Concept::named(b)),
            ));
            o.add_axiom(Axiom::SubClassOf(
                Concept::and([Concept::named(a), Concept::named(b)]),
                Concept::Top,
            ));
            o
        };
        let r1 = Clausifier::clausify(build());
        let r2 = Clausifier::clausify(build());
        assert_eq!(r1.clauses.len(), r2.clauses.len());
        for (c1, c2) in r1.clauses.iter().zip(r2.clauses.iter()) {
            assert_eq!(c1.id.as_u32(), c2.id.as_u32());
            assert_eq!(c1.source_axiom, c2.source_axiom);
            assert_eq!(c1.body, c2.body);
            assert_eq!(c1.head, c2.head);
            assert_eq!(c1.num_vars, c2.num_vars);
        }
    }

    // ----------------------------------------------- Phase 12 chunk 4
    // Incremental clausification: clausify additional axioms against
    // an existing interner + structural-transformer state.

    /// Build ontology O₁ with [A1, A2] eagerly. Build O₂ with [A1] —
    /// pre-interning C so the IRI table layout matches O₁ — extract
    /// the post-clausification state, resume against it, add A2,
    /// finish. The combined clauses (base + extension) must be
    /// identical to the eager [A1, A2] clausification.
    ///
    /// The probe-pre-interning step mirrors what
    /// `CompiledOntology::extend_with_augmentation` does in chunk 5:
    /// every individual / concept name the augmentation references is
    /// already present in the base interner (ontology has been cloned
    /// or the names were interned by the augmentation builder
    /// up-front). The clausifier itself never re-orders interner ids,
    /// so the only thing that needs care at the API surface is the
    /// order of `interner.intern_concept(...)` calls relative to
    /// fresh-name allocation.
    #[test]
    fn resume_produces_same_clauses_as_full_clausify() {
        // A ⊑ ∃R.B  (axiom 1) — introduces a fresh name X for ∃R.B.
        // C ⊑ ∃R.B  (axiom 2) — REUSES the cached fresh name X via
        // the structural transformer's cache.
        let build_a1 = |o: &mut Ontology| {
            let a = cn(o, "A");
            let b = cn(o, "B");
            let r = rn(o, "R");
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(a),
                Concept::exists(Role::Atomic(r), Concept::named(b)),
            ));
        };
        let build_a2 = |o: &mut Ontology| {
            let c_name = cn(o, "C");
            let b = cn(o, "B");
            let r = rn(o, "R");
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(c_name),
                Concept::exists(Role::Atomic(r), Concept::named(b)),
            ));
        };

        // Eager: clausify [A1, A2] in one shot. Interner ends up with
        // A, B, C interned BEFORE the clausifier's first fresh name
        // is allocated (ontology builder owns the order).
        let mut o_eager = Ontology::new();
        build_a1(&mut o_eager);
        build_a2(&mut o_eager);
        let eager = Clausifier::clausify(o_eager);

        // Incremental, mirroring the augmentation pattern: pre-intern
        // every concept the extension axiom uses BEFORE clausifying,
        // so the interner layout matches the eager run.
        let mut o_base = Ontology::new();
        build_a1(&mut o_base);
        // Pre-intern C in the base's interner so the eager and
        // incremental runs see the same id assignment.
        let _ = o_base.interner_mut().intern_concept("C");
        let (base, base_state) = Clausifier::clausify_with_state(o_base);

        let mut clausifier = Clausifier::resume(base_state);
        let c_name = clausifier.interner.intern_concept("C");
        let b = clausifier.interner.intern_concept("B");
        let r = clausifier.interner.intern_role("R");
        let a2_axiom = Axiom::SubClassOf(
            Concept::named(c_name),
            Concept::exists(Role::Atomic(r), Concept::named(b)),
        );
        // The eager run assigns AxiomId 1 to A2.
        clausifier.add_axiom(AxiomId::from_raw(1), a2_axiom);
        let extension = clausifier.finish();

        let combined: Vec<&DlClause> = base
            .clauses
            .iter()
            .chain(extension.clauses.iter())
            .collect();

        assert_eq!(
            combined.len(),
            eager.clauses.len(),
            "incremental + base clauses must match eager clauses count"
        );

        // Eager and incremental produce the same SET of clauses, but
        // not necessarily in the same order: eager interleaves
        // GCI-clauses with definition-clauses by emitting all GCIs
        // first then all defs once at the end; incremental emits the
        // base's defs at the end of the base run, then the
        // extension's GCIs. Compare as a multiset by debug-rendering
        // each clause and sorting (Atom doesn't implement Ord, but
        // its Debug output is deterministic).
        let render = |c: &DlClause| -> String {
            format!(
                "src={:?}|body={:?}|head={:?}|nv={}",
                c.source_axiom, c.body, c.head, c.num_vars
            )
        };
        let mut eager_keys: Vec<String> = eager.clauses.iter().map(render).collect();
        let mut inc_keys: Vec<String> = combined.iter().map(|&c| render(c)).collect();
        eager_keys.sort();
        inc_keys.sort();
        assert_eq!(
            eager_keys, inc_keys,
            "incremental + base must produce identical clause multiset to eager"
        );

        // Cache was preserved: the fresh name minted for ∃R.B during
        // [A1] is reused when A2 references the same subconcept; the
        // extension produces ZERO new definitions.
        assert!(
            extension.definitions_added.is_empty(),
            "shared subconcept should reuse base fresh name (no new defs): {:?}",
            extension.definitions_added
        );
    }

    /// Resume + add an axiom that needs k fresh names. The new fresh
    /// names must come AFTER the base's fresh names — no collision,
    /// monotonically increasing concept ids.
    #[test]
    fn resume_does_not_collide_fresh_names() {
        // Base: A ⊑ ∃R.B mints one fresh name (for ∃R.B).
        let mut base_ont = Ontology::new();
        {
            let a = cn(&mut base_ont, "A");
            let b = cn(&mut base_ont, "B");
            let r = rn(&mut base_ont, "R");
            base_ont.add_axiom(Axiom::SubClassOf(
                Concept::named(a),
                Concept::exists(Role::Atomic(r), Concept::named(b)),
            ));
        }
        let (base, base_state) = Clausifier::clausify_with_state(base_ont);
        assert_eq!(
            base.definitions.len(),
            1,
            "base should produce one fresh name for ∃R.B"
        );
        let &base_fresh = base.definitions.keys().next().unwrap();
        let base_concept_count = base_state.interner.concept_count();

        // Extension: D ⊑ ∃R.E mints a NEW fresh name (different
        // subconcept than the cached one). Use new role/concept
        // names to make the subconcept distinct.
        let mut clausifier = Clausifier::resume(base_state);
        let d = clausifier.interner.intern_concept("D");
        let e = clausifier.interner.intern_concept("E");
        let r2 = clausifier.interner.intern_role("R2");
        clausifier.add_axiom(
            AxiomId::from_raw(1),
            Axiom::SubClassOf(
                Concept::named(d),
                Concept::exists(Role::Atomic(r2), Concept::named(e)),
            ),
        );
        let extension = clausifier.finish();

        // Exactly one new fresh name in the extension.
        assert_eq!(extension.definitions_added.len(), 1);
        let &new_fresh = extension.definitions_added.keys().next().unwrap();
        // The new fresh id must be strictly greater than the base
        // fresh id — no collision, monotonic allocation.
        assert!(
            new_fresh.as_u32() > base_fresh.as_u32(),
            "extension fresh name {} must come after base fresh name {}",
            new_fresh.as_u32(),
            base_fresh.as_u32()
        );
        // And must come after every concept the base interner held.
        assert!(
            new_fresh.as_u32() >= base_concept_count as u32,
            "extension fresh name {} must come at or after base concept count {}",
            new_fresh.as_u32(),
            base_concept_count
        );
    }

    /// `ClausifierExtension::definitions_added` must be the DELTA —
    /// only definitions newly minted during the extension, never the
    /// base's.
    #[test]
    fn resume_definition_delta_excludes_base() {
        // Base: two SubClassOf axioms each minting one fresh name.
        let mut base_ont = Ontology::new();
        {
            let a = cn(&mut base_ont, "A");
            let b = cn(&mut base_ont, "B");
            let r = rn(&mut base_ont, "R");
            base_ont.add_axiom(Axiom::SubClassOf(
                Concept::named(a),
                Concept::exists(Role::Atomic(r), Concept::named(b)),
            ));
            let c = cn(&mut base_ont, "C");
            let d = cn(&mut base_ont, "D");
            let r2 = rn(&mut base_ont, "R2");
            base_ont.add_axiom(Axiom::SubClassOf(
                Concept::named(c),
                Concept::exists(Role::Atomic(r2), Concept::named(d)),
            ));
        }
        let (base, base_state) = Clausifier::clausify_with_state(base_ont);
        assert_eq!(base.definitions.len(), 2, "base should have 2 fresh names");
        let base_keys: Vec<ConceptName> = base.definitions.keys().copied().collect();

        // Extension: one new SubClassOf with a fresh subconcept.
        let mut clausifier = Clausifier::resume(base_state);
        let e = clausifier.interner.intern_concept("E");
        let f = clausifier.interner.intern_concept("F");
        let r3 = clausifier.interner.intern_role("R3");
        clausifier.add_axiom(
            AxiomId::from_raw(2),
            Axiom::SubClassOf(
                Concept::named(e),
                Concept::exists(Role::Atomic(r3), Concept::named(f)),
            ),
        );
        let extension = clausifier.finish();

        // Delta contains exactly one entry — the new fresh name.
        assert_eq!(
            extension.definitions_added.len(),
            1,
            "extension delta must have exactly the newly-minted definition"
        );
        for base_key in &base_keys {
            assert!(
                !extension.definitions_added.contains_key(base_key),
                "base fresh name {base_key:?} must NOT appear in extension delta"
            );
        }

        // Cross-check: state in the returned ClausifierExtension still
        // includes all base definitions plus the extension's.
        let total_defs = extension.state.transformer.definitions().len();
        assert_eq!(total_defs, 3, "post-extension state must have 3 defs total");
    }

    /// Two `resume(state)` runs followed by the same axiom sequence
    /// must produce byte-identical clauses. The determinism gate.
    #[test]
    fn resume_is_deterministic() {
        let build_base = || {
            let mut o = Ontology::new();
            let a = cn(&mut o, "A");
            let b = cn(&mut o, "B");
            let r = rn(&mut o, "R");
            o.add_axiom(Axiom::SubClassOf(
                Concept::named(a),
                Concept::exists(Role::Atomic(r), Concept::named(b)),
            ));
            o
        };
        let run_extension = || {
            let (_, state) = Clausifier::clausify_with_state(build_base());
            let mut clausifier = Clausifier::resume(state);
            let c = clausifier.interner.intern_concept("C");
            let b = clausifier.interner.intern_concept("B");
            let r = clausifier.interner.intern_role("R");
            clausifier.add_axiom(
                AxiomId::from_raw(1),
                Axiom::SubClassOf(
                    Concept::named(c),
                    Concept::exists(Role::Atomic(r), Concept::named(b)),
                ),
            );
            clausifier.finish()
        };
        let r1 = run_extension();
        let r2 = run_extension();
        assert_eq!(r1.clauses.len(), r2.clauses.len());
        for (c1, c2) in r1.clauses.iter().zip(r2.clauses.iter()) {
            assert_eq!(c1.source_axiom, c2.source_axiom);
            assert_eq!(c1.body, c2.body);
            assert_eq!(c1.head, c2.head);
            assert_eq!(c1.num_vars, c2.num_vars);
        }
        assert_eq!(r1.definitions_added.len(), r2.definitions_added.len());
    }
}
