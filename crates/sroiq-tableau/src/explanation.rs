//! Proof tree extraction and rendering (PLAN §5.2).
//!
//! Every fact derived during reasoning records a [`crate::proof::ProofNode`]
//! tying its conclusion to the [`crate::proof::Justification`] that
//! produced it and the premises the justification depends on. This
//! module wraps that DAG with:
//!
//! - [`Proof`] — an owning snapshot of `(root, ProofGraph, Ontology)`,
//!   the three pieces a renderer needs to produce a self-contained
//!   explanation independent of the reasoner that built it.
//! - text rendering of the proof tree, with [`ConceptName`], [`Role`],
//!   and [`IndividualName`] resolved through the ontology's
//!   [`sroiq_syntax::Interner`] back to their input IRIs / fragments.
//! - [`Proof::used_axioms`] — every input [`AxiomId`] cited as a
//!   `Justification::Asserted` leaf, the seed for minimal-justification
//!   work in Phase 6.
//!
//! ## Scope
//!
//! Phase 5 covers proof rendering for **positive** entailments — the
//! conclusion bottoms out at a clash, e.g. `O ∪ {C(probe)}` is
//! inconsistent ⇒ `C` is unsatisfiable. Negative-entailment witnesses
//! (a saturated branch model proving non-subsumption) are deferred:
//! the calculus already builds the model, but rendering it usefully is
//! Phase 6 (PLAN §5.2).
//!
//! ## Determinism
//!
//! `render` walks proof children in their stored order with
//! deduplication keyed on [`sroiq_syntax::ProofNodeId`], so the same
//! proof produces byte-identical output across runs.

use crate::proof::{ClashKind, Justification, ProofConclusion, ProofGraph};
use slotmap::Key;
use sroiq_syntax::{
    Axiom, AxiomId, ClauseId, Concept, ConceptName, IndividualName, Interner, NodeId, Ontology,
    Polarity, ProofNodeId, Role, SubRoleExpression,
};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Stable, compact rendering of a [`NodeId`].
///
/// `slotmap` keys are wider than `u32` and otherwise leak slot/version
/// internals if rendered via `Debug`. We project to `Key::data().as_ffi()`
/// — the same projection blocking ordering uses, so node labels in the
/// proof and in trace output agree.
fn node_label(n: NodeId) -> u64 {
    n.data().as_ffi()
}

// ---------------------------------------------------------------- Proof

/// Self-contained snapshot of a proof tree.
///
/// Owns the [`ProofGraph`], [`Ontology`], and the clause→axiom
/// provenance mapping needed to render a proof independently of the
/// reasoner that produced it. Cheap to clone if the caller wants to
/// retain proofs across queries.
#[derive(Clone, Debug)]
pub struct Proof {
    /// The proof's root — typically a [`ProofConclusion::Clash`] for
    /// positive entailment queries.
    pub root: ProofNodeId,
    /// Snapshot of the proof DAG at the moment the conclusion was
    /// reached. Append-only, so backjumped nodes remain visible but
    /// won't be reached from `root`.
    pub graph: ProofGraph,
    /// The ontology compiled into the reasoner that produced `graph`.
    /// Includes any synthetic axioms the service introduced (probe
    /// `C(a*)` for satisfiability, `¬D(probe)` for subsumption, …).
    pub ontology: Ontology,
    /// Source axiom for each absorbed DL-clause, indexed by
    /// [`ClauseId`]. Lets `used_axioms` and the renderer follow
    /// `HyperResolution` cites back to the input axiom they came from.
    pub clause_sources: Vec<AxiomId>,
    /// Expansion support is lifted before callers filter query-assumption IDs.
    pub source_origins: std::sync::Arc<sroiq_normalize::definitions::SourceOrigins>,
}

impl Proof {
    /// The conclusion at the proof's root, if `root` resolves.
    pub fn root_conclusion(&self) -> Option<&ProofConclusion> {
        self.graph.get(self.root).map(|n| &n.conclusion)
    }

    /// Every input [`AxiomId`] cited as an `Asserted` leaf in the
    /// proof DAG reachable from `root`.
    ///
    /// Phase 6's minimal-justification finder consumes this set as the
    /// initial candidate justification before running Reiter's HSDT.
    pub fn used_axioms(&self) -> BTreeSet<AxiomId> {
        let mut acc = BTreeSet::new();
        let mut visited: BTreeSet<ProofNodeId> = BTreeSet::new();
        self.collect_axioms(self.root, &mut acc, &mut visited);
        let mut originals = self.source_origins.lift(acc);
        // Population certificates already cite original source IDs. Lift
        // executable premises first, then add these without a second expansion.
        for id in visited {
            if let Some(node) = self.graph.get(id) {
                match &node.justification {
                    Justification::PopulationEmpty { certificate, .. } => {
                        originals.extend(certificate.support().iter().copied())
                    }
                    Justification::SuccessorCoverClash { certificate, .. } => {
                        originals.extend(certificate.support().iter().copied())
                    }
                    Justification::PopulationDivisibility { certificate } => {
                        originals.extend(certificate.support().iter().copied())
                    }
                    Justification::CheckedImplicationClash { certificate, .. } => {
                        originals.extend(certificate.support().iter().copied())
                    }
                    _ => {}
                }
            }
        }
        add_datatype_definition_support(&self.ontology, &mut originals);
        originals
    }

    /// Every cited [`AxiomId`] belonging to `source` (excluding synthetic query
    /// assumptions appended past `source.len()`).
    #[must_use]
    pub fn source_axiom_ids(&self, source: &Ontology) -> BTreeSet<AxiomId> {
        self.used_axioms()
            .into_iter()
            .filter(|id| source.axiom(*id).is_some())
            .collect()
    }

    fn collect_axioms(
        &self,
        id: ProofNodeId,
        acc: &mut BTreeSet<AxiomId>,
        visited: &mut BTreeSet<ProofNodeId>,
    ) {
        if !visited.insert(id) {
            return;
        }
        let Some(node) = self.graph.get(id) else {
            return;
        };
        match &node.justification {
            Justification::PopulationDivisibility { .. } => {}
            Justification::CheckedImplicationClash { denial, .. } => {
                acc.insert(*denial);
            }
            Justification::PopulationEmpty { membership, .. } => {
                self.collect_axioms(*membership, acc, visited);
            }
            Justification::SuccessorCoverClash {
                membership,
                exclusion,
                ..
            } => {
                self.collect_axioms(*membership, acc, visited);
                self.collect_axioms(*exclusion, acc, visited);
            }
            Justification::IdentityMerge { premises } => {
                for premise in premises {
                    self.collect_axioms(*premise, acc, visited);
                }
            }
            Justification::InverseRoleExpansion { premise }
            | Justification::SelfRoleExpansion { premise }
            | Justification::SelfRoleIntroduction { premise }
            | Justification::NominalEquality { premise } => {
                self.collect_axioms(*premise, acc, visited);
            }
            Justification::PropertyInclusion {
                source_axiom,
                premise,
            }
            | Justification::NominalAbsorption {
                source_axiom,
                premise,
            } => {
                if source_axiom.as_u32() != u32::MAX {
                    acc.insert(*source_axiom);
                }
                self.collect_axioms(*premise, acc, visited);
            }
            Justification::Asserted { axiom } => {
                // Synthetic axioms are flagged by the reasoner with
                // u32::MAX; only count real input axioms here.
                if axiom.as_u32() != u32::MAX {
                    acc.insert(*axiom);
                }
            }
            Justification::RoleChain {
                source_axiom,
                first,
                second,
            }
            | Justification::FunctionalEquality {
                source_axiom,
                first,
                second,
            } => {
                if source_axiom.as_u32() != u32::MAX {
                    acc.insert(*source_axiom);
                }
                self.collect_axioms(*first, acc, visited);
                self.collect_axioms(*second, acc, visited);
            }
            Justification::AtMostMerge { premises } => {
                for premise in premises {
                    self.collect_axioms(*premise, acc, visited);
                }
            }
            Justification::HyperResolution { clause, premises } => {
                // The clause's source axiom is the input the user
                // wrote down — credit it as part of the justification.
                if let Some(axiom) = self.clause_source(*clause)
                    && axiom.as_u32() != u32::MAX
                {
                    acc.insert(axiom);
                }
                for p in premises {
                    self.collect_axioms(*p, acc, visited);
                }
            }
            Justification::BranchExhaustion {
                clause,
                premises,
                failures,
            } => {
                if let Some(axiom) = self.clause_source(*clause)
                    && axiom.as_u32() != u32::MAX
                {
                    acc.insert(axiom);
                }
                for proof in premises.iter().chain(failures) {
                    self.collect_axioms(*proof, acc, visited);
                }
            }
            Justification::NogoodReplay { source, premises } => {
                self.collect_axioms(*source, acc, visited);
                for premise in premises {
                    self.collect_axioms(*premise, acc, visited);
                }
            }
            Justification::KeyEquality {
                source_axiom,
                premises,
            }
            | Justification::RoleAbsorption {
                source_axiom,
                premises,
            } => {
                if source_axiom.as_u32() != u32::MAX {
                    acc.insert(*source_axiom);
                }
                for premise in premises {
                    self.collect_axioms(*premise, acc, visited);
                }
            }
            Justification::JointDataConstraints {
                source_axioms,
                premises,
                ..
            } => {
                acc.extend(
                    source_axioms
                        .iter()
                        .copied()
                        .filter(|axiom| axiom.as_u32() != u32::MAX),
                );
                for premise in premises {
                    self.collect_axioms(*premise, acc, visited);
                }
            }
            Justification::DataWitnessRejection {
                candidate,
                failures,
            } => {
                self.collect_axioms(*candidate, acc, visited);
                for failure in failures {
                    self.collect_axioms(*failure, acc, visited);
                }
            }
            Justification::NominalConstraintRefutation { source_axioms }
            | Justification::UnaryClassConstraintRefutation { source_axioms } => {
                acc.extend(
                    source_axioms
                        .iter()
                        .copied()
                        .filter(|source| source.as_u32() != u32::MAX),
                );
            }
            Justification::ExistentialIntro { triggering, .. }
            | Justification::AtLeastIntro { triggering, .. } => {
                self.collect_axioms(*triggering, acc, visited);
            }
            Justification::AutomatonStep {
                forall,
                edges,
                source_axioms,
            } => {
                acc.extend(source_axioms.iter().copied());
                self.collect_axioms(*forall, acc, visited);
                for edge in edges {
                    self.collect_axioms(*edge, acc, visited);
                }
            }
            Justification::Reflexivity => {}
            Justification::AbsorptionPropagation {
                parent,
                source_axiom,
                ..
            } => {
                // Cite the source axiom that introduced the direct
                // `A ⊑ B` edge — absorbed binary subsumption replaces
                // a Horn clause whose source axiom would have been
                // credited via HyperResolution.
                if source_axiom.as_u32() != u32::MAX {
                    acc.insert(*source_axiom);
                }
                self.collect_axioms(*parent, acc, visited);
            }
            Justification::DisjointnessAbsorption {
                a_proof,
                b_proof,
                source_axiom,
            } => {
                // Phase 13/7 — cite the disjointness axiom and walk
                // both contradicting facts. The witnesses array on the
                // Clash conclusion duplicates a/b proofs (handled
                // unconditionally below) but `visited` deduplicates.
                if source_axiom.as_u32() != u32::MAX {
                    acc.insert(*source_axiom);
                }
                self.collect_axioms(*a_proof, acc, visited);
                self.collect_axioms(*b_proof, acc, visited);
            }
            Justification::DisjointRoleProperties {
                r_proof,
                s_proof,
                source_axiom,
            } => {
                // Phase 13/8 — same pattern as DisjointnessAbsorption,
                // but for object-property disjointness clashes.
                if source_axiom.as_u32() != u32::MAX {
                    acc.insert(*source_axiom);
                }
                self.collect_axioms(*r_proof, acc, visited);
                self.collect_axioms(*s_proof, acc, visited);
            }
            Justification::NegativeRoleAssertionClash {
                edge_proof,
                source_axiom,
            } => {
                // Phase 13/9 — cite the negative-assertion source axiom
                // and walk the contradicting edge proof.
                if source_axiom.as_u32() != u32::MAX {
                    acc.insert(*source_axiom);
                }
                self.collect_axioms(*edge_proof, acc, visited);
            }
            Justification::IrreflexivityViolation {
                edge_proof,
                source_axiom,
            } => {
                if source_axiom.as_u32() != u32::MAX {
                    acc.insert(*source_axiom);
                }
                self.collect_axioms(*edge_proof, acc, visited);
            }
            Justification::AsymmetryViolation {
                forward_proof,
                backward_proof,
                source_axiom,
            } => {
                if source_axiom.as_u32() != u32::MAX {
                    acc.insert(*source_axiom);
                }
                self.collect_axioms(*forward_proof, acc, visited);
                self.collect_axioms(*backward_proof, acc, visited);
            }
            Justification::MergeMigration { original, cause } => {
                self.collect_axioms(*original, acc, visited);
                if let Some(cause) = cause {
                    self.collect_axioms(*cause, acc, visited);
                }
            }
        }
        // Clash conclusions cite their witnesses directly; recurse
        // into them too.
        if let ProofConclusion::Clash { witnesses, .. } = &node.conclusion {
            for w in witnesses {
                self.collect_axioms(*w, acc, visited);
            }
        }
    }

    /// Source axiom for clause `id`, if known. The mapping is captured
    /// at proof-snapshot time from the absorbed clause set.
    fn clause_source(&self, id: ClauseId) -> Option<AxiomId> {
        self.clause_sources.get(id.as_u32() as usize).copied()
    }

    /// Render the proof tree as multiline text.
    ///
    /// Each line corresponds to one proof node, indented to reflect
    /// depth. Children are deduplicated: a fact reused as a premise in
    /// multiple places is fully expanded the first time and printed as
    /// a back-reference (`(see above)`) thereafter, so the rendering
    /// stays a tree of finite size even for highly shared proof DAGs.
    pub fn render(&self) -> String {
        let mut out = String::new();
        let mut visited: BTreeSet<ProofNodeId> = BTreeSet::new();
        self.render_node(self.root, 0, &mut visited, &mut out);
        let mut raw = BTreeSet::new();
        self.collect_axioms(self.root, &mut raw, &mut BTreeSet::new());
        for source in self
            .source_origins
            .lift(raw.iter().copied())
            .difference(&raw)
        {
            let _ = writeln!(
                out,
                "definition support: {}",
                format_axiom_id(*source, &self.ontology)
            );
        }
        out
    }

    fn render_node(
        &self,
        id: ProofNodeId,
        depth: usize,
        visited: &mut BTreeSet<ProofNodeId>,
        out: &mut String,
    ) {
        let indent = "  ".repeat(depth);
        let Some(node) = self.graph.get(id) else {
            let _ = writeln!(out, "{indent}<missing proof node>");
            return;
        };
        let conclusion = format_conclusion(&node.conclusion, self.ontology.interner());
        let already_seen = !visited.insert(id);
        if already_seen {
            let _ = writeln!(out, "{indent}- {conclusion} (see above)");
            return;
        }
        let _ = writeln!(out, "{indent}- {conclusion}");

        // For Clash conclusions, the witnesses ARE the contradicting
        // facts. Render them once via the justification (HyperResolution
        // premises overlap with witnesses for empty-head clashes;
        // Reflexivity carries no premises so we render witnesses
        // explicitly).
        let is_clash = matches!(node.conclusion, ProofConclusion::Clash { .. });

        match &node.justification {
            Justification::IdentityMerge { premises } => {
                let _ = writeln!(out, "{indent}  by IdentityMerge");
                for premise in premises {
                    self.render_node(*premise, depth + 2, visited, out);
                }
            }
            Justification::NominalEquality { premise } => {
                let _ = writeln!(out, "{indent}  by NominalEquality");
                self.render_node(*premise, depth + 2, visited, out);
            }
            Justification::InverseRoleExpansion { premise } => {
                let _ = writeln!(out, "{indent}  by InverseRoleExpansion");
                self.render_node(*premise, depth + 2, visited, out);
            }
            Justification::SelfRoleExpansion { premise } => {
                let _ = writeln!(out, "{indent}  by SelfRoleExpansion");
                self.render_node(*premise, depth + 2, visited, out);
            }
            Justification::SelfRoleIntroduction { premise } => {
                let _ = writeln!(out, "{indent}  by SelfRoleIntroduction");
                self.render_node(*premise, depth + 2, visited, out);
            }
            Justification::PropertyInclusion {
                source_axiom,
                premise,
            } => {
                let source = format_axiom_id(*source_axiom, &self.ontology);
                let _ = writeln!(out, "{indent}  by PropertyInclusion: {source}");
                self.render_node(*premise, depth + 2, visited, out);
            }
            Justification::Asserted { axiom } => {
                let axiom_text = format_axiom_id(*axiom, &self.ontology);
                let _ = writeln!(out, "{indent}  by Asserted: {axiom_text}");
            }
            Justification::RoleChain {
                source_axiom,
                first,
                second,
            } => {
                let source = format_axiom_id(*source_axiom, &self.ontology);
                let _ = writeln!(out, "{indent}  by RoleChain: {source}");
                self.render_node(*first, depth + 2, visited, out);
                self.render_node(*second, depth + 2, visited, out);
            }
            Justification::AtMostMerge { premises } => {
                let _ = writeln!(out, "{indent}  by AtMostMerge");
                for premise in premises {
                    self.render_node(*premise, depth + 2, visited, out);
                }
            }
            Justification::HyperResolution { clause, premises } => {
                let provenance = match self.clause_source(*clause) {
                    Some(axiom) => format!(" from {}", format_axiom_id(axiom, &self.ontology)),
                    None => String::new(),
                };
                let _ = writeln!(
                    out,
                    "{indent}  by HyperResolution (clause C{}){provenance}",
                    clause.as_u32()
                );
                for p in premises {
                    self.render_node(*p, depth + 2, visited, out);
                }
            }
            Justification::BranchExhaustion {
                clause,
                premises,
                failures,
            } => {
                let provenance = match self.clause_source(*clause) {
                    Some(axiom) => format!(" from {}", format_axiom_id(axiom, &self.ontology)),
                    None => String::new(),
                };
                let _ = writeln!(
                    out,
                    "{indent}  by BranchExhaustion (clause C{}){provenance}",
                    clause.as_u32()
                );
                for proof in premises.iter().chain(failures) {
                    self.render_node(*proof, depth + 2, visited, out);
                }
            }
            Justification::NogoodReplay { source, premises } => {
                let _ = writeln!(out, "{indent}  by NogoodReplay");
                self.render_node(*source, depth + 2, visited, out);
                for premise in premises {
                    self.render_node(*premise, depth + 2, visited, out);
                }
            }
            Justification::ExistentialIntro {
                on_node,
                triggering,
            } => {
                let _ = writeln!(
                    out,
                    "{indent}  by ExistentialIntro on N{}",
                    node_label(*on_node)
                );
                self.render_node(*triggering, depth + 2, visited, out);
            }
            Justification::AtLeastIntro {
                on_node,
                triggering,
                successor_index,
            } => {
                let _ = writeln!(
                    out,
                    "{indent}  by AtLeastIntro on N{} (#{successor_index})",
                    node_label(*on_node)
                );
                self.render_node(*triggering, depth + 2, visited, out);
            }
            Justification::AutomatonStep {
                forall,
                edges,
                source_axioms,
            } => {
                let _ = writeln!(out, "{indent}  by AutomatonStep");
                for source in source_axioms {
                    let _ = writeln!(
                        out,
                        "{indent}    using {}",
                        format_axiom_id(*source, &self.ontology)
                    );
                }
                self.render_node(*forall, depth + 2, visited, out);
                for edge in edges {
                    self.render_node(*edge, depth + 2, visited, out);
                }
            }
            Justification::FunctionalEquality {
                source_axiom,
                first,
                second,
            } => {
                let source = format_axiom_id(*source_axiom, &self.ontology);
                let _ = writeln!(out, "{indent}  by FunctionalEquality: {source}");
                self.render_node(*first, depth + 2, visited, out);
                self.render_node(*second, depth + 2, visited, out);
            }
            Justification::KeyEquality {
                source_axiom,
                premises,
            } => {
                let provenance = format_axiom_id(*source_axiom, &self.ontology);
                let _ = writeln!(out, "{indent}  by KeyEquality from {provenance}");
                for premise in premises {
                    self.render_node(*premise, depth + 2, visited, out);
                }
            }
            Justification::RoleAbsorption {
                source_axiom,
                premises,
            } => {
                let _ = writeln!(
                    out,
                    "{indent}  by RoleAbsorption: {}",
                    format_axiom_id(*source_axiom, &self.ontology)
                );
                for premise in premises {
                    self.render_node(*premise, depth + 2, visited, out);
                }
            }
            Justification::NominalAbsorption {
                source_axiom,
                premise,
            } => {
                let _ = writeln!(
                    out,
                    "{indent}  by NominalAbsorption: {}",
                    format_axiom_id(*source_axiom, &self.ontology)
                );
                self.render_node(*premise, depth + 2, visited, out);
            }
            Justification::JointDataConstraints {
                source_axioms,
                premises,
                model_choice,
            } => {
                let _ = writeln!(
                    out,
                    "{indent}  by JointDataConstraints (model choice: {model_choice})"
                );
                for axiom in source_axioms {
                    let _ = writeln!(
                        out,
                        "{indent}    {}",
                        format_axiom_id(*axiom, &self.ontology)
                    );
                }
                for premise in premises {
                    self.render_node(*premise, depth + 2, visited, out);
                }
            }
            Justification::DataWitnessRejection {
                candidate,
                failures,
            } => {
                let _ = writeln!(out, "{indent}  by DataWitnessRejection");
                self.render_node(*candidate, depth + 2, visited, out);
                for failure in failures {
                    self.render_node(*failure, depth + 2, visited, out);
                }
            }
            Justification::NominalConstraintRefutation { source_axioms } => {
                let _ = writeln!(out, "{indent}  by exact finite nominal refutation");
                for axiom in source_axioms {
                    let _ = writeln!(
                        out,
                        "{indent}    {}",
                        format_axiom_id(*axiom, &self.ontology)
                    );
                }
            }
            Justification::UnaryClassConstraintRefutation { source_axioms } => {
                let _ = writeln!(out, "{indent}  by exact finite unary class refutation");
                for axiom in source_axioms {
                    let _ = writeln!(
                        out,
                        "{indent}    {}",
                        format_axiom_id(*axiom, &self.ontology)
                    );
                }
            }
            Justification::PopulationEmpty {
                certificate,
                membership,
            } => {
                let _ = writeln!(
                    out,
                    "{indent}  source-certified finite population: {} is empty",
                    format_concept_name(certificate.class(), self.ontology.interner())
                );
                for source in certificate.support() {
                    let _ = writeln!(
                        out,
                        "{indent}    {}",
                        format_axiom_id(*source, &certificate.certificate().source)
                    );
                }
                self.render_node(*membership, depth + 2, visited, out);
            }
            Justification::SuccessorCoverClash {
                certificate,
                membership,
                exclusion,
            } => {
                let c = certificate.certificate();
                let _ = writeln!(
                    out,
                    "{indent}  source-certified successor cover: at least {} successors in {}",
                    c.lower,
                    format_concept_name(c.filler, self.ontology.interner())
                );
                for source in certificate.support() {
                    let _ = writeln!(out, "{indent}    {}", format_axiom_id(*source, &c.source));
                }
                self.render_node(*membership, depth + 2, visited, out);
                self.render_node(*exclusion, depth + 2, visited, out);
            }
            Justification::PopulationDivisibility { certificate } => {
                let c = certificate.certificate();
                let _ = writeln!(
                    out,
                    "{indent}  source-certified finite fibre: {} is not divisible by {}",
                    c.dividend, c.divisor
                );
                for source in certificate.support() {
                    let _ = writeln!(out, "{indent}    {}", format_axiom_id(*source, &c.source));
                }
            }
            Justification::CheckedImplicationClash {
                certificate,
                denial,
            } => {
                let _ = writeln!(
                    out,
                    "{indent}  by checked source implication and {}",
                    format_axiom_id(*denial, &self.ontology)
                );
                for source in certificate.support() {
                    let _ = writeln!(
                        out,
                        "{indent}    {}",
                        format_axiom_id(*source, certificate.source())
                    );
                }
            }
            Justification::Reflexivity => {
                let _ = writeln!(out, "{indent}  by Reflexivity");
                // Polarity-clash justification carries no premises; the
                // witnesses on the conclusion ARE the proof of the two
                // contradicting facts. Render them now.
                if is_clash && let ProofConclusion::Clash { witnesses, .. } = &node.conclusion {
                    for w in witnesses {
                        self.render_node(*w, depth + 2, visited, out);
                    }
                }
            }
            Justification::AbsorptionPropagation {
                parent,
                sub,
                sup,
                source_axiom,
            } => {
                let interner = self.ontology.interner();
                let sub_iri = interner.resolve_concept(*sub).unwrap_or("<unknown>");
                let sup_iri = interner.resolve_concept(*sup).unwrap_or("<unknown>");
                let provenance = if source_axiom.as_u32() != u32::MAX {
                    format!(" from {}", format_axiom_id(*source_axiom, &self.ontology))
                } else {
                    String::new()
                };
                let _ = writeln!(
                    out,
                    "{indent}  by AbsorptionPropagation: {sub_iri} ⊑ {sup_iri}{provenance}"
                );
                self.render_node(*parent, depth + 2, visited, out);
            }
            Justification::DisjointnessAbsorption {
                a_proof,
                b_proof,
                source_axiom,
            } => {
                let provenance = if source_axiom.as_u32() != u32::MAX {
                    format!(" from {}", format_axiom_id(*source_axiom, &self.ontology))
                } else {
                    String::new()
                };
                let _ = writeln!(out, "{indent}  by DisjointnessAbsorption{provenance}");
                self.render_node(*a_proof, depth + 2, visited, out);
                self.render_node(*b_proof, depth + 2, visited, out);
            }
            Justification::DisjointRoleProperties {
                r_proof,
                s_proof,
                source_axiom,
            } => {
                let provenance = if source_axiom.as_u32() != u32::MAX {
                    format!(" from {}", format_axiom_id(*source_axiom, &self.ontology))
                } else {
                    String::new()
                };
                let _ = writeln!(out, "{indent}  by DisjointRoleProperties{provenance}");
                self.render_node(*r_proof, depth + 2, visited, out);
                self.render_node(*s_proof, depth + 2, visited, out);
            }
            Justification::NegativeRoleAssertionClash {
                edge_proof,
                source_axiom,
            } => {
                let provenance = if source_axiom.as_u32() != u32::MAX {
                    format!(" from {}", format_axiom_id(*source_axiom, &self.ontology))
                } else {
                    String::new()
                };
                let _ = writeln!(out, "{indent}  by NegativeRoleAssertionClash{provenance}");
                self.render_node(*edge_proof, depth + 2, visited, out);
                if let ProofConclusion::Clash { witnesses, .. } = &node.conclusion {
                    for witness in witnesses {
                        if witness != edge_proof {
                            self.render_node(*witness, depth + 2, visited, out);
                        }
                    }
                }
            }
            Justification::IrreflexivityViolation {
                edge_proof,
                source_axiom,
            } => {
                let provenance = if source_axiom.as_u32() != u32::MAX {
                    format!(" from {}", format_axiom_id(*source_axiom, &self.ontology))
                } else {
                    String::new()
                };
                let _ = writeln!(out, "{indent}  by IrreflexivityViolation{provenance}");
                self.render_node(*edge_proof, depth + 2, visited, out);
            }
            Justification::AsymmetryViolation {
                forward_proof,
                backward_proof,
                source_axiom,
            } => {
                let provenance = if source_axiom.as_u32() != u32::MAX {
                    format!(" from {}", format_axiom_id(*source_axiom, &self.ontology))
                } else {
                    String::new()
                };
                let _ = writeln!(out, "{indent}  by AsymmetryViolation{provenance}");
                self.render_node(*forward_proof, depth + 2, visited, out);
                self.render_node(*backward_proof, depth + 2, visited, out);
            }
            Justification::MergeMigration { original, cause } => {
                let _ = writeln!(out, "{indent}  by MergeMigration");
                self.render_node(*original, depth + 2, visited, out);
                if let Some(cause) = cause {
                    self.render_node(*cause, depth + 2, visited, out);
                }
            }
        }
    }
}

fn add_datatype_definition_support(ontology: &Ontology, support: &mut BTreeSet<AxiomId>) {
    let dependencies = datatype_definition_dependencies(ontology, support);
    support.extend(dependencies);
}

pub(crate) fn datatype_definition_dependencies(
    ontology: &Ontology,
    support: &BTreeSet<AxiomId>,
) -> BTreeSet<AxiomId> {
    use sroiq_syntax::datatype::{DataRange, Datatype};

    let mut definitions = BTreeMap::new();
    for (id, axiom) in ontology.axioms() {
        if let Axiom::DatatypeDefinition(Datatype::Custom(iri), range) = axiom {
            definitions.entry(iri.clone()).or_insert((id, range));
        }
    }
    if definitions.is_empty() {
        return BTreeSet::new();
    }

    let mut pending = BTreeSet::new();
    for &id in support.iter() {
        if let Some(axiom) = ontology.axiom(id) {
            collect_axiom_datatypes(axiom, &mut pending);
        }
    }
    let mut expanded = BTreeSet::new();
    let mut required = BTreeSet::new();
    while let Some(iri) = pending.pop_first() {
        if !expanded.insert(iri.clone()) {
            continue;
        }
        let Some(&(definition, range)) = definitions.get(&iri) else {
            continue;
        };
        required.insert(definition);
        collect_range_datatypes(range, &mut pending);
    }

    fn collect_datatype(datatype: &Datatype, out: &mut BTreeSet<String>) {
        if let Datatype::Custom(iri) = datatype {
            out.insert(iri.clone());
        }
    }

    fn collect_literal(literal: &sroiq_syntax::Literal, out: &mut BTreeSet<String>) {
        collect_datatype(&literal.datatype, out);
    }

    fn collect_range_datatypes(range: &DataRange, out: &mut BTreeSet<String>) {
        match range {
            DataRange::Datatype(datatype) => collect_datatype(datatype, out),
            DataRange::Restriction { base, facets } => {
                collect_datatype(base, out);
                for (_, bound) in facets {
                    collect_literal(bound, out);
                }
            }
            DataRange::OneOf(values) => {
                for value in values {
                    collect_literal(value, out);
                }
            }
            DataRange::Intersection(parts) | DataRange::Union(parts) => {
                for part in parts {
                    collect_range_datatypes(part, out);
                }
            }
            DataRange::Complement(inner) => collect_range_datatypes(inner, out),
        }
    }

    fn collect_concept_datatypes(concept: &Concept, out: &mut BTreeSet<String>) {
        match concept {
            Concept::Not(inner)
            | Concept::Exists(_, inner)
            | Concept::Forall(_, inner)
            | Concept::AtLeast(_, _, inner)
            | Concept::AtMost(_, _, inner) => collect_concept_datatypes(inner, out),
            Concept::And(parts) | Concept::Or(parts) => {
                for part in parts {
                    collect_concept_datatypes(part, out);
                }
            }
            Concept::DataSomeValuesFrom(_, range)
            | Concept::DataAllValuesFrom(_, range)
            | Concept::DataMinCardinality(_, _, range)
            | Concept::DataMaxCardinality(_, _, range) => collect_range_datatypes(range, out),
            Concept::DataHasValue(_, value) => collect_literal(value, out),
            Concept::Top
            | Concept::Bottom
            | Concept::Named(_)
            | Concept::Nominal(_)
            | Concept::HasSelf(_) => {}
        }
    }

    fn collect_axiom_datatypes(axiom: &Axiom, out: &mut BTreeSet<String>) {
        match axiom {
            Axiom::SubClassOf(left, right) => {
                collect_concept_datatypes(left, out);
                collect_concept_datatypes(right, out);
            }
            Axiom::EquivalentClasses(parts) | Axiom::DisjointClasses(parts) => {
                for part in parts {
                    collect_concept_datatypes(part, out);
                }
            }
            Axiom::ClassAssertion(concept, _)
            | Axiom::ObjectPropertyDomain(_, concept)
            | Axiom::ObjectPropertyRange(_, concept)
            | Axiom::DataPropertyDomain(_, concept)
            | Axiom::HasKey(concept, _, _) => collect_concept_datatypes(concept, out),
            Axiom::DataPropertyRange(_, range) | Axiom::DatatypeDefinition(_, range) => {
                collect_range_datatypes(range, out);
            }
            Axiom::DataPropertyAssertion(_, _, literal)
            | Axiom::NegativeDataPropertyAssertion(_, _, literal) => {
                collect_literal(literal, out);
            }
            _ => {}
        }
    }
    required
}

// ----------------------------------------------------------- formatters

fn format_conclusion(c: &ProofConclusion, interner: &Interner) -> String {
    match c {
        ProofConclusion::Concept { n, c, polarity } => {
            let name = format_concept_name(*c, interner);
            let prefix = if *polarity == Polarity::Pos { "" } else { "¬" };
            format!("{prefix}{name}(N{})", node_label(*n))
        }
        ProofConclusion::Edge { from, to, role } => {
            format!(
                "{role_str}(N{}, N{})",
                node_label(*from),
                node_label(*to),
                role_str = format_role(*role, interner)
            )
        }
        ProofConclusion::SelfRole { n, r, polarity } => {
            let prefix = if *polarity == Polarity::Pos { "" } else { "¬" };
            format!(
                "{prefix}∃{}.Self(N{})",
                format_role(*r, interner),
                node_label(*n)
            )
        }
        ProofConclusion::Nominal { n, o, polarity } => {
            let prefix = if *polarity == Polarity::Pos { "" } else { "¬" };
            format!(
                "{prefix}{{{}}}(N{})",
                format_individual_name(*o, interner),
                node_label(*n)
            )
        }
        ProofConclusion::Equality { a, b } => {
            format!("N{} ≈ N{}", node_label(*a), node_label(*b))
        }
        ProofConclusion::DataProperty { from, p, to } => {
            let lit = interner
                .resolve_literal(*to)
                .map(|l| format!("{l:?}"))
                .unwrap_or_else(|| format!("L{}", to.as_u32()));
            format!(
                "{}(N{}, {})",
                format_dataproperty(*p, interner),
                node_label(*from),
                lit
            )
        }
        ProofConclusion::DataValueExclusion { from, p, value } => {
            format!(
                "{}(N{}, {:?}) is excluded",
                format_dataproperty(*p, interner),
                node_label(*from),
                value
            )
        }
        ProofConclusion::SymbolicDataConstraint { from, p, value } => match value {
            Some(value) => format!(
                "{}(N{}, {:?}) is symbolically excluded",
                format_dataproperty(*p, interner),
                node_label(*from),
                value
            ),
            None => format!(
                "symbolic data constraint for {}(N{})",
                format_dataproperty(*p, interner),
                node_label(*from)
            ),
        },
        ProofConclusion::SymbolicKeyWitness { a, b, p } => format!(
            "N{} and N{} necessarily share a {} value",
            node_label(*a),
            node_label(*b),
            format_dataproperty(*p, interner)
        ),
        ProofConclusion::Clash { kind, .. } => {
            format!("⊥ ({})", format_clash_kind(kind, interner))
        }
    }
}

fn format_clash_kind(k: &ClashKind, interner: &Interner) -> String {
    match k {
        ClashKind::ConceptPolarity => "concept polarity".to_string(),
        ClashKind::NominalPolarity => "nominal polarity".to_string(),
        ClashKind::SelfPolarity => "self-role polarity".to_string(),
        ClashKind::Bottom => "bottom".to_string(),
        ClashKind::DistinctNominalsMerged => "distinct nominals merged".to_string(),
        ClashKind::Datatype { property, violator } => {
            let p_name = interner
                .resolve_data_property(*property)
                .map(short_name)
                .unwrap_or_else(|| format!("P{}", property.as_u32()));
            format!("datatype violation on {p_name} by {violator:?}")
        }
        ClashKind::AtMostZero => "at-most zero".to_string(),
        ClashKind::CheckerError(msg) => format!("checker error: {msg}"),

        ClashKind::Other(msg) => msg.to_string(),
    }
}

fn format_concept_name(c: ConceptName, interner: &Interner) -> String {
    interner
        .resolve_concept(c)
        .map(short_name)
        .unwrap_or_else(|| format!("C{}", c.as_u32()))
}

fn format_individual_name(i: IndividualName, interner: &Interner) -> String {
    interner
        .resolve_individual(i)
        .map(short_name)
        .unwrap_or_else(|| format!("i{}", i.as_u32()))
}

fn format_role(r: Role, interner: &Interner) -> String {
    match r {
        Role::Atomic(name) => interner
            .resolve_role(name)
            .map(short_name)
            .unwrap_or_else(|| format!("R{}", name.as_u32())),
        Role::Inverse(name) => {
            let base = interner
                .resolve_role(name)
                .map(short_name)
                .unwrap_or_else(|| format!("R{}", name.as_u32()));
            format!("{base}⁻")
        }
        Role::Top => "U".to_string(),
    }
}

/// Trim an IRI to its fragment / last path segment so the proof
/// reads naturally. Mirrors the canonical-fixture short-name rule.
fn short_name(iri: &str) -> String {
    if let Some(idx) = iri.rfind('#') {
        return iri[idx + 1..].to_string();
    }
    if let Some(idx) = iri.rfind('/') {
        return iri[idx + 1..].to_string();
    }
    iri.to_string()
}

/// Public formatter for an [`AxiomId`] resolved against `ontology`.
///
/// Other modules (notably [`crate::justification`]) reuse this so a
/// [`BTreeSet<AxiomId>`] can be rendered with the same short-name
/// + Unicode-DL conventions the proof renderer uses.
pub fn format_axiom_id(id: AxiomId, ontology: &Ontology) -> String {
    if id.as_u32() == u32::MAX {
        return "<reasoner-synthesised>".to_string();
    }
    let Some(axiom) = ontology.axiom(id) else {
        return format!("axiom #{}", id.as_u32());
    };
    format!(
        "axiom #{}: {}",
        id.as_u32(),
        format_axiom(axiom, ontology.interner())
    )
}

/// Render an [`AxiomId`] resolved against `ontology` without its positional
/// `axiom #N:` prefix so justifications can be compared across permutations.
#[must_use]
pub fn format_axiom_canonical(id: AxiomId, ontology: &Ontology) -> Option<String> {
    if id.as_u32() == u32::MAX {
        return None;
    }
    ontology
        .axiom(id)
        .map(|axiom| format_axiom(axiom, ontology.interner()))
}

fn format_axiom(a: &Axiom, interner: &Interner) -> String {
    match a {
        Axiom::SubClassOf(lhs, rhs) => format!(
            "{} ⊑ {}",
            format_concept(lhs, interner),
            format_concept(rhs, interner)
        ),
        Axiom::EquivalentClasses(parts) => parts
            .iter()
            .map(|c| format_concept(c, interner))
            .collect::<Vec<_>>()
            .join(" ≡ "),
        Axiom::DisjointClasses(parts) => format!(
            "Disjoint({})",
            parts
                .iter()
                .map(|c| format_concept(c, interner))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Axiom::SubObjectPropertyOf(lhs, rhs) => format!(
            "{} ⊑ {}",
            format_sub_role(lhs, interner),
            format_role(*rhs, interner)
        ),
        Axiom::EquivalentObjectProperties(parts) => parts
            .iter()
            .map(|r| format_role(*r, interner))
            .collect::<Vec<_>>()
            .join(" ≡ "),
        Axiom::DisjointObjectProperties(parts) => format!(
            "DisjointRoles({})",
            parts
                .iter()
                .map(|r| format_role(*r, interner))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Axiom::InverseObjectProperties(a, b) => format!(
            "{} = ({}⁻)",
            format_role(*a, interner),
            format_role(*b, interner)
        ),
        Axiom::ObjectPropertyDomain(r, c) => format!(
            "Domain({}) = {}",
            format_role(*r, interner),
            format_concept(c, interner)
        ),
        Axiom::ObjectPropertyRange(r, c) => format!(
            "Range({}) = {}",
            format_role(*r, interner),
            format_concept(c, interner)
        ),
        Axiom::FunctionalObjectProperty(r) => {
            format!("Functional({})", format_role(*r, interner))
        }
        Axiom::InverseFunctionalObjectProperty(r) => {
            format!("InverseFunctional({})", format_role(*r, interner))
        }
        Axiom::ReflexiveObjectProperty(r) => {
            format!("Reflexive({})", format_role(*r, interner))
        }
        Axiom::IrreflexiveObjectProperty(r) => {
            format!("Irreflexive({})", format_role(*r, interner))
        }
        Axiom::SymmetricObjectProperty(r) => {
            format!("Symmetric({})", format_role(*r, interner))
        }
        Axiom::AsymmetricObjectProperty(r) => {
            format!("Asymmetric({})", format_role(*r, interner))
        }
        Axiom::TransitiveObjectProperty(r) => {
            format!("Transitive({})", format_role(*r, interner))
        }
        Axiom::ClassAssertion(c, ind) => format!(
            "{}({})",
            format_concept(c, interner),
            format_individual_name(*ind, interner)
        ),
        Axiom::ObjectPropertyAssertion(r, a, b) => format!(
            "{}({}, {})",
            format_role(*r, interner),
            format_individual_name(*a, interner),
            format_individual_name(*b, interner)
        ),
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => format!(
            "¬{}({}, {})",
            format_role(*r, interner),
            format_individual_name(*a, interner),
            format_individual_name(*b, interner)
        ),
        Axiom::SameIndividual(parts) => parts
            .iter()
            .map(|i| format_individual_name(*i, interner))
            .collect::<Vec<_>>()
            .join(" ≈ "),
        Axiom::DifferentIndividuals(parts) => format!(
            "Different({})",
            parts
                .iter()
                .map(|i| format_individual_name(*i, interner))
                .collect::<Vec<_>>()
                .join(", ")
        ),

        // --- Datatypes (Phase 10 integration) -----------------------------
        Axiom::DataPropertyAssertion(p, a, v) => format!(
            "{}({}, {:?})",
            format_dataproperty(*p, interner),
            format_individual_name(*a, interner),
            v
        ),
        Axiom::NegativeDataPropertyAssertion(p, a, v) => format!(
            "¬{}({}, {:?})",
            format_dataproperty(*p, interner),
            format_individual_name(*a, interner),
            v
        ),
        Axiom::DataPropertyDomain(p, c) => format!(
            "Domain({}) = {}",
            format_dataproperty(*p, interner),
            format_concept(c, interner)
        ),
        Axiom::DataPropertyRange(p, dr) => {
            format!("Range({}) = {:?}", format_dataproperty(*p, interner), dr)
        }
        Axiom::FunctionalDataProperty(p) => {
            format!("Functional({})", format_dataproperty(*p, interner))
        }
        Axiom::SubDataPropertyOf(sub, sup) => format!(
            "{} ⊑ {}",
            format_dataproperty(*sub, interner),
            format_dataproperty(*sup, interner)
        ),
        Axiom::EquivalentDataProperties(parts) => parts
            .iter()
            .map(|p| format_dataproperty(*p, interner))
            .collect::<Vec<_>>()
            .join(" ≡ "),
        Axiom::DisjointDataProperties(parts) => format!(
            "DisjointDataProperties({})",
            parts
                .iter()
                .map(|p| format_dataproperty(*p, interner))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Axiom::DatatypeDefinition(d, dr) => format!("{d:?} ≡ {dr:?}"),
        Axiom::HasKey(c, roles, dprops) => format!(
            "HasKey({} ({}) ({}))",
            format_concept(c, interner),
            roles
                .iter()
                .map(|r| format_role(*r, interner))
                .collect::<Vec<_>>()
                .join(" "),
            dprops
                .iter()
                .map(|p| format_dataproperty(*p, interner))
                .collect::<Vec<_>>()
                .join(" ")
        ),
        Axiom::DlSafeRule(rule) => format!(
            "DLSafeRule({} body atoms, {} head atoms)",
            rule.body.len(),
            rule.head.len()
        ),
    }
}

fn format_dataproperty(p: sroiq_syntax::name::DataPropertyName, interner: &Interner) -> String {
    interner
        .resolve_data_property(p)
        .unwrap_or("???")
        .to_string()
}

fn format_sub_role(s: &SubRoleExpression, interner: &Interner) -> String {
    match s {
        SubRoleExpression::Role(r) => format_role(*r, interner),
        SubRoleExpression::Chain(rs) => rs
            .iter()
            .map(|r| format_role(*r, interner))
            .collect::<Vec<_>>()
            .join(" ∘ "),
    }
}

fn format_concept(c: &Concept, interner: &Interner) -> String {
    match c {
        Concept::Top => "⊤".to_string(),
        Concept::Bottom => "⊥".to_string(),
        Concept::Named(n) => format_concept_name(*n, interner),
        Concept::Nominal(o) => format!("{{{}}}", format_individual_name(*o, interner)),
        Concept::Not(inner) => format!("¬{}", format_concept(inner, interner)),
        Concept::And(parts) => format!(
            "({})",
            parts
                .iter()
                .map(|c| format_concept(c, interner))
                .collect::<Vec<_>>()
                .join(" ⊓ ")
        ),
        Concept::Or(parts) => format!(
            "({})",
            parts
                .iter()
                .map(|c| format_concept(c, interner))
                .collect::<Vec<_>>()
                .join(" ⊔ ")
        ),
        Concept::Exists(r, inner) => format!(
            "∃{}.{}",
            format_role(*r, interner),
            format_concept(inner, interner)
        ),
        Concept::Forall(r, inner) => format!(
            "∀{}.{}",
            format_role(*r, interner),
            format_concept(inner, interner)
        ),
        Concept::AtLeast(n, r, inner) => format!(
            "≥{n} {}.{}",
            format_role(*r, interner),
            format_concept(inner, interner)
        ),
        Concept::AtMost(n, r, inner) => format!(
            "≤{n} {}.{}",
            format_role(*r, interner),
            format_concept(inner, interner)
        ),
        Concept::HasSelf(r) => format!("∃{}.Self", format_role(*r, interner)),

        // --- Datatypes (Phase 10 integration) -----------------------------
        Concept::DataSomeValuesFrom(p, dr) => {
            format!("∃{}.{:?}", format_dataproperty(*p, interner), dr)
        }
        Concept::DataAllValuesFrom(p, dr) => {
            format!("∀{}.{:?}", format_dataproperty(*p, interner), dr)
        }
        Concept::DataHasValue(p, v) => {
            format!("{}.hasValue({:?})", format_dataproperty(*p, interner), v)
        }
        Concept::DataMinCardinality(n, p, dr) => {
            format!("≥{} {}.{:?}", n, format_dataproperty(*p, interner), dr)
        }
        Concept::DataMaxCardinality(n, p, dr) => {
            format!("≤{} {}.{:?}", n, format_dataproperty(*p, interner), dr)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::reasoner::{AlchReasoner, Consistency};
    use sroiq_syntax::{Axiom, Concept, Ontology};

    fn intern_concept(o: &mut Ontology, s: &str) -> ConceptName {
        o.interner_mut().intern_concept(s)
    }

    fn intern_individual(o: &mut Ontology, s: &str) -> IndividualName {
        o.interner_mut().intern_individual(s)
    }

    /// Build a reasoner from `o`, run consistency, and snapshot the
    /// proof rooted at the surviving clash. Panics if `o` happens to
    /// be consistent — the caller's setup should ensure inconsistency.
    fn snapshot_clash_proof(o: Ontology) -> Proof {
        let mut reasoner = AlchReasoner::new(o.clone()).unwrap();
        assert_eq!(reasoner.check_consistency(), Consistency::Inconsistent);
        let root = *reasoner
            .tableau
            .clashes
            .last()
            .expect("inconsistent ontology must record a clash");
        let clause_sources = reasoner
            .compiled
            .absorbed
            .iter()
            .map(|c| c.source_axiom)
            .collect();
        Proof {
            root,
            graph: reasoner.tableau.proof.clone(),
            ontology: o,
            clause_sources,
            source_origins: reasoner.compiled.source_origins.clone(),
        }
    }

    #[test]
    fn directly_contradictory_assertions_render_explanation() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let alice = intern_individual(&mut o, "alice");
        // Two contradicting class assertions on alice. ClassAssertion(¬A, alice)
        // clausifies into a body=[{alice}, A], head=[] clause; the resulting
        // clash is therefore `Bottom` (empty-head), not concept polarity.
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::not(Concept::named(a)),
            alice,
        ));
        let proof = snapshot_clash_proof(o);
        let rendered = proof.render();
        assert!(rendered.contains("⊥ (bottom)"), "{rendered}");
        // The positive premise A(alice) shows up as a HyperResolution
        // step that traces back to ClassAssertion(A, alice).
        assert!(rendered.contains("A(N"), "{rendered}");
        assert!(rendered.contains("from axiom #0: A(alice)"), "{rendered}");
        // Both ClassAssertion axioms participate in the clash.
        assert_eq!(
            proof.used_axioms().len(),
            2,
            "both ClassAssertions must be cited via clause provenance"
        );
    }

    #[test]
    fn subsumption_chain_proof_cites_chain_links() {
        // A ⊑ B, B ⊑ C, then probe (A ⊓ ¬C)(alice). Inconsistent;
        // every axiom on the chain should appear in used_axioms.
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let c = intern_concept(&mut o, "C");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));
        o.add_axiom(Axiom::ClassAssertion(
            Concept::and([Concept::named(a), Concept::not(Concept::named(c))]),
            alice,
        ));
        let proof = snapshot_clash_proof(o);
        let used = proof.used_axioms();
        // All three axioms participate (the two GCIs and the
        // ClassAssertion that introduces the contradiction).
        assert_eq!(used.len(), 3, "expected all three axioms to be cited");
        let rendered = proof.render();
        assert!(
            rendered.contains("HyperResolution"),
            "rendered proof must include HyperResolution steps: {rendered}"
        );
    }

    #[test]
    fn render_traces_two_step_subsumption_chain() {
        // A ⊑ B, A(alice), ¬B(alice). The proof must thread through
        // both axioms: the absorbed clash clause for ¬B fires once
        // {alice} and B(alice) are present, and B(alice) was
        // derived via the A ⊑ B GCI from A(alice).
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "A");
        let b = intern_concept(&mut o, "B");
        let alice = intern_individual(&mut o, "alice");
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b))); // #0
        o.add_axiom(Axiom::ClassAssertion(Concept::named(a), alice)); //         #1
        o.add_axiom(Axiom::ClassAssertion(
            Concept::not(Concept::named(b)),
            alice,
        )); //                                                                   #2
        let proof = snapshot_clash_proof(o);
        let rendered = proof.render();
        // The clash citation must include the ¬B(alice) axiom.
        assert!(rendered.contains("from axiom #2: ¬B(alice)"), "{rendered}");
        // B(alice) was derived via the A ⊑ B GCI.
        assert!(rendered.contains("from axiom #0: A ⊑ B"), "{rendered}");
        // A(alice) was an asserted ClassAssertion.
        assert!(rendered.contains("from axiom #1: A(alice)"), "{rendered}");
        // All three input axioms participate.
        assert_eq!(proof.used_axioms().len(), 3);
    }

    #[test]
    fn axiom_renderer_smoke() {
        let mut o = Ontology::new();
        let a = intern_concept(&mut o, "http://x.org/A");
        let b = intern_concept(&mut o, "http://x.org/B");
        let r = o.interner_mut().intern_role("http://x.org/r");
        let alice = intern_individual(&mut o, "http://x.org/alice");
        let i = o.interner();
        // Short-name fragmenting works.
        assert_eq!(format_concept_name(a, i), "A");
        assert_eq!(format_concept_name(b, i), "B");
        assert_eq!(format_individual_name(alice, i), "alice");
        assert_eq!(format_role(sroiq_syntax::Role::Atomic(r), i), "r");
        // Concept formatter renders an existential cleanly.
        let c = Concept::exists(sroiq_syntax::Role::Atomic(r), Concept::named(a));
        assert_eq!(format_concept(&c, i), "∃r.A");
        // Axiom formatter handles SubClassOf.
        let ax = Axiom::SubClassOf(Concept::named(a), Concept::named(b));
        assert_eq!(format_axiom(&ax, i), "A ⊑ B");
    }
}
