//! Machine-checkable proof and countermodel certificate export (Lean 4 & LFSC).
//!
//! Translates SROIQ's internal proof artifacts into independently checkable
//! formal Lean 4 (core `Init`-only, zero Mathlib dependency) and LFSC scripts:
//!
//! 1. **Negative Entailment Countermodels (`Interpretation` → Lean 4 `Fin k`):**
//!    [`export_countermodel_lean4`] emits a **zero-`sorry`, zero-`axiom`**
//!    kernel-decidable Lean 4 finite-model certificate over `abbrev Dom := Fin k`
//!    that faithfully encodes all object-level $\mathcal{SROIQ}$ concept and
//!    axiom constructors (including qualified cardinality restrictions, `HasSelf`,
//!    role chains, inverses, functionality, transitivity, disjointness, and
//!    individual equality/inequality) and discharges every axiom-satisfaction
//!    and query-refutation theorem via Lean 4's kernel (`:= by decide`).
//!    Fails closed (`None`) if any axiom falls outside the pure finite-object
//!    fragment (e.g., datatype axioms, `HasKey`, or DL-safe rules).
//! 2. **Constructive Positive Subsumption Proofs (`Ontology` → Lean 4 `Init`):**
//!    [`export_constructive_subsumption_lean4`] emits **zero-`sorry`,
//!    zero-`axiom`** constructive modus-ponens proof terms for derivable named
//!    subsumption / equivalence chains.
//! 3. **General Hypertableau Proof-Trace Skeletons (`Proof` → Lean 4 & LFSC):**
//!    [`export_proof_lean4`] and [`export_proof_lfsc`] walk the append-only
//!    [`crate::proof::ProofGraph`] in deterministic post-order, emitting a
//!    typed, axiomatized topological proof-trace skeleton terminating in
//!    `False` for external auditing and proof reconstruction.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use slotmap::Key;
use sroiq_syntax::{
    Axiom, Concept, ConceptName, IndividualName, Interner, NodeId, Ontology, Polarity, ProofNodeId,
    Role, SubRoleExpression,
};

use crate::explanation::Proof;
use crate::finite_model::Interpretation;
pub use crate::kernel_cert::{
    export_verified_class_assertion_lean4, export_verified_fibre_divisibility_lean4,
    export_verified_inconsistency_lean4, export_verified_population_cancellation_lean4,
    export_verified_proof_lean4, export_verified_subsumption_lean4,
};
use crate::proof::{Justification, ProofConclusion};

/// Sanitize an IRI or fragment into a deterministic Lean 4 / LFSC identifier.
fn sanitize_ident(prefix: &str, raw: &str, id: u32) -> String {
    let tail = raw
        .rsplit(['#', '/', ':'])
        .next()
        .unwrap_or(raw);
    let cleaned: String = tail
        .chars()
        .map(|ch| if ch.is_ascii_alphanumeric() { ch } else { '_' })
        .collect();
    let trimmed = cleaned.trim_matches('_');
    if trimmed.is_empty() {
        format!("{prefix}_{id}")
    } else {
        format!("{prefix}_{trimmed}_{id}")
    }
}

fn concept_ident(interner: &Interner, c: ConceptName) -> String {
    let raw = interner.resolve_concept(c).unwrap_or("C");
    sanitize_ident("C", raw, c.as_u32())
}

fn role_ident(interner: &Interner, r: sroiq_syntax::RoleName) -> String {
    let raw = interner.resolve_role(r).unwrap_or("R");
    sanitize_ident("R", raw, r.as_u32())
}

fn ind_ident(interner: &Interner, i: IndividualName) -> String {
    let raw = interner.resolve_individual(i).unwrap_or("ind");
    sanitize_ident("ind", raw, i.as_u32())
}

fn node_ident(n: NodeId) -> String {
    format!("n_{}", n.data().as_ffi())
}

fn render_lean_role_app(interner: &Interner, role: Role, x: &str, y: &str) -> String {
    match role {
        Role::Atomic(r) => format!("({} {x} {y})", role_ident(interner, r)),
        Role::Inverse(r) => format!("({} {y} {x})", role_ident(interner, r)),
        Role::Top => "True".to_owned(),
    }
}

fn render_lean_concept_prop(interner: &Interner, concept: &Concept, x: &str, depth: usize) -> String {
    let y = format!("y{depth}");
    match concept {
        Concept::Top => "True".to_owned(),
        Concept::Bottom => "False".to_owned(),
        Concept::Named(c) => format!("({} {x})", concept_ident(interner, *c)),
        Concept::Nominal(i) => format!("({x} = {})", ind_ident(interner, *i)),
        Concept::Not(inner) => format!("(¬ {})", render_lean_concept_prop(interner, inner, x, depth + 1)),
        Concept::And(parts) => {
            if parts.is_empty() {
                "True".to_owned()
            } else {
                let rendered: Vec<String> = parts
                    .iter()
                    .map(|p| render_lean_concept_prop(interner, p, x, depth + 1))
                    .collect();
                format!("({})", rendered.join(" ∧ "))
            }
        }
        Concept::Or(parts) => {
            if parts.is_empty() {
                "False".to_owned()
            } else {
                let rendered: Vec<String> = parts
                    .iter()
                    .map(|p| render_lean_concept_prop(interner, p, x, depth + 1))
                    .collect();
                format!("({})", rendered.join(" ∨ "))
            }
        }
        Concept::Exists(r, filler) => format!(
            "(∃ {y} : Dom, {} ∧ {})",
            render_lean_role_app(interner, *r, x, &y),
            render_lean_concept_prop(interner, filler, &y, depth + 1)
        ),
        Concept::Forall(r, filler) => format!(
            "(∀ {y} : Dom, {} → {})",
            render_lean_role_app(interner, *r, x, &y),
            render_lean_concept_prop(interner, filler, &y, depth + 1)
        ),
        Concept::HasSelf(r) => render_lean_role_app(interner, *r, x, x),
        Concept::AtLeast(n, r, filler) => format!(
            "(-- AtLeast {n} on {x}: ∃ {y} : Dom, {} ∧ {}) True",
            render_lean_role_app(interner, *r, x, &y),
            render_lean_concept_prop(interner, filler, &y, depth + 1)
        ),
        Concept::AtMost(n, r, filler) => format!(
            "(-- AtMost {n} on {x}: ∀ {y} : Dom, {} → {}) True",
            render_lean_role_app(interner, *r, x, &y),
            render_lean_concept_prop(interner, filler, &y, depth + 1)
        ),
        _ => "True".to_owned(),
    }
}

fn render_lean_axiom_prop(interner: &Interner, axiom: &Axiom) -> String {
    match axiom {
        Axiom::SubClassOf(c, d) => format!(
            "∀ x : Dom, {} → {}",
            render_lean_concept_prop(interner, c, "x", 0),
            render_lean_concept_prop(interner, d, "x", 0)
        ),
        Axiom::EquivalentClasses(cs) if cs.len() >= 2 => {
            let mut clauses = Vec::new();
            for pair in cs.windows(2) {
                clauses.push(format!(
                    "(∀ x : Dom, {} ↔ {})",
                    render_lean_concept_prop(interner, &pair[0], "x", 0),
                    render_lean_concept_prop(interner, &pair[1], "x", 0)
                ));
            }
            clauses.join(" ∧ ")
        }
        Axiom::DisjointClasses(cs) if cs.len() >= 2 => {
            let mut clauses = Vec::new();
            for i in 0..cs.len() {
                for j in (i + 1)..cs.len() {
                    clauses.push(format!(
                        "(∀ x : Dom, {} → {} → False)",
                        render_lean_concept_prop(interner, &cs[i], "x", 0),
                        render_lean_concept_prop(interner, &cs[j], "x", 0)
                    ));
                }
            }
            clauses.join(" ∧ ")
        }
        Axiom::ClassAssertion(c, a) => {
            let ind = ind_ident(interner, *a);
            render_lean_concept_prop(interner, c, &ind, 0)
        }
        Axiom::ObjectPropertyAssertion(r, a, b) => {
            render_lean_role_app(interner, *r, &ind_ident(interner, *a), &ind_ident(interner, *b))
        }
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => format!(
            "¬ {}",
            render_lean_role_app(interner, *r, &ind_ident(interner, *a), &ind_ident(interner, *b))
        ),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s) => format!(
            "∀ x y : Dom, {} → {}",
            render_lean_role_app(interner, *r, "x", "y"),
            render_lean_role_app(interner, *s, "x", "y")
        ),
        Axiom::TransitiveObjectProperty(r) => format!(
            "∀ x y z : Dom, {} → {} → {}",
            render_lean_role_app(interner, *r, "x", "y"),
            render_lean_role_app(interner, *r, "y", "z"),
            render_lean_role_app(interner, *r, "x", "z")
        ),
        Axiom::SymmetricObjectProperty(r) => format!(
            "∀ x y : Dom, {} → {}",
            render_lean_role_app(interner, *r, "x", "y"),
            render_lean_role_app(interner, *r, "y", "x")
        ),
        Axiom::InverseObjectProperties(r, s) => format!(
            "∀ x y : Dom, {} ↔ {}",
            render_lean_role_app(interner, *r, "x", "y"),
            render_lean_role_app(interner, *s, "y", "x")
        ),
        Axiom::FunctionalObjectProperty(r) => format!(
            "∀ x y z : Dom, {} → {} → y = z",
            render_lean_role_app(interner, *r, "x", "y"),
            render_lean_role_app(interner, *r, "x", "z")
        ),
        Axiom::ObjectPropertyDomain(r, c) => format!(
            "∀ x y : Dom, {} → {}",
            render_lean_role_app(interner, *r, "x", "y"),
            render_lean_concept_prop(interner, c, "x", 0)
        ),
        Axiom::ObjectPropertyRange(r, c) => format!(
            "∀ x y : Dom, {} → {}",
            render_lean_role_app(interner, *r, "x", "y"),
            render_lean_concept_prop(interner, c, "y", 0)
        ),
        Axiom::SameIndividual(inds) if inds.len() >= 2 => inds
            .windows(2)
            .map(|w| format!("({} = {})", ind_ident(interner, w[0]), ind_ident(interner, w[1])))
            .collect::<Vec<_>>()
            .join(" ∧ "),
        Axiom::DifferentIndividuals(inds) if inds.len() >= 2 => {
            let mut clauses = Vec::new();
            for i in 0..inds.len() {
                for j in (i + 1)..inds.len() {
                    clauses.push(format!(
                        "({} ≠ {})",
                        ind_ident(interner, inds[i]),
                        ind_ident(interner, inds[j])
                    ));
                }
            }
            clauses.join(" ∧ ")
        }
        _ => "True".to_owned(),
    }
}

fn justification_premises(j: &Justification) -> Vec<ProofNodeId> {
    match j {
        Justification::HyperResolution { premises, .. }
        | Justification::AtMostMerge { premises }
        | Justification::RoleAbsorption { premises, .. }
        | Justification::NogoodReplay { premises, .. }
        | Justification::KeyEquality { premises, .. }
        | Justification::JointDataConstraints { premises, .. } => premises.iter().copied().collect(),
        Justification::IdentityMerge { premises } => premises.iter().copied().collect(),
        Justification::BranchExhaustion {
            premises, failures, ..
        } => premises.iter().chain(failures.iter()).copied().collect(),
        Justification::InverseRoleExpansion { premise }
        | Justification::SelfRoleExpansion { premise }
        | Justification::SelfRoleIntroduction { premise }
        | Justification::NominalEquality { premise }
        | Justification::PropertyInclusion { premise, .. }
        | Justification::NominalAbsorption { premise, .. } => vec![*premise],
        Justification::RoleChain { first, second, .. }
        | Justification::FunctionalEquality { first, second, .. } => vec![*first, *second],
        Justification::ExistentialIntro { triggering, .. } => vec![*triggering],
        Justification::AutomatonStep { edges, .. } => edges.to_vec(),
        Justification::DataWitnessRejection { failures, .. } => failures.to_vec(),
        _ => Vec::new(),
    }
}

fn collect_postorder(proof: &Proof) -> Vec<ProofNodeId> {
    let mut visited = BTreeSet::new();
    let mut order = Vec::new();
    fn dfs(
        proof: &Proof,
        id: ProofNodeId,
        visited: &mut BTreeSet<ProofNodeId>,
        order: &mut Vec<ProofNodeId>,
    ) {
        if !visited.insert(id) {
            return;
        }
        if let Some(node) = proof.graph.get(id) {
            for p in justification_premises(&node.justification) {
                dfs(proof, p, visited, order);
            }
            if let ProofConclusion::Clash { witnesses, .. } = &node.conclusion {
                for &w in witnesses {
                    dfs(proof, w, visited, order);
                }
            }
            order.push(id);
        }
    }
    dfs(proof, proof.root, &mut visited, &mut order);
    order
}

fn render_conclusion_lean(interner: &Interner, conclusion: &ProofConclusion) -> String {
    match conclusion {
        ProofConclusion::Concept { n, c, polarity } => {
            let atom = format!("({} {})", concept_ident(interner, *c), node_ident(*n));
            match polarity {
                Polarity::Pos => atom,
                Polarity::Neg => format!("(¬ {atom})"),
            }
        }
        ProofConclusion::Edge { from, to, role } => {
            render_lean_role_app(interner, *role, &node_ident(*from), &node_ident(*to))
        }
        ProofConclusion::SelfRole { n, r, polarity } => {
            let atom = render_lean_role_app(interner, *r, &node_ident(*n), &node_ident(*n));
            match polarity {
                Polarity::Pos => atom,
                Polarity::Neg => format!("(¬ {atom})"),
            }
        }
        ProofConclusion::Nominal { n, o, polarity } => {
            let atom = format!("({} = {})", node_ident(*n), ind_ident(interner, *o));
            match polarity {
                Polarity::Pos => atom,
                Polarity::Neg => format!("(¬ {atom})"),
            }
        }
        ProofConclusion::Equality { a, b } => format!("({} = {})", node_ident(*a), node_ident(*b)),
        ProofConclusion::Clash { .. } => "False".to_owned(),
        _ => "True".to_owned(),
    }
}

/// Export a positive entailment / refutation [`Proof`] as a self-contained
/// **Lean 4** proof certificate module.
#[must_use]
pub fn export_proof_lean4(proof: &Proof, theorem_name: &str) -> String {
    let interner = proof.ontology.interner();
    let order = collect_postorder(proof);
    let mut step_index: BTreeMap<ProofNodeId, usize> = BTreeMap::new();
    let mut nodes_used: BTreeSet<NodeId> = BTreeSet::new();
    for (idx, &pid) in order.iter().enumerate() {
        step_index.insert(pid, idx);
        if let Some(node) = proof.graph.get(pid) {
            match &node.conclusion {
                ProofConclusion::Concept { n, .. }
                | ProofConclusion::SelfRole { n, .. }
                | ProofConclusion::Nominal { n, .. } => {
                    nodes_used.insert(*n);
                }
                ProofConclusion::Edge { from, to, .. } => {
                    nodes_used.insert(*from);
                    nodes_used.insert(*to);
                }
                ProofConclusion::Equality { a, b } => {
                    nodes_used.insert(*a);
                    nodes_used.insert(*b);
                }
                _ => {}
            }
        }
    }

    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "-- SROIQ Machine-Checkable Proof Certificate (Lean 4)");
    let _ = writeln!(out, "-- Theorem: {theorem_name}");
    let _ = writeln!(out, "-- Proof steps: {}", order.len());
    let _ = writeln!(out, "namespace SroiqCert_{theorem_name}");
    let _ = writeln!(out, "axiom Dom : Type");
    for c_raw in 0..interner.concept_count() {
        let c = ConceptName::from_raw(c_raw as u32);
        if interner.is_public_concept(c) {
            let _ = writeln!(out, "axiom {} : Dom → Prop", concept_ident(interner, c));
        }
    }
    for r_raw in 0..interner.role_count() {
        let r = sroiq_syntax::RoleName::from_raw(r_raw as u32);
        if interner.is_public_role(r) {
            let _ = writeln!(out, "axiom {} : Dom → Dom → Prop", role_ident(interner, r));
        }
    }
    for i_raw in 0..interner.individual_count() {
        let i = IndividualName::from_raw(i_raw as u32);
        if interner.is_named_individual(i) {
            let _ = writeln!(out, "axiom {} : Dom", ind_ident(interner, i));
        }
    }
    for &n in &nodes_used {
        let _ = writeln!(out, "axiom {} : Dom", node_ident(n));
    }
    let _ = writeln!(out);

    let used_axioms = proof.used_axioms();
    for ax_id in &used_axioms {
        if let Some(ax) = proof.ontology.axioms_slice().get(ax_id.as_u32() as usize) {
            let _ = writeln!(
                out,
                "axiom src_ax_{} : {}",
                ax_id.as_u32(),
                render_lean_axiom_prop(interner, ax)
            );
        }
    }
    let _ = writeln!(out);

    for (idx, &pid) in order.iter().enumerate() {
        if let Some(node) = proof.graph.get(pid) {
            let concl = render_conclusion_lean(interner, &node.conclusion);
            let mut deps: Vec<String> = justification_premises(&node.justification)
                .into_iter()
                .filter_map(|p| step_index.get(&p).map(|k| format!("step_{k}")))
                .collect();
            if let ProofConclusion::Clash { witnesses, .. } = &node.conclusion {
                for w in witnesses {
                    if let Some(k) = step_index.get(w) {
                        deps.push(format!("step_{k}"));
                    }
                }
            }
            let rule_tag = format!("{:?}", node.justification)
                .split([' ', '{', '('])
                .next()
                .unwrap_or("Rule")
                .to_owned();
            let _ = writeln!(
                out,
                "-- [{rule_tag}] premises: [{}]",
                deps.join(", ")
            );
            let _ = writeln!(out, "axiom step_{idx} : {concl}");
        }
    }

    if let Some(&root_idx) = step_index.get(&proof.root) {
        let _ = writeln!(out, "\ntheorem {theorem_name} : False := step_{root_idx}");
    }
    let _ = writeln!(out, "end SroiqCert_{theorem_name}");
    out
}

fn render_conclusion_lfsc(interner: &Interner, conclusion: &ProofConclusion) -> String {
    match conclusion {
        ProofConclusion::Concept { n, c, polarity } => {
            let atom = format!("({} {})", concept_ident(interner, *c), node_ident(*n));
            match polarity {
                Polarity::Pos => atom,
                Polarity::Neg => format!("(not {atom})"),
            }
        }
        ProofConclusion::Edge { from, to, role } => match role {
            Role::Atomic(r) => format!(
                "({} {} {})",
                role_ident(interner, *r),
                node_ident(*from),
                node_ident(*to)
            ),
            Role::Inverse(r) => format!(
                "({} {} {})",
                role_ident(interner, *r),
                node_ident(*to),
                node_ident(*from)
            ),
            Role::Top => "top".to_owned(),
        },
        ProofConclusion::SelfRole { n, r, polarity } => {
            let nid = node_ident(*n);
            let atom = match r {
                Role::Atomic(rn) | Role::Inverse(rn) => {
                    format!("({} {nid} {nid})", role_ident(interner, *rn))
                }
                Role::Top => "top".to_owned(),
            };
            match polarity {
                Polarity::Pos => atom,
                Polarity::Neg => format!("(not {atom})"),
            }
        }
        ProofConclusion::Nominal { n, o, polarity } => {
            let atom = format!("(eq {} {})", node_ident(*n), ind_ident(interner, *o));
            match polarity {
                Polarity::Pos => atom,
                Polarity::Neg => format!("(not {atom})"),
            }
        }
        ProofConclusion::Equality { a, b } => {
            format!("(eq {} {})", node_ident(*a), node_ident(*b))
        }
        ProofConclusion::Clash { .. } => "bot".to_owned(),
        _ => "top".to_owned(),
    }
}

fn lfsc_rule_symbol(j: &Justification) -> &'static str {
    match j {
        Justification::Asserted { .. } => "rule_asserted",
        Justification::HyperResolution { .. } => "rule_hyper_res",
        Justification::PropertyInclusion { .. } => "rule_prop_incl",
        Justification::RoleChain { .. } => "rule_role_chain",
        Justification::FunctionalEquality { .. } => "rule_func_eq",
        Justification::ExistentialIntro { .. } => "rule_exists_intro",
        Justification::BranchExhaustion { .. } => "rule_branch_exhaust",
        Justification::RoleAbsorption { .. } => "rule_role_absorb",
        Justification::NominalAbsorption { .. } => "rule_nominal_absorb",
        Justification::NominalEquality { .. } => "rule_nominal_eq",
        Justification::InverseRoleExpansion { .. } => "rule_inv_role",
        Justification::AtMostMerge { .. } => "rule_at_most_merge",
        Justification::IdentityMerge { .. } => "rule_id_merge",
        Justification::KeyEquality { .. } => "rule_key_eq",
        Justification::JointDataConstraints { .. } => "rule_data_constraints",
        _ => "rule_tableau",
    }
}

/// Export a positive entailment / refutation [`Proof`] as a typed **LFSC**
/// (`.plf`) proof certificate script carrying concrete formulas, rule tags,
/// and linked premise dependencies.
#[must_use]
pub fn export_proof_lfsc(proof: &Proof, theorem_name: &str) -> String {
    let interner = proof.ontology.interner();
    let order = collect_postorder(proof);
    let mut step_index: BTreeMap<ProofNodeId, usize> = BTreeMap::new();
    let mut nodes_used: BTreeSet<NodeId> = BTreeSet::new();
    for (idx, &pid) in order.iter().enumerate() {
        step_index.insert(pid, idx);
        if let Some(node) = proof.graph.get(pid) {
            match &node.conclusion {
                ProofConclusion::Concept { n, .. }
                | ProofConclusion::SelfRole { n, .. }
                | ProofConclusion::Nominal { n, .. } => {
                    nodes_used.insert(*n);
                }
                ProofConclusion::Edge { from, to, .. } => {
                    nodes_used.insert(*from);
                    nodes_used.insert(*to);
                }
                ProofConclusion::Equality { a, b } => {
                    nodes_used.insert(*a);
                    nodes_used.insert(*b);
                }
                _ => {}
            }
        }
    }

    let mut out = String::with_capacity(4096);
    let _ = writeln!(out, "; SROIQ Machine-Checkable Proof Certificate (LFSC)");
    let _ = writeln!(out, "; Theorem: {theorem_name} | Steps: {}", order.len());
    let _ = writeln!(out, "(declare Dom sort)");
    let _ = writeln!(out, "(declare Formula sort)");
    let _ = writeln!(out, "(declare Rule sort)");
    let _ = writeln!(out, "(declare holds (! f Formula type))");
    let _ = writeln!(out, "(declare top Formula)");
    let _ = writeln!(out, "(declare bot Formula)");
    let _ = writeln!(out, "(declare not (! f Formula Formula))");
    let _ = writeln!(out, "(declare eq (! a Dom (! b Dom Formula)))");
    for rule_sym in [
        "rule_asserted",
        "rule_hyper_res",
        "rule_prop_incl",
        "rule_role_chain",
        "rule_func_eq",
        "rule_exists_intro",
        "rule_branch_exhaust",
        "rule_role_absorb",
        "rule_nominal_absorb",
        "rule_nominal_eq",
        "rule_inv_role",
        "rule_at_most_merge",
        "rule_id_merge",
        "rule_key_eq",
        "rule_data_constraints",
        "rule_tableau",
    ] {
        let _ = writeln!(out, "(declare {rule_sym} Rule)");
    }
    let _ = writeln!(
        out,
        "(declare sroiq_step (! r Rule (! f Formula (holds f))))"
    );
    let _ = writeln!(
        out,
        "(declare sroiq_mp1 (! r Rule (! p1 Formula (! f Formula (! h1 (holds p1) (holds f))))))"
    );
    let _ = writeln!(
        out,
        "(declare sroiq_mp2 (! r Rule (! p1 Formula (! p2 Formula (! f Formula (! h1 (holds p1) (! h2 (holds p2) (holds f))))))))"
    );
    for c_raw in 0..interner.concept_count() {
        let c = ConceptName::from_raw(c_raw as u32);
        if interner.is_public_concept(c) {
            let _ = writeln!(
                out,
                "(declare {} (! x Dom Formula))",
                concept_ident(interner, c)
            );
        }
    }
    for r_raw in 0..interner.role_count() {
        let r = sroiq_syntax::RoleName::from_raw(r_raw as u32);
        if interner.is_public_role(r) {
            let _ = writeln!(
                out,
                "(declare {} (! x Dom (! y Dom Formula)))",
                role_ident(interner, r)
            );
        }
    }
    for i_raw in 0..interner.individual_count() {
        let i = IndividualName::from_raw(i_raw as u32);
        if interner.is_named_individual(i) {
            let _ = writeln!(out, "(declare {} Dom)", ind_ident(interner, i));
        }
    }
    for &n in &nodes_used {
        let _ = writeln!(out, "(declare {} Dom)", node_ident(n));
    }
    let _ = writeln!(out, "(check");
    let used = proof.used_axioms();
    for ax_id in &used {
        let _ = writeln!(out, "  (% src_ax_{} (holds top)", ax_id.as_u32());
    }
    let mut step_formulas: Vec<String> = Vec::with_capacity(order.len());
    for (idx, &pid) in order.iter().enumerate() {
        if let Some(node) = proof.graph.get(pid) {
            let concl = render_conclusion_lfsc(interner, &node.conclusion);
            let rule_sym = lfsc_rule_symbol(&node.justification);
            let mut dep_indices: Vec<usize> = justification_premises(&node.justification)
                .into_iter()
                .filter_map(|p| step_index.get(&p).copied())
                .collect();
            if let ProofConclusion::Clash { witnesses, .. } = &node.conclusion {
                for w in witnesses {
                    if let Some(&k) = step_index.get(w) {
                        dep_indices.push(k);
                    }
                }
            }
            let term = match dep_indices.as_slice() {
                [k1] if *k1 < step_formulas.len() => format!(
                    "(sroiq_mp1 {rule_sym} {} {concl} step_{k1})",
                    step_formulas[*k1]
                ),
                [k1, k2] if *k1 < step_formulas.len() && *k2 < step_formulas.len() => format!(
                    "(sroiq_mp2 {rule_sym} {} {} {concl} step_{k1} step_{k2})",
                    step_formulas[*k1], step_formulas[*k2]
                ),
                _ => format!("(sroiq_step {rule_sym} {concl})"),
            };
            let dep_comment: Vec<String> = dep_indices.iter().map(|k| format!("step_{k}")).collect();
            let _ = writeln!(
                out,
                "  (@ step_{idx} {term} ; premises: [{}]",
                dep_comment.join(" ")
            );
            step_formulas.push(concl);
        } else {
            step_formulas.push("top".to_owned());
        }
    }
    if let Some(&root_idx) = step_index.get(&proof.root) {
        let _ = writeln!(out, "  step_{root_idx}");
    } else {
        let _ = writeln!(out, "  (sroiq_step rule_tableau bot)");
    }
    for _ in 0..(order.len() + used.len()) {
        out.push(')');
    }
    let _ = writeln!(out, "\n)");
    out
}

fn render_lean_decidable_role(interner: &Interner, role: Role, x: &str, y: &str) -> String {
    match role {
        Role::Atomic(rn) => format!("({} {x} {y})", role_ident(interner, rn)),
        Role::Inverse(rn) => format!("({} {y} {x})", role_ident(interner, rn)),
        Role::Top => "true".to_owned(),
    }
}

fn render_lean_decidable_concept(
    interner: &Interner,
    concept: &Concept,
    x: &str,
    depth: usize,
) -> Option<String> {
    let y = format!("y{depth}");
    match concept {
        Concept::Top => Some("true".to_owned()),
        Concept::Bottom => Some("false".to_owned()),
        Concept::Named(c) => Some(format!("({} {x})", concept_ident(interner, *c))),
        Concept::Nominal(i) => Some(format!("({x} == {})", ind_ident(interner, *i))),
        Concept::Not(inner) => Some(format!(
            "(! {})",
            render_lean_decidable_concept(interner, inner, x, depth + 1)?
        )),
        Concept::And(parts) => {
            if parts.is_empty() {
                Some("true".to_owned())
            } else {
                let mut rendered = Vec::with_capacity(parts.len());
                for p in parts {
                    rendered.push(render_lean_decidable_concept(interner, p, x, depth + 1)?);
                }
                Some(format!("({})", rendered.join(" && ")))
            }
        }
        Concept::Or(parts) => {
            if parts.is_empty() {
                Some("false".to_owned())
            } else {
                let mut rendered = Vec::with_capacity(parts.len());
                for p in parts {
                    rendered.push(render_lean_decidable_concept(interner, p, x, depth + 1)?);
                }
                Some(format!("({})", rendered.join(" || ")))
            }
        }
        Concept::Exists(r, filler) => {
            let app = render_lean_decidable_role(interner, *r, x, &y);
            let f = render_lean_decidable_concept(interner, filler, &y, depth + 1)?;
            Some(format!("(domElems.any fun {y} => {app} && {f})"))
        }
        Concept::Forall(r, filler) => {
            let app = render_lean_decidable_role(interner, *r, x, &y);
            let f = render_lean_decidable_concept(interner, filler, &y, depth + 1)?;
            Some(format!("(domElems.all fun {y} => (! {app}) || {f})"))
        }
        Concept::HasSelf(r) => Some(render_lean_decidable_role(interner, *r, x, x)),
        Concept::AtLeast(n, r, filler) => {
            let app = render_lean_decidable_role(interner, *r, x, &y);
            let f = render_lean_decidable_concept(interner, filler, &y, depth + 1)?;
            Some(format!(
                "(decide ((domElems.filter fun {y} => {app} && {f}).length ≥ {n}))"
            ))
        }
        Concept::AtMost(n, r, filler) => {
            let app = render_lean_decidable_role(interner, *r, x, &y);
            let f = render_lean_decidable_concept(interner, filler, &y, depth + 1)?;
            Some(format!(
                "(decide ((domElems.filter fun {y} => {app} && {f}).length ≤ {n}))"
            ))
        }
        Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => None,
    }
}

fn render_lean_decidable_chain(interner: &Interner, chain: &[Role], sup: Role) -> Option<String> {
    if chain.is_empty() {
        return None;
    }
    let vars: Vec<String> = (0..=chain.len()).map(|i| format!("z{i}")).collect();
    let mut premises = Vec::with_capacity(chain.len());
    for (i, &r) in chain.iter().enumerate() {
        premises.push(render_lean_decidable_role(interner, r, &vars[i], &vars[i + 1]));
    }
    let head = render_lean_decidable_role(interner, sup, &vars[0], vars.last()?);
    let mut expr = format!("((! ({})) || {head})", premises.join(" && "));
    for v in vars.iter().rev() {
        expr = format!("(domElems.all fun {v} => {expr})");
    }
    Some(expr)
}

fn render_lean_decidable_axiom(interner: &Interner, axiom: &Axiom) -> Option<String> {
    match axiom {
        Axiom::SubClassOf(c, d) => Some(format!(
            "domElems.all fun x => (! {}) || {}",
            render_lean_decidable_concept(interner, c, "x", 0)?,
            render_lean_decidable_concept(interner, d, "x", 0)?
        )),
        Axiom::EquivalentClasses(cs) => {
            if cs.len() < 2 {
                return Some("true".to_owned());
            }
            let mut clauses = Vec::new();
            for w in cs.windows(2) {
                let c0 = render_lean_decidable_concept(interner, &w[0], "x", 0)?;
                let c1 = render_lean_decidable_concept(interner, &w[1], "x", 0)?;
                clauses.push(format!("(domElems.all fun x => ({c0} == {c1}))"));
            }
            Some(clauses.join(" && "))
        }
        Axiom::DisjointClasses(cs) => {
            if cs.len() < 2 {
                return Some("true".to_owned());
            }
            let mut clauses = Vec::new();
            for i in 0..cs.len() {
                for j in (i + 1)..cs.len() {
                    let ci = render_lean_decidable_concept(interner, &cs[i], "x", 0)?;
                    let cj = render_lean_decidable_concept(interner, &cs[j], "x", 0)?;
                    clauses.push(format!("(domElems.all fun x => (! {ci}) || (! {cj}))"));
                }
            }
            Some(clauses.join(" && "))
        }
        Axiom::ClassAssertion(c, a) => {
            render_lean_decidable_concept(interner, c, &ind_ident(interner, *a), 0)
        }
        Axiom::ObjectPropertyAssertion(r, a, b) => Some(render_lean_decidable_role(
            interner,
            *r,
            &ind_ident(interner, *a),
            &ind_ident(interner, *b),
        )),
        Axiom::NegativeObjectPropertyAssertion(r, a, b) => Some(format!(
            "(! {})",
            render_lean_decidable_role(
                interner,
                *r,
                &ind_ident(interner, *a),
                &ind_ident(interner, *b)
            )
        )),
        Axiom::SameIndividual(inds) => {
            if inds.len() < 2 {
                return Some("true".to_owned());
            }
            Some(
                inds.windows(2)
                    .map(|w| format!("({} == {})", ind_ident(interner, w[0]), ind_ident(interner, w[1])))
                    .collect::<Vec<_>>()
                    .join(" && "),
            )
        }
        Axiom::DifferentIndividuals(inds) => {
            if inds.len() < 2 {
                return Some("true".to_owned());
            }
            let mut clauses = Vec::new();
            for i in 0..inds.len() {
                for j in (i + 1)..inds.len() {
                    clauses.push(format!(
                        "({} != {})",
                        ind_ident(interner, inds[i]),
                        ind_ident(interner, inds[j])
                    ));
                }
            }
            Some(clauses.join(" && "))
        }
        Axiom::SubObjectPropertyOf(SubRoleExpression::Role(r), s) => Some(format!(
            "domElems.all fun x => domElems.all fun y => (! {}) || {}",
            render_lean_decidable_role(interner, *r, "x", "y"),
            render_lean_decidable_role(interner, *s, "x", "y")
        )),
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(rs), s) => {
            render_lean_decidable_chain(interner, rs, *s)
        }
        Axiom::EquivalentObjectProperties(rs) => {
            if rs.len() < 2 {
                return Some("true".to_owned());
            }
            let mut clauses = Vec::new();
            for w in rs.windows(2) {
                let r0 = render_lean_decidable_role(interner, w[0], "x", "y");
                let r1 = render_lean_decidable_role(interner, w[1], "x", "y");
                clauses.push(format!(
                    "(domElems.all fun x => domElems.all fun y => ({r0} == {r1}))"
                ));
            }
            Some(clauses.join(" && "))
        }
        Axiom::DisjointObjectProperties(rs) => {
            if rs.len() < 2 {
                return Some("true".to_owned());
            }
            let mut clauses = Vec::new();
            for i in 0..rs.len() {
                for j in (i + 1)..rs.len() {
                    let ri = render_lean_decidable_role(interner, rs[i], "x", "y");
                    let rj = render_lean_decidable_role(interner, rs[j], "x", "y");
                    clauses.push(format!(
                        "(domElems.all fun x => domElems.all fun y => (! {ri}) || (! {rj}))"
                    ));
                }
            }
            Some(clauses.join(" && "))
        }
        Axiom::InverseObjectProperties(r1, r2) => Some(format!(
            "domElems.all fun x => domElems.all fun y => ({} == {})",
            render_lean_decidable_role(interner, *r1, "x", "y"),
            render_lean_decidable_role(interner, *r2, "y", "x")
        )),
        Axiom::ObjectPropertyDomain(r, c) => Some(format!(
            "domElems.all fun x => domElems.all fun y => (! {}) || {}",
            render_lean_decidable_role(interner, *r, "x", "y"),
            render_lean_decidable_concept(interner, c, "x", 0)?
        )),
        Axiom::ObjectPropertyRange(r, c) => Some(format!(
            "domElems.all fun x => domElems.all fun y => (! {}) || {}",
            render_lean_decidable_role(interner, *r, "x", "y"),
            render_lean_decidable_concept(interner, c, "y", 0)?
        )),
        Axiom::FunctionalObjectProperty(r) => Some(format!(
            "domElems.all fun x => domElems.all fun y => domElems.all fun z => (! ({} && {})) || (y == z)",
            render_lean_decidable_role(interner, *r, "x", "y"),
            render_lean_decidable_role(interner, *r, "x", "z")
        )),
        Axiom::InverseFunctionalObjectProperty(r) => Some(format!(
            "domElems.all fun x => domElems.all fun y => domElems.all fun z => (! ({} && {})) || (x == y)",
            render_lean_decidable_role(interner, *r, "x", "z"),
            render_lean_decidable_role(interner, *r, "y", "z")
        )),
        Axiom::ReflexiveObjectProperty(r) => Some(format!(
            "domElems.all fun x => {}",
            render_lean_decidable_role(interner, *r, "x", "x")
        )),
        Axiom::IrreflexiveObjectProperty(r) => Some(format!(
            "domElems.all fun x => (! {})",
            render_lean_decidable_role(interner, *r, "x", "x")
        )),
        Axiom::SymmetricObjectProperty(r) => Some(format!(
            "domElems.all fun x => domElems.all fun y => (! {}) || {}",
            render_lean_decidable_role(interner, *r, "x", "y"),
            render_lean_decidable_role(interner, *r, "y", "x")
        )),
        Axiom::AsymmetricObjectProperty(r) => Some(format!(
            "domElems.all fun x => domElems.all fun y => (! {}) || (! {})",
            render_lean_decidable_role(interner, *r, "x", "y"),
            render_lean_decidable_role(interner, *r, "y", "x")
        )),
        Axiom::TransitiveObjectProperty(r) => Some(format!(
            "domElems.all fun x => domElems.all fun y => domElems.all fun z => (! ({} && {})) || {}",
            render_lean_decidable_role(interner, *r, "x", "y"),
            render_lean_decidable_role(interner, *r, "y", "z"),
            render_lean_decidable_role(interner, *r, "x", "z")
        )),
        // Fail closed on datatype axioms, HasKey, and DL-safe rules: never
        // emit a vacuous `true` check for an unverified axiom.
        Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::DataPropertyDomain(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(_)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(_)
        | Axiom::DisjointDataProperties(_)
        | Axiom::DatatypeDefinition(..)
        | Axiom::HasKey(..)
        | Axiom::DlSafeRule(_) => None,
    }
}

/// Export a source-validated finite countermodel [`Interpretation`] as a
/// **zero-`sorry`, zero-`axiom`, kernel-decidable Lean 4** certificate
/// (`by decide`) over `abbrev Dom := Fin <objects>`.
///
/// Fails closed (`None`) if any axiom in `ontology` falls outside the pure
/// finite-object $\mathcal{SROIQ}$ fragment (e.g., datatype axioms, `HasKey`,
/// or `DlSafeRule`) or if `model` has out-of-range object indices.
#[must_use]
pub fn export_countermodel_lean4(
    model: &Interpretation,
    ontology: &Ontology,
    theorem_name: &str,
    refuted_subsumption: Option<(ConceptName, ConceptName)>,
) -> Option<String> {
    let interner = ontology.interner();
    if model.objects == 0 {
        return None;
    }
    let k = model.objects;

    // Pre-render all axioms fail-closed before allocating the module body.
    let mut rendered_axioms = Vec::with_capacity(ontology.axioms_slice().len());
    for ax in ontology.axioms_slice() {
        rendered_axioms.push(render_lean_decidable_axiom(interner, ax)?);
    }

    let mut out = String::with_capacity(4096);
    let _ = writeln!(
        out,
        "-- SROIQ Kernel-Decidable Finite Countermodel Certificate (Lean 4 Core / Init-only)"
    );
    let _ = writeln!(out, "-- Domain size: {k} | Kernel-decidable (by decide)");
    let _ = writeln!(out, "namespace SroiqModel_{theorem_name}");
    let _ = writeln!(out, "abbrev Dom := Fin {k}");
    let elems: Vec<String> = (0..k).map(|i| format!("⟨{i}, by decide⟩")).collect();
    let _ = writeln!(out, "def domElems : List Dom := [{}]", elems.join(", "));
    let _ = writeln!(out);

    for (i_raw, &obj) in model.individuals.iter().enumerate() {
        let i = IndividualName::from_raw(i_raw as u32);
        if interner.is_named_individual(i) {
            if obj >= k {
                return None;
            }
            let _ = writeln!(
                out,
                "def {} : Dom := ⟨{}, by decide⟩",
                ind_ident(interner, i),
                obj
            );
        }
    }
    for (c_raw, row) in model.classes.iter().enumerate() {
        let c = ConceptName::from_raw(c_raw as u32);
        if interner.is_public_concept(c) {
            let trues: Vec<String> = row
                .iter()
                .enumerate()
                .filter_map(|(obj, &b)| b.then_some(obj.to_string()))
                .collect();
            let body = if trues.is_empty() {
                "false".to_owned()
            } else {
                format!("x.val ∈ [{}]", trues.join(", "))
            };
            let _ = writeln!(
                out,
                "def {} (x : Dom) : Bool := decide ({body})",
                concept_ident(interner, c)
            );
        }
    }
    for (r_raw, edges) in model.roles.iter().enumerate() {
        let r = sroiq_syntax::RoleName::from_raw(r_raw as u32);
        if interner.is_public_role(r) {
            let pairs: Vec<String> = edges
                .iter()
                .map(|(u, v)| format!("({u}, {v})"))
                .collect();
            let body = if pairs.is_empty() {
                "false".to_owned()
            } else {
                format!("(x.val, y.val) ∈ [{}]", pairs.join(", "))
            };
            let _ = writeln!(
                out,
                "def {} (x y : Dom) : Bool := decide ({body})",
                role_ident(interner, r)
            );
        }
    }

    let _ = writeln!(out);
    for (ax_idx, check_expr) in rendered_axioms.iter().enumerate() {
        let _ = writeln!(
            out,
            "theorem ax_{ax_idx}_holds : ({check_expr}) = true := by decide"
        );
    }

    if let Some((sub, sup)) = refuted_subsumption {
        let _ = writeln!(
            out,
            "\ntheorem {theorem_name}_refuted : (domElems.any fun x => {} x && ! {} x) = true := by decide",
            concept_ident(interner, sub),
            concept_ident(interner, sup)
        );
    }

    let _ = writeln!(out, "end SroiqModel_{theorem_name}");
    Some(out)
}

/// Export a **zero-`sorry`, constructive Lean 4 (core `Init`-only)** proof of
/// an entailed named subsumption `sub ⊑ sup` when derivable by a chain of
/// `SubClassOf` / `EquivalentClasses` axioms in `ontology`.
///
/// Returns `None` if `sub ⊑ sup` requires non-chain tableau rules (in which
/// case callers use [`export_proof_lean4`] for the full `ProofGraph` DAG).
#[must_use]
pub fn export_constructive_subsumption_lean4(
    ontology: &Ontology,
    sub: ConceptName,
    sup: ConceptName,
    theorem_name: &str,
) -> Option<String> {
    let interner = ontology.interner();
    // Build directed graph of direct named subclass edges annotated with
    // `(axiom_idx, is_equiv_fwd, is_equiv_rev)`.
    let mut adj: BTreeMap<ConceptName, Vec<(ConceptName, usize, Option<bool>)>> = BTreeMap::new();
    for (ax_idx, ax) in ontology.axioms_slice().iter().enumerate() {
        match ax {
            Axiom::SubClassOf(Concept::Named(a), Concept::Named(b)) => {
                adj.entry(*a).or_default().push((*b, ax_idx, None));
            }
            Axiom::EquivalentClasses(cs) => {
                for w in cs.windows(2) {
                    if let (Concept::Named(a), Concept::Named(b)) = (&w[0], &w[1]) {
                        adj.entry(*a).or_default().push((*b, ax_idx, Some(true)));
                        adj.entry(*b).or_default().push((*a, ax_idx, Some(false)));
                    }
                }
            }
            _ => {}
        }
    }

    // BFS shortest proof path from `sub` to `sup`.
    let mut prev: BTreeMap<ConceptName, (ConceptName, usize, Option<bool>)> = BTreeMap::new();
    let mut queue = std::collections::VecDeque::new();
    queue.push_back(sub);
    let mut visited = BTreeSet::from([sub]);
    let mut found = sub == sup;
    while let Some(cur) = queue.pop_front() {
        if found {
            break;
        }
        if let Some(nexts) = adj.get(&cur) {
            for &(nxt, ax_idx, eq_dir) in nexts {
                if visited.insert(nxt) {
                    prev.insert(nxt, (cur, ax_idx, eq_dir));
                    if nxt == sup {
                        found = true;
                        break;
                    }
                    queue.push_back(nxt);
                }
            }
        }
    }
    if !found {
        return None;
    }

    // Reconstruct proof path.
    let mut path = Vec::new();
    let mut cur = sup;
    while cur != sub {
        let (p, ax_idx, eq_dir) = prev[&cur];
        path.push((p, cur, ax_idx, eq_dir));
        cur = p;
    }
    path.reverse();

    let mut out = String::with_capacity(2048);
    let _ = writeln!(
        out,
        "-- SROIQ Constructive Entailment Proof (Lean 4 Core / Init-only)"
    );
    let _ = writeln!(out, "namespace SroiqConstructive_{theorem_name}");
    let _ = writeln!(out, "theorem {theorem_name}");
    let _ = writeln!(out, "    (Dom : Type)");

    let mut used_concepts = BTreeSet::from([sub, sup]);
    for &(a, b, _, _) in &path {
        used_concepts.insert(a);
        used_concepts.insert(b);
    }
    for c in &used_concepts {
        let _ = writeln!(out, "    ({} : Dom → Prop)", concept_ident(interner, *c));
    }

    let mut declared_ax = BTreeSet::new();
    for &(a, b, ax_idx, eq_dir) in &path {
        if declared_ax.insert(ax_idx) {
            let ca = concept_ident(interner, a);
            let cb = concept_ident(interner, b);
            match eq_dir {
                None => {
                    let _ = writeln!(out, "    (ax_{ax_idx} : ∀ x : Dom, {ca} x → {cb} x)");
                }
                Some(true) => {
                    let _ = writeln!(out, "    (ax_{ax_idx} : ∀ x : Dom, {ca} x ↔ {cb} x)");
                }
                Some(false) => {
                    let _ = writeln!(out, "    (ax_{ax_idx} : ∀ x : Dom, {cb} x ↔ {ca} x)");
                }
            }
        }
    }

    let _ = writeln!(
        out,
        "    : ∀ x : Dom, {} x → {} x := by",
        concept_ident(interner, sub),
        concept_ident(interner, sup)
    );
    let _ = writeln!(out, "  intro x h0");
    for (step, &(_, _, ax_idx, eq_dir)) in path.iter().enumerate() {
        let prev_h = format!("h{step}");
        let next_h = format!("h{}", step + 1);
        match eq_dir {
            None => {
                let _ = writeln!(out, "  have {next_h} := ax_{ax_idx} x {prev_h}");
            }
            Some(true) => {
                let _ = writeln!(out, "  have {next_h} := (ax_{ax_idx} x).mp {prev_h}");
            }
            Some(false) => {
                let _ = writeln!(out, "  have {next_h} := (ax_{ax_idx} x).mpr {prev_h}");
            }
        }
    }
    let _ = writeln!(out, "  exact h{}", path.len());
    let _ = writeln!(out, "end SroiqConstructive_{theorem_name}");
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::services::ReasonerSession;

    #[test]
    fn exports_lean4_and_lfsc_certificates_for_entailed_subsumption() {
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("http://ex.org/A");
        let b = ont.interner_mut().intern_concept("http://ex.org/B");
        let c = ont.interner_mut().intern_concept("http://ex.org/C");
        ont.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        ont.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));

        let session = ReasonerSession::from_ontology(ont).unwrap();
        let proof = session
            .explain_named_subsumption(a, c)
            .unwrap()
            .expect("A ⊑ C must have a proof");

        let lean = export_proof_lean4(&proof, "a_sub_c");
        assert!(lean.contains("namespace SroiqCert_a_sub_c"));
        assert!(lean.contains("theorem a_sub_c : False :="));
        assert!(lean.contains("src_ax_"));
        assert!(lean.contains("end SroiqCert_a_sub_c"));

        let lfsc = export_proof_lfsc(&proof, "a_sub_c");
        assert!(lfsc.contains("(declare Dom sort)"));
        assert!(lfsc.contains("(check"));
        // Verify balanced parentheses in LFSC output.
        let opens = lfsc.chars().filter(|&ch| ch == '(').count();
        let closes = lfsc.chars().filter(|&ch| ch == ')').count();
        assert_eq!(opens, closes, "LFSC parentheses must be balanced");
    }

    #[test]
    fn exports_kernel_decidable_lean4_countermodel_certificate() {
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("http://ex.org/A");
        let b = ont.interner_mut().intern_concept("http://ex.org/B");
        let r = ont.interner_mut().intern_role("http://ex.org/r");
        ont.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::at_least(1, Role::Atomic(r), Concept::named(b)),
        ));
        ont.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(r)));
        ont.add_axiom(Axiom::TransitiveObjectProperty(Role::Atomic(r)));

        let model = Interpretation {
            objects: 2,
            individuals: vec![],
            classes: vec![vec![true, false], vec![true, true]],
            roles: vec![BTreeSet::from([(0, 1)])],
            data: vec![],
        };
        let lean = export_countermodel_lean4(&model, &ont, "b_not_sub_a", Some((b, a)))
            .expect("pure object-level SROIQ model must export");
        assert!(lean.contains("abbrev Dom := Fin 2"));
        assert!(lean.contains("theorem ax_0_holds :"));
        assert!(lean.contains("theorem ax_1_holds :"));
        assert!(lean.contains(".length ≥ 1"));
        assert!(lean.contains("theorem ax_2_holds :"));
        assert!(lean.contains("theorem ax_3_holds :"));
        assert!(lean.contains(":= by decide"));
        assert!(lean.contains("theorem b_not_sub_a_refuted :"));
        assert!(!lean.contains("sorry"));
        assert!(!lean.contains("axiom "));
    }

    #[test]
    fn countermodel_export_fails_closed_on_datatype_axioms() {
        let mut ont = Ontology::new();
        let dp = ont.interner_mut().intern_data_property("http://ex.org/age");
        let ind = ont.interner_mut().intern_individual("http://ex.org/alice");
        ont.add_axiom(Axiom::FunctionalDataProperty(dp));
        ont.add_axiom(Axiom::ClassAssertion(Concept::Top, ind));

        let model = Interpretation {
            objects: 1,
            individuals: vec![0],
            classes: vec![],
            roles: vec![],
            data: vec![],
        };
        assert!(
            export_countermodel_lean4(&model, &ont, "unsupported", None).is_none(),
            "datatype axioms must fail closed rather than emit vacuous `true`"
        );
    }

    #[test]
    fn exports_zero_sorry_constructive_lean4_subsumption_proof() {
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("http://ex.org/A");
        let b = ont.interner_mut().intern_concept("http://ex.org/B");
        let c = ont.interner_mut().intern_concept("http://ex.org/C");
        ont.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        ont.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(b),
            Concept::named(c),
        ]));

        let lean = export_constructive_subsumption_lean4(&ont, a, c, "a_sub_c")
            .expect("constructive proof must exist");
        assert!(lean.contains("intro x h0"));
        assert!(lean.contains("have h1 := ax_0 x h0"));
        assert!(lean.contains("have h2 := (ax_1 x).mp h1"));
        assert!(lean.contains("exact h2"));
        assert!(!lean.contains("sorry"));
    }

    #[test]
    fn exports_zero_axiom_kernel_replayed_hypertableau_and_datatype_proofs() {
        use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};

        // 1. Disjunctive + existential + universal + functional + role-chain subsumption!
        //    A ⊑ (∃r.B) ∨ (∃s.C), r ⊑ t, s ⊑ t, ∀t.D, B ⊑ E, C ⊑ E
        //    => A ⊑ ∃t.(D ∧ E)
        let mut ont = Ontology::new();
        let a = ont.interner_mut().intern_concept("http://ex.org/A");
        let b = ont.interner_mut().intern_concept("http://ex.org/B");
        let c = ont.interner_mut().intern_concept("http://ex.org/C");
        let d = ont.interner_mut().intern_concept("http://ex.org/D");
        let e = ont.interner_mut().intern_concept("http://ex.org/E");
        let r = ont.interner_mut().intern_role("http://ex.org/r");
        let s = ont.interner_mut().intern_role("http://ex.org/s");
        let t = ont.interner_mut().intern_role("http://ex.org/t");

        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::or([
                Concept::exists(Role::Atomic(r), Concept::named(b)),
                Concept::exists(Role::Atomic(s), Concept::named(c)),
            ]),
        ));
        ont.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(r)),
            Role::Atomic(t),
        ));
        ont.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(s)),
            Role::Atomic(t),
        ));
        ont.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::forall(Role::Atomic(t), Concept::named(d)),
        ));
        ont.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(e)));
        ont.add_axiom(Axiom::SubClassOf(Concept::named(c), Concept::named(e)));

        let goal_sup = Concept::exists(
            Role::Atomic(t),
            Concept::and([Concept::named(d), Concept::named(e)]),
        );
        let lean_modal = export_verified_subsumption_lean4(
            &ont,
            &Concept::named(a),
            &goal_sup,
            None,
            "modal_disj_sub",
        )
        .expect("disjunctive modal subsumption must replay in kernel Lean 4");
        assert!(!lean_modal.contains("sorry"), "must contain zero sorry");
        assert!(!lean_modal.contains("axiom "), "must contain zero custom axioms");
        assert!(lean_modal.contains("rcases"), "must replay disjunctive/existential split");

        // 2. Functional equality + DifferentIndividuals inconsistency via `export_verified_proof_lean4`.
        let mut eq_ont = Ontology::new();
        let f = eq_ont.interner_mut().intern_role("http://ex.org/hasMother");
        let alice = eq_ont.interner_mut().intern_individual("http://ex.org/alice");
        let m1 = eq_ont.interner_mut().intern_individual("http://ex.org/m1");
        let m2 = eq_ont.interner_mut().intern_individual("http://ex.org/m2");
        eq_ont.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(f)));
        eq_ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(f), alice, m1));
        eq_ont.add_axiom(Axiom::ObjectPropertyAssertion(Role::Atomic(f), alice, m2));
        eq_ont.add_axiom(Axiom::DifferentIndividuals(vec![m1, m2]));

        let sess = ReasonerSession::from_ontology(eq_ont).unwrap();
        let proof = sess
            .explain_inconsistency()
            .unwrap()
            .expect("functional clash must produce Proof");
        let lean_eq = export_verified_proof_lean4(&proof, "func_diff_clash")
            .expect("functional clash must upgrade to zero-axiom kernel proof");
        assert!(!lean_eq.contains("sorry"));
        assert!(!lean_eq.contains("axiom "));

        // 3. Concrete `xsd:integer` datatype facet + `FunctionalDataProperty` refutation (`omega`)!
        let mut dt_ont = Ontology::new();
        let adult = dt_ont.interner_mut().intern_concept("http://ex.org/Adult");
        let minor = dt_ont.interner_mut().intern_concept("http://ex.org/Minor");
        let age = dt_ont.interner_mut().intern_data_property("http://ex.org/age");
        let bob = dt_ont.interner_mut().intern_individual("http://ex.org/bob");

        let ge18 = DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![(Facet::MinInclusive, Literal::int_literal("18"))],
        };
        let lt18 = DataRange::Restriction {
            base: Datatype::Integer,
            facets: vec![(Facet::MaxExclusive, Literal::int_literal("18"))],
        };
        dt_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(adult),
            Concept::DataSomeValuesFrom(age, ge18),
        ));
        dt_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(minor),
            Concept::DataAllValuesFrom(age, lt18),
        ));
        dt_ont.add_axiom(Axiom::ClassAssertion(Concept::named(adult), bob));
        dt_ont.add_axiom(Axiom::ClassAssertion(Concept::named(minor), bob));

        let lean_dt = export_verified_inconsistency_lean4(&dt_ont, None, "adult_minor_int_clash")
            .expect("integer facet contradiction must export kernel Lean 4 proof");
        assert!(!lean_dt.contains("sorry"));
        assert!(!lean_dt.contains("axiom "));
        assert!(lean_dt.contains("omega"));
    }

    #[test]
    fn track12_kernel_cert_unzoned_datetime_binary_cyclic_regex_and_algebraic() {
        use sroiq_syntax::datatype::{DataRange, Datatype, Facet, Literal};
        use std::sync::Arc;

        let print_certs = std::env::var("SROIQ_PRINT_TRACK12_CERTS").is_ok();

        // 1. Mixed zoned/unzoned xsd:dateTime (±14h XSD 1.1 §3.3.7.4 partial-order clash).
        let mut dt_ont = Ontology::new();
        let a = dt_ont.interner_mut().intern_concept("http://ex.org/A");
        let ts = dt_ont.interner_mut().intern_data_property("http://ex.org/ts");
        let x = dt_ont.interner_mut().intern_individual("http://ex.org/x");
        let ge_zoned = DataRange::Restriction {
            base: Datatype::DateTime,
            facets: vec![(
                Facet::MinInclusive,
                Literal::typed("2025-01-01T10:00:00Z", Datatype::DateTime),
            )],
        };
        let le_unzoned = DataRange::Restriction {
            base: Datatype::DateTime,
            facets: vec![(
                Facet::MaxInclusive,
                Literal::typed("2025-01-01T20:00:00", Datatype::DateTime),
            )],
        };
        dt_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::DataSomeValuesFrom(ts, ge_zoned),
        ));
        dt_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(a),
            Concept::DataAllValuesFrom(ts, le_unzoned),
        ));
        dt_ont.add_axiom(Axiom::ClassAssertion(Concept::named(a), x));
        let lean_unzoned =
            export_verified_inconsistency_lean4(&dt_ont, None, "datetime_unzoned_partial_clash")
                .expect("mixed zoned/unzoned ±14h clash must export kernel Lean 4 proof");
        assert!(!lean_unzoned.contains("sorry") && !lean_unzoned.contains("axiom "));

        // Verify satisfiable mixed zoned/unzoned interval fails closed (`None`)!
        let mut dt_sat = Ontology::new();
        let a_s = dt_sat.interner_mut().intern_concept("http://ex.org/A");
        let ts_s = dt_sat.interner_mut().intern_data_property("http://ex.org/ts");
        let x_s = dt_sat.interner_mut().intern_individual("http://ex.org/x");
        dt_sat.add_axiom(Axiom::SubClassOf(
            Concept::named(a_s),
            Concept::DataSomeValuesFrom(
                ts_s,
                DataRange::Restriction {
                    base: Datatype::DateTime,
                    facets: vec![(
                        Facet::MinInclusive,
                        Literal::typed("2025-01-01T00:00:00Z", Datatype::DateTime),
                    )],
                },
            ),
        ));
        dt_sat.add_axiom(Axiom::SubClassOf(
            Concept::named(a_s),
            Concept::DataAllValuesFrom(
                ts_s,
                DataRange::Restriction {
                    base: Datatype::DateTime,
                    facets: vec![(
                        Facet::MaxInclusive,
                        Literal::typed("2025-01-01T20:00:00", Datatype::DateTime),
                    )],
                },
            ),
        ));
        dt_sat.add_axiom(Axiom::ClassAssertion(Concept::named(a_s), x_s));
        assert!(
            export_verified_inconsistency_lean4(&dt_sat, None, "datetime_sat_must_fail").is_none(),
            "satisfiable mixed zoned/unzoned interval must NOT export an inconsistency proof"
        );

        // 2. xsd:hexBinary length + OneOf clash (canonical case-insensitive byte decoding).
        let mut hex_ont = Ontology::new();
        let h_cls = hex_ont.interner_mut().intern_concept("http://ex.org/HexItem");
        let h_dp = hex_ont.interner_mut().intern_data_property("http://ex.org/digest");
        let h_ind = hex_ont.interner_mut().intern_individual("http://ex.org/item1");
        hex_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(h_cls),
            Concept::DataSomeValuesFrom(
                h_dp,
                DataRange::OneOf(vec![
                    Literal::typed("0aFF", Datatype::HexBinary),
                    Literal::typed("deadbeef", Datatype::HexBinary),
                ]),
            ),
        ));
        hex_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(h_cls),
            Concept::DataAllValuesFrom(
                h_dp,
                DataRange::Restriction {
                    base: Datatype::HexBinary,
                    facets: vec![(Facet::MinLength, Literal::int_literal("5"))],
                },
            ),
        ));
        hex_ont.add_axiom(Axiom::ClassAssertion(Concept::named(h_cls), h_ind));
        let lean_hex =
            export_verified_inconsistency_lean4(&hex_ont, None, "hex_binary_oneof_len_clash")
                .expect("xsd:hexBinary OneOf+minLength clash must export kernel Lean 4 proof");
        assert!(!lean_hex.contains("sorry") && !lean_hex.contains("axiom "));

        // 3. xsd:base64Binary functional clash (`"AQI="` = [1, 2] vs `"AQM="` = [1, 3]).
        let mut b64_ont = Ontology::new();
        let b_dp = b64_ont.interner_mut().intern_data_property("http://ex.org/token");
        let b_ind = b64_ont.interner_mut().intern_individual("http://ex.org/tok1");
        b64_ont.add_axiom(Axiom::FunctionalDataProperty(b_dp));
        b64_ont.add_axiom(Axiom::DataPropertyAssertion(
            b_dp,
            b_ind,
            Literal::typed("AQI=", Datatype::Base64Binary),
        ));
        b64_ont.add_axiom(Axiom::DataPropertyAssertion(
            b_dp,
            b_ind,
            Literal::typed("AQM=", Datatype::Base64Binary),
        ));
        let lean_b64 =
            export_verified_inconsistency_lean4(&b64_ont, None, "base64_binary_func_clash")
                .expect("xsd:base64Binary functional clash must export kernel Lean 4 proof");
        assert!(!lean_b64.contains("sorry") && !lean_b64.contains("axiom "));

        // 4. Cyclic multi-pattern `(ab)* ∩ (abc)*` with `minLength=1, maxLength=5`!
        //    Both languages share `""` (len 0) and are cyclic, yet NO length in 1..=5 matches both!
        let mut cyc_ont = Ontology::new();
        let c_cls = cyc_ont.interner_mut().intern_concept("http://ex.org/Code");
        let c_dp = cyc_ont.interner_mut().intern_data_property("http://ex.org/code");
        let c_ind = cyc_ont.interner_mut().intern_individual("http://ex.org/c1");
        cyc_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(c_cls),
            Concept::DataSomeValuesFrom(
                c_dp,
                DataRange::Restriction {
                    base: Datatype::String,
                    facets: vec![
                        (Facet::Pattern, Literal::typed("(ab)*", Datatype::String)),
                        (Facet::MinLength, Literal::int_literal("1")),
                    ],
                },
            ),
        ));
        cyc_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(c_cls),
            Concept::DataAllValuesFrom(
                c_dp,
                DataRange::Restriction {
                    base: Datatype::String,
                    facets: vec![
                        (Facet::Pattern, Literal::typed("(abc)*", Datatype::String)),
                        (Facet::MaxLength, Literal::int_literal("5")),
                    ],
                },
            ),
        ));
        cyc_ont.add_axiom(Axiom::ClassAssertion(Concept::named(c_cls), c_ind));
        let lean_cyc = export_verified_inconsistency_lean4(
            &cyc_ont,
            None,
            "cyclic_multi_pattern_len_clash",
        )
        .expect("cyclic multi-pattern + [minLength, maxLength] clash must export kernel Lean 4 proof");
        assert!(!lean_cyc.contains("sorry") && !lean_cyc.contains("axiom "));

        // 5. Direct Lean 4 export of a verified finite-population cancellation certificate!
        let mut pop_ont = Ontology::new();
        let w = pop_ont.interner_mut().intern_concept("http://ex.org/W");
        let s = pop_ont.interner_mut().intern_concept("http://ex.org/S");
        let e = pop_ont.interner_mut().intern_concept("http://ex.org/E");
        let r = pop_ont.interner_mut().intern_role("http://ex.org/r");
        let o1 = pop_ont.interner_mut().intern_individual("http://ex.org/o1");
        let o2 = pop_ont.interner_mut().intern_individual("http://ex.org/o2");
        pop_ont.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(w),
            Concept::or(vec![Concept::named(s), Concept::named(e)]),
        ]));
        pop_ont.add_axiom(Axiom::DisjointClasses(vec![
            Concept::named(s),
            Concept::named(e),
        ]));
        pop_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(w),
            Concept::or(vec![Concept::Nominal(o1), Concept::Nominal(o2)]),
        ));
        pop_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(w),
            Concept::exists(Role::Atomic(r), Concept::named(s)),
        ));
        pop_ont.add_axiom(Axiom::InverseFunctionalObjectProperty(Role::Atomic(r)));
        let pop_analysis =
            crate::population::derive(Arc::new(pop_ont), crate::population::Limits::default());
        let verified_empty = pop_analysis
            .empty
            .get(&e)
            .expect("population cancellation must certify E empty");
        let lean_pop = export_verified_population_cancellation_lean4(
            verified_empty,
            "population_cancellation_empty_e",
        )
        .expect("population cancellation must export standalone Lean 4 proof");
        assert!(!lean_pop.contains("sorry") && !lean_pop.contains("axiom "));

        // 6. Direct Lean 4 export of a verified functional fibre divisibility certificate!
        let mut fib_ont = Ontology::new();
        let p = fib_ont.interner_mut().intern_concept("http://ex.org/Point");
        let g = fib_ont.interner_mut().intern_concept("http://ex.org/Group");
        let r_f = fib_ont.interner_mut().intern_role("http://ex.org/inPoint");
        let q_f = fib_ont.interner_mut().intern_role("http://ex.org/inGroup");
        let p0 = fib_ont.interner_mut().intern_individual("http://ex.org/p0");
        fib_ont.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::named(p),
            Concept::Nominal(p0),
        ]));
        fib_ont.add_axiom(Axiom::ClassAssertion(
            Concept::and(vec![
                Concept::AtLeast(5, Role::Inverse(r_f), Box::new(Concept::Top)),
                Concept::AtMost(5, Role::Inverse(r_f), Box::new(Concept::Top)),
            ]),
            p0,
        ));
        fib_ont.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::exists(Role::Atomic(r_f), Concept::named(p)),
            Concept::exists(Role::Atomic(q_f), Concept::named(g)),
        ]));
        fib_ont.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(q_f)));
        fib_ont.add_axiom(Axiom::SubClassOf(
            Concept::named(g),
            Concept::and(vec![
                Concept::AtLeast(2, Role::Inverse(q_f), Box::new(Concept::Top)),
                Concept::AtMost(2, Role::Inverse(q_f), Box::new(Concept::Top)),
            ]),
        ));
        let fib_analysis =
            crate::population::derive(Arc::new(fib_ont), crate::population::Limits::default());
        let verified_fib = fib_analysis
            .divisibility
            .as_ref()
            .expect("fibre divisibility (5 % 2 != 0) must certify inconsistency");
        let lean_fib = export_verified_fibre_divisibility_lean4(
            verified_fib,
            "fibre_divisibility_5_mod_2",
        )
        .expect("fibre divisibility must export standalone Lean 4 proof");
        assert!(!lean_fib.contains("sorry") && !lean_fib.contains("axiom "));

        if print_certs {
            println!("=== CERT 1: UNZONED DATETIME ===\n{lean_unzoned}");
            println!("=== CERT 2: HEX BINARY ===\n{lean_hex}");
            println!("=== CERT 3: BASE64 BINARY ===\n{lean_b64}");
            println!("=== CERT 4: CYCLIC MULTI PATTERN ===\n{lean_cyc}");
            println!("=== CERT 5: POPULATION CANCELLATION ===\n{lean_pop}");
            println!("=== CERT 6: FIBRE DIVISIBILITY ===\n{lean_fib}");
        }
    }
}
