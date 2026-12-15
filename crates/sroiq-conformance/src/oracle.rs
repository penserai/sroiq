//! Full-IRI comparison against explicitly selected external references.
//!
//! [`compare_with_references`] keeps the system under test out of the
//! reference set. Only unanimous external evidence is used for missing or
//! unexpected-edge diagnostics. Every reference disagreement remains
//! unresolved, even when a majority agrees. Agreement is evidence, not a
//! semantic proof; disagreements require an independently checked model,
//! derivation, or minimized counterexample.
//!
//! Named taxonomies are transitively closed before comparison; equivalence
//! is mutual subsumption and unsatisfiability uses the full OWL Nothing IRI.
//! Legacy majority statistics remain available through [`evaluate`] for
//! historical reports, but must not be used as a correctness or release gate.

use crate::canonical::{CanonicalFacts, Consistency as CanonicalConsistency};
use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology};
use sroiq_tableau::ClassHierarchy;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Canonical full IRI for the top concept (`owl:Thing`).
pub const THING: &str = "http://www.w3.org/2002/07/owl#Thing";
/// Canonical full IRI for the bottom concept (`owl:Nothing`).
pub const NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

/// A subsumption edge `sub ⊑ sup`, both as class IRIs.
pub type Subsumption = (String, String);

/// Independently checked resolution of a reference disagreement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdjudicatedDispute {
    /// External engines that reported the entailed edge.
    pub reference_votes: Vec<String>,
    /// Human-readable identity of the exact certificate used.
    pub certificate: String,
}

/// One reasoner's reported result on one ontology.
///
/// `subsumptions` should be the reasoner's subsumption set over named
/// classes (direct or closed — [`evaluate`] canonicalises, and the
/// builders close). Unsatisfiable classes are encoded as
/// `(C, owl:Nothing)`. `consistent` is the optional consistency verdict
/// (`None` if the reasoner didn't run a consistency check).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ReasonerVerdict {
    /// Reasoner label (e.g. `"sroiq"`, `"konclude"`, `"hermit"`).
    pub reasoner: String,
    /// Reported consistency, if checked.
    pub consistent: Option<bool>,
    /// Reported subsumptions over named classes (`sub ⊑ sup`).
    pub subsumptions: BTreeSet<Subsumption>,
}

impl ReasonerVerdict {
    /// An empty verdict for `reasoner`. Push subsumptions onto
    /// [`Self::subsumptions`] (the external-reasoner drivers will populate
    /// this from their parsed taxonomy output).
    #[must_use]
    pub fn new(reasoner: impl Into<String>) -> Self {
        Self {
            reasoner: reasoner.into(),
            consistent: None,
            subsumptions: BTreeSet::new(),
        }
    }

    /// Build the `sroiq`-side verdict from a classified [`ClassHierarchy`].
    ///
    /// Reads direct subsumptions, expands equivalence classes to mutual
    /// subsumption, encodes unsatisfiable classes as `(C, owl:Nothing)`,
    /// drops private concept IDs, preserves every public IRI, and stores
    /// the **transitive closure** so the result is directly comparable
    /// against any other reasoner's closed set.
    #[must_use]
    pub fn from_class_hierarchy(
        reasoner: impl Into<String>,
        hierarchy: &ClassHierarchy,
        ontology: &Ontology,
    ) -> Self {
        let interner = ontology.interner();
        let name = |c| {
            interner
                .resolve_concept(c)
                .filter(|_| interner.is_public_concept(c))
        };
        let mut edges: BTreeSet<Subsumption> = BTreeSet::new();

        for &(sub, sup) in &hierarchy.direct_subsumptions {
            if let (Some(s), Some(p)) = (name(sub), name(sup)) {
                edges.insert((s.to_owned(), p.to_owned()));
            }
        }
        for class in &hierarchy.equivalence_classes {
            // Mutual subsumption between every distinct ordered pair.
            for &a in class {
                for &b in class {
                    if a != b
                        && let (Some(sa), Some(sb)) = (name(a), name(b))
                    {
                        edges.insert((sa.to_owned(), sb.to_owned()));
                    }
                }
            }
        }
        for &c in &hierarchy.unsatisfiable {
            if let Some(s) = name(c) {
                edges.insert((s.to_owned(), NOTHING.to_string()));
            }
        }

        Self {
            reasoner: reasoner.into(),
            consistent: None,
            subsumptions: transitive_closure(&canonicalize(&edges)),
        }
    }

    /// Build a verdict from a reasoner's [`CanonicalFacts`] — the form
    /// HermiT's corpus `expected.txt` files (and `canonical_facts_from_ontology`
    /// for our own side) already produce. Subsumptions and unsatisfiable
    /// classes (`(C, owl:Nothing)`) are folded in, the consistency flag is
    /// carried, and the result is transitively closed. This is what lets the
    /// oracle run on the existing differential corpus without new plumbing.
    #[must_use]
    pub fn from_canonical_facts(reasoner: impl Into<String>, facts: &CanonicalFacts) -> Self {
        let mut edges: BTreeSet<Subsumption> = facts.subsumptions.clone();
        for c in &facts.unsatisfiable {
            edges.insert((c.clone(), NOTHING.to_string()));
        }
        Self {
            reasoner: reasoner.into(),
            consistent: Some(matches!(
                facts.consistency,
                CanonicalConsistency::Consistent
            )),
            subsumptions: transitive_closure(&canonicalize(&edges)),
        }
    }

    /// Return this verdict with its subsumptions canonicalised and
    /// transitively closed — the form [`evaluate`] compares. Driver
    /// authors parsing external-reasoner output should call this so a
    /// reasoner that emits only direct edges is compared fairly.
    #[must_use]
    pub fn closed(mut self) -> Self {
        self.subsumptions = transitive_closure(&canonicalize(&self.subsumptions));
        self
    }
}

/// Drop semantically-trivial edges: reflexive `C ⊑ C`, the universally-true
/// `C ⊑ owl:Thing`, and `owl:Nothing ⊑ C`. Keeps `C ⊑ owl:Nothing`
/// (unsatisfiability) and `owl:Thing ⊑ C` (C is universal).
#[must_use]
pub fn canonicalize(edges: &BTreeSet<Subsumption>) -> BTreeSet<Subsumption> {
    edges
        .iter()
        .filter(|(sub, sup)| sub != sup && sup != THING && sub != NOTHING)
        .cloned()
        .collect()
}

/// Transitive closure of a subsumption relation, by DFS from each source
/// node over a `sub → direct-sups` adjacency map. Deterministic
/// (BTree-ordered), terminates on cyclic (equivalence) relations via the
/// per-source `seen` guard, and never adds a reflexive edge.
///
/// Cost is `O(V·(V+E))` — each reachable node is visited once per source —
/// versus the naive "rescan every edge pair to a fixpoint" approach, which is
/// a high-degree polynomial (`~O(E²)` per pass × many passes) that chokes on
/// medium taxonomies. The *output* is still `O(V²)` for a dense hierarchy
/// (that is the closure, unavoidable), so for SNOMED-scale taxonomies prefer
/// comparing direct edges or a sampled signature over the full closure.
#[must_use]
pub fn transitive_closure(edges: &BTreeSet<Subsumption>) -> BTreeSet<Subsumption> {
    // Adjacency (sub → direct sups), borrowing from `edges`. BTreeMap keeps
    // source iteration deterministic.
    let mut succ: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (sub, sup) in edges {
        succ.entry(sub.as_str()).or_default().push(sup.as_str());
    }

    let mut closure: BTreeSet<Subsumption> = BTreeSet::new();
    for &start in succ.keys() {
        let mut seen: BTreeSet<&str> = BTreeSet::new();
        let mut stack: Vec<&str> = vec![start];
        while let Some(node) = stack.pop() {
            let Some(sups) = succ.get(node) else {
                continue;
            };
            for &sup in sups {
                // Skip the reflexive edge a cycle closes back to `start`;
                // `seen` both dedups and guarantees termination on cycles.
                if sup != start && seen.insert(sup) {
                    closure.insert((start.to_string(), sup.to_string()));
                    stack.push(sup);
                }
            }
        }
    }
    closure
}

/// A taxonomy comparison with the subject excluded from the reference set.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReferenceComparison {
    pub subject: String,
    pub references: Vec<String>,
    /// Keep each consistency verdict visible when the references disagree.
    pub subject_consistency: Option<bool>,
    pub reference_consistency: BTreeMap<String, Option<bool>>,
    /// Edges reported by every reference.
    pub confirmed: BTreeSet<Subsumption>,
    /// Edges on which the references disagree, regardless of majority.
    pub disputed: BTreeSet<Subsumption>,
    /// External engines reporting each disputed edge. Keys are exactly
    /// [`Self::disputed`]; voter lists are deterministic by reasoner name.
    pub disputed_reference_votes: BTreeMap<Subsumption, Vec<String>>,
    /// Disputed edges also reported by the subject. Keeping this separate
    /// makes adjudication explicit without allowing the subject to vote.
    pub subject_reported_disputes: BTreeSet<Subsumption>,
    /// Former disputes resolved by an independent semantic certificate.
    /// These do not make an absent subject edge pass: adjudication converts
    /// that case into [`Self::missing`] instead.
    pub adjudicated_disputes: BTreeMap<Subsumption, AdjudicatedDispute>,
    /// Independent source-level certificate resolving a consistency dispute.
    pub adjudicated_consistency: Option<String>,
    /// Unanimous reference edges missing from the subject.
    pub missing: BTreeSet<Subsumption>,
    /// Subject edges reported by no reference.
    pub unexpected: BTreeSet<Subsumption>,
    /// None if any participant omitted consistency, or references disagree.
    pub consistency_agrees: Option<bool>,
}

impl ReferenceComparison {
    /// True only with complete agreement on all compared obligations.
    #[must_use]
    pub fn passes(&self) -> bool {
        self.disputed.is_empty()
            && self.missing.is_empty()
            && self.unexpected.is_empty()
            && self.consistency_agrees == Some(true)
    }

    /// Resolve only reference disputes covered by exact independent
    /// certificates. The subject is never a voter: if it omitted a certified
    /// edge, the edge becomes a native missing obligation.
    pub fn adjudicate(&mut self, certificates: &BTreeMap<Subsumption, String>) {
        for (edge, certificate) in certificates {
            if !self.disputed.remove(edge) {
                continue;
            }
            let votes = self
                .disputed_reference_votes
                .remove(edge)
                .expect("every disputed edge retains its reference voters");
            if self.subject_reported_disputes.remove(edge) {
                self.adjudicated_disputes.insert(
                    edge.clone(),
                    AdjudicatedDispute {
                        reference_votes: votes,
                        certificate: certificate.clone(),
                    },
                );
            } else {
                self.missing.insert(edge.clone());
            }
        }
    }

    /// Resolve a reference consistency dispute with an independent source
    /// certificate of inconsistency. A subject that reported consistency still
    /// fails; the certificate cannot vote away a native wrong answer.
    pub fn adjudicate_inconsistency(&mut self, certificate: String) {
        if self.consistency_agrees.is_some()
            || self.reference_consistency.values().any(Option::is_none)
        {
            return;
        }
        self.consistency_agrees = Some(self.subject_consistency == Some(false));
        self.adjudicated_consistency = Some(certificate);
    }
}

/// Prove a named-individual class clash using only direct source axioms and a
/// small Horn inclusion closure. Supported inclusion steps are named
/// `SubClassOf`, named equivalence, named conjuncts implied by an equivalent
/// intersection, and named disjuncts implying an equivalent named class.
#[must_use]
pub fn named_class_clash_certificate(ontology: &Ontology) -> Option<String> {
    let mut edges = BTreeMap::<ConceptName, Vec<(ConceptName, u32)>>::new();
    let mut assertions = BTreeMap::<sroiq_syntax::IndividualName, Vec<(ConceptName, u32)>>::new();
    let mut disjoint = Vec::<(ConceptName, ConceptName, u32)>::new();
    let add_edge = |edges: &mut BTreeMap<_, Vec<_>>, sub, sup, source| {
        if sub != sup {
            edges.entry(sub).or_default().push((sup, source));
        }
    };
    for (id, axiom) in ontology.axioms() {
        let source = id.as_u32();
        match axiom {
            Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup)) => {
                add_edge(&mut edges, *sub, *sup, source);
            }
            Axiom::EquivalentClasses(parts) => {
                for from in parts {
                    for to in parts {
                        match (from, to) {
                            (Concept::Named(sub), Concept::Named(sup)) => {
                                add_edge(&mut edges, *sub, *sup, source);
                            }
                            (Concept::Named(sub), Concept::And(conjuncts)) => {
                                for conjunct in conjuncts {
                                    if let Concept::Named(sup) = conjunct {
                                        add_edge(&mut edges, *sub, *sup, source);
                                    }
                                }
                            }
                            (Concept::Or(disjuncts), Concept::Named(sup)) => {
                                for disjunct in disjuncts {
                                    if let Concept::Named(sub) = disjunct {
                                        add_edge(&mut edges, *sub, *sup, source);
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            Axiom::ClassAssertion(Concept::Named(class), individual) => assertions
                .entry(*individual)
                .or_default()
                .push((*class, source)),
            Axiom::DisjointClasses(parts) => {
                for left in 0..parts.len() {
                    for right in left + 1..parts.len() {
                        if let (Concept::Named(a), Concept::Named(b)) =
                            (&parts[left], &parts[right])
                        {
                            disjoint.push((*a, *b, source));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    for values in edges.values_mut() {
        values.sort_unstable();
        values.dedup();
    }
    disjoint.sort_unstable();
    let interner = ontology.interner();
    for (individual, seeds) in assertions {
        let mut paths = BTreeMap::<ConceptName, Vec<u32>>::new();
        let mut queue = VecDeque::new();
        for (class, source) in seeds {
            if paths.insert(class, vec![source]).is_none() {
                queue.push_back(class);
            }
        }
        while let Some(sub) = queue.pop_front() {
            let prefix = paths[&sub].clone();
            for &(sup, source) in edges.get(&sub).into_iter().flatten() {
                if paths.contains_key(&sup) {
                    continue;
                }
                let mut path = prefix.clone();
                path.push(source);
                paths.insert(sup, path);
                queue.push_back(sup);
            }
        }
        for &(left, right, source) in &disjoint {
            let (Some(left_path), Some(right_path)) = (paths.get(&left), paths.get(&right)) else {
                continue;
            };
            let mut axioms = left_path
                .iter()
                .chain(right_path)
                .copied()
                .chain([source])
                .collect::<Vec<_>>();
            axioms.sort_unstable();
            axioms.dedup();
            return Some(format!(
                "source axioms {} derive disjoint classes {} and {} for named individual {}",
                axioms
                    .iter()
                    .map(u32::to_string)
                    .collect::<Vec<_>>()
                    .join(", "),
                interner.resolve_concept(left).unwrap_or("<unknown>"),
                interner.resolve_concept(right).unwrap_or("<unknown>"),
                interner
                    .resolve_individual(individual)
                    .unwrap_or("<unknown>")
            ));
        }
    }
    None
}

/// Exact certificates induced by source axioms `owl:Thing ⊑ C` for named
/// `C`. Such an axiom proves `A ⊑ C` for every named source class `A`
/// without consulting any reasoner's classification output.
#[must_use]
pub fn universal_superclass_certificates(ontology: &Ontology) -> BTreeMap<Subsumption, String> {
    let interner = ontology.interner();
    let public_classes = (0..interner.concept_count())
        .filter_map(|raw| {
            let name = ConceptName::from_raw(u32::try_from(raw).ok()?);
            interner
                .is_public_concept(name)
                .then(|| interner.resolve_concept(name).map(str::to_owned))
                .flatten()
        })
        .collect::<Vec<_>>();
    let mut certificates = BTreeMap::new();
    for (axiom_id, axiom) in ontology.axioms() {
        let Axiom::SubClassOf(Concept::Top, Concept::Named(superclass)) = axiom else {
            continue;
        };
        let Some(superclass) = interner.resolve_concept(*superclass) else {
            continue;
        };
        let certificate = format!(
            "source axiom {}: owl:Thing ⊑ {superclass}",
            axiom_id.as_u32()
        );
        for subclass in public_classes.iter().map(String::as_str).chain([THING]) {
            if subclass != superclass && subclass != NOTHING {
                certificates.insert(
                    (subclass.to_owned(), superclass.to_owned()),
                    certificate.clone(),
                );
            }
        }
    }
    certificates
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReferenceError {
    NoReferences,
    SubjectInReferences(String),
    DuplicateReference(String),
}

impl std::fmt::Display for ReferenceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoReferences => f.write_str("no external reference results supplied"),
            Self::SubjectInReferences(name) => {
                write!(f, "subject {name:?} cannot be its own reference")
            }
            Self::DuplicateReference(name) => write!(f, "duplicate reference label {name:?}"),
        }
    }
}

impl std::error::Error for ReferenceError {}

/// Compare against independent reference results selected by the caller.
/// Duplicate labels and the subject's own label are rejected. A caller must
/// also establish engine provenance and applicability; distinct labels alone
/// cannot establish independence. Missing consistency is inconclusive.
pub fn compare_with_references(
    subject: &ReasonerVerdict,
    references: &[ReasonerVerdict],
) -> Result<ReferenceComparison, ReferenceError> {
    if references.is_empty() {
        return Err(ReferenceError::NoReferences);
    }
    let mut by_name = BTreeMap::new();
    for reference in references {
        let name = reference.reasoner.to_ascii_lowercase();
        if name == subject.reasoner.to_ascii_lowercase() {
            return Err(ReferenceError::SubjectInReferences(
                reference.reasoner.clone(),
            ));
        }
        if by_name.insert(name, reference.clone().closed()).is_some() {
            return Err(ReferenceError::DuplicateReference(
                reference.reasoner.clone(),
            ));
        }
    }
    let mut confirmed = by_name
        .values()
        .next()
        .expect("nonempty references")
        .subsumptions
        .clone();
    let mut union = BTreeSet::new();
    let reference_consistency = by_name.values().next().and_then(|r| r.consistent);
    let consistency_agrees = reference_consistency.and_then(|value| {
        if by_name.values().all(|r| r.consistent == Some(value)) {
            subject.consistent.map(|actual| actual == value)
        } else {
            None
        }
    });
    for reference in by_name.values() {
        confirmed.retain(|edge| reference.subsumptions.contains(edge));
        union.extend(reference.subsumptions.iter().cloned());
    }
    let actual = subject.clone().closed().subsumptions;
    let disputed: BTreeSet<_> = union.difference(&confirmed).cloned().collect();
    let disputed_reference_votes = disputed
        .iter()
        .map(|edge| {
            let voters = by_name
                .values()
                .filter(|reference| reference.subsumptions.contains(edge))
                .map(|reference| reference.reasoner.clone())
                .collect();
            (edge.clone(), voters)
        })
        .collect();
    let subject_reported_disputes = disputed.intersection(&actual).cloned().collect();
    Ok(ReferenceComparison {
        subject: subject.reasoner.clone(),
        references: by_name.values().map(|r| r.reasoner.clone()).collect(),
        subject_consistency: subject.consistent,
        reference_consistency: by_name
            .values()
            .map(|r| (r.reasoner.clone(), r.consistent))
            .collect(),
        missing: confirmed.difference(&actual).cloned().collect(),
        unexpected: actual.difference(&union).cloned().collect(),
        disputed,
        disputed_reference_votes,
        subject_reported_disputes,
        adjudicated_disputes: BTreeMap::new(),
        adjudicated_consistency: None,
        confirmed,
        consistency_agrees,
    })
}

#[must_use]
pub fn render_reference_comparison(report: &ReferenceComparison, ontology: &str) -> String {
    use std::fmt::Write as _;
    let mut out = format!("## Reference comparison: {ontology}\n\n");
    let _ = writeln!(
        out,
        "Subject: {} | References: {}\n",
        report.subject,
        report.references.join(", ")
    );
    let _ = writeln!(
        out,
        "Agreement: **{}** | Missing: {} | Unexpected: {} | Taxonomy disputes: {} | Consistency agrees: {}\n",
        if report.passes() {
            "PASS"
        } else {
            "UNRESOLVED / MISMATCH"
        },
        report.missing.len(),
        report.unexpected.len(),
        report.disputed.len(),
        report
            .consistency_agrees
            .map_or("undecided", |agrees| if agrees { "yes" } else { "NO" })
    );
    let verdict = |value| match value {
        Some(true) => "consistent",
        Some(false) => "inconsistent",
        None => "unknown",
    };
    let _ = write!(
        out,
        "Consistency verdicts: {}={}",
        report.subject,
        verdict(report.subject_consistency)
    );
    for (reference, value) in &report.reference_consistency {
        let _ = write!(out, "; {reference}={}", verdict(*value));
    }
    out.push_str("\n\n");
    for (label, edges) in [
        ("Missing", &report.missing),
        ("Unexpected", &report.unexpected),
        ("Reference disputes", &report.disputed),
    ] {
        if !edges.is_empty() {
            let _ = writeln!(
                out,
                "{label} (first {} of {}):\n",
                edges.len().min(50),
                edges.len()
            );
            for edge @ (sub, sup) in edges.iter().take(50) {
                if label == "Reference disputes" {
                    let voters = report
                        .disputed_reference_votes
                        .get(edge)
                        .expect("every disputed edge retains its reference voters");
                    let subject = if report.subject_reported_disputes.contains(edge) {
                        "yes"
                    } else {
                        "no"
                    };
                    let _ = writeln!(
                        out,
                        "- `{sub}` ⊑ `{sup}` (references: {}; {}: {subject})",
                        voters.join(", "),
                        report.subject,
                    );
                } else {
                    let _ = writeln!(out, "- `{sub}` ⊑ `{sup}`");
                }
            }
            out.push('\n');
        }
    }
    if !report.adjudicated_disputes.is_empty() {
        let _ = writeln!(
            out,
            "Adjudicated reference disputes (first {} of {}):\n",
            report.adjudicated_disputes.len().min(50),
            report.adjudicated_disputes.len()
        );
        for ((sub, sup), adjudication) in report.adjudicated_disputes.iter().take(50) {
            let _ = writeln!(
                out,
                "- `{sub}` ⊑ `{sup}` (references: {}; certificate: {})",
                adjudication.reference_votes.join(", "),
                adjudication.certificate,
            );
        }
        out.push('\n');
    }
    if let Some(certificate) = &report.adjudicated_consistency {
        let _ = writeln!(out, "Adjudicated consistency dispute: {certificate}\n");
    }
    out
}

/// How the majority voted on a single candidate edge.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// Strict majority of voters derived it — part of the ground truth.
    Accepted,
    /// Strict majority did *not* derive it.
    Rejected,
    /// Exact tie (even voter pool split 50/50). Excluded from ground
    /// truth; surfaced for human adjudication rather than coin-flipped.
    Disputed,
}

/// Legacy majority statistics across a voter pool; not semantic ground truth.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct GroundTruth {
    /// Edges a strict majority derived.
    pub accepted: BTreeSet<Subsumption>,
    /// Edges a strict majority did not derive (but at least one did).
    pub rejected: BTreeSet<Subsumption>,
    /// Edges split exactly 50/50 — neither accepted nor rejected.
    pub disputed: BTreeSet<Subsumption>,
    /// Number of voters (reasoners) in the pool.
    pub voters: usize,
    /// Majority consistency verdict among reasoners that reported one
    /// (`None` on tie or no votes).
    pub consistent: Option<bool>,
}

impl GroundTruth {
    /// Classify a single candidate edge given its yes-vote count and the
    /// pool size.
    #[must_use]
    pub fn verdict_for(yes_votes: usize, voters: usize) -> Verdict {
        use std::cmp::Ordering::{Equal, Greater, Less};
        match (yes_votes * 2).cmp(&voters) {
            Greater => Verdict::Accepted,
            Less => Verdict::Rejected,
            Equal => Verdict::Disputed,
        }
    }
}

/// One reasoner's score against the [`GroundTruth`].
#[derive(Clone, Debug, PartialEq)]
pub struct Score {
    /// Reasoner label.
    pub reasoner: String,
    /// Accepted edges the reasoner correctly derived.
    pub true_positives: usize,
    /// Accepted edges the reasoner FAILED to derive (incompleteness).
    pub missing: BTreeSet<Subsumption>,
    /// Rejected edges the reasoner DID derive (unsoundness).
    pub spurious: BTreeSet<Subsumption>,
    /// `true_positives / |accepted|` (1.0 when nothing is accepted).
    pub recall: f64,
    /// `true_positives / (true_positives + spurious)` (1.0 when the
    /// reasoner reported nothing definitive).
    pub precision: f64,
    /// `true` iff the reasoner has neither missing nor spurious edges —
    /// it agrees with the majority exactly.
    pub agrees: bool,
    /// Whether the reasoner's consistency verdict matches the majority
    /// (`None` if either side abstained).
    pub consistency_agrees: Option<bool>,
}

/// The full oracle output: ground truth plus a per-reasoner score, in the
/// reasoners' input order.
#[derive(Clone, Debug, PartialEq)]
pub struct OracleReport {
    /// The majority-vote ground truth.
    pub ground_truth: GroundTruth,
    /// One [`Score`] per input reasoner, in input order.
    pub scores: Vec<Score>,
}

/// Compute the majority-vote ground truth across `reports`.
///
/// A candidate edge is any edge at least one reasoner reports. It is
/// [`Verdict::Accepted`] iff a strict majority report it, [`Verdict::Rejected`]
/// iff a strict minority do, and [`Verdict::Disputed`] on an exact tie.
#[must_use]
pub fn majority_vote(reports: &[ReasonerVerdict]) -> GroundTruth {
    let voters = reports.len();
    let mut yes: BTreeMap<Subsumption, usize> = BTreeMap::new();
    for report in reports {
        for edge in canonicalize(&report.subsumptions) {
            *yes.entry(edge).or_insert(0) += 1;
        }
    }

    let mut ground = GroundTruth {
        voters,
        consistent: majority_consistency(reports),
        ..GroundTruth::default()
    };
    for (edge, count) in yes {
        match GroundTruth::verdict_for(count, voters) {
            Verdict::Accepted => ground.accepted.insert(edge),
            Verdict::Rejected => ground.rejected.insert(edge),
            Verdict::Disputed => ground.disputed.insert(edge),
        };
    }
    ground
}

/// Majority consistency verdict among reasoners that reported one.
/// `None` on an exact tie or when nobody reported consistency.
fn majority_consistency(reports: &[ReasonerVerdict]) -> Option<bool> {
    let mut consistent = 0usize;
    let mut inconsistent = 0usize;
    for r in reports {
        match r.consistent {
            Some(true) => consistent += 1,
            Some(false) => inconsistent += 1,
            None => {}
        }
    }
    use std::cmp::Ordering::{Equal, Greater, Less};
    match consistent.cmp(&inconsistent) {
        Greater => Some(true),
        Less => Some(false),
        Equal => None,
    }
}

/// Score one reasoner's verdict against the ground truth.
#[must_use]
pub fn score(report: &ReasonerVerdict, ground: &GroundTruth) -> Score {
    let reported = canonicalize(&report.subsumptions);

    let true_positives = reported.intersection(&ground.accepted).count();
    let missing: BTreeSet<Subsumption> = ground.accepted.difference(&reported).cloned().collect();
    let spurious: BTreeSet<Subsumption> =
        reported.intersection(&ground.rejected).cloned().collect();

    let recall = ratio(true_positives, ground.accepted.len());
    let precision = ratio(true_positives, true_positives + spurious.len());
    let agrees = missing.is_empty() && spurious.is_empty();
    let consistency_agrees = match (report.consistent, ground.consistent) {
        (Some(r), Some(g)) => Some(r == g),
        _ => None,
    };

    Score {
        reasoner: report.reasoner.clone(),
        true_positives,
        missing,
        spurious,
        recall,
        precision,
        agrees,
        consistency_agrees,
    }
}

/// `numerator / denominator`, defaulting to `1.0` when the denominator is
/// zero (no opportunity to be wrong is perfect by convention).
fn ratio(numerator: usize, denominator: usize) -> f64 {
    if denominator == 0 {
        1.0
    } else {
        numerator as f64 / denominator as f64
    }
}

/// Legacy descriptive majority statistics. Use `compare_with_references` for verification.
#[must_use]
pub fn evaluate(reports: &[ReasonerVerdict]) -> OracleReport {
    let ground_truth = majority_vote(reports);
    let scores = reports.iter().map(|r| score(r, &ground_truth)).collect();
    OracleReport {
        ground_truth,
        scores,
    }
}

/// Render an [`OracleReport`] as a markdown summary table, matching the
/// style of the `bench-vs-*` reports.
#[must_use]
pub fn render_report(report: &OracleReport, ontology_label: &str) -> String {
    let gt = &report.ground_truth;
    let mut out = String::new();
    out.push_str(&format!(
        "# Descriptive majority statistics: {ontology_label}\n\n"
    ));
    out.push_str(&format!(
        "Voters: {} | accepted: {} | rejected: {} | disputed: {} | consistency: {}\n\n",
        gt.voters,
        gt.accepted.len(),
        gt.rejected.len(),
        gt.disputed.len(),
        gt.consistent
            .map_or_else(|| "—".to_string(), |c| c.to_string()),
    ));
    out.push_str("| Reasoner | Recall | Precision | Missing | Spurious | Agrees |\n");
    out.push_str("|----------|--------|-----------|---------|----------|--------|\n");
    for s in &report.scores {
        out.push_str(&format!(
            "| {:<8} | {:>6.3} | {:>9.3} | {:>7} | {:>8} | {:^6} |\n",
            s.reasoner,
            s.recall,
            s.precision,
            s.missing.len(),
            s.spurious.len(),
            if s.agrees { "yes" } else { "NO" },
        ));
    }
    if !gt.disputed.is_empty() {
        out.push_str("\nDisputed (50/50, adjudicate manually):\n");
        for (sub, sup) in &gt.disputed {
            out.push_str(&format!("  {sub} ⊑ {sup}\n"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{Axiom, Concept, Ontology};
    use sroiq_tableau::ReasonerSession;

    /// Build a verdict from `(reasoner, &[(sub, sup)])` for terse tests.
    fn verdict(reasoner: &str, edges: &[(&str, &str)]) -> ReasonerVerdict {
        let mut v = ReasonerVerdict::new(reasoner);
        v.subsumptions = edges
            .iter()
            .map(|(s, p)| ((*s).to_string(), (*p).to_string()))
            .collect();
        v
    }

    fn checked(reasoner: &str, edges: &[(&str, &str)]) -> ReasonerVerdict {
        let mut v = verdict(reasoner, edges);
        v.consistent = Some(true);
        v
    }

    #[test]
    fn subject_cannot_vote_away_its_missing_or_unexpected_edges() {
        let subject = checked("sroiq", &[("A", "Wrong")]);
        let reference = checked("hermit", &[("A", "B")]);
        let result = compare_with_references(&subject, &[reference]).unwrap();
        assert_eq!(result.missing, BTreeSet::from([("A".into(), "B".into())]));
        assert_eq!(
            result.unexpected,
            BTreeSet::from([("A".into(), "Wrong".into())])
        );
        assert!(!result.passes());
    }

    #[test]
    fn every_reference_disagreement_remains_unresolved() {
        let subject = checked("sroiq", &[("A", "B")]);
        let references = [
            checked("hermit", &[("A", "B")]),
            checked("openllet", &[("A", "B")]),
            checked("konclude", &[]),
        ];
        let result = compare_with_references(&subject, &references).unwrap();
        assert!(
            !result.passes(),
            "two agreeing references cannot overrule a dispute"
        );
        assert_eq!(result.disputed, BTreeSet::from([("A".into(), "B".into())]));
        assert_eq!(
            result
                .disputed_reference_votes
                .get(&("A".into(), "B".into())),
            Some(&vec!["hermit".into(), "openllet".into()])
        );
        assert_eq!(
            result.subject_reported_disputes,
            BTreeSet::from([("A".into(), "B".into())])
        );
        let rendered = render_reference_comparison(&result, "disputed");
        assert!(
            rendered.contains("references: hermit, openllet; sroiq: yes"),
            "{rendered}"
        );
        let reversed: Vec<_> = references.into_iter().rev().collect();
        assert_eq!(
            result,
            compare_with_references(&subject, &reversed).unwrap()
        );
    }

    #[test]
    fn exact_adjudication_resolves_only_subject_reported_disputes() {
        let edge = ("A".to_string(), "B".to_string());
        let references = [checked("hermit", &[("A", "B")]), checked("konclude", &[])];
        let certificate = BTreeMap::from([(edge.clone(), "independent proof".into())]);

        let mut supported =
            compare_with_references(&checked("sroiq", &[("A", "B")]), &references).unwrap();
        supported.adjudicate(&certificate);
        assert!(supported.passes());
        assert!(supported.disputed.is_empty());
        assert_eq!(
            supported.adjudicated_disputes[&edge].reference_votes,
            vec!["hermit"]
        );

        let mut missing = compare_with_references(&checked("sroiq", &[]), &references).unwrap();
        missing.adjudicate(&certificate);
        assert!(!missing.passes());
        assert_eq!(missing.missing, BTreeSet::from([edge]));
        assert!(missing.adjudicated_disputes.is_empty());
    }

    #[test]
    fn top_subclass_axiom_certifies_every_public_named_subclass() {
        let mut ontology = Ontology::new();
        let a = ontology.interner_mut().intern_concept("A");
        let universal = ontology.interner_mut().intern_concept("Universal");
        let axiom = ontology.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::named(universal)));

        let certificates = universal_superclass_certificates(&ontology);

        assert_eq!(
            certificates.get(&("A".into(), "Universal".into())),
            Some(&format!(
                "source axiom {}: owl:Thing ⊑ Universal",
                axiom.as_u32()
            ))
        );
        assert!(certificates.contains_key(&(THING.into(), "Universal".into())));
        assert!(!certificates.contains_key(&("Universal".into(), "Universal".into())));
        assert_eq!(ontology.interner().resolve_concept(a), Some("A"));
    }

    #[test]
    fn named_horn_chain_certifies_a_disjoint_class_clash() {
        let mut ontology = Ontology::new();
        let key = ontology.interner_mut().intern_concept("Key");
        let non_key = ontology.interner_mut().intern_concept("NonKey");
        let middle = ontology.interner_mut().intern_concept("Middle");
        let individual = ontology.interner_mut().intern_individual("item");
        let disjoint = ontology.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(key),
            Concept::Named(non_key),
        ]));
        let equivalent = ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(middle),
            Concept::Or(vec![Concept::Named(non_key)]),
        ]));
        let subclass = ontology.add_axiom(Axiom::SubClassOf(
            Concept::Named(middle),
            Concept::Named(key),
        ));
        let assertion =
            ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(non_key), individual));

        let certificate = named_class_clash_certificate(&ontology).unwrap();
        for id in [disjoint, equivalent, subclass, assertion] {
            assert!(
                certificate.contains(&id.as_u32().to_string()),
                "{certificate}"
            );
        }
        assert!(certificate.contains("item"), "{certificate}");
    }

    #[test]
    fn inconsistency_certificate_cannot_excuse_a_consistent_subject() {
        let with_consistency = |reasoner, consistent| {
            let mut value = verdict(reasoner, &[]);
            value.consistent = Some(consistent);
            value
        };
        let references = [
            with_consistency("hermit", false),
            with_consistency("konclude", true),
        ];
        let mut correct =
            compare_with_references(&with_consistency("sroiq", false), &references).unwrap();
        correct.adjudicate_inconsistency("source clash".into());
        assert!(correct.passes());

        let mut wrong =
            compare_with_references(&with_consistency("sroiq", true), &references).unwrap();
        wrong.adjudicate_inconsistency("source clash".into());
        assert!(!wrong.passes());
        assert_eq!(wrong.consistency_agrees, Some(false));
    }

    #[test]
    fn inconsistency_certificate_does_not_replace_missing_reference_evidence() {
        let with_consistency = |reasoner, consistent| {
            let mut value = verdict(reasoner, &[]);
            value.consistent = consistent;
            value
        };
        let references = [
            with_consistency("hermit", Some(false)),
            with_consistency("konclude", None),
        ];
        let mut comparison =
            compare_with_references(&with_consistency("sroiq", Some(false)), &references).unwrap();
        comparison.adjudicate_inconsistency("source clash".into());
        assert_eq!(comparison.consistency_agrees, None);
        assert_eq!(comparison.adjudicated_consistency, None);
        assert!(!comparison.passes());
    }

    #[test]
    fn reference_comparison_rejects_missing_self_and_duplicate_references() {
        let subject = checked("sroiq", &[]);
        assert_eq!(
            compare_with_references(&subject, &[]),
            Err(ReferenceError::NoReferences)
        );
        assert!(matches!(
            compare_with_references(&subject, &[checked("SROIQ", &[])]),
            Err(ReferenceError::SubjectInReferences(_))
        ));
        assert!(matches!(
            compare_with_references(&subject, &[checked("hermit", &[]), checked("HERMIT", &[])]),
            Err(ReferenceError::DuplicateReference(_))
        ));
    }

    #[test]
    fn agreement_requires_decided_consistency_and_equal_closed_taxonomies() {
        let subject = checked("sroiq", &[("A", "B"), ("B", "C")]);
        let reference = checked("hermit", &[("A", "B"), ("B", "C"), ("A", "C")]);
        assert!(
            compare_with_references(&subject, std::slice::from_ref(&reference))
                .unwrap()
                .passes()
        );
        let mut unchecked = reference.clone();
        unchecked.consistent = None;
        assert!(
            !compare_with_references(&subject, &[unchecked])
                .unwrap()
                .passes()
        );
        let mut inconsistent = reference;
        inconsistent.consistent = Some(false);
        assert!(
            !compare_with_references(&subject, &[inconsistent])
                .unwrap()
                .passes()
        );
    }

    #[test]
    fn consistency_disagreements_show_every_engine_verdict() {
        let mut subject = checked("sroiq", &[]);
        subject.consistent = Some(false);
        let mut hermit = checked("hermit", &[]);
        hermit.consistent = Some(false);
        let openllet = checked("openllet", &[]);
        let report = compare_with_references(&subject, &[hermit, openllet]).unwrap();
        assert!(!report.passes());
        assert_eq!(report.consistency_agrees, None);
        let rendered = render_reference_comparison(&report, "counterexample");
        for verdict in [
            "sroiq=inconsistent",
            "hermit=inconsistent",
            "openllet=consistent",
        ] {
            assert!(rendered.contains(verdict), "{rendered}");
        }
        assert!(rendered.contains("UNRESOLVED / MISMATCH"));
    }

    #[test]
    fn canonicalize_drops_trivial_edges() {
        let edges: BTreeSet<Subsumption> = [
            ("A", "A"),      // reflexive
            ("A", THING),    // trivial
            (NOTHING, "A"),  // trivial
            ("A", "B"),      // kept
            ("A", NOTHING),  // unsat — kept
            (THING, "Univ"), // universal — kept
        ]
        .iter()
        .map(|(s, p)| ((*s).to_string(), (*p).to_string()))
        .collect();
        let canon = canonicalize(&edges);
        assert!(canon.contains(&("A".into(), "B".into())));
        assert!(canon.contains(&("A".into(), NOTHING.into())));
        assert!(canon.contains(&(THING.into(), "Univ".into())));
        assert!(!canon.contains(&("A".into(), "A".into())));
        assert!(!canon.contains(&("A".into(), THING.into())));
        assert!(!canon.contains(&(NOTHING.into(), "A".into())));
    }

    #[test]
    fn transitive_closure_chains() {
        let edges: BTreeSet<Subsumption> = [("A", "B"), ("B", "C"), ("C", "D")]
            .iter()
            .map(|(s, p)| ((*s).to_string(), (*p).to_string()))
            .collect();
        let closed = transitive_closure(&edges);
        for pair in [("A", "C"), ("A", "D"), ("B", "D")] {
            assert!(
                closed.contains(&(pair.0.into(), pair.1.into())),
                "closure must contain {pair:?}"
            );
        }
        // No spurious reverse edges.
        assert!(!closed.contains(&("D".into(), "A".into())));
    }

    #[test]
    fn transitive_closure_terminates_on_cycle() {
        // A ↔ B (equivalence) + B ⊑ C. The DFS `seen` guard must terminate and
        // must NOT emit reflexive edges (A,A)/(B,B) while still closing A ⊑ C.
        let edges: BTreeSet<Subsumption> = [("A", "B"), ("B", "A"), ("B", "C")]
            .iter()
            .map(|(s, p)| ((*s).to_string(), (*p).to_string()))
            .collect();
        let closed = transitive_closure(&edges);
        for pair in [("A", "B"), ("B", "A"), ("B", "C"), ("A", "C")] {
            assert!(
                closed.contains(&(pair.0.into(), pair.1.into())),
                "closure must contain {pair:?}"
            );
        }
        assert!(
            !closed.contains(&("A".into(), "A".into())),
            "no reflexive edge"
        );
        assert!(
            !closed.contains(&("B".into(), "B".into())),
            "no reflexive edge"
        );
        // C has no out-edges, so nothing flows back to it.
        assert!(!closed.contains(&("C".into(), "A".into())));
    }

    #[test]
    fn unanimous_agreement_scores_perfect() {
        let reports = [
            verdict("a", &[("Cat", "Animal"), ("Dog", "Animal")]),
            verdict("b", &[("Cat", "Animal"), ("Dog", "Animal")]),
            verdict("c", &[("Cat", "Animal"), ("Dog", "Animal")]),
        ];
        let report = evaluate(&reports);
        assert_eq!(report.ground_truth.accepted.len(), 2);
        assert!(report.ground_truth.rejected.is_empty());
        for s in &report.scores {
            assert!((s.recall - 1.0).abs() < f64::EPSILON);
            assert!((s.precision - 1.0).abs() < f64::EPSILON);
            assert!(s.agrees);
            assert!(s.missing.is_empty() && s.spurious.is_empty());
        }
    }

    #[test]
    fn minority_spurious_edge_is_rejected_and_dings_precision() {
        // 'c' alone claims Cat ⊑ Plant — a minority of 1 of 3 ⇒ rejected.
        let reports = [
            verdict("a", &[("Cat", "Animal")]),
            verdict("b", &[("Cat", "Animal")]),
            verdict("c", &[("Cat", "Animal"), ("Cat", "Plant")]),
        ];
        let report = evaluate(&reports);
        assert!(
            report
                .ground_truth
                .accepted
                .contains(&("Cat".into(), "Animal".into()))
        );
        assert!(
            report
                .ground_truth
                .rejected
                .contains(&("Cat".into(), "Plant".into()))
        );

        let c = report.scores.iter().find(|s| s.reasoner == "c").unwrap();
        assert!(!c.agrees, "c is unsound vs the majority");
        assert!(c.spurious.contains(&("Cat".into(), "Plant".into())));
        // precision = tp 1 / (tp 1 + spurious 1) = 0.5
        assert!((c.precision - 0.5).abs() < f64::EPSILON);
        assert!(
            (c.recall - 1.0).abs() < f64::EPSILON,
            "c still found the accepted edge"
        );

        let a = report.scores.iter().find(|s| s.reasoner == "a").unwrap();
        assert!(a.agrees);
    }

    #[test]
    fn missing_edge_dings_recall_not_precision() {
        // 'b' fails to derive Dog ⊑ Animal (2/3 derive it ⇒ accepted).
        let reports = [
            verdict("a", &[("Cat", "Animal"), ("Dog", "Animal")]),
            verdict("b", &[("Cat", "Animal")]),
            verdict("c", &[("Cat", "Animal"), ("Dog", "Animal")]),
        ];
        let report = evaluate(&reports);
        assert_eq!(report.ground_truth.accepted.len(), 2);
        let b = report.scores.iter().find(|s| s.reasoner == "b").unwrap();
        assert!(b.missing.contains(&("Dog".into(), "Animal".into())));
        assert!(
            b.spurious.is_empty(),
            "missing is incompleteness, not unsoundness"
        );
        assert!((b.recall - 0.5).abs() < f64::EPSILON);
        assert!((b.precision - 1.0).abs() < f64::EPSILON);
        assert!(!b.agrees);
    }

    #[test]
    fn even_split_is_disputed_not_coinflipped() {
        // 2 voters, 1 each ⇒ exact tie ⇒ disputed, neutral to scores.
        let reports = [verdict("a", &[("X", "Y")]), verdict("b", &[])];
        let report = evaluate(&reports);
        assert!(report.ground_truth.accepted.is_empty());
        assert!(report.ground_truth.rejected.is_empty());
        assert!(
            report
                .ground_truth
                .disputed
                .contains(&("X".into(), "Y".into()))
        );
        for s in &report.scores {
            assert!(s.agrees, "disputed edges are neutral");
            assert!(s.spurious.is_empty() && s.missing.is_empty());
        }
    }

    #[test]
    fn consistency_majority_and_agreement() {
        let mut a = verdict("a", &[]);
        a.consistent = Some(true);
        let mut b = verdict("b", &[]);
        b.consistent = Some(true);
        let mut c = verdict("c", &[]);
        c.consistent = Some(false);
        let report = evaluate(&[a, b, c]);
        assert_eq!(report.ground_truth.consistent, Some(true));
        let cs = report.scores.iter().find(|s| s.reasoner == "c").unwrap();
        assert_eq!(cs.consistency_agrees, Some(false));
        let as_ = report.scores.iter().find(|s| s.reasoner == "a").unwrap();
        assert_eq!(as_.consistency_agrees, Some(true));
    }

    #[test]
    fn from_class_hierarchy_closes_and_preserves_full_iris() {
        // A ⊑ B ⊑ C : the closure must include the indirect A ⊑ C, and
        // names must preserve their entire namespace.
        let mut o = Ontology::new();
        let base = "http://ex#";
        let a = o.interner_mut().intern_concept(&format!("{base}A"));
        let b = o.interner_mut().intern_concept(&format!("{base}B"));
        let c = o.interner_mut().intern_concept(&format!("{base}C"));
        o.add_axiom(Axiom::SubClassOf(Concept::named(a), Concept::named(b)));
        o.add_axiom(Axiom::SubClassOf(Concept::named(b), Concept::named(c)));

        let session = ReasonerSession::from_ontology(o.clone()).expect("compile");
        let hierarchy = session.classify().expect("classify");
        let v = ReasonerVerdict::from_class_hierarchy("sroiq", &hierarchy, &o);

        assert!(
            v.subsumptions
                .contains(&("http://ex#A".into(), "http://ex#B".into()))
        );
        assert!(
            v.subsumptions
                .contains(&("http://ex#B".into(), "http://ex#C".into()))
        );
        assert!(
            v.subsumptions
                .contains(&("http://ex#A".into(), "http://ex#C".into())),
            "transitive closure must carry A ⊑ C; got {:?}",
            v.subsumptions
        );

        // And a single-reasoner pool agrees with itself trivially.
        let report = evaluate(&[v]);
        assert!(report.scores[0].agrees);
    }

    #[test]
    fn render_report_smoke() {
        let reports = [
            verdict("sroiq", &[("Cat", "Animal")]),
            verdict("konclude", &[("Cat", "Animal")]),
        ];
        let r = render_report(&evaluate(&reports), "toy");
        assert!(r.starts_with("# Descriptive majority statistics: toy"));
        assert!(r.contains("Voters: 2"));
        assert!(r.contains("sroiq"));
        assert!(r.contains("konclude"));
    }
}
