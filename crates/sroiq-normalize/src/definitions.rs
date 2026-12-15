//! Exact elimination of explicit, acyclic class definitions.
//!
//! If D contains one equation A = E per selected name and its dependency
//! graph is acyclic, every model of sigma(K \\ D) extends uniquely to a
//! model of K. Queries must use the SAME sigma. This is substitution, not
//! deletion of one implication of an equivalence.
//!
//! Source IDs and the original signature survive. A removed equation occupies
//! an inert Top <= Top slot; each rewritten slot records the defining sources
//! needed to interpret it. Limits abandon the entire preparation, never a
//! partially expanded ontology. HasKey currently keeps the original compiler:
//! its reactive hooks inspect named labels and need a separate adaptation.

use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, Ontology};
use std::collections::{BTreeMap, BTreeSet};

/// Bounds eager expansion, including memo copies, proof support, and copied
/// literal/IRI bytes. A data enumeration is not a constant-size leaf.
#[derive(Clone, Copy, Debug)]
pub struct DefinitionLimits {
    pub max_nodes: usize,
    pub max_depth: usize,
}

impl Default for DefinitionLimits {
    fn default() -> Self {
        Self {
            max_nodes: 2_000_000,
            max_depth: 128,
        }
    }
}

/// Sparse mapping: an absent entry denotes the unchanged singleton {source}.
/// Entries contain ORIGINAL IDs, so lifting is one step, not recursive.
#[derive(Clone, Debug, Default)]
pub struct SourceOrigins {
    legacy: BTreeMap<AxiomId, Vec<AxiomId>>,
    shared: Option<std::sync::Arc<crate::shared_definitions::OriginDag>>,
    roots: BTreeMap<AxiomId, u32>,
}

impl SourceOrigins {
    pub fn record(&mut self, source: AxiomId, mut definitions: BTreeSet<AxiomId>) {
        if !definitions.is_empty() {
            definitions.insert(source);
            self.legacy
                .insert(source, definitions.into_iter().collect());
        }
    }

    pub fn lift(&self, sources: impl IntoIterator<Item = AxiomId>) -> BTreeSet<AxiomId> {
        let mut result = BTreeSet::new();
        let mut shared_roots = Vec::new();
        for source in sources {
            if let Some(&root) = self.roots.get(&source) {
                shared_roots.push(root);
            } else if let Some(origins) = self.legacy.get(&source) {
                result.extend(origins.iter().copied());
            } else if source.as_u32() != u32::MAX {
                result.insert(source);
            }
        }
        if let Some(shared) = &self.shared {
            result.extend(shared.lift(shared_roots));
        }
        result
    }

    pub(crate) fn from_shared(
        shared: std::sync::Arc<crate::shared_definitions::OriginDag>,
        roots: BTreeMap<AxiomId, u32>,
    ) -> Self {
        Self {
            shared: Some(shared),
            roots,
            legacy: BTreeMap::new(),
        }
    }
}

#[derive(Clone, Debug)]
struct Expansion {
    expression: Concept,
    nodes: usize,
    sources: BTreeSet<AxiomId>,
}

/// Frozen substitution for a compiled snapshot and all its query/ABox overlays.
#[derive(Clone, Debug, Default)]
pub struct DefinitionPlan {
    expanded: BTreeMap<ConceptName, Expansion>,
    /// Original defining equations, with their stable source IDs.
    equations: Vec<(AxiomId, Axiom)>,
    shared: Option<std::sync::Arc<crate::shared_definitions::SharedPlan>>,
}

impl DefinitionPlan {
    pub fn len(&self) -> usize {
        self.expanded.len()
    }
    pub fn is_empty(&self) -> bool {
        self.expanded.is_empty()
    }

    /// True if `concept` was eliminated/rewritten by this definition plan.
    /// Concepts not in the plan keep their original semantics in the compiled
    /// clause set and do not require source-overlay recompilation.
    pub fn eliminates_concept(&self, concept: ConceptName) -> bool {
        self.expanded.contains_key(&concept)
            || self
                .shared
                .as_ref()
                .is_some_and(|plan| plan.eliminates_concept(concept))
    }

    /// Shared preparation diagnostics; None denotes the legacy bounded path.
    pub fn shared_stats(&self) -> Option<crate::shared_definitions::SharedDefinitionStats> {
        self.shared.as_ref().map(|plan| plan.stats())
    }

    pub fn equations(&self) -> &[(AxiomId, Axiom)] {
        &self.equations
    }

    /// Rewrite an overlay atomically. A miss requires the original compilation;
    /// never silently mix an unmodified query with a reduced signature.
    pub fn rewrite_batch(
        &self,
        axioms: &[Axiom],
        limits: DefinitionLimits,
    ) -> Option<Vec<(Axiom, BTreeSet<AxiomId>)>> {
        let mut budget = Budget::new(limits);
        axioms
            .iter()
            .map(|axiom| {
                let (value, mut support) = rewrite_axiom(axiom, &self.expanded, &mut budget)?;
                if let Some(shared) = &self.shared {
                    let lifted = shared.overlay_support(axiom)?;
                    budget.charge(lifted.len())?;
                    support.extend(lifted);
                }
                Some((value, support))
            })
            .collect()
    }
}

#[derive(Debug)]
pub struct PreparedDefinitions {
    pub executable: Ontology,
    pub plan: DefinitionPlan,
    pub origins: SourceOrigins,
    /// Conservative extension records. Their clauses have no original axiom
    /// premise; original equation leaves live in source origins instead.
    pub structural_definitions: sroiq_syntax::FxMap<ConceptName, crate::structural::Definition>,
}

/// Conservative execution guard for the current tableau's nominal-introduction
/// calculus. Exact substitution remains semantically valid for these inputs,
/// but exposing complex counting/nominal GCIs can change equality search in a
/// way the existing kernel does not yet handle. Keep its original compilation.
pub fn has_nominal_counting_interaction(ontology: &Ontology) -> bool {
    axioms_have_nominal_counting_interaction(ontology.axioms().map(|(_, axiom)| axiom))
}

pub fn axioms_have_nominal_counting_interaction<'a>(
    axioms: impl IntoIterator<Item = &'a Axiom>,
) -> bool {
    let mut nominal = false;
    let mut counting = false;
    for axiom in axioms {
        let mut pending: Vec<&Concept> = match axiom {
            Axiom::SubClassOf(a, b) => vec![a, b],
            Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => cs.iter().collect(),
            Axiom::ClassAssertion(c, _)
            | Axiom::ObjectPropertyDomain(_, c)
            | Axiom::ObjectPropertyRange(_, c)
            | Axiom::DataPropertyDomain(_, c)
            | Axiom::HasKey(c, _, _) => vec![c],
            _ => Vec::new(),
        };
        while let Some(c) = pending.pop() {
            nominal |= matches!(c, Concept::Nominal(_));
            counting |= matches!(c, Concept::AtLeast(..) | Concept::AtMost(..));
            if nominal && counting {
                return true;
            }
            pending.extend(children(c));
        }
    }
    false
}

/// None means use the original ontology, including for unsupported/budget cases.
pub(crate) fn shared_plan(
    equations: Vec<(AxiomId, Axiom)>,
    replacements: BTreeMap<ConceptName, Concept>,
    shared: std::sync::Arc<crate::shared_definitions::SharedPlan>,
) -> DefinitionPlan {
    DefinitionPlan {
        expanded: replacements
            .into_iter()
            .map(|(name, expression)| {
                (
                    name,
                    Expansion {
                        nodes: 1 + children(&expression).len().saturating_mul(2),
                        expression,
                        sources: BTreeSet::new(),
                    },
                )
            })
            .collect(),
        equations,
        shared: Some(shared),
    }
}

type SelectedDefinitions<'a> = BTreeMap<ConceptName, (AxiomId, &'a Concept)>;

pub(crate) fn select_definitions(
    ontology: &Ontology,
) -> Option<(SelectedDefinitions<'_>, Vec<ConceptName>)> {
    if ontology
        .axioms()
        .any(|(_, a)| matches!(a, Axiom::HasKey(..)))
    {
        return None;
    }
    let mut selected = BTreeMap::new();
    for (source, axiom) in ontology.axioms() {
        let Axiom::EquivalentClasses(parts) = axiom else {
            continue;
        };
        let [left, right] = parts.as_slice() else {
            continue;
        };
        let (name, rhs) = match (left, right) {
            (Concept::Named(name), rhs) => (*name, rhs),
            (lhs, Concept::Named(name)) => (*name, lhs),
            _ => continue,
        };
        if matches!(
            ontology.interner().resolve_concept(name),
            Some(
                "owl:Thing"
                    | "owl:Nothing"
                    | "http://www.w3.org/2002/07/owl#Thing"
                    | "http://www.w3.org/2002/07/owl#Nothing"
            )
        ) {
            continue;
        }
        // A second definition is a residual constraint, not an alternative RHS.
        selected.entry(name).or_insert((source, rhs));
    }
    if selected.is_empty() {
        return None;
    }
    let graph: BTreeMap<_, Vec<_>> = selected
        .iter()
        .map(|(&name, (_, rhs))| {
            let dependencies = concept_names(rhs)
                .into_iter()
                .filter(|n| selected.contains_key(n))
                .collect();
            (name, dependencies)
        })
        .collect();
    let (order, cyclic) = dependency_order(&graph);
    selected.retain(|name, _| !cyclic.contains(name));
    if selected.is_empty() {
        return None;
    }
    Some((selected, order))
}

/// Owned-source preparation used by compiled snapshots. Object expressions
/// use a shared graph; unsupported syntax keeps the bounded legacy compiler.
/// Resource admission never publishes a partly lowered ontology.
pub fn prepare_owned(
    ontology: std::sync::Arc<Ontology>,
    limits: DefinitionLimits,
) -> Option<PreparedDefinitions> {
    match crate::shared_definitions::prepare(
        ontology.clone(),
        crate::shared_definitions::SharedDefinitionLimits::from_legacy(limits),
        &mut || false,
    ) {
        Ok(prepared) => prepared,
        Err(crate::shared_definitions::SharedDefinitionError::Unsupported) => {
            prepare(&ontology, limits)
        }
        Err(_) => None,
    }
}

/// Keep admitted small expansions on the original calculus; otherwise use the
/// bounded shared graph. Admission scratch and a failed eager probe are dropped
/// before shared lowering, so both plans are never retained together.
pub fn prepare_adaptive_owned(
    ontology: std::sync::Arc<Ontology>,
    limits: DefinitionLimits,
) -> Option<PreparedDefinitions> {
    if crate::shared_definitions::admits_small_expansion(
        &ontology,
        crate::shared_definitions::SharedDefinitionLimits::from_legacy(limits),
    ) && let Some(small) = prepare(
        &ontology,
        DefinitionLimits {
            max_nodes: limits.max_nodes.min(65_536),
            max_depth: limits.max_depth.min(64),
        },
    ) {
        // Tree-size admission alone misses repeated universal propagation:
        // nested fillers can fit the eager cap while exhausting search nodes.
        // Keep those definitions shallow. This is a preparation heuristic;
        // both paths retain the complete calculus and caller resource limits.
        if !small
            .plan
            .expanded
            .values()
            .any(|value| exceeds_universal_depth(&value.expression, 4))
        {
            return Some(small);
        }
    }
    prepare_owned(ontology, limits)
}

// Called only on the admitted eager plan (at most 65,536 charged units and
// depth 64). The walk allocates nothing and drops with that plan before the
// shared compiler starts. Other quantifiers preserve the universal depth.
fn exceeds_universal_depth(concept: &Concept, remaining: usize) -> bool {
    match concept {
        Concept::Forall(_, child) => {
            remaining == 0 || exceeds_universal_depth(child, remaining - 1)
        }
        Concept::Not(child)
        | Concept::Exists(_, child)
        | Concept::AtLeast(_, _, child)
        | Concept::AtMost(_, _, child) => exceeds_universal_depth(child, remaining),
        Concept::And(children) | Concept::Or(children) => children
            .iter()
            .any(|child| exceeds_universal_depth(child, remaining)),
        _ => false,
    }
}

pub fn prepare(ontology: &Ontology, limits: DefinitionLimits) -> Option<PreparedDefinitions> {
    let (selected, order) = select_definitions(ontology)?;
    let mut expanded = BTreeMap::new();
    let mut budget = Budget::new(limits);
    for name in order {
        let Some(&(source, rhs)) = selected.get(&name) else {
            continue;
        };
        let mut sources = BTreeSet::from([source]);
        let (expression, nodes) = rewrite_concept(rhs, &expanded, &mut budget, 0, &mut sources)?;
        expanded.insert(
            name,
            Expansion {
                expression,
                nodes,
                sources,
            },
        );
    }
    let removed: BTreeSet<_> = selected.values().map(|(source, _)| *source).collect();
    let mut equations = Vec::new();
    let mut executable = Ontology::with_interner(ontology.interner().clone());
    for iri in ontology.imports() {
        executable.add_import(iri.clone());
    }
    let mut origins = SourceOrigins::default();
    for (source, axiom) in ontology.axioms() {
        if removed.contains(&source) {
            equations.push((source, axiom.clone()));
            executable.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
        } else {
            let (rewritten, support) = rewrite_axiom(axiom, &expanded, &mut budget)?;
            origins.record(source, support);
            executable.add_axiom(rewritten);
        }
    }
    Some(PreparedDefinitions {
        executable,
        plan: DefinitionPlan {
            expanded,
            equations,
            shared: None,
        },
        origins,
        structural_definitions: Default::default(),
    })
}

struct Budget {
    remaining: usize,
    max_depth: usize,
}
impl Budget {
    fn new(limits: DefinitionLimits) -> Self {
        Self {
            remaining: limits.max_nodes,
            max_depth: limits.max_depth,
        }
    }
    fn charge(&mut self, cost: usize) -> Option<()> {
        self.remaining = self.remaining.checked_sub(cost)?;
        Some(())
    }
}

fn rewrite_concept(
    c: &Concept,
    expanded: &BTreeMap<ConceptName, Expansion>,
    budget: &mut Budget,
    depth: usize,
    sources: &mut BTreeSet<AxiomId>,
) -> Option<(Concept, usize)> {
    if depth.saturating_add(data_range_depth(c)) > budget.max_depth {
        return None;
    }
    if let Concept::Named(name) = c
        && let Some(value) = expanded.get(name)
    {
        budget.charge(value.nodes.checked_add(value.sources.len())?)?;
        // The memo itself was depth-checked, but copies can be nested further.
        if concept_depth(&value.expression).checked_add(depth)? > budget.max_depth {
            return None;
        }
        sources.extend(value.sources.iter().copied());
        return Some((value.expression.clone(), value.nodes));
    }
    let mut nodes = 1usize.saturating_add(data_payload_weight(c));
    budget.charge(nodes)?;
    let mut child = |c: &Concept| {
        let (value, size) = rewrite_concept(c, expanded, budget, depth + 1, sources)?;
        nodes = nodes.checked_add(size)?;
        Some(value)
    };
    let value = match c {
        Concept::Not(c) => Concept::not(child(c)?),
        Concept::And(cs) => Concept::And(cs.iter().map(&mut child).collect::<Option<_>>()?),
        Concept::Or(cs) => Concept::Or(cs.iter().map(&mut child).collect::<Option<_>>()?),
        Concept::Exists(r, c) => Concept::exists(*r, child(c)?),
        Concept::Forall(r, c) => Concept::forall(*r, child(c)?),
        Concept::AtLeast(n, r, c) => Concept::at_least(*n, *r, child(c)?),
        Concept::AtMost(n, r, c) => Concept::at_most(*n, *r, child(c)?),
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => c.clone(),
    };
    Some((value, nodes))
}

fn datatype_weight(datatype: &Datatype) -> usize {
    match datatype {
        Datatype::Custom(iri) => iri.len(),
        _ => 0,
    }
}

fn literal_weight(literal: &Literal) -> usize {
    1usize
        .saturating_add(literal.lexical.len())
        .saturating_add(literal.lang.as_ref().map_or(0, String::len))
        .saturating_add(datatype_weight(&literal.datatype))
}

fn data_payload_weight(c: &Concept) -> usize {
    let range = match c {
        Concept::DataSomeValuesFrom(_, range)
        | Concept::DataAllValuesFrom(_, range)
        | Concept::DataMinCardinality(_, _, range)
        | Concept::DataMaxCardinality(_, _, range) => range,
        Concept::DataHasValue(_, value) => return literal_weight(value),
        _ => return 0,
    };
    let mut pending = vec![range];
    let mut weight = 0usize;
    while let Some(range) = pending.pop() {
        weight = weight.saturating_add(1);
        match range {
            DataRange::Datatype(d) => weight = weight.saturating_add(datatype_weight(d)),
            DataRange::Restriction { base, facets } => {
                weight = weight.saturating_add(datatype_weight(base));
                for (_, literal) in facets {
                    weight = weight.saturating_add(literal_weight(literal));
                }
            }
            DataRange::OneOf(values) => {
                for literal in values {
                    weight = weight.saturating_add(literal_weight(literal));
                }
            }
            DataRange::Intersection(ranges) | DataRange::Union(ranges) => pending.extend(ranges),
            DataRange::Complement(range) => pending.push(range),
        }
    }
    weight
}

fn data_range_depth(c: &Concept) -> usize {
    let range = match c {
        Concept::DataSomeValuesFrom(_, range)
        | Concept::DataAllValuesFrom(_, range)
        | Concept::DataMinCardinality(_, _, range)
        | Concept::DataMaxCardinality(_, _, range) => range,
        _ => return 0,
    };
    let mut pending = vec![(range, 1usize)];
    let mut max = 0;
    while let Some((range, depth)) = pending.pop() {
        max = max.max(depth);
        match range {
            DataRange::Intersection(rs) | DataRange::Union(rs) => {
                pending.extend(rs.iter().map(|r| (r, depth.saturating_add(1))))
            }
            DataRange::Complement(r) => pending.push((r, depth.saturating_add(1))),
            _ => {}
        }
    }
    max
}

fn rewrite_axiom(
    axiom: &Axiom,
    expanded: &BTreeMap<ConceptName, Expansion>,
    budget: &mut Budget,
) -> Option<(Axiom, BTreeSet<AxiomId>)> {
    budget.charge(1)?;
    let mut sources = BTreeSet::new();
    let mut rewrite =
        |c: &Concept| rewrite_concept(c, expanded, budget, 0, &mut sources).map(|v| v.0);
    let value = match axiom {
        Axiom::SubClassOf(a, b) => Axiom::SubClassOf(rewrite(a)?, rewrite(b)?),
        Axiom::EquivalentClasses(cs) => {
            Axiom::EquivalentClasses(cs.iter().map(&mut rewrite).collect::<Option<_>>()?)
        }
        Axiom::DisjointClasses(cs) => {
            Axiom::DisjointClasses(cs.iter().map(&mut rewrite).collect::<Option<_>>()?)
        }
        Axiom::ClassAssertion(c, i) => Axiom::ClassAssertion(rewrite(c)?, *i),
        Axiom::ObjectPropertyDomain(r, c) => Axiom::ObjectPropertyDomain(*r, rewrite(c)?),
        Axiom::ObjectPropertyRange(r, c) => Axiom::ObjectPropertyRange(*r, rewrite(c)?),
        Axiom::DataPropertyDomain(p, c) => Axiom::DataPropertyDomain(*p, rewrite(c)?),
        Axiom::HasKey(c, rs, ps) => Axiom::HasKey(rewrite(c)?, rs.clone(), ps.clone()),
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
        | Axiom::ObjectPropertyAssertion(..)
        | Axiom::NegativeObjectPropertyAssertion(..)
        | Axiom::SameIndividual(..)
        | Axiom::DifferentIndividuals(..)
        | Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(..)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(..)
        | Axiom::DisjointDataProperties(..)
        | Axiom::DatatypeDefinition(..)
        | Axiom::DlSafeRule(..) => axiom.clone(),
    };
    Some((value, sources))
}

fn children(c: &Concept) -> &[Concept] {
    match c {
        Concept::Not(c)
        | Concept::Exists(_, c)
        | Concept::Forall(_, c)
        | Concept::AtLeast(_, _, c)
        | Concept::AtMost(_, _, c) => std::slice::from_ref(c),
        Concept::And(cs) | Concept::Or(cs) => cs,
        _ => &[],
    }
}

fn concept_names(c: &Concept) -> BTreeSet<ConceptName> {
    let mut pending = vec![c];
    let mut names = BTreeSet::new();
    while let Some(c) = pending.pop() {
        if let Concept::Named(n) = c {
            names.insert(*n);
        }
        pending.extend(children(c));
    }
    names
}

fn concept_depth(c: &Concept) -> usize {
    let mut pending = vec![(c, 0usize)];
    let mut max = 0;
    while let Some((c, depth)) = pending.pop() {
        max = max.max(depth.saturating_add(data_range_depth(c)));
        pending.extend(children(c).iter().map(|c| (c, depth + 1)));
    }
    max
}

/// Iterative Kosaraju: input depth cannot overflow the call stack. Return
/// dependency-first order and ALL members of recursive components.
fn dependency_order(
    graph: &BTreeMap<ConceptName, Vec<ConceptName>>,
) -> (Vec<ConceptName>, BTreeSet<ConceptName>) {
    let mut visited = BTreeSet::new();
    let mut order = Vec::new();
    for &start in graph.keys() {
        let mut pending = vec![(start, false)];
        while let Some((name, finish)) = pending.pop() {
            if finish {
                order.push(name);
            } else if visited.insert(name) {
                pending.push((name, true));
                pending.extend(graph[&name].iter().rev().map(|&n| (n, false)));
            }
        }
    }
    let mut reverse: BTreeMap<_, Vec<_>> = graph.keys().map(|&n| (n, Vec::new())).collect();
    for (&name, edges) in graph {
        for edge in edges {
            reverse
                .get_mut(edge)
                .expect("selected dependency")
                .push(name);
        }
    }
    visited.clear();
    let mut cyclic = BTreeSet::new();
    for &start in order.iter().rev() {
        if visited.contains(&start) {
            continue;
        }
        let mut component = Vec::new();
        let mut pending = vec![start];
        while let Some(name) = pending.pop() {
            if visited.insert(name) {
                component.push(name);
                pending.extend(&reverse[&name]);
            }
        }
        if component.len() > 1 || graph[&start].contains(&start) {
            cyclic.extend(component);
        }
    }
    (order, cyclic)
}
