//! Bounded, original-source-owned definition substitution and shallow lowering.
//!
//! Syntax sharing and source origins are independent DAGs. Private definitions
//! are conservative extensions with BOTH directions; they are not source axioms.
//! An error abandons every staged graph, symbol and clause before publication.

use crate::definitions::{self, DefinitionLimits, PreparedDefinitions, SourceOrigins};
use crate::structural::Definition;
use rustc_hash::FxHasher;
use sroiq_syntax::expr::{
    ExprBuilder, ExprError, ExprLimits, ExprNode, OwnedExprArena, SignedExpr,
};
use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, FxMap, FxSet, IndividualName, Interner, Ontology,
    RoleName,
};
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone, Copy, Debug)]
pub struct SharedDefinitionLimits {
    pub expression: ExprLimits,
    pub axioms: usize,
    pub source_nodes: usize,
    pub origin_nodes: usize,
    pub origin_edges: usize,
    pub wrappers: usize,
    pub wrapper_edges: usize,
    pub work: usize,
    /// Worst-case final origin traversal and ordered output insertion work.
    pub lift_work: usize,
    /// Combined conservative graph and staging charges, excluding shared source.
    pub bytes: usize,
}
impl Default for SharedDefinitionLimits {
    fn default() -> Self {
        Self {
            expression: ExprLimits::default(),
            axioms: 10_000,
            source_nodes: 100_000,
            origin_nodes: 100_000,
            origin_edges: 250_000,
            wrappers: 100_000,
            wrapper_edges: 250_000,
            work: 2_000_000,
            lift_work: 1_000_000,
            bytes: 64 * 1024 * 1024,
        }
    }
}
impl SharedDefinitionLimits {
    pub(crate) fn from_legacy(limits: DefinitionLimits) -> Self {
        let mut result = Self::default();
        result.expression.nodes = result.expression.nodes.min(limits.max_nodes);
        result.expression.depth = limits.max_depth;
        result.source_nodes = result.source_nodes.min(limits.max_nodes);
        result.work = result.work.min(limits.max_nodes.saturating_mul(8));
        result
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharedDefinitionError {
    Unsupported,
    Resource,
    Cancelled,
    ForeignId,
}
impl From<ExprError> for SharedDefinitionError {
    fn from(error: ExprError) -> Self {
        match error {
            ExprError::Unsupported | ExprError::Vocabulary => Self::Unsupported,
            ExprError::Resource => Self::Resource,
            ExprError::Cancelled => Self::Cancelled,
            ExprError::ForeignId => Self::ForeignId,
        }
    }
}
type Result<T> = std::result::Result<T, SharedDefinitionError>;

#[derive(Clone, Copy, Debug, Default)]
pub struct SharedDefinitionStats {
    pub expression_nodes: usize,
    pub expression_edges: usize,
    pub source_nodes: usize,
    pub origin_nodes: usize,
    pub origin_edges: usize,
    pub wrappers: usize,
    pub wrapper_edges: usize,
    pub work: usize,
    pub charged_bytes: usize,
    /// Lowering emits literals and shallow definitions, never expanded trees.
    pub expanded_compatibility_nodes: usize,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum Origin {
    Leaf(AxiomId),
    Union(Vec<u32>),
}
#[derive(Debug, Default)]
pub(crate) struct OriginDag {
    nodes: Vec<Origin>,
}
impl OriginDag {
    /// Global admission bounds nodes AND edges, hence every final lift is
    /// bounded by that graph plus at most the original source axiom count.
    pub(crate) fn lift(&self, roots: impl IntoIterator<Item = u32>) -> BTreeSet<AxiomId> {
        let mut pending: Vec<_> = roots.into_iter().collect();
        let mut visited = FxSet::default();
        let mut result = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !visited.insert(id) {
                continue;
            }
            match &self.nodes[id as usize] {
                Origin::Leaf(source) => {
                    result.insert(*source);
                }
                Origin::Union(children) => pending.extend(children.iter().copied()),
            }
        }
        result
    }
}
#[derive(Default)]
struct Origins {
    dag: OriginDag,
    keys: FxMap<Origin, u32>,
    edges: usize,
}
impl Origins {
    fn intern(&mut self, node: Origin, budget: &mut Budget) -> Result<u32> {
        let edges = match &node {
            Origin::Leaf(_) => 0,
            Origin::Union(cs) => cs.len(),
        };
        budget.work(1 + edges)?;
        if let Some(&id) = self.keys.get(&node) {
            return Ok(id);
        }
        let total = self
            .edges
            .checked_add(edges)
            .ok_or(SharedDefinitionError::Resource)?;
        if self.dag.nodes.len() >= budget.limits.origin_nodes || total > budget.limits.origin_edges
        {
            return Err(SharedDefinitionError::Resource);
        }
        // Includes the retained node, the temporary equality key, and lift
        // traversal/visited storage. Keys are discarded on freeze.
        budget.charge(192usize.saturating_add(edges.saturating_mul(32)))?;
        let id =
            u32::try_from(self.dag.nodes.len()).map_err(|_| SharedDefinitionError::Resource)?;
        self.keys.insert(node.clone(), id);
        self.dag.nodes.push(node);
        self.edges = total;
        Ok(id)
    }
    fn union(&mut self, mut children: Vec<u32>, budget: &mut Budget) -> Result<u32> {
        budget.work(
            children
                .len()
                .saturating_mul(children.len().max(1).ilog2() as usize + 1),
        )?;
        children.sort_unstable();
        children.dedup();
        if children.len() == 1 {
            return Ok(children[0]);
        }
        self.intern(Origin::Union(children), budget)
    }
}

struct Budget {
    limits: SharedDefinitionLimits,
    bytes: usize,
    work: usize,
    source_nodes: usize,
    wrappers: usize,
    wrapper_edges: usize,
}
impl Budget {
    fn work(&mut self, n: usize) -> Result<()> {
        self.work = self
            .work
            .checked_add(n)
            .ok_or(SharedDefinitionError::Resource)?;
        if self.work > self.limits.work {
            return Err(SharedDefinitionError::Resource);
        }
        Ok(())
    }
    fn charge(&mut self, n: usize) -> Result<()> {
        self.bytes = self
            .bytes
            .checked_add(n)
            .ok_or(SharedDefinitionError::Resource)?;
        // The expression builder receives the other half of the total cap.
        if self.bytes > self.limits.bytes / 2 {
            return Err(SharedDefinitionError::Resource);
        }
        Ok(())
    }
    fn scratch(&self, n: usize) -> Result<()> {
        if self.bytes.saturating_add(n.saturating_mul(128)) > self.limits.bytes / 2 {
            return Err(SharedDefinitionError::Resource);
        }
        Ok(())
    }
}

/// The exact source owner and arena namespace remain frozen with the plan.
/// Overlay constructors are local to their resumable clausifier; they only
/// substitute these already-defined literals and never import foreign ExprIds.
#[derive(Debug)]
pub(crate) struct SharedPlan {
    _arena: OwnedExprArena,
    origins: Arc<OriginDag>,
    replacement_origins: BTreeMap<ConceptName, u32>,
    stats: SharedDefinitionStats,
}
impl SharedPlan {
    pub(crate) fn stats(&self) -> SharedDefinitionStats {
        self.stats
    }
    pub(crate) fn eliminates_concept(&self, concept: ConceptName) -> bool {
        self.replacement_origins.contains_key(&concept)
    }

    pub(crate) fn overlay_support(&self, axiom: &Axiom) -> Option<BTreeSet<AxiomId>> {
        let mut roots = Vec::new();
        let mut remaining = 100_000usize;
        map_axiom(axiom, &mut |c| {
            let mut pending = vec![c];
            while let Some(c) = pending.pop() {
                remaining = remaining
                    .checked_sub(1)
                    .ok_or(SharedDefinitionError::Resource)?;
                if is_data(c) {
                    return Err(SharedDefinitionError::Unsupported);
                }
                if let Concept::Named(name) = c
                    && let Some(&root) = self.replacement_origins.get(name)
                {
                    roots.push(root);
                }
                pending.extend(children(c));
            }
            Ok(Concept::Top)
        })
        .ok()?;
        Some(self.origins.lift(roots))
    }
}

fn is_data(c: &Concept) -> bool {
    matches!(
        c,
        Concept::DataSomeValuesFrom(..)
            | Concept::DataAllValuesFrom(..)
            | Concept::DataHasValue(..)
            | Concept::DataMinCardinality(..)
            | Concept::DataMaxCardinality(..)
    )
}
fn children(c: &Concept) -> &[Concept] {
    match c {
        Concept::And(cs) | Concept::Or(cs) => cs,
        Concept::Not(c)
        | Concept::Exists(_, c)
        | Concept::Forall(_, c)
        | Concept::AtLeast(_, _, c)
        | Concept::AtMost(_, _, c) => std::slice::from_ref(c.as_ref()),
        _ => &[],
    }
}

/// Copy only source-sized metadata, never an expanded replacement. Admission
/// Admit source scans before attempting the small eager path. This staging
/// budget is dropped before either preparation allocates a replacement plan.
pub(crate) fn admits_small_expansion(
    source: &Ontology,
    mut limits: SharedDefinitionLimits,
) -> bool {
    if source.len() > limits.axioms
        || source.interner().data_property_count() > 0
        || source.interner().literal_count() > 0
    {
        return false;
    }
    // scan_source receives half this cap; at most 8 MiB of source clone charges.
    limits.bytes = limits.bytes.min(16 * 1024 * 1024);
    let mut budget = Budget {
        limits,
        bytes: 0,
        work: 0,
        source_nodes: 0,
        wrappers: 0,
        wrapper_edges: 0,
    };
    scan_source(source, &mut budget, &mut || false).is_ok()
}

/// for its non-concept arrays occurs in scan_source, before map_axiom is used.
fn map_axiom(axiom: &Axiom, map: &mut impl FnMut(&Concept) -> Result<Concept>) -> Result<Axiom> {
    Ok(match axiom {
        Axiom::SubClassOf(a, b) => Axiom::SubClassOf(map(a)?, map(b)?),
        Axiom::EquivalentClasses(cs) => {
            Axiom::EquivalentClasses(cs.iter().map(&mut *map).collect::<Result<_>>()?)
        }
        Axiom::DisjointClasses(cs) => {
            Axiom::DisjointClasses(cs.iter().map(&mut *map).collect::<Result<_>>()?)
        }
        Axiom::ClassAssertion(c, i) => Axiom::ClassAssertion(map(c)?, *i),
        Axiom::ObjectPropertyDomain(r, c) => Axiom::ObjectPropertyDomain(*r, map(c)?),
        Axiom::ObjectPropertyRange(r, c) => Axiom::ObjectPropertyRange(*r, map(c)?),
        Axiom::HasKey(..)
        | Axiom::DataPropertyDomain(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::FunctionalDataProperty(..)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(..)
        | Axiom::DisjointDataProperties(..)
        | Axiom::DatatypeDefinition(..) => return Err(SharedDefinitionError::Unsupported),
        _ => axiom.clone(),
    })
}

fn scan_source(
    source: &Ontology,
    budget: &mut Budget,
    cancelled: &mut impl FnMut() -> bool,
) -> Result<()> {
    let symbols = source
        .interner()
        .concept_count()
        .saturating_add(source.interner().role_count())
        .saturating_add(source.interner().individual_count());
    budget.charge(symbols.saturating_mul(192))?;
    // Interner clones retain both lookup and display strings. Dense symbol
    // counts alone do not bound a source with unusually long public IRIs.
    let interner = source.interner();
    for iri in (0..interner.concept_count())
        .filter_map(|id| interner.resolve_concept(ConceptName::from_raw(id as u32)))
        .chain(
            (0..interner.role_count())
                .filter_map(|id| interner.resolve_role(RoleName::from_raw(id as u32))),
        )
        .chain(
            (0..interner.individual_count())
                .filter_map(|id| interner.resolve_individual(IndividualName::from_raw(id as u32))),
        )
    {
        if cancelled() {
            return Err(SharedDefinitionError::Cancelled);
        }
        budget.work(1)?;
        budget.charge(iri.len().saturating_mul(2))?;
    }
    for iri in source.imports() {
        budget.charge(iri.len().saturating_add(64))?;
    }
    for (_, axiom) in source.axioms() {
        if cancelled() {
            return Err(SharedDefinitionError::Cancelled);
        }
        let extra = match axiom {
            Axiom::SubObjectPropertyOf(sroiq_syntax::SubRoleExpression::Chain(rs), _) => rs.len(),
            Axiom::EquivalentObjectProperties(rs) | Axiom::DisjointObjectProperties(rs) => rs.len(),
            Axiom::SameIndividual(is) | Axiom::DifferentIndividuals(is) => is.len(),
            Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => cs.len(),
            _ => 0,
        };
        budget.work(1 + extra)?;
        budget.charge(256usize.saturating_add(extra.saturating_mul(64)))?;
        map_axiom(axiom, &mut |c| {
            let mut pending = vec![(c, 0usize)];
            while let Some((c, depth)) = pending.pop() {
                if cancelled() {
                    return Err(SharedDefinitionError::Cancelled);
                }
                budget.work(1)?;
                budget.source_nodes += 1;
                if budget.source_nodes > budget.limits.source_nodes
                    || depth > budget.limits.expression.depth
                {
                    return Err(SharedDefinitionError::Resource);
                }
                if is_data(c) {
                    return Err(SharedDefinitionError::Unsupported);
                }
                let cs = children(c);
                budget.scratch(pending.len().saturating_add(cs.len()))?;
                pending.extend(cs.iter().map(|c| (c, depth + 1)));
            }
            Ok(Concept::Top)
        })?;
    }
    Ok(())
}

fn dependencies(
    c: &Concept,
    origins: &BTreeMap<ConceptName, u32>,
    budget: &mut Budget,
) -> Result<Vec<u32>> {
    let mut pending = vec![c];
    let mut result = Vec::new();
    while let Some(c) = pending.pop() {
        budget.work(1)?;
        if let Concept::Named(name) = c
            && let Some(&root) = origins.get(name)
        {
            budget.scratch(pending.len().saturating_add(result.len()).saturating_add(1))?;
            result.push(root);
        }
        let cs = children(c);
        budget.scratch(
            pending
                .len()
                .saturating_add(result.len())
                .saturating_add(cs.len()),
        )?;
        pending.extend(cs);
    }
    Ok(result)
}

#[derive(Clone)]
struct Lowered {
    literal: Concept,
    /// One constructor whose children are literals; preserves GCI shape.
    shallow: Concept,
    depth: usize,
}
struct Lowerer<'a> {
    arena: &'a OwnedExprArena,
    interner: Interner,
    values: FxMap<SignedExpr, Lowered>,
    definitions: FxMap<ConceptName, Definition>,
}
impl Lowerer<'_> {
    fn lower_shape(
        &mut self,
        expression: SignedExpr,
        budget: &mut Budget,
        cancelled: &mut impl FnMut() -> bool,
    ) -> Result<Concept> {
        self.lower(expression, budget, cancelled)?;
        Ok(self.values[&expression].shallow.clone())
    }

    fn lower(
        &mut self,
        expression: SignedExpr,
        budget: &mut Budget,
        cancelled: &mut impl FnMut() -> bool,
    ) -> Result<Concept> {
        let mut pending = vec![(expression, false)];
        while let Some((expression, ready)) = pending.pop() {
            if cancelled() {
                return Err(SharedDefinitionError::Cancelled);
            }
            budget.work(1)?;
            if self.values.contains_key(&expression) {
                continue;
            }
            let node = self.arena.node(expression.id)?;
            if !ready {
                budget.scratch(
                    pending
                        .len()
                        .saturating_add(node.children().len())
                        .saturating_add(1),
                )?;
                pending.push((expression, true));
                pending.extend(node.children().iter().rev().map(|c| (*c, false)));
                continue;
            }
            let depth = node
                .children()
                .iter()
                .map(|c| self.values[c].depth + 1)
                .max()
                .unwrap_or(0);
            if depth > budget.limits.expression.depth {
                return Err(SharedDefinitionError::Resource);
            }
            budget.charge(768usize.saturating_add(node.children().len().saturating_mul(512)))?;
            let child = |c: &SignedExpr| self.values[c].literal.clone();
            let mut value = match node {
                ExprNode::Top => Concept::Top,
                ExprNode::Bottom => Concept::Bottom,
                ExprNode::Named(n) => Concept::Named(*n),
                ExprNode::Nominal(n) => Concept::Nominal(*n),
                ExprNode::HasSelf(r) => Concept::HasSelf(*r),
                ExprNode::And(cs) => Concept::And(cs.iter().map(child).collect()),
                ExprNode::Or(cs) => Concept::Or(cs.iter().map(child).collect()),
                ExprNode::Exists(r, c) => Concept::Exists(*r, Box::new(child(c))),
                ExprNode::Forall(r, c) => Concept::Forall(*r, Box::new(child(c))),
                ExprNode::AtLeast(n, r, c) => Concept::AtLeast(
                    u32::try_from(*n).map_err(|_| SharedDefinitionError::Unsupported)?,
                    *r,
                    Box::new(child(c)),
                ),
                ExprNode::AtMost(n, r, c) => Concept::AtMost(
                    u32::try_from(*n).map_err(|_| SharedDefinitionError::Unsupported)?,
                    *r,
                    Box::new(child(c)),
                ),
            };
            if expression.polarity.is_neg() {
                value = match value {
                    Concept::Top => Concept::Bottom,
                    Concept::Bottom => Concept::Top,
                    Concept::Named(_) | Concept::Nominal(_) | Concept::HasSelf(_) => {
                        Concept::not(value)
                    }
                    _ => return Err(SharedDefinitionError::Unsupported),
                };
            }
            value = crate::nnf::simplify(value);
            let shallow = value.clone();
            // The legacy count boundary cannot encode the negative direction
            // of <=u32::MAX. Keep the original compiler atomically for it.
            if matches!(value, Concept::AtMost(u32::MAX, ..)) {
                return Err(SharedDefinitionError::Unsupported);
            }
            let definition = match &value {
                Concept::And(cs) => Some(Definition::And(cs.clone())),
                Concept::Or(cs) => Some(Definition::Or(cs.clone())),
                Concept::Exists(r, c) => Some(Definition::Exists(*r, c.as_ref().clone())),
                Concept::Forall(r, c) => Some(Definition::Forall(*r, c.as_ref().clone())),
                Concept::AtLeast(n, r, c) => Some(Definition::AtLeast(*n, *r, c.as_ref().clone())),
                Concept::AtMost(n, r, c) => Some(Definition::AtMost(*n, *r, c.as_ref().clone())),
                _ => None,
            };
            if let Some(definition) = definition {
                let edges = node.children().len();
                if budget.wrappers >= budget.limits.wrappers
                    || budget.wrapper_edges.saturating_add(edges) > budget.limits.wrapper_edges
                {
                    return Err(SharedDefinitionError::Resource);
                }
                // All children are literals: hashing/equality never traverses
                // a reconstructed expanded RHS. Identity is a complete key.
                let mut hasher = FxHasher::default();
                value.hash(&mut hasher);
                let label = format!("__sroiq:concept:{:016x}", hasher.finish());
                let name = self.interner.intern_structural_concept(&value, &label);
                self.definitions.entry(name).or_insert(definition);
                budget.wrappers += 1;
                budget.wrapper_edges += edges;
                value = Concept::Named(name);
            }
            self.values.insert(
                expression,
                Lowered {
                    literal: value,
                    shallow,
                    depth,
                },
            );
        }
        Ok(self.values[&expression].literal.clone())
    }
}

/// Prepare an exact, source-owned shared substitution. None means no selected
/// acyclic definition; Err requires an atomic original-source fallback.
pub fn prepare(
    source: Arc<Ontology>,
    limits: SharedDefinitionLimits,
    cancelled: &mut impl FnMut() -> bool,
) -> Result<Option<PreparedDefinitions>> {
    if cancelled() {
        return Err(SharedDefinitionError::Cancelled);
    }
    if source.len() > limits.axioms {
        return Err(SharedDefinitionError::Resource);
    }
    if source.interner().data_property_count() > 0 || source.interner().literal_count() > 0 {
        return Err(SharedDefinitionError::Unsupported);
    }
    let mut budget = Budget {
        limits,
        bytes: 0,
        work: 0,
        source_nodes: 0,
        wrappers: 0,
        wrapper_edges: 0,
    };
    scan_source(&source, &mut budget, cancelled)?;
    // Admit dependency graph/selection scratch BEFORE allocating it. Bounds
    // use source occurrences, not the recursively expanded equation size.
    budget.charge(
        source
            .len()
            .saturating_mul(384)
            .saturating_add(budget.source_nodes.saturating_mul(64)),
    )?;
    let Some((selected, order)) = definitions::select_definitions(&source) else {
        return Ok(None);
    };
    budget.charge(selected.len().saturating_mul(384))?;
    let mut expression_limits = limits.expression;
    expression_limits.bytes = expression_limits.bytes.min(limits.bytes / 2);
    let mut builder = ExprBuilder::new(&source, expression_limits)?;
    let mut roots = BTreeMap::<ConceptName, SignedExpr>::new();
    let mut replacement_origins = BTreeMap::new();
    let mut origins = Origins::default();
    for name in order {
        if cancelled() {
            return Err(SharedDefinitionError::Cancelled);
        }
        let Some(&(source_id, rhs)) = selected.get(&name) else {
            continue;
        };
        let expression = builder.import_replacing_with_cancel(
            rhs,
            Some(source_id),
            &|n| roots.get(&n).copied(),
            cancelled,
        )?;
        let expression = builder.normalize(expression, cancelled)?;
        let mut premises = dependencies(rhs, &replacement_origins, &mut budget)?;
        budget.scratch(premises.len().saturating_add(1))?;
        premises.push(origins.intern(Origin::Leaf(source_id), &mut budget)?);
        let origin = origins.union(premises, &mut budget)?;
        roots.insert(name, expression);
        replacement_origins.insert(name, origin);
    }
    let removed: BTreeSet<_> = selected.values().map(|(id, _)| *id).collect();
    let mut equations = Vec::new();
    let mut source_roots = BTreeMap::new();
    let mut axiom_roots = Vec::with_capacity(source.len());
    for (source_id, axiom) in source.axioms() {
        if cancelled() {
            return Err(SharedDefinitionError::Cancelled);
        }
        let mut expressions = Vec::new();
        if removed.contains(&source_id) {
            equations.push((source_id, axiom.clone()));
        } else {
            let mut premises = vec![origins.intern(Origin::Leaf(source_id), &mut budget)?];
            map_axiom(axiom, &mut |c| {
                budget.charge(96)?;
                let dependencies = dependencies(c, &replacement_origins, &mut budget)?;
                budget.scratch(premises.len().saturating_add(dependencies.len()))?;
                premises.extend(dependencies);
                let expression = builder.import_replacing_with_cancel(
                    c,
                    Some(source_id),
                    &|n| roots.get(&n).copied(),
                    cancelled,
                )?;
                expressions.push(builder.normalize(expression, cancelled)?);
                Ok(Concept::Top)
            })?;
            source_roots.insert(source_id, origins.union(premises, &mut budget)?);
        }
        axiom_roots.push(expressions);
    }
    let arena = builder.finish().into_owned(source.clone())?;
    let mut lowerer = Lowerer {
        arena: &arena,
        interner: source.interner().clone(),
        values: FxMap::default(),
        definitions: FxMap::default(),
    };
    let mut replacements = BTreeMap::new();
    for (name, &expression) in &roots {
        replacements.insert(
            *name,
            lowerer.lower_shape(expression, &mut budget, cancelled)?,
        );
    }
    let mut rewritten = Vec::with_capacity(source.len());
    for ((source_id, axiom), expressions) in source.axioms().zip(axiom_roots) {
        if cancelled() {
            return Err(SharedDefinitionError::Cancelled);
        }
        if removed.contains(&source_id) {
            rewritten.push(Axiom::SubClassOf(Concept::Top, Concept::Top));
            continue;
        }
        let mut expressions = expressions.into_iter();
        rewritten.push(map_axiom(axiom, &mut |_| {
            lowerer.lower_shape(
                expressions
                    .next()
                    .expect("one admitted root per source expression"),
                &mut budget,
                cancelled,
            )
        })?);
        debug_assert!(expressions.next().is_none());
    }
    let lift_work = origins
        .dag
        .nodes
        .len()
        .saturating_add(origins.edges)
        .saturating_add(
            source
                .len()
                .saturating_mul(source.len().max(1).ilog2() as usize + 1),
        );
    if lift_work > limits.lift_work {
        return Err(SharedDefinitionError::Resource);
    }
    let stats = SharedDefinitionStats {
        expression_nodes: arena.stats().nodes,
        expression_edges: arena.stats().edges,
        source_nodes: budget.source_nodes,
        origin_nodes: origins.dag.nodes.len(),
        origin_edges: origins.edges,
        wrappers: budget.wrappers,
        wrapper_edges: budget.wrapper_edges,
        work: budget.work.saturating_add(arena.stats().work),
        charged_bytes: budget.bytes.saturating_add(arena.stats().charged_bytes),
        expanded_compatibility_nodes: 0,
    };
    let Lowerer {
        interner,
        definitions: structural_definitions,
        ..
    } = lowerer;
    let executable = source.with_replaced_parts(interner, rewritten);
    let origins = Arc::new(origins.dag);
    let plan = SharedPlan {
        _arena: arena,
        origins: origins.clone(),
        replacement_origins,
        stats,
    };
    if cancelled() {
        return Err(SharedDefinitionError::Cancelled);
    }
    Ok(Some(PreparedDefinitions {
        executable,
        plan: definitions::shared_plan(equations, replacements, Arc::new(plan)),
        origins: SourceOrigins::from_shared(origins, source_roots),
        structural_definitions,
    }))
}
