//! Bounded, source-owned object expression DAGs. Signs are exact complements.
//!
//! IDs cannot escape their arena namespace. Expression equality does not carry
//! proof provenance: original axiom roots remain separate origin records.
//! Data expressions deliberately return Unsupported in this first consumer.

use crate::{AxiomId, Concept, ConceptName, FxMap, IndividualName, Ontology, Polarity, Role};
use rustc_hash::FxHasher;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_ARENA: AtomicU64 = AtomicU64::new(1);

/// Private arena namespace plus index. Neither field is a vocabulary ID.
#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ExprId {
    owner: u64,
    index: u32,
}
impl fmt::Debug for ExprId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Namespace allocation is not an observable or a stable content key.
        write!(f, "ExprId({})", self.index)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct SignedExpr {
    pub id: ExprId,
    pub polarity: Polarity,
}
impl SignedExpr {
    pub fn complement(self) -> Self {
        Self {
            polarity: self.polarity.flip(),
            ..self
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum ExprNode {
    Top,
    Bottom,
    Named(ConceptName),
    Nominal(IndividualName),
    HasSelf(Role),
    And(Box<[SignedExpr]>),
    Or(Box<[SignedExpr]>),
    Exists(Role, SignedExpr),
    Forall(Role, SignedExpr),
    AtLeast(u64, Role, SignedExpr),
    AtMost(u64, Role, SignedExpr),
}
impl ExprNode {
    pub fn children(&self) -> &[SignedExpr] {
        match self {
            Self::And(cs) | Self::Or(cs) => cs,
            Self::Exists(_, c)
            | Self::Forall(_, c)
            | Self::AtLeast(_, _, c)
            | Self::AtMost(_, _, c) => std::slice::from_ref(c),
            _ => &[],
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExprError {
    Unsupported,
    ForeignId,
    Vocabulary,
    Resource,
    Cancelled,
}

#[derive(Clone, Copy, Debug)]
pub struct ExprLimits {
    pub nodes: usize,
    pub edges: usize,
    pub origins: usize,
    pub work: usize,
    pub depth: usize,
    /// Conservative logical allocation charges, distinct from process RSS.
    pub bytes: usize,
}
impl Default for ExprLimits {
    fn default() -> Self {
        Self {
            nodes: 100_000,
            edges: 250_000,
            origins: 10_000,
            work: 2_000_000,
            depth: 128,
            bytes: 64 * 1024 * 1024,
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct ExprStats {
    pub nodes: usize,
    pub edges: usize,
    pub origins: usize,
    pub work: usize,
    pub charged_bytes: usize,
    pub intern_hits: usize,
    pub equality_comparisons: usize,
    pub normalization_hits: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExprOrigin {
    pub source: AxiomId,
    pub expression: SignedExpr,
}

/// Immutable after construction; the borrow binds the vocabulary snapshot.
#[derive(Debug)]
pub struct ExprArena<'a> {
    source: &'a Ontology,
    owner: u64,
    nodes: Vec<ExprNode>,
    origins: Vec<ExprOrigin>,
    stats: ExprStats,
}
impl ExprArena<'_> {
    pub fn node(&self, id: ExprId) -> Result<&ExprNode, ExprError> {
        if id.owner != self.owner {
            return Err(ExprError::ForeignId);
        }
        self.nodes
            .get(id.index as usize)
            .ok_or(ExprError::ForeignId)
    }
    pub fn source(&self) -> &Ontology {
        self.source
    }
    pub fn origins(&self) -> &[ExprOrigin] {
        &self.origins
    }
    pub fn stats(&self) -> ExprStats {
        self.stats
    }

    /// Move the immutable DAG into its exact source owner. Equal source text
    /// or an equal interner does not permit rebinding IDs to another snapshot.
    pub fn into_owned(self, source: Arc<Ontology>) -> Result<OwnedExprArena, ExprError> {
        if !std::ptr::eq(self.source, source.as_ref()) {
            return Err(ExprError::ForeignId);
        }
        Ok(OwnedExprArena {
            source,
            owner: self.owner,
            nodes: self.nodes,
            origins: self.origins,
            stats: self.stats,
        })
    }
}

/// An immutable DAG retaining its source without self-referential borrows.
/// Ownership transfer preserves the namespace; no IDs are reminted.
#[derive(Debug)]
pub struct OwnedExprArena {
    source: Arc<Ontology>,
    owner: u64,
    nodes: Vec<ExprNode>,
    origins: Vec<ExprOrigin>,
    stats: ExprStats,
}
impl OwnedExprArena {
    pub fn source(&self) -> &Arc<Ontology> {
        &self.source
    }
    pub fn node(&self, id: ExprId) -> Result<&ExprNode, ExprError> {
        if id.owner != self.owner {
            return Err(ExprError::ForeignId);
        }
        self.nodes
            .get(id.index as usize)
            .ok_or(ExprError::ForeignId)
    }
    pub fn origins(&self) -> &[ExprOrigin] {
        &self.origins
    }
    pub fn stats(&self) -> ExprStats {
        self.stats
    }
    /// Retained buffers, excluding the shared source and allocator overhead.
    pub fn estimated_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            .saturating_add(
                self.nodes
                    .capacity()
                    .saturating_mul(std::mem::size_of::<ExprNode>()),
            )
            .saturating_add(
                self.origins
                    .capacity()
                    .saturating_mul(std::mem::size_of::<ExprOrigin>()),
            )
            .saturating_add(
                self.nodes
                    .iter()
                    .filter_map(|n| match n {
                        ExprNode::And(cs) | ExprNode::Or(cs) => {
                            Some(cs.len().saturating_mul(std::mem::size_of::<SignedExpr>()))
                        }
                        _ => None,
                    })
                    .fold(0, usize::saturating_add),
            )
    }
}

#[derive(Debug)]
pub struct ExprBuilder<'a> {
    arena: ExprArena<'a>,
    buckets: FxMap<u64, Vec<u32>>,
    normalized: FxMap<SignedExpr, SignedExpr>,
    limits: ExprLimits,
    #[cfg(test)]
    collide: bool,
}
impl<'a> ExprBuilder<'a> {
    #[allow(
        deprecated,
        reason = "AtomicU64::try_update is newer than the workspace Rust 1.88 MSRV"
    )]
    pub fn new(source: &'a Ontology, limits: ExprLimits) -> Result<Self, ExprError> {
        let owner = NEXT_ARENA
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .map_err(|_| ExprError::Resource)?;
        Ok(Self {
            arena: ExprArena {
                source,
                owner,
                nodes: vec![],
                origins: vec![],
                stats: ExprStats::default(),
            },
            buckets: FxMap::default(),
            normalized: FxMap::default(),
            limits,
            #[cfg(test)]
            collide: false,
        })
    }
    pub fn finish(self) -> ExprArena<'a> {
        self.arena
    }
    pub fn node(&self, id: ExprId) -> Result<&ExprNode, ExprError> {
        self.arena.node(id)
    }
    pub fn stats(&self) -> ExprStats {
        self.arena.stats
    }
    fn work(&mut self, n: usize) -> Result<(), ExprError> {
        self.arena.stats.work = self
            .arena
            .stats
            .work
            .checked_add(n)
            .ok_or(ExprError::Resource)?;
        if self.arena.stats.work > self.limits.work {
            return Err(ExprError::Resource);
        }
        Ok(())
    }
    fn charge(&mut self, n: usize) -> Result<(), ExprError> {
        let bytes = self
            .arena
            .stats
            .charged_bytes
            .checked_add(n)
            .ok_or(ExprError::Resource)?;
        if bytes > self.limits.bytes {
            return Err(ExprError::Resource);
        }
        self.arena.stats.charged_bytes = bytes;
        Ok(())
    }
    fn scratch(&self, entries: usize) -> Result<(), ExprError> {
        // Covers bounded traversal/value stacks before their next push/extend.
        let bytes = entries
            .checked_mul(128)
            .and_then(|n| n.checked_add(self.arena.stats.charged_bytes))
            .ok_or(ExprError::Resource)?;
        if bytes > self.limits.bytes {
            return Err(ExprError::Resource);
        }
        Ok(())
    }
    fn role(&self, role: Role) -> Result<(), ExprError> {
        if role
            .name()
            .is_some_and(|n| self.arena.source.interner().resolve_role(n).is_none())
        {
            Err(ExprError::Vocabulary)
        } else {
            Ok(())
        }
    }

    /// Children must already belong to this builder, so cycles are impossible.
    pub fn intern(&mut self, mut node: ExprNode) -> Result<SignedExpr, ExprError> {
        self.work(1 + node.children().len())?;
        for c in node.children() {
            self.node(c.id)?;
        }
        match &node {
            ExprNode::Named(n) if self.arena.source.interner().resolve_concept(*n).is_none() => {
                return Err(ExprError::Vocabulary);
            }
            ExprNode::Nominal(n)
                if self
                    .arena
                    .source
                    .interner()
                    .resolve_individual(*n)
                    .is_none() =>
            {
                return Err(ExprError::Vocabulary);
            }
            ExprNode::HasSelf(r)
            | ExprNode::Exists(r, _)
            | ExprNode::Forall(r, _)
            | ExprNode::AtLeast(_, r, _)
            | ExprNode::AtMost(_, r, _) => self.role(*r)?,
            _ => (),
        }
        if let ExprNode::And(cs) | ExprNode::Or(cs) = &mut node {
            self.scratch(cs.len())?;
            self.work(
                cs.len()
                    .saturating_mul(cs.len().max(1).ilog2() as usize + 1),
            )?;
            let mut sorted = cs.to_vec();
            sorted.sort_unstable();
            sorted.dedup();
            *cs = sorted.into_boxed_slice();
        }
        let mut hasher = FxHasher::default();
        node.hash(&mut hasher);
        let hash = hasher.finish();
        #[cfg(test)]
        let hash = if self.collide { 0 } else { hash };
        if let Some(indices) = self.buckets.get(&hash) {
            for &index in indices {
                let existing = &self.arena.nodes[index as usize];
                let comparisons = 1 + existing.children().len().min(node.children().len());
                self.arena.stats.work = self
                    .arena
                    .stats
                    .work
                    .checked_add(comparisons)
                    .ok_or(ExprError::Resource)?;
                if self.arena.stats.work > self.limits.work {
                    return Err(ExprError::Resource);
                }
                self.arena.stats.equality_comparisons += 1;
                if existing == &node {
                    self.arena.stats.intern_hits += 1;
                    return Ok(SignedExpr {
                        id: ExprId {
                            owner: self.arena.owner,
                            index,
                        },
                        polarity: Polarity::Pos,
                    });
                }
            }
        }
        let edges = self
            .arena
            .stats
            .edges
            .checked_add(node.children().len())
            .ok_or(ExprError::Resource)?;
        if self.arena.nodes.len() >= self.limits.nodes || edges > self.limits.edges {
            return Err(ExprError::Resource);
        }
        let index = u32::try_from(self.arena.nodes.len()).map_err(|_| ExprError::Resource)?;
        self.charge(
            256_usize
                .checked_add(
                    node.children()
                        .len()
                        .checked_mul(64)
                        .ok_or(ExprError::Resource)?,
                )
                .ok_or(ExprError::Resource)?,
        )?;
        self.arena.nodes.push(node);
        self.buckets.entry(hash).or_default().push(index);
        self.arena.stats.nodes += 1;
        self.arena.stats.edges = edges;
        Ok(SignedExpr {
            id: ExprId {
                owner: self.arena.owner,
                index,
            },
            polarity: Polarity::Pos,
        })
    }

    pub fn import(&mut self, c: &Concept) -> Result<SignedExpr, ExprError> {
        self.import_with_cancel(c, None, &mut || false)
    }
    pub fn import_with_cancel(
        &mut self,
        c: &Concept,
        origin: Option<AxiomId>,
        cancelled: &mut impl FnMut() -> bool,
    ) -> Result<SignedExpr, ExprError> {
        self.import_replacing_with_cancel(c, origin, &|_| None, cancelled)
    }

    /// Import an original-source tree while reusing already constructed DAG
    /// roots for selected names. Replacements must belong to THIS builder and
    /// the referenced name must belong to the exact source vocabulary. No
    /// expanded replacement tree is reconstructed or recursively hashed.
    pub fn import_replacing_with_cancel(
        &mut self,
        c: &Concept,
        origin: Option<AxiomId>,
        replacement: &impl Fn(ConceptName) -> Option<SignedExpr>,
        cancelled: &mut impl FnMut() -> bool,
    ) -> Result<SignedExpr, ExprError> {
        enum Task<'c> {
            Enter(&'c Concept, usize),
            Exit(&'c Concept, usize),
        }
        self.scratch(1)?;
        let mut tasks = vec![Task::Enter(c, 0)];
        let mut values: Vec<SignedExpr> = vec![];
        while let Some(task) = tasks.pop() {
            if cancelled() {
                return Err(ExprError::Cancelled);
            }
            self.work(1)?;
            match task {
                Task::Enter(c, depth) => {
                    if depth > self.limits.depth {
                        return Err(ExprError::Resource);
                    }
                    if let Concept::Named(name) = c
                        && let Some(expression) = replacement(*name)
                    {
                        if self
                            .arena
                            .source
                            .interner()
                            .resolve_concept(*name)
                            .is_none()
                        {
                            return Err(ExprError::Vocabulary);
                        }
                        self.node(expression.id)?;
                        values.push(expression);
                        continue;
                    }
                    let children: &[Concept] = match c {
                        Concept::And(cs) | Concept::Or(cs) => cs,
                        Concept::Not(c)
                        | Concept::Exists(_, c)
                        | Concept::Forall(_, c)
                        | Concept::AtLeast(_, _, c)
                        | Concept::AtMost(_, _, c) => std::slice::from_ref(c.as_ref()),
                        Concept::DataSomeValuesFrom(..)
                        | Concept::DataAllValuesFrom(..)
                        | Concept::DataHasValue(..)
                        | Concept::DataMinCardinality(..)
                        | Concept::DataMaxCardinality(..) => return Err(ExprError::Unsupported),
                        _ => &[],
                    };
                    self.scratch(
                        tasks
                            .len()
                            .checked_add(values.len())
                            .and_then(|n| n.checked_add(children.len() + 1))
                            .ok_or(ExprError::Resource)?,
                    )?;
                    tasks.push(Task::Exit(c, children.len()));
                    tasks.extend(children.iter().rev().map(|c| Task::Enter(c, depth + 1)));
                }
                Task::Exit(c, count) => {
                    let start = values.len().checked_sub(count).ok_or(ExprError::Resource)?;
                    let children = values.split_off(start);
                    let signed = if matches!(c, Concept::Not(_)) {
                        children[0].complement()
                    } else {
                        self.intern(match c {
                            Concept::Top => ExprNode::Top,
                            Concept::Bottom => ExprNode::Bottom,
                            Concept::Named(n) => ExprNode::Named(*n),
                            Concept::Nominal(n) => ExprNode::Nominal(*n),
                            Concept::HasSelf(r) => ExprNode::HasSelf(*r),
                            Concept::And(_) => ExprNode::And(children.into_boxed_slice()),
                            Concept::Or(_) => ExprNode::Or(children.into_boxed_slice()),
                            Concept::Exists(r, _) => ExprNode::Exists(*r, children[0]),
                            Concept::Forall(r, _) => ExprNode::Forall(*r, children[0]),
                            Concept::AtLeast(n, r, _) => {
                                ExprNode::AtLeast(u64::from(*n), *r, children[0])
                            }
                            Concept::AtMost(n, r, _) => {
                                ExprNode::AtMost(u64::from(*n), *r, children[0])
                            }
                            _ => return Err(ExprError::Unsupported),
                        })?
                    };
                    values.push(signed);
                }
            }
        }
        let expression = values.pop().ok_or(ExprError::Resource)?;
        if let Some(source) = origin {
            if source.as_u32() as usize >= self.arena.source.len() {
                return Err(ExprError::Vocabulary);
            }
            if self.arena.origins.len() >= self.limits.origins {
                return Err(ExprError::Resource);
            }
            self.charge(64)?;
            self.arena.origins.push(ExprOrigin { source, expression });
            self.arena.stats.origins += 1;
        }
        Ok(expression)
    }

    /// Memoized signed NNF with u64 bounds, without materializing legacy trees.
    pub fn normalize(
        &mut self,
        expression: SignedExpr,
        cancelled: &mut impl FnMut() -> bool,
    ) -> Result<SignedExpr, ExprError> {
        self.node(expression.id)?;
        self.scratch(1)?;
        let mut tasks = vec![(expression, false)];
        while let Some((expression, ready)) = tasks.pop() {
            if cancelled() {
                return Err(ExprError::Cancelled);
            }
            self.work(1)?;
            if self.normalized.contains_key(&expression) {
                self.arena.stats.normalization_hits += 1;
                continue;
            }
            let node = self.node(expression.id)?;
            let neg = expression.polarity.is_neg();
            self.scratch(
                tasks
                    .len()
                    .checked_add(node.children().len() + 1)
                    .ok_or(ExprError::Resource)?,
            )?;
            let children: Vec<_> = if neg && matches!(node, ExprNode::AtLeast(0, ..)) {
                vec![]
            } else {
                node.children()
                    .iter()
                    .map(|c| {
                        if neg
                            && matches!(
                                node,
                                ExprNode::And(_)
                                    | ExprNode::Or(_)
                                    | ExprNode::Exists(..)
                                    | ExprNode::Forall(..)
                            )
                        {
                            c.complement()
                        } else {
                            *c
                        }
                    })
                    .collect()
            };
            if !ready {
                tasks.push((expression, true));
                tasks.extend(children.into_iter().rev().map(|c| (c, false)));
                continue;
            }
            let cs: Vec<_> = children.iter().map(|c| self.normalized[c]).collect();
            let result = match node {
                ExprNode::Top => self.intern(if neg { ExprNode::Bottom } else { ExprNode::Top })?,
                ExprNode::Bottom => {
                    self.intern(if neg { ExprNode::Top } else { ExprNode::Bottom })?
                }
                ExprNode::Named(_) | ExprNode::Nominal(_) | ExprNode::HasSelf(_) => expression,
                ExprNode::And(_) => self.intern(if neg {
                    ExprNode::Or(cs.into_boxed_slice())
                } else {
                    ExprNode::And(cs.into_boxed_slice())
                })?,
                ExprNode::Or(_) => self.intern(if neg {
                    ExprNode::And(cs.into_boxed_slice())
                } else {
                    ExprNode::Or(cs.into_boxed_slice())
                })?,
                ExprNode::Exists(r, _) => self.intern(if neg {
                    ExprNode::Forall(*r, cs[0])
                } else {
                    ExprNode::Exists(*r, cs[0])
                })?,
                ExprNode::Forall(r, _) => self.intern(if neg {
                    ExprNode::Exists(*r, cs[0])
                } else {
                    ExprNode::Forall(*r, cs[0])
                })?,
                ExprNode::AtLeast(0, ..) if neg => self.intern(ExprNode::Bottom)?,
                ExprNode::AtLeast(n, r, _) => self.intern(if neg {
                    ExprNode::AtMost(n - 1, *r, cs[0])
                } else {
                    ExprNode::AtLeast(*n, *r, cs[0])
                })?,
                ExprNode::AtMost(n, r, _) => self.intern(if neg {
                    ExprNode::AtLeast(n.checked_add(1).ok_or(ExprError::Resource)?, *r, cs[0])
                } else {
                    ExprNode::AtMost(*n, *r, cs[0])
                })?,
            };
            self.charge(128)?;
            self.normalized.insert(expression, result);
        }
        Ok(self.normalized[&expression])
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod replacement_ownership_tests {
    use super::*;
    #[test]
    fn substitution_cannot_import_an_id_from_an_identical_foreign_source() {
        let mut source = Ontology::new();
        let a = source.interner_mut().intern_concept("A");
        let copy = source.clone();
        let mut foreign = ExprBuilder::new(&copy, ExprLimits::default()).unwrap();
        let id = foreign.import(&Concept::Named(a)).unwrap();
        let mut builder = ExprBuilder::new(&source, ExprLimits::default()).unwrap();
        assert_eq!(
            builder.import_replacing_with_cancel(
                &Concept::Named(a),
                None,
                &|_| Some(id),
                &mut || false
            ),
            Err(ExprError::ForeignId)
        );
    }
}
