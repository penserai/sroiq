use super::*;
use sroiq_syntax::expr::{ExprBuilder, ExprLimits, ExprNode, OwnedExprArena};
use sroiq_syntax::{Axiom, Concept, FxMap, Polarity, Role};
use std::collections::VecDeque;

const ABSENT: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ImplicationStats {
    pub nodes: usize,
    pub edges: usize,
    pub work: usize,
    pub charged_bytes: usize,
}

/// All proof nodes have been checked against this exact immutable source.
/// Fields are private: only the independent verifier can publish this type.
#[derive(Debug)]
pub struct CheckedProgram {
    pub(super) arena: OwnedExprArena,
    pub(super) expressions: Vec<SignedExpr>,
    pub(super) proofs: Vec<Step>,
    pub(super) relation: Vec<u32>,
    pub(super) named: FxMap<ConceptName, usize>,
    pub(super) nominals: FxMap<IndividualName, usize>,
    stats: ImplicationStats,
}

/// A sealed theorem plus its bounded, original-source support projection.
#[derive(Debug)]
pub struct ImplicationCertificate {
    program: Arc<CheckedProgram>,
    root: u32,
    support: BTreeSet<AxiomId>,
    uses_ground_forall: bool,
}
impl ImplicationCertificate {
    pub fn source(&self) -> &Arc<Ontology> {
        self.program.source()
    }
    pub fn support(&self) -> &BTreeSet<AxiomId> {
        &self.support
    }
    /// Proof scheduling only: the theorem is independently checked either way.
    pub(crate) fn uses_ground_forall(&self) -> bool {
        self.uses_ground_forall
    }
    pub fn proves_subsumption(
        &self,
        source: &Arc<Ontology>,
        sub: ConceptName,
        sup: ConceptName,
    ) -> bool {
        Arc::ptr_eq(source, self.source())
            && self
                .program
                .named
                .get(&sub)
                .zip(self.program.named.get(&sup))
                .is_some_and(|(&a, &b)| {
                    let s = &self.program.proofs[self.root as usize];
                    s.left == a && s.right == b
                })
    }
    pub fn proves_instance(
        &self,
        source: &Arc<Ontology>,
        individual: IndividualName,
        class: ConceptName,
    ) -> bool {
        Arc::ptr_eq(source, self.source())
            && self
                .program
                .nominals
                .get(&individual)
                .zip(self.program.named.get(&class))
                .is_some_and(|(&a, &b)| {
                    let s = &self.program.proofs[self.root as usize];
                    s.left == a && s.right == b
                })
    }
}
impl CheckedProgram {
    pub fn source(&self) -> &Arc<Ontology> {
        self.arena.source()
    }
    pub fn stats(&self) -> ImplicationStats {
        self.stats
    }
    pub fn build(
        source: Arc<Ontology>,
        limits: ImplicationLimits,
        token: Option<&CancellationToken>,
    ) -> Result<Arc<Self>, ImplicationMiss> {
        let mut budget = Budget {
            limits,
            token,
            work: 0,
            bytes: 0,
        };
        budget.work(1)?;
        if !source.imports_are_resolved() {
            return Err(ImplicationMiss::Unsupported);
        }
        let mut builder = Builder::import(&source, &mut budget)?;
        builder.saturate(&mut budget)?;
        let program = Self {
            arena: builder.arena,
            expressions: builder.expressions,
            proofs: builder.proofs,
            relation: builder.relation,
            named: builder.named,
            nominals: builder.nominals,
            stats: ImplicationStats::default(),
        };
        // No builder fact is visible until every topologically ordered proof
        // is checked independently against the original AST.
        super::verify::verify(&program, &source, &mut budget)?;
        Ok(Arc::new(Self {
            stats: ImplicationStats {
                nodes: program.expressions.len(),
                edges: program.proofs.len(),
                work: budget.work,
                charged_bytes: budget.bytes,
            },
            ..program
        }))
    }
    pub fn named_instances(&self) -> Vec<(IndividualName, ConceptName)> {
        let mut pairs = Vec::new();
        for (&individual, &i) in &self.nominals {
            for (&class, &j) in &self.named {
                if self.at(i, j).is_some() {
                    pairs.push((individual, class));
                }
            }
        }
        pairs.sort_unstable();
        pairs
    }
    pub fn named_pairs(&self) -> Vec<(ConceptName, ConceptName)> {
        let mut pairs = Vec::new();
        for (&a, &i) in &self.named {
            for (&b, &j) in &self.named {
                if a != b && self.at(i, j).is_some() {
                    pairs.push((a, b));
                }
            }
        }
        pairs.sort_unstable();
        pairs
    }
    pub fn subsumption(
        self: &Arc<Self>,
        source: &Arc<Ontology>,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<Arc<ImplicationCertificate>>, ImplicationMiss> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ImplicationMiss::Cancelled);
        }
        if !Arc::ptr_eq(source, self.source()) {
            return Err(ImplicationMiss::ForeignSource);
        }
        let Some((&a, &b)) = self.named.get(&sub).zip(self.named.get(&sup)) else {
            return Ok(None);
        };
        self.certificate(a, b, token)
    }
    pub fn instance(
        self: &Arc<Self>,
        source: &Arc<Ontology>,
        individual: IndividualName,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<Arc<ImplicationCertificate>>, ImplicationMiss> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ImplicationMiss::Cancelled);
        }
        if !Arc::ptr_eq(source, self.source()) {
            return Err(ImplicationMiss::ForeignSource);
        }
        let Some((&a, &b)) = self.nominals.get(&individual).zip(self.named.get(&class)) else {
            return Ok(None);
        };
        self.certificate(a, b, token)
    }
    fn at(&self, a: usize, b: usize) -> Option<u32> {
        let p = self.relation[a * self.expressions.len() + b];
        (p != ABSENT).then_some(p)
    }
    fn certificate(
        self: &Arc<Self>,
        a: usize,
        b: usize,
        token: Option<&CancellationToken>,
    ) -> Result<Option<Arc<ImplicationCertificate>>, ImplicationMiss> {
        let Some(root) = self.at(a, b) else {
            return Ok(None);
        };
        let mut budget = Budget {
            limits: ImplicationLimits::default(),
            token,
            work: 0,
            bytes: 0,
        };
        budget.charge(
            self.proofs
                .len()
                .checked_mul(8)
                .ok_or(ImplicationMiss::Resource)?,
        )?;
        let mut visited = vec![false; self.proofs.len()];
        let mut pending = vec![root];
        let mut support = BTreeSet::new();
        let mut uses_ground_forall = false;
        while let Some(p) = pending.pop() {
            budget.work(1)?;
            if visited[p as usize] {
                continue;
            }
            visited[p as usize] = true;
            let step = &self.proofs[p as usize];
            uses_ground_forall |= matches!(step.rule, Rule::GroundForall { .. });
            budget.charge(
                step.rule
                    .premises()
                    .len()
                    .saturating_mul(8)
                    .saturating_add(128),
            )?;
            step.rule.sources(|id| {
                support.insert(id);
            });
            step.rule.visit_premises(|id| pending.push(id));
        }
        Ok(Some(Arc::new(ImplicationCertificate {
            program: Arc::clone(self),
            root,
            support,
            uses_ground_forall,
        })))
    }
}

struct Importer<'a> {
    arena: ExprBuilder<'a>,
    expressions: Vec<SignedExpr>,
    ids: FxMap<SignedExpr, usize>,
    seeds: Vec<(usize, usize, Rule)>,
}
impl Importer<'_> {
    fn register(
        &mut self,
        expression: SignedExpr,
        budget: &mut Budget<'_>,
    ) -> Result<usize, ImplicationMiss> {
        if let Some(&i) = self.ids.get(&expression) {
            return Ok(i);
        }
        budget.work(1)?;
        if self.expressions.len() >= budget.limits.nodes {
            return Err(ImplicationMiss::Resource);
        }
        budget.charge(256)?;
        let i = self.expressions.len();
        self.ids.insert(expression, i);
        self.expressions.push(expression);
        // This is a DAG from a bounded AST import, not an unbounded recursive
        // source traversal. Register children even when the parent is signed.
        let children = self.arena.node(expression.id)?.children().to_vec();
        for c in children {
            self.register(c, budget)?;
        }
        Ok(i)
    }
    fn node(&mut self, node: ExprNode, budget: &mut Budget<'_>) -> Result<usize, ImplicationMiss> {
        let expression = self.arena.intern(node)?;
        self.register(expression, budget)
    }
    fn concept(
        &mut self,
        concept: &Concept,
        budget: &mut Budget<'_>,
    ) -> Result<Option<usize>, ImplicationMiss> {
        match self.arena.import_with_cancel(concept, None, &mut || {
            budget.token.is_some_and(CancellationToken::is_cancelled)
        }) {
            Ok(expression) => self.register(expression, budget).map(Some),
            Err(sroiq_syntax::expr::ExprError::Unsupported) => Ok(None),
            Err(e) => Err(e.into()),
        }
    }
    fn seed(
        &mut self,
        a: usize,
        b: usize,
        rule: Rule,
        budget: &mut Budget<'_>,
    ) -> Result<(), ImplicationMiss> {
        budget.work(1)?;
        if self.seeds.len() >= budget.limits.edges {
            return Err(ImplicationMiss::Resource);
        }
        budget.charge(192)?;
        self.seeds.push((a, b, rule));
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct GroundAssertion {
    role: Role,
    target: usize,
    axiom: AxiomId,
    reversed: bool,
}

struct Builder {
    arena: OwnedExprArena,
    expressions: Vec<SignedExpr>,
    proofs: Vec<Step>,
    relation: Vec<u32>,
    indices: FxMap<SignedExpr, usize>,
    predecessors: Vec<Vec<usize>>,
    successors: Vec<Vec<usize>>,
    queue: VecDeque<u32>,
    named: FxMap<ConceptName, usize>,
    nominals: FxMap<IndividualName, usize>,
    and_users: Vec<Vec<usize>>,
    or_users: Vec<Vec<usize>>,
    exists: Vec<Vec<(usize, Role)>>,
    forall: Vec<Vec<(usize, Role)>>,
    maxima: FxMap<Role, Vec<usize>>,
    functional: FxMap<Role, AxiomId>,
    ground_assertions: Vec<Vec<GroundAssertion>>,
}
impl Builder {
    fn import(source: &Arc<Ontology>, budget: &mut Budget<'_>) -> Result<Self, ImplicationMiss> {
        // Expression allocation and traversal have their own bounded charges.
        let limits = ExprLimits {
            nodes: budget.limits.nodes.saturating_mul(2),
            edges: 20_000,
            origins: 0,
            work: budget.limits.work.min(2_000_000),
            bytes: budget.limits.bytes.min(8 * 1024 * 1024),
            depth: 128,
        };
        let mut i = Importer {
            arena: ExprBuilder::new(source, limits)?,
            expressions: Vec::new(),
            ids: FxMap::default(),
            seeds: Vec::new(),
        };
        let top = i.node(ExprNode::Top, budget)?;
        let bottom = i.node(ExprNode::Bottom, budget)?;
        for raw in 0..source.interner().concept_count() {
            budget.work(1)?;
            let n = ConceptName::from_raw(raw as u32);
            i.node(ExprNode::Named(n), budget)?;
        }
        let mut functional = FxMap::default();
        let mut transitive = FxMap::default();
        let mut ground_assertions = Vec::new();
        for (id, ax) in source.axioms() {
            budget.work(1)?;
            match ax {
                Axiom::FunctionalObjectProperty(r) => {
                    if !functional.contains_key(r) {
                        budget.charge(128)?;
                        functional.insert(*r, id);
                    }
                }
                Axiom::TransitiveObjectProperty(r) => {
                    if !transitive.contains_key(r) {
                        budget.charge(128)?;
                        transitive.insert(*r, id);
                    }
                }
                _ => (),
            }
        }
        for (id, ax) in source.axioms() {
            budget.work(1)?;
            match ax {
                Axiom::SubClassOf(a, b) => {
                    let a = i.concept(a, budget)?;
                    let b = i.concept(b, budget)?;
                    if let (Some(a), Some(b)) = (a, b) {
                        i.seed(
                            a,
                            b,
                            Rule::Inclusion {
                                axiom: id,
                                left: 0,
                                right: 1,
                            },
                            budget,
                        )?;
                    }
                }
                Axiom::EquivalentClasses(cs) => {
                    budget.charge(cs.len().saturating_mul(16))?;
                    let mut ids = Vec::new();
                    for c in cs {
                        ids.push(i.concept(c, budget)?);
                    }
                    for (a, &x) in ids.iter().enumerate() {
                        for (b, &y) in ids.iter().enumerate() {
                            budget.work(1)?;
                            if a != b {
                                if let (Some(x), Some(y)) = (x, y) {
                                    i.seed(
                                        x,
                                        y,
                                        Rule::Inclusion {
                                            axiom: id,
                                            left: a,
                                            right: b,
                                        },
                                        budget,
                                    )?;
                                }
                            }
                        }
                    }
                }
                Axiom::ClassAssertion(c, n) => {
                    if let Some(c) = i.concept(c, budget)? {
                        let a = i.node(ExprNode::Nominal(*n), budget)?;
                        i.seed(a, c, Rule::ClassAssertion { axiom: id }, budget)?;
                    }
                }
                Axiom::ObjectPropertyAssertion(r, a, b) => {
                    let a = i.node(ExprNode::Nominal(*a), budget)?;
                    let b = i.node(ExprNode::Nominal(*b), budget)?;
                    // Charge temporary and indexed buffers, including growth.
                    budget.charge(256)?;
                    ground_assertions.extend([
                        (
                            a,
                            GroundAssertion {
                                role: *r,
                                target: b,
                                axiom: id,
                                reversed: false,
                            },
                        ),
                        (
                            b,
                            GroundAssertion {
                                role: r.invert(),
                                target: a,
                                axiom: id,
                                reversed: true,
                            },
                        ),
                    ]);
                    let target = i.node(ExprNode::Exists(*r, i.expressions[b]), budget)?;
                    i.seed(a, target, Rule::RoleAssertion { axiom: id }, budget)?;
                    if let Some(&transitive) = transitive.get(r) {
                        let from = i.node(ExprNode::Exists(*r, i.expressions[a]), budget)?;
                        i.seed(
                            from,
                            target,
                            Rule::TransitiveAssertion {
                                transitive,
                                assertion: id,
                            },
                            budget,
                        )?;
                    }
                }
                Axiom::SameIndividual(ns) => {
                    for (a, &x) in ns.iter().enumerate() {
                        let x = i.node(ExprNode::Nominal(x), budget)?;
                        for (b, &y) in ns.iter().enumerate() {
                            budget.work(1)?;
                            if a != b {
                                let y = i.node(ExprNode::Nominal(y), budget)?;
                                i.seed(
                                    x,
                                    y,
                                    Rule::Same {
                                        axiom: id,
                                        left: a,
                                        right: b,
                                    },
                                    budget,
                                )?;
                            }
                        }
                    }
                }
                Axiom::ObjectPropertyDomain(r, c) => {
                    if let Some(c) = i.concept(c, budget)? {
                        let e = i.node(ExprNode::Exists(*r, i.expressions[top]), budget)?;
                        i.seed(e, c, Rule::Domain { axiom: id }, budget)?;
                    }
                }
                _ => (), // Sound weakening: omitted constructs are still mandatory in the full reasoner.
            }
        }
        // Data restrictions stay outside the object-expression arena.  Only a
        // separately replayable source-AST bridge may add named endpoints.
        for bridge in super::datatype::propose(source, budget)? {
            let sub = i.node(ExprNode::Named(bridge.sub), budget)?;
            let sup = i.node(ExprNode::Named(bridge.sup), budget)?;
            i.seed(sub, sup, Rule::DatatypeBridge { bridge }, budget)?;
        }
        // Every existential can use filler monotonicity to reach its role's
        // existential-top predicate. Add only internal, source-owned nodes.
        let existing = i.expressions.clone();
        for e in existing {
            if e.polarity == Polarity::Pos {
                if let ExprNode::Exists(r, _) = *i.arena.node(e.id)? {
                    i.node(ExprNode::Exists(r, i.expressions[top]), budget)?;
                }
            }
        }
        let n = i.expressions.len();
        let cells = n.checked_mul(n).ok_or(ImplicationMiss::Resource)?;
        budget.charge(
            cells
                .checked_mul(4)
                .ok_or(ImplicationMiss::Resource)?
                .saturating_add(n.saturating_mul(256)),
        )?;
        budget.charge(i.arena.stats().charged_bytes)?;
        budget.charge(
            n.checked_mul(std::mem::size_of::<Vec<GroundAssertion>>())
                .ok_or(ImplicationMiss::Resource)?,
        )?;
        budget.work(cells)?;
        let mut b = Self {
            arena: i.arena.finish().into_owned(Arc::clone(source))?,
            expressions: i.expressions,
            proofs: Vec::new(),
            relation: vec![ABSENT; cells],
            indices: i.ids.clone(),
            predecessors: vec![Vec::new(); n],
            successors: vec![Vec::new(); n],
            queue: VecDeque::new(),
            named: FxMap::default(),
            nominals: FxMap::default(),
            and_users: vec![Vec::new(); n],
            or_users: vec![Vec::new(); n],
            exists: vec![Vec::new(); n],
            forall: vec![Vec::new(); n],
            maxima: FxMap::default(),
            functional,
            ground_assertions: vec![Vec::new(); n],
        };
        for (origin, assertion) in ground_assertions {
            budget.work(1)?;
            b.ground_assertions[origin].push(assertion);
        }
        for x in 0..n {
            budget.work(1)?;
            let e = b.expressions[x];
            if e.polarity == Polarity::Pos {
                match b.arena.node(e.id)? {
                    ExprNode::Named(c) => {
                        b.named.insert(*c, x);
                    }
                    ExprNode::Nominal(o) => {
                        b.nominals.insert(*o, x);
                    }
                    ExprNode::And(cs) | ExprNode::Or(cs) => {
                        let and = matches!(b.arena.node(e.id)?, ExprNode::And(_));
                        for c in cs {
                            let child = i.ids[c];
                            if and {
                                b.and_users[child].push(x);
                            } else {
                                b.or_users[child].push(x);
                            }
                        }
                    }
                    ExprNode::Exists(r, f) => b.exists[i.ids[f]].push((x, *r)),
                    ExprNode::Forall(r, f) => b.forall[i.ids[f]].push((x, *r)),
                    ExprNode::AtMost(1, r, f) if *f == b.expressions[top] => {
                        b.maxima.entry(*r).or_default().push(x)
                    }
                    _ => (),
                }
            }
            b.add(x, x, Rule::Reflexive, budget)?;
            b.add(x, top, Rule::Top, budget)?;
            b.add(bottom, x, Rule::Bottom, budget)?;
        }
        for x in 0..n {
            let e = b.expressions[x];
            if e.polarity != Polarity::Pos {
                continue;
            }
            match b.arena.node(e.id)?.clone() {
                ExprNode::And(cs) => {
                    for c in &cs {
                        b.add(x, i.ids[c], Rule::AndEliminate, budget)?;
                    }
                    if cs.is_empty() {
                        b.add(
                            top,
                            x,
                            Rule::AndIntroduce {
                                premises: Box::new([]),
                            },
                            budget,
                        )?;
                    }
                }
                ExprNode::Or(cs) => {
                    for c in &cs {
                        b.add(i.ids[c], x, Rule::OrIntroduce, budget)?;
                    }
                    if cs.is_empty() {
                        b.add(
                            x,
                            bottom,
                            Rule::OrEliminate {
                                premises: Box::new([]),
                            },
                            budget,
                        )?;
                    }
                }
                _ => (),
            }
        }
        for (a, c, rule) in i.seeds {
            b.add(a, c, rule, budget)?;
        }
        Ok(b)
    }
    fn at(&self, a: usize, b: usize) -> Option<u32> {
        let p = self.relation[a * self.expressions.len() + b];
        (p != ABSENT).then_some(p)
    }
    fn add(
        &mut self,
        a: usize,
        b: usize,
        rule: Rule,
        budget: &mut Budget<'_>,
    ) -> Result<(), ImplicationMiss> {
        budget.work(1)?;
        if self.at(a, b).is_some() {
            return Ok(());
        }
        if self.proofs.len() >= budget.limits.edges || self.proofs.len() >= ABSENT as usize {
            return Err(ImplicationMiss::Resource);
        }
        budget.charge(192 + rule.premises().len().saturating_mul(8))?;
        let id = self.proofs.len() as u32;
        self.proofs.push(Step {
            left: a,
            right: b,
            rule,
        });
        self.relation[a * self.expressions.len() + b] = id;
        self.predecessors[b].push(a);
        self.successors[a].push(b);
        self.queue.push_back(id);
        Ok(())
    }
    fn children(&self, expression: usize) -> Vec<usize> {
        self.arena
            .node(self.expressions[expression].id)
            .unwrap()
            .children()
            .iter()
            .map(|c| self.indices[c])
            .collect()
    }

    fn local(
        &mut self,
        c: usize,
        existential: usize,
        role: Role,
        filler: usize,
        budget: &mut Budget<'_>,
    ) -> Result<(), ImplicationMiss> {
        let Some(existence) = self.at(c, existential) else {
            return Ok(());
        };
        let Some(maxima) = self.maxima.get(&role).cloned() else {
            return Ok(());
        };
        for maximum in maxima {
            budget.work(1)?;
            let Some(bound) = self.at(c, maximum) else {
                continue;
            };
            for g in self.successors[filler].clone() {
                for (universal, r) in self.forall[g].clone() {
                    budget.work(1)?;
                    if r == role {
                        let p = self.at(filler, g).unwrap();
                        self.add(
                            c,
                            universal,
                            Rule::LocalMaximum {
                                bound,
                                existence,
                                filler: p,
                            },
                            budget,
                        )?;
                    }
                }
            }
        }
        Ok(())
    }
    fn saturate(&mut self, budget: &mut Budget<'_>) -> Result<(), ImplicationMiss> {
        while let Some(id) = self.queue.pop_front() {
            budget.work(1)?;
            let (a, b) = {
                let s = &self.proofs[id as usize];
                (s.left, s.right)
            };
            for x in self.predecessors[a].clone() {
                let first = self.at(x, a).unwrap();
                self.add(x, b, Rule::Compose { first, second: id }, budget)?;
            }
            for y in self.successors[b].clone() {
                let second = self.at(b, y).unwrap();
                self.add(a, y, Rule::Compose { first: id, second }, budget)?;
            }
            for conjunction in self.and_users[b].clone() {
                if self.at(a, conjunction).is_some() {
                    continue;
                }
                let children = self.children(conjunction);
                budget.work(children.len())?;
                budget.charge(children.len().saturating_mul(8))?;
                if let Some(ps) = children
                    .iter()
                    .map(|&c| self.at(a, c))
                    .collect::<Option<Vec<_>>>()
                {
                    self.add(
                        a,
                        conjunction,
                        Rule::AndIntroduce {
                            premises: ps.into_boxed_slice(),
                        },
                        budget,
                    )?;
                }
            }
            for disjunction in self.or_users[a].clone() {
                if self.at(disjunction, b).is_some() {
                    continue;
                }
                let children = self.children(disjunction);
                budget.work(children.len())?;
                budget.charge(children.len().saturating_mul(8))?;
                if let Some(ps) = children
                    .iter()
                    .map(|&c| self.at(c, b))
                    .collect::<Option<Vec<_>>>()
                {
                    self.add(
                        disjunction,
                        b,
                        Rule::OrEliminate {
                            premises: ps.into_boxed_slice(),
                        },
                        budget,
                    )?;
                }
            }
            for (x, r) in self.exists[a].clone() {
                for (y, s) in self.exists[b].clone() {
                    budget.work(1)?;
                    if r == s {
                        self.add(x, y, Rule::ExistsMonotone { premise: id }, budget)?;
                    }
                }
                for (y, s) in self.forall[b].clone() {
                    budget.work(1)?;
                    if r == s {
                        if let Some(&axiom) = self.functional.get(&r) {
                            self.add(x, y, Rule::Functional { axiom, premise: id }, budget)?;
                        }
                        for c in self.predecessors[x].clone() {
                            self.local(c, x, r, a, budget)?;
                        }
                    }
                }
            }
            for (x, r) in self.forall[a].clone() {
                for (y, s) in self.forall[b].clone() {
                    budget.work(1)?;
                    if r == s {
                        self.add(x, y, Rule::ForallMonotone { premise: id }, budget)?;
                    }
                }
            }
            if self.expressions[b].polarity == Polarity::Pos {
                match *self.arena.node(self.expressions[b].id)? {
                    ExprNode::Forall(r, f) => {
                        let filler = self.indices[&f];
                        // Only source assertions are indexed here. Nominal
                        // equality can reach this premise through composition;
                        // no unique-name or existential-witness assumption.
                        for index in 0..self.ground_assertions[a].len() {
                            budget.work(1)?;
                            let assertion = self.ground_assertions[a][index];
                            if r == assertion.role {
                                self.add(
                                    assertion.target,
                                    filler,
                                    Rule::GroundForall {
                                        premise: id,
                                        assertion: assertion.axiom,
                                        reversed: assertion.reversed,
                                    },
                                    budget,
                                )?;
                            }
                        }
                    }
                    ExprNode::Exists(r, f) => {
                        let filler = self.indices[&f];
                        self.local(a, b, r, filler, budget)?;
                    }
                    ExprNode::AtMost(1, r, _)
                        if self.maxima.get(&r).is_some_and(|ms| ms.contains(&b)) =>
                    {
                        for x in self.successors[a].clone() {
                            if self.expressions[x].polarity != Polarity::Pos {
                                continue;
                            }
                            if let ExprNode::Exists(s, f) =
                                *self.arena.node(self.expressions[x].id)?
                            {
                                if r == s {
                                    let filler = self.indices[&f];
                                    self.local(a, x, r, filler, budget)?;
                                }
                            }
                        }
                    }
                    _ => (),
                }
            }
        }
        Ok(())
    }
}

// The verifier can read the immutable proposal but cannot call the scheduler.
pub(super) fn parts(program: &CheckedProgram) -> (&OwnedExprArena, &[SignedExpr], &[Step], &[u32]) {
    (
        &program.arena,
        &program.expressions,
        &program.proofs,
        &program.relation,
    )
}

pub(super) fn verify_names(
    p: &CheckedProgram,
    budget: &mut Budget<'_>,
) -> Result<(), ImplicationMiss> {
    for (&n, &i) in &p.named {
        budget.work(1)?;
        let e = p.expressions.get(i).ok_or(ImplicationMiss::InvalidProof)?;
        if e.polarity != Polarity::Pos
            || !matches!(p.arena.node(e.id)?, ExprNode::Named(c) if *c == n)
        {
            return Err(ImplicationMiss::InvalidProof);
        }
    }
    for (&n, &i) in &p.nominals {
        budget.work(1)?;
        let e = p.expressions.get(i).ok_or(ImplicationMiss::InvalidProof)?;
        if e.polarity != Polarity::Pos
            || !matches!(p.arena.node(e.id)?, ExprNode::Nominal(c) if *c == n)
        {
            return Err(ImplicationMiss::InvalidProof);
        }
    }
    Ok(())
}

impl PartialEq for ImplicationCertificate {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.program, &other.program)
            && self.root == other.root
            && self.support == other.support
    }
}
impl Eq for ImplicationCertificate {}
