use super::certificate::{integer_in_datatype, integer_range, integer_value};
use super::program::ProgramData;
use super::validate::{ModelRejection, check_source};
use super::{Budget, CandidateMiss, CandidateStats, UncheckedModel, cnf::Cnf};
use sroiq_syntax::expr::{
    ExprArena, ExprBuilder, ExprError, ExprId, ExprLimits, ExprNode, SignedExpr,
};
use sroiq_syntax::{
    Axiom, Concept, ConceptName, FxMap, Ontology, Role, RoleName, SubRoleExpression,
};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

fn arena_miss(error: ExprError) -> CandidateMiss {
    match error {
        ExprError::Unsupported => CandidateMiss::Unsupported,
        ExprError::Cancelled => CandidateMiss::Cancelled,
        ExprError::Resource => CandidateMiss::Budget,
        ExprError::ForeignId | ExprError::Vocabulary => CandidateMiss::Rejected,
    }
}

const TOP: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const BOTTOM: &str = "http://www.w3.org/2002/07/owl#bottomObjectProperty";

struct Graph<'a> {
    bits: Vec<Vec<u64>>,
    words: usize,
    objects: usize,
    edges: usize,
    source: &'a Ontology,
}
impl<'a> Graph<'a> {
    fn new(source: &'a Ontology, objects: usize) -> Self {
        let words = objects.div_ceil(64).max(1);
        let role_count = source.interner().role_count();
        Self {
            bits: vec![vec![0u64; objects * words]; role_count],
            words,
            objects,
            edges: 0,
            source,
        }
    }
    fn resize(&mut self, new_objects: usize) {
        if new_objects == self.objects {
            return;
        }
        let new_words = new_objects.div_ceil(64).max(1);
        let old_objects = self.objects;
        let old_words = self.words;
        for row in &mut self.bits {
            let mut next = vec![0u64; new_objects * new_words];
            for x in 0..old_objects.min(new_objects) {
                next[x * new_words..x * new_words + old_words.min(new_words)]
                    .copy_from_slice(&row[x * old_words..x * old_words + old_words.min(new_words)]);
            }
            *row = next;
        }
        self.objects = new_objects;
        self.words = new_words;
    }
    #[inline]
    fn contains_pair(&self, r: usize, x: usize, y: usize) -> bool {
        if x >= self.objects || y >= self.objects {
            return false;
        }
        (self.bits[r][x * self.words + (y >> 6)] & (1u64 << (y & 63))) != 0
    }
    fn row_is_empty(&self, r: usize) -> bool {
        self.bits[r].iter().all(|&w| w == 0)
    }
    fn iter_row(&self, r: usize) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        let row = &self.bits[r];
        let words = self.words;
        for x in 0..self.objects {
            let base = x * words;
            for w in 0..words {
                let mut mask = row[base + w];
                while mask != 0 {
                    let tz = mask.trailing_zeros() as usize;
                    out.push((x, (w << 6) + tz));
                    mask &= mask - 1;
                }
            }
        }
        out
    }
    fn builtin(&self, r: Role) -> Option<bool> {
        match r {
            Role::Top => Some(true),
            Role::Atomic(n) | Role::Inverse(n) => match self.source.interner().resolve_role(n) {
                Some(TOP) => Some(true),
                Some(BOTTOM) => Some(false),
                _ => None,
            },
        }
    }
    fn pairs(&self, r: Role) -> Vec<(usize, usize)> {
        if let Some(top) = self.builtin(r) {
            return if top {
                (0..self.objects)
                    .flat_map(|x| (0..self.objects).map(move |y| (x, y)))
                    .collect()
            } else {
                vec![]
            };
        }
        match r {
            Role::Atomic(n) => self.iter_row(n.as_u32() as usize),
            Role::Inverse(n) => {
                let mut out = self.iter_row(n.as_u32() as usize);
                for p in &mut out {
                    *p = (p.1, p.0);
                }
                out
            }
            Role::Top => unreachable!(),
        }
    }
    fn add(
        &mut self,
        r: Role,
        x: usize,
        y: usize,
        budget: &Budget<'_>,
    ) -> Result<bool, CandidateMiss> {
        budget.tick()?;
        if let Some(top) = self.builtin(r) {
            return if top {
                Ok(false)
            } else {
                Err(CandidateMiss::BoundedUnsat)
            };
        }
        let (name, (px, py)) = match r {
            Role::Atomic(n) => (n, (x, y)),
            Role::Inverse(n) => (n, (y, x)),
            Role::Top => unreachable!(),
        };
        let r_idx = name.as_u32() as usize;
        let idx = px * self.words + (py >> 6);
        let bit = 1u64 << (py & 63);
        if (self.bits[r_idx][idx] & bit) != 0 {
            return Ok(false);
        }
        if self.edges >= budget.limits.edges {
            return Err(CandidateMiss::Budget);
        }
        budget.allocate(128)?;
        self.bits[r_idx][idx] |= bit;
        self.edges += 1;
        Ok(true)
    }
    fn close(
        &mut self,
        rules: &[(Vec<Role>, Role)],
        reflexive: &[Role],
        budget: &Budget<'_>,
    ) -> Result<(), CandidateMiss> {
        loop {
            let mut changed = false;
            for &r in reflexive {
                for x in 0..self.objects {
                    changed |= self.add(r, x, x, budget)?;
                }
            }
            for (sub, sup) in rules {
                if sub.len() == 1 {
                    for (x, y) in self.pairs(sub[0]) {
                        changed |= self.add(*sup, x, y, budget)?;
                    }
                } else if sub.len() == 2 {
                    let paths0 = self.pairs(sub[0]);
                    let mut by = vec![vec![]; self.objects];
                    for (y, z) in self.pairs(sub[1]) {
                        by[y].push(z);
                    }
                    let mut joined = Vec::new();
                    for (x, y) in paths0 {
                        for &z in &by[y] {
                            budget.tick()?;
                            if let Some(top) = self.builtin(*sup) {
                                if !top {
                                    return Err(CandidateMiss::BoundedUnsat);
                                }
                                continue;
                            }
                            let (s_idx, px, pz) = match *sup {
                                Role::Atomic(n) => (n.as_u32() as usize, x, z),
                                Role::Inverse(n) => (n.as_u32() as usize, z, x),
                                Role::Top => unreachable!(),
                            };
                            if !self.contains_pair(s_idx, px, pz) {
                                joined.push((x, z));
                            }
                        }
                    }
                    for (x, z) in joined {
                        changed |= self.add(*sup, x, z, budget)?;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        Ok(())
    }
}

fn root(parent: &[usize], mut x: usize) -> usize {
    while parent[x] != x {
        x = parent[x];
    }
    x
}
fn merge(parent: &mut [usize], a: usize, b: usize) -> bool {
    let (a, b) = (root(parent, a), root(parent, b));
    if a == b {
        false
    } else {
        parent[a.max(b)] = a.min(b);
        true
    }
}
fn classes(ax: &Axiom) -> Vec<&Concept> {
    match ax {
        Axiom::SubClassOf(a, b) => vec![a, b],
        Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => cs.iter().collect(),
        Axiom::ClassAssertion(c, _)
        | Axiom::ObjectPropertyDomain(_, c)
        | Axiom::ObjectPropertyRange(_, c)
        | Axiom::DataPropertyDomain(_, c) => vec![c],
        _ => vec![],
    }
}
fn children(c: &Concept) -> Vec<&Concept> {
    match c {
        Concept::Not(c)
        | Concept::Exists(_, c)
        | Concept::Forall(_, c)
        | Concept::AtLeast(_, _, c)
        | Concept::AtMost(_, _, c) => vec![c],
        Concept::And(cs) | Concept::Or(cs) => cs.iter().collect(),
        _ => vec![],
    }
}
fn nominals(
    c: &Concept,
    map: &[usize],
    out: &mut BTreeSet<usize>,
    budget: &Budget<'_>,
) -> Result<(), CandidateMiss> {
    budget.tick()?;
    if let Concept::Nominal(i) = c {
        out.insert(map[i.as_u32() as usize]);
    }
    for child in children(c) {
        nominals(child, map, out, budget)?;
    }
    Ok(())
}
fn targets(
    c: &Concept,
    map: &[usize],
    out: &mut BTreeMap<Role, BTreeSet<usize>>,
    budget: &Budget<'_>,
) -> Result<(), CandidateMiss> {
    budget.tick()?;
    match c {
        Concept::Exists(r, c)
        | Concept::Forall(r, c)
        | Concept::AtLeast(_, r, c)
        | Concept::AtMost(_, r, c) => nominals(c, map, out.entry(*r).or_default(), budget)?,
        Concept::HasSelf(r) => {
            out.entry(*r).or_default().extend(map.iter().copied());
        }
        _ => (),
    }
    for child in children(c) {
        targets(child, map, out, budget)?;
    }
    Ok(())
}

struct Encoder<'a, 'b, 'g> {
    source: &'a Ontology,
    graph: Graph<'a>,
    map: Vec<usize>,
    cnf: Cnf<'b>,
    budget: &'b Budget<'b>,
    edges: FxMap<(RoleName, usize, usize), i32>,
    atomic: FxMap<(ConceptName, usize), i32>,
    cache: FxMap<(ExprId, usize), i32>,
    arena: &'g ExprArena<'a>,
    roots: &'g FxMap<usize, SignedExpr>,
    expression_hits: usize,
    successors: BTreeMap<Role, Vec<Vec<usize>>>,
}
impl<'a> Encoder<'a, '_, '_> {
    fn edge(&self, r: Role, x: usize, y: usize) -> i32 {
        if let Some(value) = self.graph.builtin(r) {
            return if value { 1 } else { -1 };
        }
        let (r, x, y) = match r {
            Role::Atomic(n) => (n, x, y),
            Role::Inverse(n) => (n, y, x),
            Role::Top => unreachable!(),
        };
        self.edges.get(&(r, x, y)).copied().unwrap_or(-1)
    }
    fn successors(&mut self, r: Role, x: usize) -> Vec<usize> {
        self.successors.entry(r).or_insert_with(|| {
            let mut by = vec![vec![]; self.graph.objects];
            for (x, y) in self.graph.pairs(r) {
                by[x].push(y);
            }
            by
        })[x]
            .clone()
    }
    fn expression(&mut self, c: &'a Concept, x: usize) -> Result<i32, CandidateMiss> {
        // This address is only a temporary index into this borrowed source's
        // root table, never a cross-snapshot cache key or semantic identity.
        let id = self
            .roots
            .get(&(c as *const Concept as usize))
            .copied()
            .ok_or(CandidateMiss::Unsupported)?;
        self.expression_id(id, x)
    }
    fn expression_id(&mut self, c: SignedExpr, x: usize) -> Result<i32, CandidateMiss> {
        self.budget.tick()?;
        let signed = |v: i32| if c.polarity.is_pos() { v } else { -v };
        if let Some(v) = self.cache.get(&(c.id, x)) {
            self.expression_hits += 1;
            return Ok(signed(*v));
        }
        if self.cache.len() >= self.budget.limits.expression_cells {
            return Err(CandidateMiss::Budget);
        }
        let arena = self.arena;
        let node = arena.node(c.id).map_err(arena_miss)?;
        let value = match node {
            ExprNode::Top => 1,
            ExprNode::Bottom => -1,
            ExprNode::Named(n) => match self.source.interner().resolve_concept(*n) {
                Some("http://www.w3.org/2002/07/owl#Thing") => 1,
                Some("http://www.w3.org/2002/07/owl#Nothing") => -1,
                _ => {
                    if let Some(v) = self.atomic.get(&(*n, x)) {
                        *v
                    } else {
                        let v = self.cnf.fresh()?;
                        self.atomic.insert((*n, x), v);
                        v
                    }
                }
            },
            ExprNode::Nominal(i) => {
                if self.map[i.as_u32() as usize] == x {
                    1
                } else {
                    -1
                }
            }
            ExprNode::And(cs) | ExprNode::Or(cs) => {
                let values = cs
                    .iter()
                    .map(|c| self.expression_id(*c, x))
                    .collect::<Result<Vec<_>, _>>()?;
                if matches!(node, ExprNode::And(_)) {
                    self.cnf.both(values)?
                } else {
                    self.cnf.either(values)?
                }
            }
            ExprNode::HasSelf(r) => self.edge(*r, x, x),
            ExprNode::Exists(r, f)
            | ExprNode::Forall(r, f)
            | ExprNode::AtLeast(_, r, f)
            | ExprNode::AtMost(_, r, f) => {
                let mut values = vec![];
                for y in self.successors(*r, x) {
                    let filler = self.expression_id(*f, y)?;
                    let edge = self.edge(*r, x, y);
                    values.push(if matches!(node, ExprNode::Forall(..)) {
                        self.cnf.either(vec![-edge, filler])?
                    } else {
                        self.cnf.both(vec![edge, filler])?
                    });
                }
                match node {
                    ExprNode::Exists(..) => self.cnf.either(values)?,
                    ExprNode::Forall(..) => self.cnf.both(values)?,
                    ExprNode::AtLeast(k, ..) => self.cnf.at_least(*k, values)?,
                    ExprNode::AtMost(k, ..) => -self
                        .cnf
                        .at_least(k.checked_add(1).ok_or(CandidateMiss::Budget)?, values)?,
                    _ => unreachable!(),
                }
            }
        };
        self.cache.insert((c.id, x), value);
        Ok(signed(value))
    }
    fn encode_rules(&mut self, rules: &[(Vec<Role>, Role)]) -> Result<(), CandidateMiss> {
        for (sub, sup) in rules {
            for (x, y) in self.graph.pairs(sub[0]) {
                self.budget.tick()?;
                let first = self.edge(sub[0], x, y);
                if sub.len() == 1 {
                    self.cnf.add(vec![-first, self.edge(*sup, x, y)])?;
                } else {
                    for z in self.successors(sub[1], y) {
                        self.cnf.add(vec![
                            -first,
                            -self.edge(sub[1], y, z),
                            self.edge(*sup, x, z),
                        ])?;
                    }
                }
            }
        }
        Ok(())
    }
    fn encode_axioms(&mut self, data: &[BTreeSet<(usize, i128)>]) -> Result<(), CandidateMiss> {
        for (_, ax) in self.source.axioms() {
            self.budget.tick()?;
            match ax {
                Axiom::SubClassOf(a, b) => {
                    for x in 0..self.graph.objects {
                        let a = self.expression(a, x)?;
                        let b = self.expression(b, x)?;
                        self.cnf.add(vec![-a, b])?;
                    }
                }
                Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                    for x in 0..self.graph.objects {
                        let values = cs
                            .iter()
                            .map(|c| self.expression(c, x))
                            .collect::<Result<Vec<_>, _>>()?;
                        for a in 0..values.len() {
                            for b in a + 1..values.len() {
                                if matches!(ax, Axiom::EquivalentClasses(_)) {
                                    self.cnf.add(vec![-values[a], values[b]])?;
                                    self.cnf.add(vec![-values[b], values[a]])?;
                                } else {
                                    self.cnf.add(vec![-values[a], -values[b]])?;
                                }
                            }
                        }
                    }
                }
                Axiom::ClassAssertion(c, i) => {
                    let v = self.expression(c, self.map[i.as_u32() as usize])?;
                    self.cnf.add(vec![v])?;
                }
                Axiom::ObjectPropertyDomain(r, c) | Axiom::ObjectPropertyRange(r, c) => {
                    for (x, y) in self.graph.pairs(*r) {
                        let v = self.expression(
                            c,
                            if matches!(ax, Axiom::ObjectPropertyDomain(..)) {
                                x
                            } else {
                                y
                            },
                        )?;
                        self.cnf.add(vec![-self.edge(*r, x, y), v])?;
                    }
                }
                Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
                    self.cnf.add(vec![-self.edge(
                        *r,
                        self.map[a.as_u32() as usize],
                        self.map[b.as_u32() as usize],
                    )])?
                }
                Axiom::DifferentIndividuals(ns) => {
                    if ns
                        .iter()
                        .map(|i| self.map[i.as_u32() as usize])
                        .collect::<BTreeSet<_>>()
                        .len()
                        != ns.len()
                    {
                        self.cnf.add(vec![-1])?;
                    }
                }
                Axiom::FunctionalObjectProperty(r) | Axiom::InverseFunctionalObjectProperty(r) => {
                    let r = if matches!(ax, Axiom::InverseFunctionalObjectProperty(_)) {
                        r.invert()
                    } else {
                        *r
                    };
                    for x in 0..self.graph.objects {
                        let values = self
                            .successors(r, x)
                            .into_iter()
                            .map(|y| self.edge(r, x, y))
                            .collect();
                        let v = self.cnf.at_least(2, values)?;
                        self.cnf.add(vec![-v])?;
                    }
                }
                Axiom::IrreflexiveObjectProperty(r) => {
                    for x in 0..self.graph.objects {
                        self.cnf.add(vec![-self.edge(*r, x, x)])?;
                    }
                }
                Axiom::AsymmetricObjectProperty(r) => {
                    for (x, y) in self.graph.pairs(*r) {
                        self.cnf
                            .add(vec![-self.edge(*r, x, y), -self.edge(*r, y, x)])?;
                    }
                }
                Axiom::DisjointObjectProperties(rs) => {
                    for a in 0..rs.len() {
                        for b in a + 1..rs.len() {
                            for (x, y) in self.graph.pairs(rs[a]) {
                                self.cnf
                                    .add(vec![-self.edge(rs[a], x, y), -self.edge(rs[b], x, y)])?;
                            }
                        }
                    }
                }
                Axiom::DataPropertyDomain(p, c) => {
                    for &(x, _) in &data[p.as_u32() as usize] {
                        let v = self.expression(c, x)?;
                        self.cnf.add(vec![v])?;
                    }
                }
                Axiom::DataPropertyRange(p, r) => {
                    let d = integer_range(r).ok_or(CandidateMiss::Unsupported)?;
                    if data[p.as_u32() as usize]
                        .iter()
                        .any(|(_, v)| integer_in_datatype(*v, d) != Some(true))
                    {
                        self.cnf.add(vec![-1])?;
                    }
                }
                Axiom::FunctionalDataProperty(p) => {
                    let mut counts = vec![0; self.graph.objects];
                    for &(x, _) in &data[p.as_u32() as usize] {
                        counts[x] += 1;
                    }
                    if counts.into_iter().any(|c| c > 1) {
                        self.cnf.add(vec![-1])?;
                    }
                }
                Axiom::NegativeDataPropertyAssertion(p, i, v) => {
                    if data[p.as_u32() as usize].contains(&(
                        self.map[i.as_u32() as usize],
                        integer_value(v).ok_or(CandidateMiss::Unsupported)?,
                    )) {
                        self.cnf.add(vec![-1])?;
                    }
                }
                Axiom::DisjointDataProperties(ps) => {
                    for a in 0..ps.len() {
                        for b in a + 1..ps.len() {
                            self.budget.tick()?;
                            if !data[ps[a].as_u32() as usize]
                                .is_disjoint(&data[ps[b].as_u32() as usize])
                            {
                                self.cnf.add(vec![-1])?;
                            }
                        }
                    }
                }
                Axiom::DatatypeDefinition(..) | Axiom::HasKey(..) | Axiom::DlSafeRule(..) => {
                    return Err(CandidateMiss::Unsupported);
                }
                // Constraints already imposed by mandatory graph / quotient /
                // role implications / data closure, and rechecked independently.
                Axiom::ObjectPropertyAssertion(..)
                | Axiom::SameIndividual(_)
                | Axiom::SubObjectPropertyOf(..)
                | Axiom::EquivalentObjectProperties(_)
                | Axiom::InverseObjectProperties(..)
                | Axiom::SymmetricObjectProperty(_)
                | Axiom::TransitiveObjectProperty(_)
                | Axiom::ReflexiveObjectProperty(_)
                | Axiom::DataPropertyAssertion(..)
                | Axiom::SubDataPropertyOf(..)
                | Axiom::EquivalentDataProperties(_) => (),
            }
        }
        Ok(())
    }
}

pub(super) fn prepare<'a>(
    source: &'a Ontology,
    budget: &Budget<'_>,
    additional_objects: usize,
) -> Result<(ProgramData, ExprArena<'a>), CandidateMiss> {
    prepare_impl(source, budget, additional_objects, None, None)
}

pub(super) fn prepare_prefix<'a>(
    source: &'a Ontology,
    prefix: &super::Interpretation,
    additional_objects: usize,
    budget: &Budget<'_>,
) -> Result<(ProgramData, ExprArena<'a>), CandidateMiss> {
    prepare_impl(
        source,
        budget,
        additional_objects,
        Some((&prefix.individuals, prefix.objects)),
        Some(prefix),
    )
}

pub(super) fn prepare_mapped<'a>(
    source: &'a Ontology,
    budget: &Budget<'_>,
    individuals: &[usize],
    named_objects: usize,
    additional_objects: usize,
) -> Result<(ProgramData, ExprArena<'a>), CandidateMiss> {
    prepare_impl(
        source,
        budget,
        additional_objects,
        Some((individuals, named_objects)),
        None,
    )
}

fn prepare_impl<'a>(
    source: &'a Ontology,
    budget: &Budget<'_>,
    additional_objects: usize,
    proposed: Option<(&[usize], usize)>,
    fixed_prefix: Option<&super::Interpretation>,
) -> Result<(ProgramData, ExprArena<'a>), CandidateMiss> {
    let started = Instant::now();
    check_source(source, budget).map_err(|e| match e {
        ModelRejection::Resource(m) => m,
        ModelRejection::Imports => CandidateMiss::UnresolvedImports,
        _ => CandidateMiss::Unsupported,
    })?;
    let count = source.interner().individual_count().max(1);
    if proposed.is_none() && count > budget.limits.objects {
        return Err(CandidateMiss::Budget);
    }
    if proposed.is_some() {
        budget.allocate(
            count
                .checked_mul(std::mem::size_of::<usize>())
                .ok_or(CandidateMiss::Budget)?,
        )?;
    }
    let mut parent: Vec<_> = (0..count).collect();
    let mut rules = vec![];
    let mut reflexive = vec![];
    let mut functional = vec![];
    let mut data_rules = vec![];
    for (_, ax) in source.axioms() {
        budget.tick()?;
        match ax {
            Axiom::SameIndividual(ns) => {
                for pair in ns.windows(2) {
                    merge(
                        &mut parent,
                        pair[0].as_u32() as usize,
                        pair[1].as_u32() as usize,
                    );
                }
            }
            Axiom::SubObjectPropertyOf(sub, r) => rules.push((
                match sub {
                    SubRoleExpression::Role(s) => vec![*s],
                    SubRoleExpression::Chain(rs) if rs.len() <= 2 => rs.clone(),
                    SubRoleExpression::Chain(_) => return Err(CandidateMiss::Unsupported),
                },
                *r,
            )),
            Axiom::EquivalentObjectProperties(rs) => {
                for pair in rs.windows(2) {
                    rules.push((vec![pair[0]], pair[1]));
                    rules.push((vec![pair[1]], pair[0]));
                }
            }
            Axiom::InverseObjectProperties(a, b) => {
                rules.push((vec![*a], b.invert()));
                rules.push((vec![b.invert()], *a));
            }
            Axiom::SymmetricObjectProperty(r) => rules.push((vec![*r], r.invert())),
            Axiom::TransitiveObjectProperty(r) => rules.push((vec![*r, *r], *r)),
            Axiom::ReflexiveObjectProperty(r) => reflexive.push(*r),
            Axiom::FunctionalObjectProperty(r) => functional.push(*r),
            Axiom::InverseFunctionalObjectProperty(r) => functional.push(r.invert()),
            Axiom::SubDataPropertyOf(a, b) => data_rules.push((*a, *b)),
            Axiom::EquivalentDataProperties(ps) => {
                for pair in ps.windows(2) {
                    data_rules.push((pair[0], pair[1]));
                    data_rules.push((pair[1], pair[0]));
                }
            }
            _ => (),
        }
    }
    let (map, mut mandatory) = if let Some((proposed, named_objects)) = proposed {
        if proposed.len() != source.interner().individual_count() || named_objects == 0 {
            return Err(CandidateMiss::Rejected);
        }
        if named_objects > budget.limits.objects.min(256) {
            return Err(CandidateMiss::Budget);
        }
        for individual in 0..source.interner().individual_count() {
            budget.tick()?;
            if proposed[individual] >= named_objects {
                return Err(CandidateMiss::Rejected);
            }
            if proposed[individual] != proposed[root(&parent, individual)] {
                return Err(CandidateMiss::BoundedUnsat);
            }
        }
        budget.allocate(
            proposed
                .len()
                .checked_mul(std::mem::size_of::<usize>())
                .ok_or(CandidateMiss::Budget)?,
        )?;
        let map = proposed.to_vec();
        let mut graph = Graph::new(source, named_objects);
        for (_, ax) in source.axioms() {
            if let Axiom::ObjectPropertyAssertion(r, a, b) = ax {
                graph.add(
                    *r,
                    map[a.as_u32() as usize],
                    map[b.as_u32() as usize],
                    budget,
                )?;
            }
        }
        graph.close(&rules, &reflexive, budget)?;
        for &r in &functional {
            let mut target = vec![None; named_objects];
            for (x, y) in graph.pairs(r) {
                budget.tick()?;
                if let Some(first) = target[x] {
                    if first != y {
                        return Err(CandidateMiss::BoundedUnsat);
                    }
                } else {
                    target[x] = Some(y);
                }
            }
        }
        (map, graph)
    } else {
        loop {
            let roots: BTreeSet<_> = (0..count).map(|x| root(&parent, x)).collect();
            let ids: BTreeMap<_, _> = roots.iter().enumerate().map(|(i, &r)| (r, i)).collect();
            let map: Vec<_> = (0..count).map(|x| ids[&root(&parent, x)]).collect();
            let mut graph = Graph::new(source, roots.len());
            for (_, ax) in source.axioms() {
                if let Axiom::ObjectPropertyAssertion(r, a, b) = ax {
                    graph.add(
                        *r,
                        map[a.as_u32() as usize],
                        map[b.as_u32() as usize],
                        budget,
                    )?;
                }
            }
            graph.close(&rules, &reflexive, budget)?;
            let roots: Vec<_> = roots.into_iter().collect();
            let mut changed = false;
            for &r in &functional {
                let mut target = vec![None; roots.len()];
                for (x, y) in graph.pairs(r) {
                    budget.tick()?;
                    if let Some(first) = target[x] {
                        changed |= merge(&mut parent, roots[first], roots[y]);
                    } else {
                        target[x] = Some(y);
                    }
                }
            }
            if !changed {
                break (map, graph);
            }
        }
    };
    let named_objects = mandatory.objects;
    let n = named_objects
        .checked_add(additional_objects)
        .ok_or(CandidateMiss::Budget)?;
    if n > budget.limits.objects.min(256) {
        return Err(CandidateMiss::Budget);
    }
    // No vocabulary extension or asserted disequality. Only the original
    // source's reflexivity axioms force reflexive edges on these objects.
    mandatory.resize(n);
    mandatory.close(&rules, &reflexive, budget)?;
    let mut role_targets = BTreeMap::<Role, BTreeSet<usize>>::new();
    for r in 0..mandatory.bits.len() {
        if !mandatory.row_is_empty(r) {
            role_targets
                .entry(Role::Atomic(RoleName::from_raw(r as u32)))
                .or_default()
                .extend(mandatory.iter_row(r).into_iter().map(|(_, y)| y));
        }
    }
    for (_, ax) in source.axioms() {
        for c in classes(ax) {
            targets(c, &map, &mut role_targets, budget)?;
        }
    }
    let mut graph = Graph::new(source, n);
    if let Some(prefix) = fixed_prefix {
        // Seed all fixed-prefix true edges so RBox closure and universal
        // restrictions see the exact fixed base model without allocating
        // dead variables on the O(m^2) false fixed-to-fixed pairs.
        for (r, pairs) in prefix.roles.iter().enumerate() {
            let role = Role::Atomic(RoleName::from_raw(r as u32));
            for &(x, y) in pairs {
                graph.add(role, x, y, budget)?;
            }
        }
        for (r, mut targets) in role_targets {
            if targets.is_empty() {
                targets.insert(0);
            }
            targets.extend(named_objects..n);
            for x in 0..n {
                for &y in &targets {
                    if x >= prefix.objects || y >= prefix.objects {
                        graph.add(r, x, y, budget)?;
                    }
                }
            }
        }
    } else {
        for (r, mut targets) in role_targets {
            if targets.is_empty() {
                targets.insert(0);
            }
            targets.extend(named_objects..n);
            for x in 0..n {
                for &y in &targets {
                    graph.add(r, x, y, budget)?;
                }
            }
        }
    }
    // Include all required facts even when no restriction mentions their role.
    for r in 0..mandatory.bits.len() {
        for (x, y) in mandatory.iter_row(r) {
            graph.add(Role::Atomic(RoleName::from_raw(r as u32)), x, y, budget)?;
        }
    }
    graph.close(&rules, &reflexive, budget)?;
    let mut cnf = Cnf::new(budget)?;
    let mut edges = FxMap::default();
    for r in 0..graph.bits.len() {
        for (x, y) in graph.iter_row(r) {
            let v = if let Some(prefix) = fixed_prefix
                && x < prefix.objects
                && y < prefix.objects
            {
                if prefix.roles.get(r).is_some_and(|row| row.contains(&(x, y))) {
                    1
                } else {
                    -1
                }
            } else if mandatory.contains_pair(r, x, y) {
                1
            } else {
                cnf.fresh()?
            };
            edges.insert((RoleName::from_raw(r as u32), x, y), v);
        }
    }
    let mut data = vec![BTreeSet::new(); source.interner().data_property_count()];
    for (_, ax) in source.axioms() {
        if let Axiom::DataPropertyAssertion(p, i, v) = ax {
            data[p.as_u32() as usize].insert((
                map[i.as_u32() as usize],
                integer_value(v).ok_or(CandidateMiss::Unsupported)?,
            ));
        }
    }
    loop {
        let mut changed = false;
        for &(a, b) in &data_rules {
            let values = data[a.as_u32() as usize].clone();
            for value in values {
                budget.tick()?;
                changed |= data[b.as_u32() as usize].insert(value);
            }
        }
        if data.iter().map(BTreeSet::len).sum::<usize>() > budget.limits.edges {
            return Err(CandidateMiss::Budget);
        }
        if !changed {
            break;
        }
    }
    let mut builder = ExprBuilder::new(
        source,
        ExprLimits {
            nodes: budget.limits.source_nodes,
            edges: budget
                .limits
                .source_nodes
                .checked_mul(2)
                .ok_or(CandidateMiss::Budget)?,
            origins: budget.limits.source_nodes,
            work: budget.limits.operations.saturating_sub(budget.work.get()),
            bytes: budget.limits.rust_bytes.saturating_sub(budget.bytes.get()),
            depth: 128,
        },
    )
    .map_err(arena_miss)?;
    let mut roots = FxMap::default();
    for (aid, axiom) in source.axioms() {
        for c in classes(axiom) {
            let id = builder
                .import_with_cancel(c, Some(aid), &mut || budget.check().is_err())
                .map_err(|error| budget.check().err().unwrap_or_else(|| arena_miss(error)))?;
            roots.insert(c as *const Concept as usize, id);
        }
    }
    let arena = builder.finish();
    let arena_stats = arena.stats();
    budget.charge(arena_stats.work)?;
    budget.allocate(arena_stats.charged_bytes)?;
    // Allocate every original named class, including declared-only classes.
    // Builtins have explicit constant cells and never depend on SAT defaults.
    let cells = n
        .checked_mul(source.interner().concept_count())
        .ok_or(CandidateMiss::Budget)?;
    if cells > budget.limits.expression_cells {
        return Err(CandidateMiss::Budget);
    }
    budget.allocate(cells.checked_mul(80).ok_or(CandidateMiss::Budget)?)?;
    let mut atomic = FxMap::default();
    let mut class_cells = Vec::new();
    class_cells
        .try_reserve_exact(source.interner().concept_count())
        .map_err(|_| CandidateMiss::Budget)?;
    for k in 0..source.interner().concept_count() {
        let name = ConceptName::from_raw(k as u32);
        let builtin = match source.interner().resolve_concept(name) {
            Some("http://www.w3.org/2002/07/owl#Thing") => Some(1),
            Some("http://www.w3.org/2002/07/owl#Nothing") => Some(-1),
            _ => None,
        };
        let mut row = Vec::new();
        row.try_reserve_exact(n)
            .map_err(|_| CandidateMiss::Budget)?;
        for x in 0..n {
            budget.tick()?;
            let v = if let Some(prefix) = fixed_prefix
                && x < prefix.objects
            {
                if prefix
                    .classes
                    .get(k)
                    .and_then(|r| r.get(x))
                    .copied()
                    .unwrap_or(false)
                {
                    1
                } else {
                    -1
                }
            } else {
                match builtin {
                    Some(v) => v,
                    None => cnf.fresh()?,
                }
            };
            atomic.insert((name, x), v);
            row.push(v);
        }
        class_cells.push(row);
    }
    let mut encoder = Encoder {
        source,
        graph,
        map,
        cnf,
        budget,
        edges,
        arena: &arena,
        roots: &roots,
        expression_hits: 0,
        atomic,
        cache: FxMap::default(),
        successors: BTreeMap::new(),
    };
    encoder.encode_rules(&rules)?;
    encoder.encode_axioms(&data)?;
    let stats = CandidateStats {
        objects: n,
        edges: encoder.graph.edges,
        variables: encoder.cnf.variables,
        clauses: encoder.cnf.clauses,
        preparation: started.elapsed(),
        expression_nodes: arena_stats.nodes,
        expression_edges: arena_stats.edges,
        expression_intern_hits: arena_stats.intern_hits,
        expression_work: arena_stats.work,
        expression_bytes: arena_stats.charged_bytes,
        expression_cache_hits: encoder.expression_hits,
        ..CandidateStats::default()
    };
    let individual_map = encoder.map[..source.interner().individual_count()].to_vec();
    budget.allocate(
        encoder
            .edges
            .len()
            .checked_mul(std::mem::size_of::<(RoleName, usize, usize, i32)>())
            .ok_or(CandidateMiss::Budget)?,
    )?;
    let mut edge_cells = Vec::new();
    edge_cells
        .try_reserve_exact(encoder.edges.len())
        .map_err(|_| CandidateMiss::Budget)?;
    edge_cells.extend(encoder.edges.into_iter().map(|((r, x, y), v)| (r, x, y, v)));
    let data = ProgramData {
        objects: n,
        individuals: individual_map,
        classes: class_cells,
        edges: edge_cells,
        data,
        cnf: encoder.cnf.finish(),
        stats,
    };
    budget.check()?;
    Ok((data, arena))
}

pub(super) fn propose<'a>(
    source: &'a Ontology,
    budget: &Budget<'_>,
) -> Result<UncheckedModel<'a>, CandidateMiss> {
    let (program, _arena) = prepare(source, budget, 0)?;
    program.propose(source, None, budget)
}
