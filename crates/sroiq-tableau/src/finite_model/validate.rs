//! Direct finite-interpretation semantics. Deliberately independent of SAT,
//! candidate graph closure, normalization, absorption and tableau rules.
use super::certificate::{integer_in_datatype, integer_range, integer_value};
use super::packed::ObjectView;
use super::{
    Budget, CandidateLimits, CandidateMiss, CandidateStats, Interpretation, UncheckedModel,
};
use crate::CancellationToken;
use sroiq_syntax::{
    Axiom, AxiomId, Concept, ConceptName, DataPropertyName, FxMap, IndividualName, Ontology, Role,
    RoleName, SubRoleExpression,
};
use std::collections::BTreeSet;
use std::time::Instant;

#[path = "validation_roles.rs"]
mod roles;

#[path = "query.rs"]
mod query;
pub use query::{ModelQuery, ModelWitness, OwnedValidatedModel, QueryLimits, WitnessQuery};

const THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";
const TOP_ROLE: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
const BOTTOM_ROLE: &str = "http://www.w3.org/2002/07/owl#bottomObjectProperty";
const TOP_DATA: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
const BOTTOM_DATA: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelRejection {
    SourceMismatch,
    Malformed,
    Builtin,
    Unsupported,
    Imports,
    Violated(AxiomId),
    Resource(CandidateMiss),
}
impl From<CandidateMiss> for ModelRejection {
    fn from(miss: CandidateMiss) -> Self {
        Self::Resource(miss)
    }
}

/// Can only be built by this module after checking every original axiom.
/// The source stays immutably borrowed until checked exact-Arc ownership
/// transfer; neither replacement vocabulary nor a digest can rebind it.
#[derive(Debug)]
pub struct ValidatedModel<'a> {
    source: &'a Ontology,
    interpretation: Interpretation,
    stats: CandidateStats,
}
impl<'a> ValidatedModel<'a> {
    pub fn source(&self) -> &'a Ontology {
        self.source
    }
    pub fn interpretation(&self) -> &Interpretation {
        &self.interpretation
    }
    pub fn stats(&self) -> &CandidateStats {
        &self.stats
    }
}

pub fn validate_model<'a>(
    source: &'a Ontology,
    model: UncheckedModel<'a>,
    limits: &CandidateLimits,
    token: Option<&CancellationToken>,
) -> Result<ValidatedModel<'a>, ModelRejection> {
    validate(source, model, &Budget::new(limits, token))
}

// Validate the WHOLE grammar before any vacuous or short-circuit evaluation.
// E.g. an unsupported datatype in a restriction on an empty class must reject.
fn check_concept(
    c: &Concept,
    source: &Ontology,
    budget: &Budget<'_>,
    depth: usize,
    nodes: &mut usize,
) -> Result<(), ModelRejection> {
    budget.tick()?;
    *nodes += 1;
    if depth > 128 || *nodes > budget.limits.source_nodes {
        return Err(CandidateMiss::Budget.into());
    }
    let role = |r| check_role(r, source);
    match c {
        Concept::Top | Concept::Bottom => (),
        Concept::Named(n) => {
            source
                .interner()
                .resolve_concept(*n)
                .ok_or(ModelRejection::Malformed)?;
        }
        Concept::Nominal(n) => {
            source
                .interner()
                .resolve_individual(*n)
                .ok_or(ModelRejection::Malformed)?;
        }
        Concept::Not(c) => check_concept(c, source, budget, depth + 1, nodes)?,
        Concept::And(cs) | Concept::Or(cs) => {
            for c in cs {
                check_concept(c, source, budget, depth + 1, nodes)?;
            }
        }
        Concept::Exists(r, c)
        | Concept::Forall(r, c)
        | Concept::AtLeast(_, r, c)
        | Concept::AtMost(_, r, c) => {
            role(*r)?;
            check_concept(c, source, budget, depth + 1, nodes)?;
        }
        Concept::HasSelf(r) => role(*r)?,
        Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => return Err(ModelRejection::Unsupported),
    }
    Ok(())
}
fn check_role(r: Role, s: &Ontology) -> Result<(), ModelRejection> {
    if let Some(n) = r.name() {
        s.interner()
            .resolve_role(n)
            .ok_or(ModelRejection::Malformed)?;
    }
    Ok(())
}

pub(super) fn check_source(source: &Ontology, budget: &Budget<'_>) -> Result<(), ModelRejection> {
    check_source_nodes(source, budget).map(|_| ())
}

/// Return the checked syntax-cell count so storage charges follow the source,
/// independently of the caller's larger grammar-admission ceiling.
pub(super) fn check_source_nodes(
    source: &Ontology,
    budget: &Budget<'_>,
) -> Result<usize, ModelRejection> {
    budget.check()?;
    if !source.imports_are_resolved() {
        return Err(ModelRejection::Imports);
    }
    let i = source.interner();
    if source.len() > budget.limits.axioms
        || i.individual_count() > budget.limits.individual_names
        || i.concept_count() > budget.limits.source_nodes
        || i.role_count() > budget.role_names_limit
        || i.data_property_count() > 256
    {
        return Err(CandidateMiss::Budget.into());
    }
    // Individual names are signature entries, not domain objects. Charge the
    // complete scan while keeping its admission boundary independent of the
    // bounded interpretation carrier.
    budget.charge(i.individual_count())?;
    if i.get_data_property(TOP_DATA).is_some() {
        return Err(ModelRejection::Unsupported);
    }
    let mut nodes = 0usize;
    let individual = |n| {
        i.resolve_individual(n)
            .map(|_| ())
            .ok_or(ModelRejection::Malformed)
    };
    let property = |n| {
        i.resolve_data_property(n)
            .map(|_| ())
            .ok_or(ModelRejection::Malformed)
    };
    for (_, ax) in source.axioms() {
        budget.tick()?;
        // Charge non-concept lists before iterating or constructing candidate
        // rule vectors. Repeated IDs can otherwise hide unbounded input behind
        // a tiny signature and one axiom.
        let width = match ax {
            Axiom::SameIndividual(ns) | Axiom::DifferentIndividuals(ns) => ns.len(),
            Axiom::EquivalentObjectProperties(rs) | Axiom::DisjointObjectProperties(rs) => rs.len(),
            Axiom::EquivalentDataProperties(ps) | Axiom::DisjointDataProperties(ps) => ps.len(),
            _ => 1,
        };
        nodes = nodes.saturating_add(width);
        if nodes > budget.limits.source_nodes {
            return Err(CandidateMiss::Budget.into());
        }
        let mut concept = |c: &Concept| check_concept(c, source, budget, 0, &mut nodes);
        match ax {
            Axiom::SubClassOf(a, b) => {
                concept(a)?;
                concept(b)?;
            }
            Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                for c in cs {
                    concept(c)?;
                }
            }
            Axiom::ClassAssertion(c, n) => {
                concept(c)?;
                individual(*n)?;
            }
            Axiom::ObjectPropertyDomain(r, c) | Axiom::ObjectPropertyRange(r, c) => {
                check_role(*r, source)?;
                concept(c)?;
            }
            Axiom::SubObjectPropertyOf(sub, r) => {
                check_role(*r, source)?;
                match sub {
                    SubRoleExpression::Role(r) => check_role(*r, source)?,
                    SubRoleExpression::Chain(rs) => {
                        if rs.is_empty() || rs.len() > 8 {
                            return Err(ModelRejection::Unsupported);
                        }
                        for r in rs {
                            check_role(*r, source)?;
                        }
                    }
                }
            }
            Axiom::EquivalentObjectProperties(rs) | Axiom::DisjointObjectProperties(rs) => {
                for r in rs {
                    check_role(*r, source)?;
                }
            }
            Axiom::InverseObjectProperties(a, b) => {
                check_role(*a, source)?;
                check_role(*b, source)?;
            }
            Axiom::FunctionalObjectProperty(r)
            | Axiom::InverseFunctionalObjectProperty(r)
            | Axiom::ReflexiveObjectProperty(r)
            | Axiom::IrreflexiveObjectProperty(r)
            | Axiom::SymmetricObjectProperty(r)
            | Axiom::AsymmetricObjectProperty(r)
            | Axiom::TransitiveObjectProperty(r) => check_role(*r, source)?,
            Axiom::ObjectPropertyAssertion(r, a, b)
            | Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
                check_role(*r, source)?;
                individual(*a)?;
                individual(*b)?;
            }
            Axiom::SameIndividual(ns) | Axiom::DifferentIndividuals(ns) => {
                for n in ns {
                    individual(*n)?;
                }
            }
            Axiom::DataPropertyAssertion(p, n, v)
            | Axiom::NegativeDataPropertyAssertion(p, n, v) => {
                property(*p)?;
                individual(*n)?;
                integer_value(v).ok_or(ModelRejection::Unsupported)?;
            }
            Axiom::DataPropertyDomain(p, c) => {
                property(*p)?;
                concept(c)?;
            }
            Axiom::DataPropertyRange(p, r) => {
                property(*p)?;
                // The represented data edges are integers. A string range is
                // therefore satisfied exactly when this property's edge set
                // is empty; it does not require a string-valued carrier.
                if !matches!(
                    r,
                    sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::String
                    )
                ) {
                    integer_range(r).ok_or(ModelRejection::Unsupported)?;
                }
            }
            Axiom::FunctionalDataProperty(p) => property(*p)?,
            Axiom::SubDataPropertyOf(a, b) => {
                property(*a)?;
                property(*b)?;
            }
            Axiom::EquivalentDataProperties(ps) | Axiom::DisjointDataProperties(ps) => {
                for p in ps {
                    property(*p)?;
                }
            }
            Axiom::DatatypeDefinition(..) | Axiom::HasKey(..) | Axiom::DlSafeRule(..) => {
                return Err(ModelRejection::Unsupported);
            }
        }
    }
    budget.check()?;
    Ok(nodes)
}

struct Evaluator<'a, 'b, M: ObjectView = Interpretation, const SPARSE: bool = true> {
    m: &'a M,
    budget: &'b Budget<'b>,
    cache: FxMap<&'a Concept, Vec<bool>>,
    cells: usize,
}
impl<'a, M: ObjectView, const SPARSE: bool> Evaluator<'a, '_, M, SPARSE> {
    fn individual(&self, n: IndividualName) -> usize {
        self.m.individual(n.as_u32() as usize)
    }
    fn edge(&self, r: Role, x: usize, y: usize) -> bool {
        let (name, x, y) = match r {
            Role::Top => return true,
            Role::Atomic(n) => (n, x, y),
            Role::Inverse(n) => (n, y, x),
        };
        let role = name.as_u32() as usize;
        self.m.edge(role, x, y)
    }
    fn relation(&self, r: Role) -> Result<BTreeSet<(usize, usize)>, ModelRejection> {
        if SPARSE {
            let role = match r {
                Role::Atomic(name) => Some((name, false)),
                Role::Inverse(name) => Some((name, true)),
                Role::Top => None,
            };
            if let Some((name, inverse)) = role {
                if let Some(edges) = self.m.original_role(name.as_u32() as usize) {
                    return roles::relation(edges, inverse, self.budget).map_err(Into::into);
                }
            }
        }
        let mut pairs = BTreeSet::new();
        for x in 0..self.m.objects() {
            for y in 0..self.m.objects() {
                self.budget.tick()?;
                if self.edge(r, x, y) {
                    pairs.insert((x, y));
                }
            }
        }
        Ok(pairs)
    }
    fn expression(&mut self, c: &'a Concept) -> Result<Vec<bool>, ModelRejection> {
        self.budget.tick()?;
        if let Some(v) = self.cache.get(c) {
            return Ok(v.clone());
        }
        self.cells = self.cells.saturating_add(self.m.objects());
        if self.cells > self.budget.limits.expression_cells {
            return Err(CandidateMiss::Budget.into());
        }
        let n = self.m.objects();
        let values = match c {
            Concept::Top => vec![true; n],
            Concept::Bottom => vec![false; n],
            Concept::Named(name) => self.m.class_row(name.as_u32() as usize),
            Concept::Nominal(ind) => (0..n).map(|x| x == self.individual(*ind)).collect(),
            Concept::Not(inner) => self.expression(inner)?.iter().map(|v| !v).collect(),
            Concept::And(cs) | Concept::Or(cs) => {
                let and = matches!(c, Concept::And(_));
                let mut row = vec![and; n];
                for child in cs {
                    let values = self.expression(child)?;
                    for (v, c) in row.iter_mut().zip(values) {
                        if and {
                            *v &= c;
                        } else {
                            *v |= c;
                        }
                    }
                }
                row
            }
            Concept::HasSelf(r) => (0..n).map(|x| self.edge(*r, x, x)).collect(),
            Concept::Exists(r, f)
            | Concept::Forall(r, f)
            | Concept::AtLeast(_, r, f)
            | Concept::AtMost(_, r, f) => {
                let filler = self.expression(f)?;
                let original = if SPARSE && n <= 256 {
                    match r {
                        Role::Atomic(name) => self
                            .m
                            .original_role(name.as_u32() as usize)
                            .map(|edges| (edges, false)),
                        Role::Inverse(name) => self
                            .m
                            .original_role(name.as_u32() as usize)
                            .map(|edges| (edges, true)),
                        Role::Top => None,
                    }
                } else {
                    None
                };
                if let Some((edges, inverse)) = original {
                    roles::restriction(edges, inverse, c, &filler, self.budget)?
                } else {
                    let mut row = vec![false; n];
                    for (x, value) in row.iter_mut().enumerate() {
                        let mut count = 0;
                        let mut all = true;
                        for (y, &member) in filler.iter().enumerate() {
                            self.budget.tick()?;
                            if self.edge(*r, x, y) {
                                count += usize::from(member);
                                all &= member;
                            }
                        }
                        *value = match c {
                            Concept::Exists(..) => count > 0,
                            Concept::Forall(..) => all,
                            Concept::AtLeast(k, ..) => count as u64 >= u64::from(*k),
                            Concept::AtMost(k, ..) => count as u64 <= u64::from(*k),
                            _ => unreachable!(),
                        };
                    }
                    row
                }
            }
            Concept::DataSomeValuesFrom(..)
            | Concept::DataAllValuesFrom(..)
            | Concept::DataHasValue(..)
            | Concept::DataMinCardinality(..)
            | Concept::DataMaxCardinality(..) => return Err(ModelRejection::Unsupported),
        };
        self.cache.insert(c, values.clone());
        Ok(values)
    }
}
impl<'a, const SPARSE: bool> Evaluator<'a, '_, Interpretation, SPARSE> {
    fn axiom(&mut self, ax: &'a Axiom) -> Result<bool, ModelRejection> {
        let n = self.m.objects;
        let holds = match ax {
            Axiom::SubClassOf(a, b) => self
                .expression(a)?
                .iter()
                .zip(self.expression(b)?)
                .all(|(a, b)| !a || b),
            Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                let values = cs
                    .iter()
                    .map(|c| self.expression(c))
                    .collect::<Result<Vec<_>, _>>()?;
                let mut valid = true;
                for a in 0..values.len() {
                    for b in a + 1..values.len() {
                        self.budget.tick()?;
                        valid &= if matches!(ax, Axiom::EquivalentClasses(_)) {
                            values[a] == values[b]
                        } else {
                            values[a].iter().zip(&values[b]).all(|(a, b)| !(*a && *b))
                        };
                    }
                }
                valid
            }
            Axiom::ClassAssertion(c, i) => self.expression(c)?[self.individual(*i)],
            Axiom::ObjectPropertyAssertion(r, a, b) => {
                self.edge(*r, self.individual(*a), self.individual(*b))
            }
            Axiom::NegativeObjectPropertyAssertion(r, a, b) => {
                !self.edge(*r, self.individual(*a), self.individual(*b))
            }
            Axiom::SameIndividual(ns) => ns
                .windows(2)
                .all(|p| self.individual(p[0]) == self.individual(p[1])),
            Axiom::DifferentIndividuals(ns) => {
                ns.iter()
                    .map(|n| self.individual(*n))
                    .collect::<BTreeSet<_>>()
                    .len()
                    == ns.len()
            }
            Axiom::ObjectPropertyDomain(r, c) | Axiom::ObjectPropertyRange(r, c) => {
                let values = self.expression(c)?;
                self.relation(*r)?.iter().all(|&(x, y)| {
                    values[if matches!(ax, Axiom::ObjectPropertyDomain(..)) {
                        x
                    } else {
                        y
                    }]
                })
            }
            Axiom::SubObjectPropertyOf(sub, sup) => {
                let relation = match sub {
                    SubRoleExpression::Role(r) => self.relation(*r)?,
                    SubRoleExpression::Chain(rs) => {
                        let mut paths = self.relation(rs[0])?;
                        for r in &rs[1..] {
                            let step = self.relation(*r)?;
                            let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
                            for (y, z) in step {
                                adj[y].push(z);
                            }
                            let mut next = BTreeSet::new();
                            for &(x, y) in &paths {
                                for &z in &adj[y] {
                                    self.budget.tick()?;
                                    next.insert((x, z));
                                }
                            }
                            paths = next;
                        }
                        paths
                    }
                };
                relation.iter().all(|&(x, y)| self.edge(*sup, x, y))
            }
            Axiom::EquivalentObjectProperties(rs) | Axiom::DisjointObjectProperties(rs) => {
                let mut valid = true;
                for a in 0..rs.len() {
                    for b in a + 1..rs.len() {
                        let left = self.relation(rs[a])?;
                        let right = self.relation(rs[b])?;
                        valid &= if matches!(ax, Axiom::EquivalentObjectProperties(_)) {
                            left == right
                        } else {
                            left.is_disjoint(&right)
                        };
                    }
                }
                valid
            }
            Axiom::InverseObjectProperties(a, b) => {
                self.relation(*a)? == self.relation(b.invert())?
            }
            Axiom::SymmetricObjectProperty(r) => self.relation(*r)? == self.relation(r.invert())?,
            Axiom::ReflexiveObjectProperty(r) => (0..n).all(|x| self.edge(*r, x, x)),
            Axiom::IrreflexiveObjectProperty(r) => (0..n).all(|x| !self.edge(*r, x, x)),
            Axiom::AsymmetricObjectProperty(r) => self
                .relation(*r)?
                .iter()
                .all(|&(x, y)| !self.edge(*r, y, x)),
            Axiom::FunctionalObjectProperty(r) | Axiom::InverseFunctionalObjectProperty(r) => {
                let r = if matches!(ax, Axiom::InverseFunctionalObjectProperty(_)) {
                    r.invert()
                } else {
                    *r
                };
                let mut counts = vec![0usize; n];
                for (x, _) in self.relation(r)? {
                    counts[x] += 1;
                }
                counts.iter().all(|&c| c <= 1)
            }
            Axiom::TransitiveObjectProperty(r) => {
                let rel = self.relation(*r)?;
                let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
                for &(x, y) in &rel {
                    adj[x].push(y);
                }
                let mut valid = true;
                'trans: for &(x, y) in &rel {
                    for &z in &adj[y] {
                        self.budget.tick()?;
                        if !rel.contains(&(x, z)) {
                            valid = false;
                            break 'trans;
                        }
                    }
                }
                valid
            }
            Axiom::DataPropertyAssertion(p, i, v)
            | Axiom::NegativeDataPropertyAssertion(p, i, v) => {
                let exists = self.m.data[p.as_u32() as usize].contains(&(
                    self.individual(*i),
                    integer_value(v).ok_or(ModelRejection::Unsupported)?,
                ));
                exists == matches!(ax, Axiom::DataPropertyAssertion(..))
            }
            Axiom::DataPropertyDomain(p, c) => {
                let values = self.expression(c)?;
                self.m.data[p.as_u32() as usize]
                    .iter()
                    .all(|(x, _)| values[*x])
            }
            Axiom::DataPropertyRange(p, r) => {
                if matches!(
                    r,
                    sroiq_syntax::datatype::DataRange::Datatype(
                        sroiq_syntax::datatype::Datatype::String
                    )
                ) {
                    return Ok(self.m.data[p.as_u32() as usize].is_empty());
                }
                let d = integer_range(r).ok_or(ModelRejection::Unsupported)?;
                self.m.data[p.as_u32() as usize]
                    .iter()
                    .all(|(_, v)| integer_in_datatype(*v, d) == Some(true))
            }
            Axiom::FunctionalDataProperty(p) => {
                let mut counts = vec![0usize; n];
                for (x, _) in &self.m.data[p.as_u32() as usize] {
                    counts[*x] += 1;
                }
                counts.iter().all(|&c| c <= 1)
            }
            Axiom::SubDataPropertyOf(a, b) => {
                self.m.data[a.as_u32() as usize].is_subset(&self.m.data[b.as_u32() as usize])
            }
            Axiom::EquivalentDataProperties(ps) | Axiom::DisjointDataProperties(ps) => {
                let mut valid = true;
                for a in 0..ps.len() {
                    for b in a + 1..ps.len() {
                        self.budget.tick()?;
                        let left = &self.m.data[ps[a].as_u32() as usize];
                        let right = &self.m.data[ps[b].as_u32() as usize];
                        valid &= if matches!(ax, Axiom::EquivalentDataProperties(_)) {
                            left == right
                        } else {
                            left.is_disjoint(right)
                        };
                    }
                }
                valid
            }
            Axiom::DatatypeDefinition(..) | Axiom::HasKey(..) | Axiom::DlSafeRule(..) => {
                return Err(ModelRejection::Unsupported);
            }
        };
        Ok(holds)
    }
}

pub(super) fn validate<'a>(
    source: &'a Ontology,
    model: UncheckedModel<'a>,
    budget: &Budget<'_>,
) -> Result<ValidatedModel<'a>, ModelRejection> {
    validate_impl::<true>(source, model, budget)
}

#[cfg(test)]
pub(super) fn validate_scalar<'a>(
    source: &'a Ontology,
    model: UncheckedModel<'a>,
    budget: &Budget<'_>,
) -> Result<ValidatedModel<'a>, ModelRejection> {
    validate_impl::<false>(source, model, budget)
}

// The scalar instantiation is retained for semantic differential tests. Neither
// evaluation path can bypass the original grammar, shape or builtin checks.
fn validate_impl<'a, const SPARSE: bool>(
    source: &'a Ontology,
    mut model: UncheckedModel<'a>,
    budget: &Budget<'_>,
) -> Result<ValidatedModel<'a>, ModelRejection> {
    let _phase = budget.phase(super::Phase::Validation);
    let started = Instant::now();
    budget.check()?;
    if !std::ptr::eq(source, model.source) {
        return Err(ModelRejection::SourceMismatch);
    }
    check_source(source, budget)?;
    let m = &model.interpretation;
    let i = source.interner();
    if m.objects == 0
        || m.objects > budget.limits.objects.min(256)
        || m.individuals.len() != i.individual_count()
        || m.classes.len() != i.concept_count()
        || m.roles.len() != i.role_count()
        || m.data.len() != i.data_property_count()
        || m.individuals.iter().any(|&x| x >= m.objects)
        || m.classes.iter().any(|c| c.len() != m.objects)
    {
        return Err(ModelRejection::Malformed);
    }
    let edges = m
        .roles
        .iter()
        .map(BTreeSet::len)
        .chain(m.data.iter().map(BTreeSet::len))
        .fold(0usize, usize::saturating_add);
    if edges > budget.limits.edges {
        return Err(CandidateMiss::Budget.into());
    }
    for row in &m.roles {
        for &(x, y) in row {
            budget.tick()?;
            if x >= m.objects || y >= m.objects {
                return Err(ModelRejection::Malformed);
            }
        }
    }
    for row in &m.data {
        for &(x, _) in row {
            budget.tick()?;
            if x >= m.objects {
                return Err(ModelRejection::Malformed);
            }
        }
    }
    for (k, row) in m.classes.iter().enumerate() {
        budget.tick()?;
        match i.resolve_concept(ConceptName::from_raw(k as u32)) {
            Some(THING) if row.iter().any(|&v| !v) => return Err(ModelRejection::Builtin),
            Some(NOTHING) if row.iter().any(|&v| v) => return Err(ModelRejection::Builtin),
            _ => (),
        }
    }
    for (k, row) in m.roles.iter().enumerate() {
        budget.tick()?;
        match i.resolve_role(RoleName::from_raw(k as u32)) {
            Some(TOP_ROLE) if row.len() != m.objects * m.objects => {
                return Err(ModelRejection::Builtin);
            }
            Some(BOTTOM_ROLE) if !row.is_empty() => return Err(ModelRejection::Builtin),
            _ => (),
        }
    }
    for (k, row) in m.data.iter().enumerate() {
        if i.resolve_data_property(DataPropertyName::from_raw(k as u32)) == Some(BOTTOM_DATA)
            && !row.is_empty()
        {
            return Err(ModelRejection::Builtin);
        }
    }
    let mut evaluator = Evaluator::<_, SPARSE> {
        m,
        budget,
        cache: FxMap::default(),
        cells: 0,
    };
    for (id, ax) in source.axioms() {
        budget.tick()?;
        if !evaluator.axiom(ax)? {
            return Err(ModelRejection::Violated(id));
        }
    }
    budget.check()?;
    model.stats.validation = started.elapsed();
    model.stats.operations = budget.work.get();
    Ok(ValidatedModel {
        source,
        interpretation: model.interpretation,
        stats: model.stats,
    })
}
