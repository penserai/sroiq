//! Conjunctive Query (SPARQL Basic Graph Pattern) answering engine over
//! inferred SROIQ knowledge graphs.
//!
//! Supports answering conjunctive queries composed of:
//! - Class membership atoms: `C(t)` (including arbitrary complex SROIQ concepts)
//! - Object-property atoms: `r(t1, t2)` (including atomic, inverse, top,
//!   transitive, and chain-entailed roles)
//! - Data-property atoms: `p(t, d)` (over known ontology literals)
//! - Individual equality / inequality atoms: `t1 ≈ t2`, `t1 ≠ t2`
//!
//! Execution strategy:
//! 1. Validates all query symbols and variable typing up front.
//! 2. Evaluates ground atoms immediately via exact SROIQ checks.
//! 3. Pre-computes and intersects unary variable domains using
//!    [`ReasonerSession::instances_of_with_cancel`] and grounded binary seeds.
//! 4. Executes a Minimum-Remaining-Values (MRV) backtracking join that expands
//!    connected binary atoms via cached [`ReasonerSession::object_property_values`],
//!    [`ReasonerSession::data_property_values`], and
//!    [`ReasonerSession::same_individuals`] lookups, verifying every newly
//!    bound atom with exact SROIQ entailment checks.
//! 5. Projects and deduplicates answers onto `query.distinguished` in a
//!    deterministic sorted order, with cooperative [`CancellationToken`] checks.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use rayon::prelude::*;
use sroiq_syntax::datatype::regex_matches;
use sroiq_syntax::{
    Axiom, Concept, DataPropertyName, DataRange, FxMap, FxSet, IndividualName, Literal, Role,
    RoleName,
};

use super::{ReasonerSession, validate_query_concept, validate_query_individual};
use crate::cancel::CancellationToken;
use crate::reasoner::{Consistency, ReasonerError};

/// A query variable identifier (e.g. `?0`, `?1`, ...).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QueryVar(pub u32);

/// An individual-position term in a conjunctive query atom.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IndividualTerm {
    /// A query variable bound to a named individual.
    Var(QueryVar),
    /// A fixed named individual constant.
    Constant(IndividualName),
}

/// A data-position term in a conjunctive query atom.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DataTerm {
    /// A query variable bound to a literal value.
    Var(QueryVar),
    /// A fixed literal constant.
    Constant(Literal),
}

/// W3C SPARQL 1.1 property path expression evaluated over entailed object
/// properties (reading directly from Phase 2 CSR on RL ontologies).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SparqlPropertyPath {
    /// Direct or inverse object property role (`p` or `^p`).
    Role(Role),
    /// Inverse path (`^path`).
    Inverse(Box<SparqlPropertyPath>),
    /// Sequence path (`p1 / p2`).
    Sequence(Box<SparqlPropertyPath>, Box<SparqlPropertyPath>),
    /// Alternative path (`p1 | p2`).
    Alternative(Box<SparqlPropertyPath>, Box<SparqlPropertyPath>),
    /// Zero-or-more transitive-reflexive closure (`p*`).
    ZeroOrMore(Box<SparqlPropertyPath>),
    /// One-or-more transitive closure (`p+`).
    OneOrMore(Box<SparqlPropertyPath>),
    /// Zero-or-one optional step (`p?`).
    ZeroOrOne(Box<SparqlPropertyPath>),
    /// Negated property set (`!(p1 | p2 | ...)`).
    NegatedPropertySet(Vec<RoleName>),
}

impl SparqlPropertyPath {
    /// Algebraically invert a property path (`(p / q)^-1 = q^-1 / p^-1`, etc.).
    #[must_use]
    pub fn invert(&self) -> Self {
        match self {
            Self::Role(r) => Self::Role(r.invert()),
            Self::Inverse(inner) => (**inner).clone(),
            Self::Sequence(a, b) => Self::Sequence(Box::new(b.invert()), Box::new(a.invert())),
            Self::Alternative(a, b) => {
                Self::Alternative(Box::new(a.invert()), Box::new(b.invert()))
            }
            Self::ZeroOrMore(inner) => Self::ZeroOrMore(Box::new(inner.invert())),
            Self::OneOrMore(inner) => Self::OneOrMore(Box::new(inner.invert())),
            Self::ZeroOrOne(inner) => Self::ZeroOrOne(Box::new(inner.invert())),
            Self::NegatedPropertySet(_) => Self::Inverse(Box::new(self.clone())),
        }
    }

    fn validate_roles(&self, interner: &sroiq_syntax::Interner) -> Result<(), ReasonerError> {
        match self {
            Self::Role(r) => validate_role(interner, *r, "property path role"),
            Self::Inverse(p) | Self::ZeroOrMore(p) | Self::OneOrMore(p) | Self::ZeroOrOne(p) => {
                p.validate_roles(interner)
            }
            Self::Sequence(a, b) | Self::Alternative(a, b) => {
                a.validate_roles(interner)?;
                b.validate_roles(interner)
            }
            Self::NegatedPropertySet(rs) => {
                for &rn in rs {
                    validate_role(interner, Role::Atomic(rn), "negated property set role")?;
                }
                Ok(())
            }
        }
    }
}

/// An atomic conjunct in a [`ConjunctiveQuery`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueryAtom {
    /// Class assertion atom: `concept(term)`.
    Class(Concept, IndividualTerm),
    /// Object-property atom: `role(subject, object)`.
    ObjectProperty(Role, IndividualTerm, IndividualTerm),
    /// SPARQL 1.1 property path atom: `path(subject, object)`.
    PropertyPath(SparqlPropertyPath, IndividualTerm, IndividualTerm),
    /// Data-property atom: `property(subject, value)`.
    DataProperty(DataPropertyName, IndividualTerm, DataTerm),
    /// Individual equality atom: `lhs ≈ rhs`.
    SameAs(IndividualTerm, IndividualTerm),
    /// Individual inequality atom: `lhs ≠ rhs`.
    DifferentFrom(IndividualTerm, IndividualTerm),
}

/// A conjunctive query (SPARQL Basic Graph Pattern) over an inferred SROIQ
/// knowledge graph.
///
/// Variables listed in `distinguished` are projected into each returned answer
/// binding; variables appearing only in `atoms` are treated as undistinguished
/// (existential) variables over the named individual / known literal domain.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConjunctiveQuery {
    /// Variables to project into returned answer rows.
    pub distinguished: Vec<QueryVar>,
    /// Conjunction of query atoms that must all be entailed under a binding.
    pub atoms: Vec<QueryAtom>,
}

impl ConjunctiveQuery {
    /// Construct a new conjunctive query with explicit distinguished variables.
    #[must_use]
    pub fn new(distinguished: Vec<QueryVar>, atoms: Vec<QueryAtom>) -> Self {
        Self {
            distinguished,
            atoms,
        }
    }

    /// Construct a boolean (`ASK`) conjunctive query with no distinguished
    /// variables.
    #[must_use]
    pub fn ask(atoms: Vec<QueryAtom>) -> Self {
        Self {
            distinguished: Vec::new(),
            atoms,
        }
    }
}

/// A bound value in a conjunctive query answer row.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum QueryValue {
    /// A named individual.
    Individual(IndividualName),
    /// A typed or language-tagged RDF literal.
    Literal(Literal),
}

fn cmp_literal(a: &Literal, b: &Literal) -> Ordering {
    (a.datatype.iri(), &a.lexical, &a.lang).cmp(&(b.datatype.iri(), &b.lexical, &b.lang))
}

impl Ord for QueryValue {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Individual(a), Self::Individual(b)) => a.cmp(b),
            (Self::Individual(_), Self::Literal(_)) => Ordering::Less,
            (Self::Literal(_), Self::Individual(_)) => Ordering::Greater,
            (Self::Literal(a), Self::Literal(b)) => cmp_literal(a, b),
        }
    }
}

impl PartialOrd for QueryValue {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn check_cancelled(token: &CancellationToken) -> Result<(), ReasonerError> {
    if token.is_cancelled() {
        Err(ReasonerError::Cancelled)
    } else {
        Ok(())
    }
}

fn validate_role(
    interner: &sroiq_syntax::Interner,
    role: Role,
    context: &str,
) -> Result<(), ReasonerError> {
    if let Some(name) = role.name()
        && !interner.is_public_role(name)
    {
        return Err(ReasonerError::InvalidArgument(format!(
            "{context}: unknown or private role id {}",
            name.as_u32()
        )));
    }
    Ok(())
}

fn validate_data_property(
    interner: &sroiq_syntax::Interner,
    property: DataPropertyName,
    context: &str,
) -> Result<(), ReasonerError> {
    if (property.as_u32() as usize) >= interner.data_property_count() {
        return Err(ReasonerError::InvalidArgument(format!(
            "{context}: unknown data property id {}",
            property.as_u32()
        )));
    }
    Ok(())
}

fn collect_concept_literals(concept: &Concept, out: &mut Vec<Literal>) {
    match concept {
        Concept::DataHasValue(_, lit) => out.push(lit.clone()),
        Concept::DataSomeValuesFrom(_, dr)
        | Concept::DataAllValuesFrom(_, dr)
        | Concept::DataMinCardinality(_, _, dr)
        | Concept::DataMaxCardinality(_, _, dr) => collect_datarange_literals(dr, out),
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => collect_concept_literals(inner, out),
        Concept::And(parts) | Concept::Or(parts) => {
            for p in parts {
                collect_concept_literals(p, out);
            }
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_) => {}
    }
}

fn collect_datarange_literals(dr: &DataRange, out: &mut Vec<Literal>) {
    match dr {
        DataRange::OneOf(lits) => out.extend(lits.iter().cloned()),
        DataRange::Complement(inner) => collect_datarange_literals(inner, out),
        DataRange::Intersection(parts) | DataRange::Union(parts) => {
            for p in parts {
                collect_datarange_literals(p, out);
            }
        }
        DataRange::Datatype(_) | DataRange::Restriction { .. } => {}
    }
}

/// Per-query evaluation cache so repeated binary/unary checks during
/// backtracking never trigger duplicate tableau invocations.
#[derive(Default)]
struct CqEvalCache {
    related: FxMap<(IndividualName, Role, IndividualName), bool>,
    data_related: FxMap<(IndividualName, DataPropertyName, Literal), bool>,
    same: FxMap<(IndividualName, IndividualName), bool>,
    different: FxMap<(IndividualName, IndividualName), bool>,
    obj_values: FxMap<(IndividualName, Role), BTreeSet<IndividualName>>,
    path_values: FxMap<(IndividualName, SparqlPropertyPath), BTreeSet<IndividualName>>,
    data_values: FxMap<(IndividualName, DataPropertyName), Vec<Literal>>,
    same_set: FxMap<IndividualName, BTreeSet<IndividualName>>,
    instances: FxMap<usize, BTreeSet<IndividualName>>,
}

struct CqExecutor<'a> {
    session: &'a ReasonerSession,
    token: &'a CancellationToken,
    atoms: &'a [QueryAtom],
    distinguished: Vec<QueryVar>,
    ind_vars: BTreeSet<QueryVar>,
    data_vars: BTreeSet<QueryVar>,
    ind_domains: BTreeMap<QueryVar, BTreeSet<IndividualName>>,
    data_domains: BTreeMap<QueryVar, Vec<Literal>>,
    all_individuals: Vec<IndividualName>,
    all_literals: Option<Vec<Literal>>,
    cache: CqEvalCache,
    stop_after_first: bool,
    results: BTreeSet<Vec<(QueryVar, QueryValue)>>,
}

impl<'a> CqExecutor<'a> {
    fn check_related(
        &mut self,
        s: IndividualName,
        r: Role,
        o: IndividualName,
    ) -> Result<bool, ReasonerError> {
        check_cancelled(self.token)?;
        let key = (s, r, o);
        if let Some(&v) = self.cache.related.get(&key) {
            return Ok(v);
        }
        let v = self.session.is_related(s, r, o)?;
        self.cache.related.insert(key, v);
        Ok(v)
    }

    fn check_data_related(
        &mut self,
        s: IndividualName,
        p: DataPropertyName,
        lit: &Literal,
    ) -> Result<bool, ReasonerError> {
        check_cancelled(self.token)?;
        let key = (s, p, lit.clone());
        if let Some(&v) = self.cache.data_related.get(&key) {
            return Ok(v);
        }
        let v = self.session.is_data_related(s, p, lit)?;
        self.cache.data_related.insert(key, v);
        Ok(v)
    }

    fn check_same(&mut self, a: IndividualName, b: IndividualName) -> Result<bool, ReasonerError> {
        check_cancelled(self.token)?;
        if a == b {
            return Ok(true);
        }
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(&v) = self.cache.same.get(&key) {
            return Ok(v);
        }
        let v = self.session.is_same_individual(a, b)?;
        self.cache.same.insert(key, v);
        Ok(v)
    }

    fn check_different(
        &mut self,
        a: IndividualName,
        b: IndividualName,
    ) -> Result<bool, ReasonerError> {
        check_cancelled(self.token)?;
        let key = if a < b { (a, b) } else { (b, a) };
        if let Some(&v) = self.cache.different.get(&key) {
            return Ok(v);
        }
        let v = self.session.is_different_individual(a, b)?;
        self.cache.different.insert(key, v);
        Ok(v)
    }

    fn get_object_values(
        &mut self,
        s: IndividualName,
        r: Role,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        check_cancelled(self.token)?;
        let key = (s, r);
        if let Some(vals) = self.cache.obj_values.get(&key) {
            return Ok(vals.clone());
        }
        let vals = self.session.object_property_values(s, r)?;
        for &o in &vals {
            self.cache.related.insert((s, r, o), true);
        }
        self.cache.obj_values.insert(key, vals.clone());
        Ok(vals)
    }

    fn get_path_values(
        &mut self,
        s: IndividualName,
        path: &SparqlPropertyPath,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        check_cancelled(self.token)?;
        let key = (s, path.clone());
        if let Some(vals) = self.cache.path_values.get(&key) {
            return Ok(vals.clone());
        }
        let vals = self.eval_path_from(s, path)?;
        self.cache.path_values.insert(key, vals.clone());
        Ok(vals)
    }

    fn eval_path_from(
        &mut self,
        start: IndividualName,
        path: &SparqlPropertyPath,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        check_cancelled(self.token)?;
        // Zero-copy Phase 2 CSR fast path for property path traversal over `RlProgram`
        // (avoids cloning `BTreeSet`s on every BFS hop).
        if let Some(rl) = self.session.rl_program_if_exact(Some(self.token))?
            && !rl.is_inconsistent()
        {
            let interner = self.session.compiled().source_ontology.interner();
            let start_rep = rl.canonical_individual(start).as_u32();
            let reached_reps = eval_path_csr_reps(rl, interner, start_rep, path, self.token)?;
            let has_equiv = !rl.is_equiv_empty();
            let mut out = BTreeSet::new();
            for rep_raw in reached_reps {
                let rep = IndividualName::from_raw(rep_raw);
                if has_equiv {
                    for m in rl.equiv_named_members(rep) {
                        out.insert(m);
                    }
                } else if interner.is_named_individual(rep) {
                    out.insert(rep);
                }
            }
            return Ok(out);
        }
        self.eval_path_from_general(start, path)
    }

    fn eval_path_from_general(
        &mut self,
        start: IndividualName,
        path: &SparqlPropertyPath,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        check_cancelled(self.token)?;
        match path {
            SparqlPropertyPath::Role(r) => self.get_object_values(start, *r),
            SparqlPropertyPath::Inverse(inner) => match inner.as_ref() {
                SparqlPropertyPath::NegatedPropertySet(excluded) => {
                    // Inverse of negated property set: all `o` with `r(o, start)` for `r ∉ excluded`.
                    let interner = self.session.compiled().source_ontology.interner();
                    let excl: FxSet<RoleName> = excluded.iter().copied().collect();
                    let mut out = BTreeSet::new();
                    for raw in 0..interner.role_count() {
                        let rn = RoleName::from_raw(raw as u32);
                        if interner.is_public_role(rn) && !excl.contains(&rn) {
                            out.extend(self.get_object_values(start, Role::Inverse(rn))?);
                        }
                    }
                    Ok(out)
                }
                other => self.eval_path_from_general(start, &other.invert()),
            },
            SparqlPropertyPath::Sequence(a, b) => {
                let mids = self.eval_path_from_general(start, a)?;
                let mut out = BTreeSet::new();
                for mid in mids {
                    out.extend(self.eval_path_from_general(mid, b)?);
                }
                Ok(out)
            }
            SparqlPropertyPath::Alternative(a, b) => {
                let mut out = self.eval_path_from_general(start, a)?;
                out.extend(self.eval_path_from_general(start, b)?);
                Ok(out)
            }
            SparqlPropertyPath::ZeroOrOne(inner) => {
                let mut out = self.eval_path_from_general(start, inner)?;
                out.insert(start);
                Ok(out)
            }
            SparqlPropertyPath::OneOrMore(inner) => {
                let mut reached = BTreeSet::new();
                let mut queue = VecDeque::new();
                for next in self.eval_path_from_general(start, inner)? {
                    if reached.insert(next) {
                        queue.push_back(next);
                    }
                }
                while let Some(cur) = queue.pop_front() {
                    check_cancelled(self.token)?;
                    for next in self.eval_path_from_general(cur, inner)? {
                        if reached.insert(next) {
                            queue.push_back(next);
                        }
                    }
                }
                Ok(reached)
            }
            SparqlPropertyPath::ZeroOrMore(inner) => {
                let mut reached = BTreeSet::new();
                let mut queue = VecDeque::new();
                reached.insert(start);
                queue.push_back(start);
                while let Some(cur) = queue.pop_front() {
                    check_cancelled(self.token)?;
                    for next in self.eval_path_from_general(cur, inner)? {
                        if reached.insert(next) {
                            queue.push_back(next);
                        }
                    }
                }
                Ok(reached)
            }
            SparqlPropertyPath::NegatedPropertySet(excluded) => {
                let interner = self.session.compiled().source_ontology.interner();
                let excl: FxSet<RoleName> = excluded.iter().copied().collect();
                let mut out = BTreeSet::new();
                for raw in 0..interner.role_count() {
                    let rn = RoleName::from_raw(raw as u32);
                    if interner.is_public_role(rn) && !excl.contains(&rn) {
                        out.extend(self.get_object_values(start, Role::Atomic(rn))?);
                    }
                }
                Ok(out)
            }
        }
    }

    fn get_data_values(
        &mut self,
        s: IndividualName,
        p: DataPropertyName,
    ) -> Result<Vec<Literal>, ReasonerError> {
        check_cancelled(self.token)?;
        let key = (s, p);
        if let Some(vals) = self.cache.data_values.get(&key) {
            return Ok(vals.clone());
        }
        let vals = self.session.data_property_values(s, p)?;
        for lit in &vals {
            self.cache.data_related.insert((s, p, lit.clone()), true);
        }
        self.cache.data_values.insert(key, vals.clone());
        Ok(vals)
    }

    fn get_same_set(
        &mut self,
        a: IndividualName,
    ) -> Result<BTreeSet<IndividualName>, ReasonerError> {
        check_cancelled(self.token)?;
        if let Some(vals) = self.cache.same_set.get(&a) {
            return Ok(vals.clone());
        }
        let vals = self.session.same_individuals(a)?;
        for &b in &vals {
            let key = if a < b { (a, b) } else { (b, a) };
            self.cache.same.insert(key, true);
        }
        self.cache.same_set.insert(a, vals.clone());
        Ok(vals)
    }

    fn known_literals(&mut self) -> Vec<Literal> {
        if let Some(lits) = &self.all_literals {
            return lits.clone();
        }
        let mut lits = Vec::new();
        for (_, axiom) in self.session.compiled().source_ontology.axioms() {
            match axiom {
                Axiom::DataPropertyAssertion(_, _, lit)
                | Axiom::NegativeDataPropertyAssertion(_, _, lit) => lits.push(lit.clone()),
                Axiom::ClassAssertion(c, _)
                | Axiom::ObjectPropertyDomain(_, c)
                | Axiom::ObjectPropertyRange(_, c)
                | Axiom::DataPropertyDomain(_, c)
                | Axiom::HasKey(c, _, _) => collect_concept_literals(c, &mut lits),
                Axiom::SubClassOf(a, b) => {
                    collect_concept_literals(a, &mut lits);
                    collect_concept_literals(b, &mut lits);
                }
                Axiom::EquivalentClasses(cs) | Axiom::DisjointClasses(cs) => {
                    for c in cs {
                        collect_concept_literals(c, &mut lits);
                    }
                }
                Axiom::DataPropertyRange(_, dr) | Axiom::DatatypeDefinition(_, dr) => {
                    collect_datarange_literals(dr, &mut lits);
                }
                _ => {}
            }
        }
        lits.sort_by(cmp_literal);
        lits.dedup();
        self.all_literals = Some(lits.clone());
        lits
    }

    fn resolve_ind(
        term: IndividualTerm,
        env: &FxMap<QueryVar, QueryValue>,
    ) -> Option<IndividualName> {
        match term {
            IndividualTerm::Constant(ind) => Some(ind),
            IndividualTerm::Var(v) => match env.get(&v) {
                Some(QueryValue::Individual(ind)) => Some(*ind),
                _ => None,
            },
        }
    }

    fn resolve_data<'b>(
        term: &'b DataTerm,
        env: &'b FxMap<QueryVar, QueryValue>,
    ) -> Option<&'b Literal> {
        match term {
            DataTerm::Constant(lit) => Some(lit),
            DataTerm::Var(v) => match env.get(v) {
                Some(QueryValue::Literal(lit)) => Some(lit),
                _ => None,
            },
        }
    }

    /// Evaluate a fully-bound atom. Returns `Ok(None)` if the atom still has an
    /// unbound variable, or `Ok(Some(bool))` if all of its terms are bound.
    fn eval_bound_atom(
        &mut self,
        atom_idx: usize,
        env: &FxMap<QueryVar, QueryValue>,
    ) -> Result<Option<bool>, ReasonerError> {
        match &self.atoms[atom_idx] {
            QueryAtom::Class(concept, term) => {
                let Some(ind) = Self::resolve_ind(*term, env) else {
                    return Ok(None);
                };
                if let Some(inst_set) = self.cache.instances.get(&atom_idx) {
                    return Ok(Some(inst_set.contains(&ind)));
                }
                check_cancelled(self.token)?;
                Ok(Some(self.session.is_instance_of(ind, concept)?))
            }
            QueryAtom::ObjectProperty(role, s_term, o_term) => {
                let (Some(s), Some(o)) = (
                    Self::resolve_ind(*s_term, env),
                    Self::resolve_ind(*o_term, env),
                ) else {
                    return Ok(None);
                };
                Ok(Some(self.check_related(s, *role, o)?))
            }
            QueryAtom::PropertyPath(path, s_term, o_term) => {
                let (Some(s), Some(o)) = (
                    Self::resolve_ind(*s_term, env),
                    Self::resolve_ind(*o_term, env),
                ) else {
                    return Ok(None);
                };
                // Bidirectional zero-copy CSR reachability fast path for bound-bound
                // `p+` / `p*` paths over RL-exact graphs!
                if matches!(
                    path,
                    SparqlPropertyPath::OneOrMore(_) | SparqlPropertyPath::ZeroOrMore(_)
                ) && let Some(rl) = self.session.rl_program_if_exact(Some(self.token))?
                    && !rl.is_inconsistent()
                {
                    let interner = self.session.compiled().source_ontology.interner();
                    let s_rep = rl.canonical_individual(s).as_u32();
                    let o_rep = rl.canonical_individual(o).as_u32();
                    let reached =
                        check_path_csr_bidirectional(rl, interner, s_rep, o_rep, path, self.token)?;
                    return Ok(Some(reached));
                }
                let p = path.clone();
                let vals = self.get_path_values(s, &p)?;
                Ok(Some(vals.contains(&o)))
            }
            QueryAtom::DataProperty(prop, s_term, d_term) => {
                let (Some(s), Some(lit)) = (
                    Self::resolve_ind(*s_term, env),
                    Self::resolve_data(d_term, env),
                ) else {
                    return Ok(None);
                };
                let lit = lit.clone();
                Ok(Some(self.check_data_related(s, *prop, &lit)?))
            }
            QueryAtom::SameAs(a_term, b_term) => {
                let (Some(a), Some(b)) = (
                    Self::resolve_ind(*a_term, env),
                    Self::resolve_ind(*b_term, env),
                ) else {
                    return Ok(None);
                };
                Ok(Some(self.check_same(a, b)?))
            }
            QueryAtom::DifferentFrom(a_term, b_term) => {
                let (Some(a), Some(b)) = (
                    Self::resolve_ind(*a_term, env),
                    Self::resolve_ind(*b_term, env),
                ) else {
                    return Ok(None);
                };
                Ok(Some(self.check_different(a, b)?))
            }
        }
    }

    fn intersect_ind_domain(
        &mut self,
        var: QueryVar,
        candidates: BTreeSet<IndividualName>,
    ) -> bool {
        match self.ind_domains.get_mut(&var) {
            Some(existing) => {
                existing.retain(|ind| candidates.contains(ind));
                !existing.is_empty()
            }
            None => {
                let non_empty = !candidates.is_empty();
                self.ind_domains.insert(var, candidates);
                non_empty
            }
        }
    }

    fn intersect_data_domain(&mut self, var: QueryVar, mut candidates: Vec<Literal>) -> bool {
        candidates.sort_by(cmp_literal);
        candidates.dedup();
        match self.data_domains.get_mut(&var) {
            Some(existing) => {
                existing.retain(|lit| candidates.contains(lit));
                !existing.is_empty()
            }
            None => {
                let non_empty = !candidates.is_empty();
                self.data_domains.insert(var, candidates);
                non_empty
            }
        }
    }

    /// Pre-evaluate ground atoms and shrink variable domains using unary
    /// `Class` atoms and single-variable grounded binary atoms.
    fn preprocess(&mut self) -> Result<bool, ReasonerError> {
        let empty_env = FxMap::default();
        // 1. Evaluate all ground atoms first.
        for idx in 0..self.atoms.len() {
            if let Some(holds) = self.eval_bound_atom(idx, &empty_env)?
                && !holds
            {
                return Ok(false);
            }
        }

        // 2. Shrink domains from unary Class atoms and grounded binary atoms.
        for idx in 0..self.atoms.len() {
            check_cancelled(self.token)?;
            match &self.atoms[idx] {
                QueryAtom::Class(concept, IndividualTerm::Var(v)) => {
                    let insts: BTreeSet<IndividualName> = self
                        .session
                        .instances_of_with_cancel(concept, self.token)?
                        .into_iter()
                        .collect();
                    self.cache.instances.insert(idx, insts.clone());
                    if !self.intersect_ind_domain(*v, insts) {
                        return Ok(false);
                    }
                }
                QueryAtom::ObjectProperty(
                    role,
                    IndividualTerm::Constant(s),
                    IndividualTerm::Var(v),
                ) => {
                    let vals = self.get_object_values(*s, *role)?;
                    if !self.intersect_ind_domain(*v, vals) {
                        return Ok(false);
                    }
                }
                QueryAtom::ObjectProperty(
                    role,
                    IndividualTerm::Var(v),
                    IndividualTerm::Constant(o),
                ) => {
                    let vals = self.get_object_values(*o, role.invert())?;
                    if !self.intersect_ind_domain(*v, vals) {
                        return Ok(false);
                    }
                }
                QueryAtom::PropertyPath(
                    path,
                    IndividualTerm::Constant(s),
                    IndividualTerm::Var(v),
                ) => {
                    let p = path.clone();
                    let vals = self.get_path_values(*s, &p)?;
                    if !self.intersect_ind_domain(*v, vals) {
                        return Ok(false);
                    }
                }
                QueryAtom::PropertyPath(
                    path,
                    IndividualTerm::Var(v),
                    IndividualTerm::Constant(o),
                ) => {
                    let inv = path.invert();
                    let vals = self.get_path_values(*o, &inv)?;
                    if !self.intersect_ind_domain(*v, vals) {
                        return Ok(false);
                    }
                }
                QueryAtom::SameAs(IndividualTerm::Constant(a), IndividualTerm::Var(v))
                | QueryAtom::SameAs(IndividualTerm::Var(v), IndividualTerm::Constant(a)) => {
                    let vals = self.get_same_set(*a)?;
                    if !self.intersect_ind_domain(*v, vals) {
                        return Ok(false);
                    }
                }
                QueryAtom::DataProperty(prop, IndividualTerm::Constant(s), DataTerm::Var(v)) => {
                    let vals = self.get_data_values(*s, *prop)?;
                    if !self.intersect_data_domain(*v, vals) {
                        return Ok(false);
                    }
                }
                _ => {}
            }
        }

        // 3. Batch-prewarm `DataProperty(prop, ?s, ...)` across all remaining
        // candidate subjects for `?s` in a single multi-subject batch denial
        // pass, and tighten `?s`'s domain to subjects that actually satisfy
        // the atom.
        let mut batched_data_props: Vec<(DataPropertyName, QueryVar, Option<Literal>)> = Vec::new();
        for atom in self.atoms {
            if let QueryAtom::DataProperty(prop, IndividualTerm::Var(s_var), d_term) = atom {
                let const_lit = match d_term {
                    DataTerm::Constant(lit) => Some(lit.clone()),
                    DataTerm::Var(_) => None,
                };
                batched_data_props.push((*prop, *s_var, const_lit));
            }
        }
        for (prop, s_var, const_lit) in batched_data_props {
            check_cancelled(self.token)?;
            let subjects: Vec<IndividualName> = match self.ind_domains.get(&s_var) {
                Some(dom) => dom.iter().copied().collect(),
                None => self.all_individuals.clone(),
            };
            if subjects.is_empty() {
                return Ok(false);
            }
            let batch = self
                .session
                .data_property_values_batch(&subjects, prop, Some(self.token))?;
            let mut matching_subjects = BTreeSet::new();
            for (s, vals) in batch {
                let matches_const = match &const_lit {
                    Some(target) => vals.contains(target),
                    None => !vals.is_empty(),
                };
                if matches_const {
                    matching_subjects.insert(s);
                }
                for lit in &vals {
                    self.cache.data_related.insert((s, prop, lit.clone()), true);
                }
                self.cache.data_values.insert((s, prop), vals);
            }
            if !self.intersect_ind_domain(s_var, matching_subjects) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Select the next unbound variable and its candidate values using the
    /// Minimum Remaining Values (MRV) heuristic, preferring tightly constrained
    /// neighbors of already-bound variables.
    fn pick_next_var(
        &mut self,
        env: &FxMap<QueryVar, QueryValue>,
    ) -> Result<Option<(QueryVar, Vec<QueryValue>)>, ReasonerError> {
        let mut best: Option<(QueryVar, Vec<QueryValue>)> = None;

        fn update_best(
            best: &mut Option<(QueryVar, Vec<QueryValue>)>,
            var: QueryVar,
            cands: Vec<QueryValue>,
        ) {
            let better = match best {
                None => true,
                Some((best_var, best_cands)) => {
                    cands.len() < best_cands.len()
                        || (cands.len() == best_cands.len() && var < *best_var)
                }
            };
            if better {
                *best = Some((var, cands));
            }
        }

        // 1. Try expanding unbound variables adjacent to already-bound terms.
        for idx in 0..self.atoms.len() {
            match &self.atoms[idx] {
                QueryAtom::ObjectProperty(role, s_term, o_term) => {
                    match (
                        Self::resolve_ind(*s_term, env),
                        Self::resolve_ind(*o_term, env),
                    ) {
                        (Some(s), None) => {
                            if let IndividualTerm::Var(v) = *o_term {
                                let mut vals = self.get_object_values(s, *role)?;
                                if let Some(dom) = self.ind_domains.get(&v) {
                                    vals.retain(|ind| dom.contains(ind));
                                }
                                let cands: Vec<QueryValue> =
                                    vals.into_iter().map(QueryValue::Individual).collect();
                                let empty = cands.is_empty();
                                update_best(&mut best, v, cands);
                                if empty {
                                    return Ok(best);
                                }
                            }
                        }
                        (None, Some(o)) => {
                            if let IndividualTerm::Var(v) = *s_term {
                                let mut vals = self.get_object_values(o, role.invert())?;
                                if let Some(dom) = self.ind_domains.get(&v) {
                                    vals.retain(|ind| dom.contains(ind));
                                }
                                let cands: Vec<QueryValue> =
                                    vals.into_iter().map(QueryValue::Individual).collect();
                                let empty = cands.is_empty();
                                update_best(&mut best, v, cands);
                                if empty {
                                    return Ok(best);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                QueryAtom::PropertyPath(path, s_term, o_term) => {
                    match (
                        Self::resolve_ind(*s_term, env),
                        Self::resolve_ind(*o_term, env),
                    ) {
                        (Some(s), None) => {
                            if let IndividualTerm::Var(v) = *o_term {
                                let p = path.clone();
                                let mut vals = self.get_path_values(s, &p)?;
                                if let Some(dom) = self.ind_domains.get(&v) {
                                    vals.retain(|ind| dom.contains(ind));
                                }
                                let cands: Vec<QueryValue> =
                                    vals.into_iter().map(QueryValue::Individual).collect();
                                let empty = cands.is_empty();
                                update_best(&mut best, v, cands);
                                if empty {
                                    return Ok(best);
                                }
                            }
                        }
                        (None, Some(o)) => {
                            if let IndividualTerm::Var(v) = *s_term {
                                let inv = path.invert();
                                let mut vals = self.get_path_values(o, &inv)?;
                                if let Some(dom) = self.ind_domains.get(&v) {
                                    vals.retain(|ind| dom.contains(ind));
                                }
                                let cands: Vec<QueryValue> =
                                    vals.into_iter().map(QueryValue::Individual).collect();
                                let empty = cands.is_empty();
                                update_best(&mut best, v, cands);
                                if empty {
                                    return Ok(best);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                QueryAtom::SameAs(a_term, b_term) => {
                    match (
                        Self::resolve_ind(*a_term, env),
                        Self::resolve_ind(*b_term, env),
                    ) {
                        (Some(a), None) => {
                            if let IndividualTerm::Var(v) = *b_term {
                                let mut vals = self.get_same_set(a)?;
                                if let Some(dom) = self.ind_domains.get(&v) {
                                    vals.retain(|ind| dom.contains(ind));
                                }
                                let cands: Vec<QueryValue> =
                                    vals.into_iter().map(QueryValue::Individual).collect();
                                let empty = cands.is_empty();
                                update_best(&mut best, v, cands);
                                if empty {
                                    return Ok(best);
                                }
                            }
                        }
                        (None, Some(b)) => {
                            if let IndividualTerm::Var(v) = *a_term {
                                let mut vals = self.get_same_set(b)?;
                                if let Some(dom) = self.ind_domains.get(&v) {
                                    vals.retain(|ind| dom.contains(ind));
                                }
                                let cands: Vec<QueryValue> =
                                    vals.into_iter().map(QueryValue::Individual).collect();
                                let empty = cands.is_empty();
                                update_best(&mut best, v, cands);
                                if empty {
                                    return Ok(best);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                QueryAtom::DataProperty(prop, s_term, d_term) => {
                    if let (Some(s), DataTerm::Var(v)) = (Self::resolve_ind(*s_term, env), d_term)
                        && !env.contains_key(v)
                    {
                        let mut vals = self.get_data_values(s, *prop)?;
                        if let Some(dom) = self.data_domains.get(v) {
                            vals.retain(|lit| dom.contains(lit));
                        }
                        let cands: Vec<QueryValue> =
                            vals.into_iter().map(QueryValue::Literal).collect();
                        let empty = cands.is_empty();
                        update_best(&mut best, *v, cands);
                        if empty {
                            return Ok(best);
                        }
                    }
                }
                _ => {}
            }
        }

        // 2. Also consider pre-computed unary domains for unbound individual vars.
        // Check domain cardinality BEFORE materializing `Vec<QueryValue>` so
        // binding one variable with a small adjacency list never copies O(N)
        // unary domains on every backtracking step (eliminates O(N^2) on cyclic
        // joins such as LUBM-Q9).
        for &v in &self.ind_vars {
            if env.contains_key(&v) {
                continue;
            }
            if let Some(dom) = self.ind_domains.get(&v) {
                let dom_len = dom.len();
                let better = match &best {
                    None => true,
                    Some((best_var, best_cands)) => {
                        dom_len < best_cands.len()
                            || (dom_len == best_cands.len() && v < *best_var)
                    }
                };
                if better {
                    let cands: Vec<QueryValue> =
                        dom.iter().copied().map(QueryValue::Individual).collect();
                    best = Some((v, cands));
                }
            } else if best.is_none() {
                let cands: Vec<QueryValue> = self
                    .all_individuals
                    .iter()
                    .copied()
                    .map(QueryValue::Individual)
                    .collect();
                update_best(&mut best, v, cands);
            }
        }

        if best.is_some() {
            return Ok(best);
        }

        // 3. Fallback: unbound data variables (only when no individual vars remain).
        let unbound_data: Vec<QueryVar> = self
            .data_vars
            .iter()
            .copied()
            .filter(|v| !env.contains_key(v))
            .collect();
        for v in unbound_data {
            let lits = match self.data_domains.get(&v) {
                Some(dom) => dom.clone(),
                None => self.known_literals(),
            };
            let cands: Vec<QueryValue> = lits.into_iter().map(QueryValue::Literal).collect();
            update_best(&mut best, v, cands);
        }

        Ok(best)
    }

    fn backtrack(
        &mut self,
        env: &mut FxMap<QueryVar, QueryValue>,
        verified: &mut Vec<bool>,
    ) -> Result<(), ReasonerError> {
        check_cancelled(self.token)?;
        if self.stop_after_first && !self.results.is_empty() {
            return Ok(());
        }

        // Verify any newly-bound atoms.
        let mut newly_verified = Vec::new();
        for idx in 0..self.atoms.len() {
            if verified[idx] {
                continue;
            }
            if let Some(holds) = self.eval_bound_atom(idx, env)? {
                if !holds {
                    for prev in newly_verified {
                        verified[prev] = false;
                    }
                    return Ok(());
                }
                verified[idx] = true;
                newly_verified.push(idx);
            }
        }

        // If all variables are bound, record the projected answer row.
        let total_vars = self.ind_vars.len() + self.data_vars.len();
        if env.len() == total_vars {
            let mut row: Vec<(QueryVar, QueryValue)> = self
                .distinguished
                .iter()
                .map(|&v| (v, env[&v].clone()))
                .collect();
            row.sort_by_key(|(v, _)| *v);
            self.results.insert(row);
            for prev in newly_verified {
                verified[prev] = false;
            }
            return Ok(());
        }

        if let Some((var, candidates)) = self.pick_next_var(env)? {
            for val in candidates {
                check_cancelled(self.token)?;
                env.insert(var, val);
                self.backtrack(env, verified)?;
                env.swap_remove(&var);
                if self.stop_after_first && !self.results.is_empty() {
                    break;
                }
            }
        }

        for prev in newly_verified {
            verified[prev] = false;
        }
        Ok(())
    }
}

impl ReasonerSession {
    /// Answer a conjunctive query (SPARQL Basic Graph Pattern) over the
    /// inferred SROIQ knowledge graph.
    ///
    /// Returns deduplicated variable bindings projected onto
    /// `query.distinguished` in deterministic sorted order.
    pub fn answer_conjunctive_query(
        &self,
        query: &ConjunctiveQuery,
    ) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
        let token = CancellationToken::new();
        self.answer_conjunctive_query_with_cancel(query, &token)
    }

    /// Cooperative-cancellation variant of
    /// [`ReasonerSession::answer_conjunctive_query`].
    pub fn answer_conjunctive_query_with_cancel(
        &self,
        query: &ConjunctiveQuery,
        token: &CancellationToken,
    ) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
        self.run_conjunctive_query(query, token, false)
    }

    /// Evaluate a boolean (`ASK`) conjunctive query: returns `true` iff there
    /// exists at least one satisfying binding of the query variables.
    pub fn ask_conjunctive_query(&self, query: &ConjunctiveQuery) -> Result<bool, ReasonerError> {
        let token = CancellationToken::new();
        self.ask_conjunctive_query_with_cancel(query, &token)
    }

    /// Cooperative-cancellation variant of
    /// [`ReasonerSession::ask_conjunctive_query`].
    pub fn ask_conjunctive_query_with_cancel(
        &self,
        query: &ConjunctiveQuery,
        token: &CancellationToken,
    ) -> Result<bool, ReasonerError> {
        Ok(!self.run_conjunctive_query(query, token, true)?.is_empty())
    }

    fn run_conjunctive_query(
        &self,
        query: &ConjunctiveQuery,
        token: &CancellationToken,
        stop_after_first: bool,
    ) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
        self.run_conjunctive_query_with_domains(query, token, stop_after_first, None)
    }

    fn run_conjunctive_query_with_domains(
        &self,
        query: &ConjunctiveQuery,
        token: &CancellationToken,
        stop_after_first: bool,
        initial_ind_domains: Option<&BTreeMap<QueryVar, BTreeSet<IndividualName>>>,
    ) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
        check_cancelled(token)?;
        let interner = self.compiled().source_ontology.interner();

        // 1. Validate all query symbols and collect variable typing.
        let mut ind_vars = BTreeSet::new();
        let mut data_vars = BTreeSet::new();
        let record_ind = |term: IndividualTerm,
                          ind_vars: &mut BTreeSet<QueryVar>,
                          ctx: &str|
         -> Result<(), ReasonerError> {
            match term {
                IndividualTerm::Var(v) => {
                    ind_vars.insert(v);
                    Ok(())
                }
                IndividualTerm::Constant(ind) => validate_query_individual(interner, ind, ctx),
            }
        };

        for atom in &query.atoms {
            match atom {
                QueryAtom::Class(concept, term) => {
                    validate_query_concept(interner, concept, "conjunctive query concept")?;
                    record_ind(*term, &mut ind_vars, "conjunctive query class term")?;
                }
                QueryAtom::ObjectProperty(role, s, o) => {
                    validate_role(interner, *role, "conjunctive query role")?;
                    record_ind(*s, &mut ind_vars, "conjunctive query subject")?;
                    record_ind(*o, &mut ind_vars, "conjunctive query object")?;
                }
                QueryAtom::PropertyPath(path, s, o) => {
                    path.validate_roles(interner)?;
                    record_ind(*s, &mut ind_vars, "conjunctive query path subject")?;
                    record_ind(*o, &mut ind_vars, "conjunctive query path object")?;
                }
                QueryAtom::DataProperty(prop, s, d) => {
                    validate_data_property(interner, *prop, "conjunctive query data property")?;
                    record_ind(*s, &mut ind_vars, "conjunctive query data subject")?;
                    if let DataTerm::Var(v) = d {
                        data_vars.insert(*v);
                    }
                }
                QueryAtom::SameAs(a, b) | QueryAtom::DifferentFrom(a, b) => {
                    record_ind(*a, &mut ind_vars, "conjunctive query lhs")?;
                    record_ind(*b, &mut ind_vars, "conjunctive query rhs")?;
                }
            }
        }

        if let Some(&mixed) = ind_vars.intersection(&data_vars).next() {
            return Err(ReasonerError::InvalidArgument(format!(
                "conjunctive query variable ?{} used as both individual and data variable",
                mixed.0
            )));
        }

        let mut distinguished: Vec<QueryVar> = Vec::new();
        let mut seen_dist = BTreeSet::new();
        for &v in &query.distinguished {
            if !ind_vars.contains(&v) && !data_vars.contains(&v) {
                return Err(ReasonerError::InvalidArgument(format!(
                    "conjunctive query distinguished variable ?{} does not appear in any atom",
                    v.0
                )));
            }
            if seen_dist.insert(v) {
                distinguished.push(v);
            }
        }

        // 2. Check ontology consistency.
        match self.check_consistency() {
            Consistency::Unknown => return Err(ReasonerError::IncompleteReasoning),
            Consistency::Inconsistent if distinguished.is_empty() => {
                // Ex falso quodlibet: an inconsistent ontology entails every
                // boolean query, even when no named individuals exist.
                return Ok(vec![BTreeMap::new()]);
            }
            Consistency::Consistent | Consistency::Inconsistent => {}
        }

        // Empty query is trivially satisfied by the empty substitution.
        if query.atoms.is_empty() {
            return Ok(vec![BTreeMap::new()]);
        }

        // Zero-copy Phase 2 CSR fast path for ALL pure-individual RL BGPs
        // (both acyclic star/chain/single-atom queries AND cyclic triangles/cliques,
        // with exact `owl:sameAs` canonical expansion).
        if initial_ind_domains.is_none()
            && let Some(rows) = super::wcoj::try_evaluate_rl_csr(
                self,
                &query.atoms,
                &distinguished,
                stop_after_first,
                token,
            )?
        {
            return Ok(rows
                .into_iter()
                .map(|row| row.into_iter().collect())
                .collect());
        }

        // Dispatch cyclic pure-individual BGPs (e.g. triangles, LUBM-Q9,
        // cliques) on non-RL ontologies to Worst-Case Optimal Leapfrog Triejoin.
        if initial_ind_domains.is_none() && super::wcoj::is_cyclic_wcoj_eligible(&query.atoms) {
            let rows = super::wcoj::evaluate_wcoj(
                self,
                &query.atoms,
                &distinguished,
                stop_after_first,
                token,
            )?;
            return Ok(rows
                .into_iter()
                .map(|row| row.into_iter().collect())
                .collect());
        }

        let all_individuals: Vec<IndividualName> = (0..interner.individual_count())
            .map(|raw| IndividualName::from_raw(raw as u32))
            .filter(|&ind| interner.is_named_individual(ind))
            .collect();

        let mut seeded_ind_domains: BTreeMap<QueryVar, BTreeSet<IndividualName>> = BTreeMap::new();
        if let Some(doms) = initial_ind_domains {
            for (&var, vals) in doms {
                if ind_vars.contains(&var) {
                    if vals.is_empty() {
                        return Ok(Vec::new());
                    }
                    seeded_ind_domains.insert(var, vals.clone());
                }
            }
        }

        let mut executor = CqExecutor {
            session: self,
            token,
            atoms: &query.atoms,
            distinguished,
            ind_vars,
            data_vars,
            ind_domains: seeded_ind_domains,
            data_domains: BTreeMap::new(),
            all_individuals,
            all_literals: None,
            cache: CqEvalCache::default(),
            stop_after_first,
            results: BTreeSet::new(),
        };

        if !executor.preprocess()? {
            return Ok(Vec::new());
        }

        let mut env = FxMap::default();
        let mut verified = vec![false; query.atoms.len()];
        executor.backtrack(&mut env, &mut verified)?;

        Ok(executor
            .results
            .into_iter()
            .map(|row| row.into_iter().collect())
            .collect())
    }
}

// ---------------------------------------------------------------------------
// Extended SPARQL-OWL 2 DL Algebra: FILTER, OPTIONAL, UNION, ORDER BY, LIMIT
// ---------------------------------------------------------------------------

/// An operand in a [`QueryFilter`] expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FilterExpr {
    /// Reference to a bound query variable.
    Var(QueryVar),
    /// Constant individual or literal value.
    Value(QueryValue),
    /// Nested scalar expression (e.g. `?a + ?b`, `STRLEN(?s)`).
    Expr(Box<ValueExpr>),
}

/// Scalar expression evaluated over a query binding row (`BIND (expr AS ?v)`,
/// `SELECT (expr AS ?v)`, and aggregate inputs).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValueExpr {
    /// Reference to a bound query variable.
    Var(QueryVar),
    /// Constant individual or literal value.
    Value(QueryValue),
    /// Numeric addition (`a + b`).
    Add(Box<ValueExpr>, Box<ValueExpr>),
    /// Numeric subtraction (`a - b`).
    Sub(Box<ValueExpr>, Box<ValueExpr>),
    /// Numeric multiplication (`a * b`).
    Mul(Box<ValueExpr>, Box<ValueExpr>),
    /// Numeric division (`a / b`).
    Div(Box<ValueExpr>, Box<ValueExpr>),
    /// Unary numeric negation (`-a`).
    Neg(Box<ValueExpr>),
    /// `ABS(e)` — absolute numeric value.
    Abs(Box<ValueExpr>),
    /// `ROUND(e)` — nearest integer.
    Round(Box<ValueExpr>),
    /// `CEIL(e)` — ceiling integer.
    Ceil(Box<ValueExpr>),
    /// `FLOOR(e)` — floor integer.
    Floor(Box<ValueExpr>),
    /// `STR(e)` — lexical form of a literal or IRI string of an individual.
    Str(Box<ValueExpr>),
    /// `LANG(e)` — language tag of a language-tagged literal, or `""`.
    Lang(Box<ValueExpr>),
    /// `DATATYPE(e)` — datatype IRI of a literal as a string.
    Datatype(Box<ValueExpr>),
    /// `LCASE(e)` — lowercase string.
    LCase(Box<ValueExpr>),
    /// `UCASE(e)` — uppercase string.
    UCase(Box<ValueExpr>),
    /// `STRLEN(e)` — Unicode character count as `xsd:integer`.
    StrLen(Box<ValueExpr>),
    /// `SUBSTR(s, start [, length])` — 1-based Unicode substring.
    SubStr {
        text: Box<ValueExpr>,
        start: Box<ValueExpr>,
        length: Option<Box<ValueExpr>>,
    },
    /// `STRBEFORE(s, needle)` — substring preceding first occurrence of `needle`.
    StrBefore(Box<ValueExpr>, Box<ValueExpr>),
    /// `STRAFTER(s, needle)` — substring following first occurrence of `needle`.
    StrAfter(Box<ValueExpr>, Box<ValueExpr>),
    /// `CONCAT(e1, e2, ...)` — string concatenation.
    Concat(Vec<ValueExpr>),
    /// `COALESCE(e1, e2, ...)` — first non-error / bound expression value.
    Coalesce(Vec<ValueExpr>),
    /// `IF(cond, then_expr, else_expr)` — conditional expression.
    If(Box<QueryFilter>, Box<ValueExpr>, Box<ValueExpr>),
}

/// SPARQL 1.1 aggregate operation evaluated over a group of binding rows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AggregateOp {
    /// `COUNT(*)` (`expr == None`) or `COUNT(expr)` (`expr == Some(...)`).
    Count {
        expr: Option<ValueExpr>,
        distinct: bool,
    },
    /// `SUM(expr)` over numeric values.
    Sum { expr: ValueExpr, distinct: bool },
    /// `AVG(expr)` over numeric values.
    Avg { expr: ValueExpr, distinct: bool },
    /// `MIN(expr)` using SPARQL semantic ordering.
    Min { expr: ValueExpr, distinct: bool },
    /// `MAX(expr)` using SPARQL semantic ordering.
    Max { expr: ValueExpr, distinct: bool },
    /// `GROUP_CONCAT(expr ; SEPARATOR=...)` over deterministic sorted values.
    GroupConcat {
        expr: ValueExpr,
        separator: String,
        distinct: bool,
    },
    /// `SAMPLE(expr)` — deterministic first value in the group.
    Sample { expr: ValueExpr, distinct: bool },
}

/// Output variable binding for a single aggregate in `GraphPattern::Group`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AggregateBinding {
    /// Target variable receiving the aggregate result.
    pub var: QueryVar,
    /// Aggregate operation to compute over each group.
    pub op: AggregateOp,
}

/// Boolean filter expression evaluated over a query binding row (`FILTER (...)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QueryFilter {
    /// `lhs = rhs` (numeric-aware for numeric XSD literals).
    Equals(FilterExpr, FilterExpr),
    /// `lhs != rhs`
    NotEquals(FilterExpr, FilterExpr),
    /// `lhs < rhs`
    LessThan(FilterExpr, FilterExpr),
    /// `lhs <= rhs`
    LessOrEqual(FilterExpr, FilterExpr),
    /// `lhs > rhs`
    GreaterThan(FilterExpr, FilterExpr),
    /// `lhs >= rhs`
    GreaterOrEqual(FilterExpr, FilterExpr),
    /// `BOUND(?v)` — true iff `?v` is bound in the current row.
    Bound(QueryVar),
    /// `isIRI(?v)` / `isURI(?v)` — true iff `?v` is bound to an individual.
    IsIri(QueryVar),
    /// `isLiteral(?v)` — true iff `?v` is bound to a literal.
    IsLiteral(QueryVar),
    /// `LANGMATCHES(LANG(?v), tag)` — case-insensitive language-tag prefix match.
    LangMatches { var: QueryVar, tag: String },
    /// `CONTAINS(?v, needle)` — substring match on a literal's lexical form or IRI.
    Contains { var: QueryVar, needle: String },
    /// `STRSTARTS(?v, prefix)` — prefix match on a literal's lexical form or IRI.
    StartsWith { var: QueryVar, prefix: String },
    /// `STRENDS(?v, suffix)` — suffix match on a literal's lexical form or IRI.
    EndsWith { var: QueryVar, suffix: String },
    /// `REGEX(expr, pattern [, flags])` — linear-time Thompson NFA regex match.
    Regex {
        expr: ValueExpr,
        pattern: String,
        flags: Option<String>,
    },
    /// `lhs IN (rhs_1, ..., rhs_k)`.
    In(FilterExpr, Vec<FilterExpr>),
    /// `lhs NOT IN (rhs_1, ..., rhs_k)`.
    NotIn(FilterExpr, Vec<FilterExpr>),
    /// Logical conjunction (`&&`).
    And(Box<QueryFilter>, Box<QueryFilter>),
    /// Logical disjunction (`||`).
    Or(Box<QueryFilter>, Box<QueryFilter>),
    /// Logical negation (`!`).
    Not(Box<QueryFilter>),
    /// Correlated pattern existence check (`FILTER EXISTS { ... }`;
    /// `FILTER NOT EXISTS { ... }` lowers to `Not(Exists(...))`).
    Exists(Box<GraphPattern>),
}

/// Term inside a SPARQL `CONSTRUCT` triple template.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ConstructTerm {
    /// Query variable resolved from each solution row.
    Var(QueryVar),
    /// Constant IRI string.
    Iri(String),
    /// Constant RDF literal.
    Literal(Literal),
}

/// One triple template inside a SPARQL `CONSTRUCT { ... }` block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstructTripleTemplate {
    pub subject: ConstructTerm,
    pub predicate: ConstructTerm,
    pub object: ConstructTerm,
}

/// Concrete RDF triple emitted by [`ReasonerSession::query_sparql_construct`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ConstructTriple {
    /// Subject IRI.
    pub subject: String,
    /// Predicate IRI.
    pub predicate: String,
    /// Object IRI or literal value.
    pub object: ConstructObject,
}

/// Object term of an emitted [`ConstructTriple`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum ConstructObject {
    Iri(String),
    Literal(Literal),
}

/// Sort key for `ORDER BY` solution modifiers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OrderBy {
    /// Variable to order by.
    pub var: QueryVar,
    /// `true` for `DESC(?var)`, `false` for `ASC(?var)`.
    pub descending: bool,
}

/// Named graph selector in a SPARQL 1.1 `GRAPH <iri> { ... }` or
/// `GRAPH ?g { ... }` clause.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GraphTerm {
    /// Fixed named graph IRI (`GRAPH <http://...> { ... }`).
    Iri(String),
    /// Named graph variable (`GRAPH ?g { ... }`).
    Var(QueryVar),
}

/// Composable SPARQL-OWL graph pattern algebra.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GraphPattern {
    /// Basic Graph Pattern (conjunction of SROIQ query atoms).
    Bgp(Vec<QueryAtom>),
    /// Named graph scoped pattern (`GRAPH <iri> { ... }` or `GRAPH ?g { ... }`).
    Graph {
        graph: GraphTerm,
        pattern: Box<GraphPattern>,
    },
    /// Inner join of two graph patterns.
    Join(Box<GraphPattern>, Box<GraphPattern>),
    /// Left-outer join (`OPTIONAL { right }`), with an optional filter
    /// applied to the combined extension.
    LeftJoin {
        left: Box<GraphPattern>,
        right: Box<GraphPattern>,
        filter: Option<QueryFilter>,
    },
    /// Set difference (`left MINUS { right }`, W3C SPARQL 1.1 §8.2).
    Minus {
        left: Box<GraphPattern>,
        right: Box<GraphPattern>,
    },
    /// Disjunctive union (`{ p1 } UNION { p2 } ...`).
    Union(Vec<GraphPattern>),
    /// Filtered graph pattern (`pattern` restricted to rows satisfying `filter`).
    Filter {
        pattern: Box<GraphPattern>,
        filter: QueryFilter,
    },
    /// Inline data table (`VALUES ?x { ... }` or `VALUES (?x ?y) { ... }`).
    Values {
        vars: Vec<QueryVar>,
        rows: Vec<BTreeMap<QueryVar, QueryValue>>,
    },
    /// Computed binding (`BIND (expr AS ?var)` or `SELECT (expr AS ?var)`).
    Extend {
        pattern: Box<GraphPattern>,
        var: QueryVar,
        expr: ValueExpr,
    },
    /// Grouping and aggregation (`GROUP BY ...` with `COUNT`, `SUM`, `AVG`,
    /// `MIN`, `MAX`, `GROUP_CONCAT`, `SAMPLE`).
    Group {
        pattern: Box<GraphPattern>,
        group_vars: Vec<QueryVar>,
        aggregates: Vec<AggregateBinding>,
    },
    /// Nested `SELECT` subquery (`{ SELECT ... WHERE { ... } }`).
    Subquery(Box<SparqlQuery>),
}

/// Result shape and solution modifiers for a [`SparqlQuery`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SparqlQueryKind {
    /// `SELECT` query with projection, `DISTINCT`, `ORDER BY`, `OFFSET`, `LIMIT`.
    Select {
        projected: Vec<QueryVar>,
        distinct: bool,
        order_by: Vec<OrderBy>,
        offset: usize,
        limit: Option<usize>,
    },
    /// Boolean `ASK` query.
    Ask,
}

/// A full SPARQL-OWL 2 DL query (`SELECT` or `ASK`) over an inferred SROIQ
/// knowledge graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SparqlQuery {
    /// `SELECT` (with modifiers) or `ASK`.
    pub kind: SparqlQueryKind,
    /// Algebraic graph pattern (`Bgp`, `Join`, `LeftJoin`/`OPTIONAL`, `Union`, `Filter`).
    pub pattern: GraphPattern,
    /// Human-readable variable names (without leading `?`).
    pub var_names: BTreeMap<QueryVar, String>,
}

/// Result of executing a [`SparqlQuery`] on a [`ReasonerSession`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SparqlResult {
    /// Tabular bindings for a `SELECT` query.
    Solutions {
        /// Ordered projected `(QueryVar, name)` columns.
        vars: Vec<(QueryVar, String)>,
        /// Result binding rows after `FILTER`, `OPTIONAL`, `UNION`, `DISTINCT`,
        /// `ORDER BY`, `OFFSET`, and `LIMIT`.
        rows: Vec<BTreeMap<QueryVar, QueryValue>>,
    },
    /// Boolean result for an `ASK` query.
    Boolean(bool),
}

fn is_integral_datatype(dt: &sroiq_syntax::Datatype) -> bool {
    matches!(
        dt,
        sroiq_syntax::Datatype::Integer
            | sroiq_syntax::Datatype::Int
            | sroiq_syntax::Datatype::Long
            | sroiq_syntax::Datatype::Short
            | sroiq_syntax::Datatype::Byte
            | sroiq_syntax::Datatype::NonNegativeInteger
            | sroiq_syntax::Datatype::PositiveInteger
            | sroiq_syntax::Datatype::NonPositiveInteger
            | sroiq_syntax::Datatype::NegativeInteger
            | sroiq_syntax::Datatype::UnsignedLong
            | sroiq_syntax::Datatype::UnsignedInt
            | sroiq_syntax::Datatype::UnsignedShort
            | sroiq_syntax::Datatype::UnsignedByte
    )
}

fn is_numeric_datatype(dt: &sroiq_syntax::Datatype) -> bool {
    is_integral_datatype(dt)
        || matches!(
            dt,
            sroiq_syntax::Datatype::Decimal
                | sroiq_syntax::Datatype::Double
                | sroiq_syntax::Datatype::Float
        )
}

fn compare_query_values_semantic(
    a: &QueryValue,
    b: &QueryValue,
    interner: &sroiq_syntax::Interner,
) -> Option<Ordering> {
    match (a, b) {
        (QueryValue::Individual(ia), QueryValue::Individual(ib)) => {
            if ia == ib {
                Some(Ordering::Equal)
            } else {
                let sa = interner.resolve_individual(*ia).unwrap_or("");
                let sb = interner.resolve_individual(*ib).unwrap_or("");
                Some(sa.cmp(sb).then_with(|| ia.cmp(ib)))
            }
        }
        (QueryValue::Literal(la), QueryValue::Literal(lb)) => {
            if is_integral_datatype(&la.datatype) && is_integral_datatype(&lb.datatype) {
                if let (Ok(na), Ok(nb)) = (
                    la.lexical.trim().parse::<i128>(),
                    lb.lexical.trim().parse::<i128>(),
                ) {
                    return Some(na.cmp(&nb));
                }
            }
            if is_numeric_datatype(&la.datatype) && is_numeric_datatype(&lb.datatype) {
                if let (Ok(fa), Ok(fb)) = (
                    la.lexical.trim().parse::<f64>(),
                    lb.lexical.trim().parse::<f64>(),
                ) {
                    return fa.partial_cmp(&fb);
                }
            }
            Some(cmp_literal(la, lb))
        }
        _ => None,
    }
}

fn resolve_filter_expr(
    expr: &FilterExpr,
    row: &BTreeMap<QueryVar, QueryValue>,
    interner: &sroiq_syntax::Interner,
) -> Option<QueryValue> {
    match expr {
        FilterExpr::Var(v) => row.get(v).cloned(),
        FilterExpr::Value(val) => Some(val.clone()),
        FilterExpr::Expr(ve) => eval_value_expr(ve, row, interner),
    }
}

fn eval_filter(
    filter: &QueryFilter,
    row: &BTreeMap<QueryVar, QueryValue>,
    interner: &sroiq_syntax::Interner,
) -> bool {
    match filter {
        QueryFilter::Equals(lhs, rhs) => {
            let (Some(a), Some(b)) = (
                resolve_filter_expr(lhs, row, interner),
                resolve_filter_expr(rhs, row, interner),
            ) else {
                return false;
            };
            compare_query_values_semantic(&a, &b, interner) == Some(Ordering::Equal)
        }
        QueryFilter::NotEquals(lhs, rhs) => {
            let (Some(a), Some(b)) = (
                resolve_filter_expr(lhs, row, interner),
                resolve_filter_expr(rhs, row, interner),
            ) else {
                return false;
            };
            compare_query_values_semantic(&a, &b, interner)
                .is_some_and(|ord| ord != Ordering::Equal)
        }
        QueryFilter::LessThan(lhs, rhs) => {
            let (Some(a), Some(b)) = (
                resolve_filter_expr(lhs, row, interner),
                resolve_filter_expr(rhs, row, interner),
            ) else {
                return false;
            };
            compare_query_values_semantic(&a, &b, interner) == Some(Ordering::Less)
        }
        QueryFilter::LessOrEqual(lhs, rhs) => {
            let (Some(a), Some(b)) = (
                resolve_filter_expr(lhs, row, interner),
                resolve_filter_expr(rhs, row, interner),
            ) else {
                return false;
            };
            matches!(
                compare_query_values_semantic(&a, &b, interner),
                Some(Ordering::Less | Ordering::Equal)
            )
        }
        QueryFilter::GreaterThan(lhs, rhs) => {
            let (Some(a), Some(b)) = (
                resolve_filter_expr(lhs, row, interner),
                resolve_filter_expr(rhs, row, interner),
            ) else {
                return false;
            };
            compare_query_values_semantic(&a, &b, interner) == Some(Ordering::Greater)
        }
        QueryFilter::GreaterOrEqual(lhs, rhs) => {
            let (Some(a), Some(b)) = (
                resolve_filter_expr(lhs, row, interner),
                resolve_filter_expr(rhs, row, interner),
            ) else {
                return false;
            };
            matches!(
                compare_query_values_semantic(&a, &b, interner),
                Some(Ordering::Greater | Ordering::Equal)
            )
        }
        QueryFilter::Bound(v) => row.contains_key(v),
        QueryFilter::IsIri(v) => matches!(row.get(v), Some(QueryValue::Individual(_))),
        QueryFilter::IsLiteral(v) => matches!(row.get(v), Some(QueryValue::Literal(_))),
        QueryFilter::LangMatches { var, tag } => match row.get(var) {
            Some(QueryValue::Literal(lit)) => {
                let lang_opt = lit.lang.as_deref().or_else(|| {
                    (lit.datatype == sroiq_syntax::Datatype::PlainLiteral)
                        .then(|| sroiq_syntax::datatype::plain_literal_parts(&lit.lexical))
                        .flatten()
                        .and_then(|(_, l)| l)
                });
                let Some(lang) = lang_opt else {
                    return false;
                };
                if tag == "*" {
                    !lang.is_empty()
                } else {
                    let lang_l = lang.to_ascii_lowercase();
                    let tag_l = tag.to_ascii_lowercase();
                    lang_l == tag_l || lang_l.starts_with(&format!("{tag_l}-"))
                }
            }
            _ => false,
        },
        QueryFilter::Contains { var, needle } => match row.get(var) {
            Some(QueryValue::Literal(lit)) => {
                let text = if lit.datatype == sroiq_syntax::Datatype::PlainLiteral {
                    sroiq_syntax::datatype::plain_literal_parts(&lit.lexical)
                        .map(|(v, _)| v)
                        .unwrap_or(&lit.lexical)
                } else {
                    &lit.lexical
                };
                text.contains(needle.as_str())
            }
            Some(QueryValue::Individual(ind)) => interner
                .resolve_individual(*ind)
                .is_some_and(|iri| iri.contains(needle.as_str())),
            None => false,
        },
        QueryFilter::StartsWith { var, prefix } => match row.get(var) {
            Some(QueryValue::Literal(lit)) => {
                let text = if lit.datatype == sroiq_syntax::Datatype::PlainLiteral {
                    sroiq_syntax::datatype::plain_literal_parts(&lit.lexical)
                        .map(|(v, _)| v)
                        .unwrap_or(&lit.lexical)
                } else {
                    &lit.lexical
                };
                text.starts_with(prefix.as_str())
            }
            Some(QueryValue::Individual(ind)) => interner
                .resolve_individual(*ind)
                .is_some_and(|iri| iri.starts_with(prefix.as_str())),
            None => false,
        },
        QueryFilter::EndsWith { var, suffix } => match row.get(var) {
            Some(QueryValue::Literal(lit)) => {
                let text = if lit.datatype == sroiq_syntax::Datatype::PlainLiteral {
                    sroiq_syntax::datatype::plain_literal_parts(&lit.lexical)
                        .map(|(v, _)| v)
                        .unwrap_or(&lit.lexical)
                } else {
                    &lit.lexical
                };
                text.ends_with(suffix.as_str())
            }
            Some(QueryValue::Individual(ind)) => interner
                .resolve_individual(*ind)
                .is_some_and(|iri| iri.ends_with(suffix.as_str())),
            None => false,
        },
        QueryFilter::Regex {
            expr,
            pattern,
            flags,
        } => {
            let Some(val) = eval_value_expr(expr, row, interner) else {
                return false;
            };
            let text = query_value_as_string(&val, interner);
            regex_matches(pattern, &text, flags.as_deref()).unwrap_or(false)
        }
        QueryFilter::In(lhs, items) => {
            let Some(a) = resolve_filter_expr(lhs, row, interner) else {
                return false;
            };
            items.iter().any(|rhs| {
                resolve_filter_expr(rhs, row, interner)
                    .is_some_and(|b| compare_query_values_semantic(&a, &b, interner) == Some(Ordering::Equal))
            })
        }
        QueryFilter::NotIn(lhs, items) => {
            let Some(a) = resolve_filter_expr(lhs, row, interner) else {
                return false;
            };
            items.iter().all(|rhs| {
                resolve_filter_expr(rhs, row, interner)
                    .is_some_and(|b| compare_query_values_semantic(&a, &b, interner) != Some(Ordering::Equal))
            })
        }
        QueryFilter::And(a, b) => eval_filter(a, row, interner) && eval_filter(b, row, interner),
        QueryFilter::Or(a, b) => eval_filter(a, row, interner) || eval_filter(b, row, interner),
        QueryFilter::Not(inner) => !eval_filter(inner, row, interner),
        QueryFilter::Exists(_) => false,
    }
}

/// Session-aware filter evaluation supporting correlated `FILTER EXISTS { ... }`
/// and `FILTER NOT EXISTS { ... }` patterns.
fn eval_filter_with_session(
    filter: &QueryFilter,
    row: &BTreeMap<QueryVar, QueryValue>,
    session: &ReasonerSession,
    token: &CancellationToken,
) -> Result<bool, ReasonerError> {
    check_cancelled(token)?;
    let interner = session.compiled().source_ontology.interner();
    match filter {
        QueryFilter::And(a, b) => {
            Ok(eval_filter_with_session(a, row, session, token)?
                && eval_filter_with_session(b, row, session, token)?)
        }
        QueryFilter::Or(a, b) => {
            Ok(eval_filter_with_session(a, row, session, token)?
                || eval_filter_with_session(b, row, session, token)?)
        }
        QueryFilter::Not(inner) => Ok(!eval_filter_with_session(inner, row, session, token)?),
        QueryFilter::Exists(sub_pat) => {
            let Some(substituted) = substitute_pattern(sub_pat, row) else {
                return Ok(false);
            };
            let rows = session.eval_graph_pattern_with_outer(&substituted, Some(row), token)?;
            Ok(!rows.is_empty())
        }
        other => Ok(eval_filter(other, row, interner)),
    }
}

/// Zero-copy Phase 2 CSR single-step neighbors for a [`SparqlPropertyPath`]
/// over canonical representative `u32` IDs.
fn eval_path_csr_reps(
    rl: &crate::rl::RlProgram,
    interner: &sroiq_syntax::Interner,
    start: u32,
    path: &SparqlPropertyPath,
    token: &CancellationToken,
) -> Result<FxSet<u32>, ReasonerError> {
    check_cancelled(token)?;
    match path {
        SparqlPropertyPath::Role(r) => {
            let mut out = FxSet::default();
            match *r {
                Role::Atomic(rn) => {
                    if let Some(store) = rl.role_store().role(rn) {
                        for &nb in store.targets_cow(start).as_ref() {
                            out.insert(nb);
                        }
                    }
                }
                Role::Inverse(rn) => {
                    if let Some(store) = rl.role_store().role(rn) {
                        for &nb in store.sources_cow(start).as_ref() {
                            out.insert(nb);
                        }
                    }
                }
                Role::Top => {
                    for raw in 0..interner.individual_count() as u32 {
                        let ind = IndividualName::from_raw(raw);
                        if interner.is_named_individual(ind) {
                            out.insert(rl.canonical_individual(ind).as_u32());
                        }
                    }
                }
            }
            Ok(out)
        }
        SparqlPropertyPath::Inverse(inner) => match inner.as_ref() {
            SparqlPropertyPath::NegatedPropertySet(excluded) => {
                let excl: FxSet<RoleName> = excluded.iter().copied().collect();
                let mut out = FxSet::default();
                for raw in 0..interner.role_count() {
                    let rn = RoleName::from_raw(raw as u32);
                    if interner.is_public_role(rn)
                        && !excl.contains(&rn)
                        && let Some(store) = rl.role_store().role(rn)
                    {
                        for &nb in store.sources_cow(start).as_ref() {
                            out.insert(nb);
                        }
                    }
                }
                Ok(out)
            }
            other => eval_path_csr_reps(rl, interner, start, &other.invert(), token),
        },
        SparqlPropertyPath::Sequence(a, b) => {
            let mids = eval_path_csr_reps(rl, interner, start, a, token)?;
            let mut out = FxSet::default();
            for mid in mids {
                out.extend(eval_path_csr_reps(rl, interner, mid, b, token)?);
            }
            Ok(out)
        }
        SparqlPropertyPath::Alternative(a, b) => {
            let mut out = eval_path_csr_reps(rl, interner, start, a, token)?;
            out.extend(eval_path_csr_reps(rl, interner, start, b, token)?);
            Ok(out)
        }
        SparqlPropertyPath::ZeroOrOne(inner) => {
            let mut out = eval_path_csr_reps(rl, interner, start, inner, token)?;
            out.insert(start);
            Ok(out)
        }
        SparqlPropertyPath::OneOrMore(inner) => {
            let mut reached = FxSet::default();
            let mut queue = VecDeque::new();
            for next in eval_path_csr_reps(rl, interner, start, inner, token)? {
                if reached.insert(next) {
                    queue.push_back(next);
                }
            }
            while let Some(cur) = queue.pop_front() {
                check_cancelled(token)?;
                for next in eval_path_csr_reps(rl, interner, cur, inner, token)? {
                    if reached.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
            Ok(reached)
        }
        SparqlPropertyPath::ZeroOrMore(inner) => {
            let mut reached = FxSet::default();
            let mut queue = VecDeque::new();
            reached.insert(start);
            queue.push_back(start);
            while let Some(cur) = queue.pop_front() {
                check_cancelled(token)?;
                for next in eval_path_csr_reps(rl, interner, cur, inner, token)? {
                    if reached.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
            Ok(reached)
        }
        SparqlPropertyPath::NegatedPropertySet(excluded) => {
            let excl: FxSet<RoleName> = excluded.iter().copied().collect();
            let mut out = FxSet::default();
            for raw in 0..interner.role_count() {
                let rn = RoleName::from_raw(raw as u32);
                if interner.is_public_role(rn)
                    && !excl.contains(&rn)
                    && let Some(store) = rl.role_store().role(rn)
                {
                    for &nb in store.targets_cow(start).as_ref() {
                        out.insert(nb);
                    }
                }
            }
            Ok(out)
        }
    }
}

/// Bidirectional zero-copy CSR BFS for bound-bound `p+` and `p*` reachability.
fn check_path_csr_bidirectional(
    rl: &crate::rl::RlProgram,
    interner: &sroiq_syntax::Interner,
    start: u32,
    target: u32,
    path: &SparqlPropertyPath,
    token: &CancellationToken,
) -> Result<bool, ReasonerError> {
    let (inner, allow_zero) = match path {
        SparqlPropertyPath::ZeroOrMore(inner) => (inner.as_ref(), true),
        SparqlPropertyPath::OneOrMore(inner) => (inner.as_ref(), false),
        other => {
            return Ok(eval_path_csr_reps(rl, interner, start, other, token)?.contains(&target));
        }
    };
    if allow_zero && start == target {
        return Ok(true);
    }

    let inv_inner = inner.invert();
    let mut fwd_visited: FxSet<u32> = FxSet::default();
    let mut bwd_visited: FxSet<u32> = FxSet::default();
    let mut fwd_frontier: Vec<u32> = Vec::new();
    let mut bwd_frontier: Vec<u32> = Vec::new();

    // For `OneOrMore`, require at least 1 forward step before intersecting with `target`.
    for next in eval_path_csr_reps(rl, interner, start, inner, token)? {
        if next == target {
            return Ok(true);
        }
        if fwd_visited.insert(next) {
            fwd_frontier.push(next);
        }
    }
    if fwd_frontier.is_empty() {
        return Ok(false);
    }
    bwd_visited.insert(target);
    bwd_frontier.push(target);

    while !fwd_frontier.is_empty() && !bwd_frontier.is_empty() {
        check_cancelled(token)?;
        if fwd_frontier.len() <= bwd_frontier.len() {
            let mut next_frontier = Vec::new();
            for cur in fwd_frontier {
                check_cancelled(token)?;
                for nb in eval_path_csr_reps(rl, interner, cur, inner, token)? {
                    if bwd_visited.contains(&nb) {
                        return Ok(true);
                    }
                    if fwd_visited.insert(nb) {
                        next_frontier.push(nb);
                    }
                }
            }
            fwd_frontier = next_frontier;
        } else {
            let mut next_frontier = Vec::new();
            for cur in bwd_frontier {
                check_cancelled(token)?;
                for nb in eval_path_csr_reps(rl, interner, cur, &inv_inner, token)? {
                    if fwd_visited.contains(&nb) {
                        return Ok(true);
                    }
                    if bwd_visited.insert(nb) {
                        next_frontier.push(nb);
                    }
                }
            }
            bwd_frontier = next_frontier;
        }
    }
    Ok(false)
}

fn collect_atom_vars(atoms: &[QueryAtom]) -> Vec<QueryVar> {
    let mut vars = BTreeSet::new();
    for atom in atoms {
        match atom {
            QueryAtom::Class(_, IndividualTerm::Var(v)) => {
                vars.insert(*v);
            }
            QueryAtom::ObjectProperty(_, s, o)
            | QueryAtom::PropertyPath(_, s, o)
            | QueryAtom::SameAs(s, o)
            | QueryAtom::DifferentFrom(s, o) => {
                if let IndividualTerm::Var(v) = s {
                    vars.insert(*v);
                }
                if let IndividualTerm::Var(v) = o {
                    vars.insert(*v);
                }
            }
            QueryAtom::DataProperty(_, s, d) => {
                if let IndividualTerm::Var(v) = s {
                    vars.insert(*v);
                }
                if let DataTerm::Var(v) = d {
                    vars.insert(*v);
                }
            }
            QueryAtom::Class(_, IndividualTerm::Constant(_)) => {}
        }
    }
    vars.into_iter().collect()
}

/// Substitute already-bound variables from `binding` into `pattern` so nested
/// `Join` / `LeftJoin` (`OPTIONAL`) right-hand patterns only evaluate the
/// concrete individuals/literals bound by the left side. Returns `None` if a
/// type mismatch (individual vs. literal) makes `pattern` unsatisfiable under
/// `binding`.
fn substitute_pattern(
    pattern: &GraphPattern,
    binding: &BTreeMap<QueryVar, QueryValue>,
) -> Option<GraphPattern> {
    let sub_ind = |term: IndividualTerm| -> Option<IndividualTerm> {
        match term {
            IndividualTerm::Constant(c) => Some(IndividualTerm::Constant(c)),
            IndividualTerm::Var(v) => match binding.get(&v) {
                None => Some(IndividualTerm::Var(v)),
                Some(QueryValue::Individual(ind)) => Some(IndividualTerm::Constant(*ind)),
                Some(QueryValue::Literal(_)) => None,
            },
        }
    };
    let sub_data = |term: &DataTerm| -> Option<DataTerm> {
        match term {
            DataTerm::Constant(lit) => Some(DataTerm::Constant(lit.clone())),
            DataTerm::Var(v) => match binding.get(v) {
                None => Some(DataTerm::Var(*v)),
                Some(QueryValue::Literal(lit)) => Some(DataTerm::Constant(lit.clone())),
                Some(QueryValue::Individual(_)) => None,
            },
        }
    };

    match pattern {
        GraphPattern::Bgp(atoms) => {
            let mut out = Vec::with_capacity(atoms.len());
            for atom in atoms {
                match atom {
                    QueryAtom::Class(c, t) => {
                        out.push(QueryAtom::Class(c.clone(), sub_ind(*t)?));
                    }
                    QueryAtom::ObjectProperty(r, s, o) => {
                        out.push(QueryAtom::ObjectProperty(*r, sub_ind(*s)?, sub_ind(*o)?));
                    }
                    QueryAtom::PropertyPath(p, s, o) => {
                        out.push(QueryAtom::PropertyPath(p.clone(), sub_ind(*s)?, sub_ind(*o)?));
                    }
                    QueryAtom::DataProperty(p, s, d) => {
                        out.push(QueryAtom::DataProperty(*p, sub_ind(*s)?, sub_data(d)?));
                    }
                    QueryAtom::SameAs(a, b) => {
                        out.push(QueryAtom::SameAs(sub_ind(*a)?, sub_ind(*b)?));
                    }
                    QueryAtom::DifferentFrom(a, b) => {
                        out.push(QueryAtom::DifferentFrom(sub_ind(*a)?, sub_ind(*b)?));
                    }
                }
            }
            Some(GraphPattern::Bgp(out))
        }
        GraphPattern::Graph { graph, pattern } => Some(GraphPattern::Graph {
            graph: graph.clone(),
            pattern: Box::new(substitute_pattern(pattern, binding)?),
        }),
        GraphPattern::Join(l, r) => Some(GraphPattern::Join(
            Box::new(substitute_pattern(l, binding)?),
            Box::new(substitute_pattern(r, binding)?),
        )),
        GraphPattern::LeftJoin {
            left,
            right,
            filter,
        } => {
            let new_left = substitute_pattern(left, binding)?;
            // If `right` has a type mismatch under `binding`, the optional
            // branch simply produces no extension rather than failing `left`.
            match substitute_pattern(right, binding) {
                Some(new_right) => Some(GraphPattern::LeftJoin {
                    left: Box::new(new_left),
                    right: Box::new(new_right),
                    filter: filter.clone(),
                }),
                None => Some(new_left),
            }
        }
        GraphPattern::Minus { left, right } => {
            let new_left = substitute_pattern(left, binding)?;
            // Do NOT substitute `binding` into `right` blindly because W3C
            // SPARQL 1.1 `MINUS` semantics depend on shared domain variables!
            Some(GraphPattern::Minus {
                left: Box::new(new_left),
                right: right.clone(),
            })
        }
        GraphPattern::Subquery(sub) => Some(GraphPattern::Subquery(sub.clone())),
        GraphPattern::Union(branches) => {
            let kept: Vec<GraphPattern> = branches
                .iter()
                .filter_map(|b| substitute_pattern(b, binding))
                .collect();
            Some(GraphPattern::Union(kept))
        }
        GraphPattern::Filter { pattern, filter } => Some(GraphPattern::Filter {
            pattern: Box::new(substitute_pattern(pattern, binding)?),
            filter: filter.clone(),
        }),
        GraphPattern::Values { vars, rows } => {
            let compatible: Vec<BTreeMap<QueryVar, QueryValue>> = rows
                .iter()
                .filter(|r| merge_compatible(binding, r).is_some())
                .cloned()
                .collect();
            Some(GraphPattern::Values {
                vars: vars.clone(),
                rows: compatible,
            })
        }
        GraphPattern::Extend { pattern, var, expr } => Some(GraphPattern::Extend {
            pattern: Box::new(substitute_pattern(pattern, binding)?),
            var: *var,
            expr: expr.clone(),
        }),
        GraphPattern::Group {
            pattern,
            group_vars,
            aggregates,
        } => Some(GraphPattern::Group {
            pattern: Box::new(substitute_pattern(pattern, binding)?),
            group_vars: group_vars.clone(),
            aggregates: aggregates.clone(),
        }),
    }
}

fn format_decimal_clean(val: f64) -> String {
    if val.fract() == 0.0 && val.abs() < 1e15 {
        format!("{val:.1}")
    } else {
        format!("{val}")
    }
}

fn query_value_as_string(val: &QueryValue, interner: &sroiq_syntax::Interner) -> String {
    match val {
        QueryValue::Individual(i) => interner.resolve_individual(*i).unwrap_or("").to_string(),
        QueryValue::Literal(l) => {
            if l.datatype == sroiq_syntax::Datatype::PlainLiteral
                && let Some((lex, _)) = l.lexical.rsplit_once('@')
            {
                lex.to_string()
            } else {
                l.lexical.clone()
            }
        }
    }
}

fn query_value_as_lang(val: &QueryValue) -> Option<String> {
    let QueryValue::Literal(l) = val else {
        return None;
    };
    if let Some(tag) = &l.lang {
        return Some(tag.clone());
    }
    if l.datatype == sroiq_syntax::Datatype::PlainLiteral
        && let Some((_, tag)) = l.lexical.rsplit_once('@')
    {
        return Some(tag.to_string());
    }
    Some(String::new())
}

#[derive(Debug, Clone, Copy)]
enum NumericVal {
    Int(i128),
    Float(f64),
}

impl NumericVal {
    fn from_value(val: &QueryValue) -> Option<Self> {
        let QueryValue::Literal(lit) = val else {
            return None;
        };
        if is_integral_datatype(&lit.datatype)
            && let Ok(n) = lit.lexical.trim().parse::<i128>()
        {
            return Some(Self::Int(n));
        }
        if is_numeric_datatype(&lit.datatype)
            && let Ok(f) = lit.lexical.trim().parse::<f64>()
            && f.is_finite()
        {
            return Some(Self::Float(f));
        }
        None
    }

    fn as_f64(self) -> f64 {
        match self {
            Self::Int(n) => n as f64,
            Self::Float(f) => f,
        }
    }

    fn to_query_value(self) -> QueryValue {
        match self {
            Self::Int(n) => QueryValue::Literal(Literal::int_literal(n.to_string())),
            Self::Float(f) => QueryValue::Literal(Literal::typed(
                format_decimal_clean(f),
                sroiq_syntax::Datatype::Decimal,
            )),
        }
    }
}

fn eval_value_expr(
    expr: &ValueExpr,
    row: &BTreeMap<QueryVar, QueryValue>,
    interner: &sroiq_syntax::Interner,
) -> Option<QueryValue> {
    match expr {
        ValueExpr::Var(v) => row.get(v).cloned(),
        ValueExpr::Value(val) => Some(val.clone()),
        ValueExpr::Neg(inner) => {
            let n = NumericVal::from_value(&eval_value_expr(inner, row, interner)?)?;
            match n {
                NumericVal::Int(i) => i.checked_neg().map(|v| NumericVal::Int(v).to_query_value()),
                NumericVal::Float(f) => Some(NumericVal::Float(-f).to_query_value()),
            }
        }
        ValueExpr::Abs(inner) => {
            let n = NumericVal::from_value(&eval_value_expr(inner, row, interner)?)?;
            match n {
                NumericVal::Int(i) => i.checked_abs().map(|v| NumericVal::Int(v).to_query_value()),
                NumericVal::Float(f) => Some(NumericVal::Float(f.abs()).to_query_value()),
            }
        }
        ValueExpr::Round(inner) => {
            let n = NumericVal::from_value(&eval_value_expr(inner, row, interner)?)?;
            match n {
                NumericVal::Int(i) => Some(NumericVal::Int(i).to_query_value()),
                NumericVal::Float(f) => Some(NumericVal::Int(f.round() as i128).to_query_value()),
            }
        }
        ValueExpr::Ceil(inner) => {
            let n = NumericVal::from_value(&eval_value_expr(inner, row, interner)?)?;
            match n {
                NumericVal::Int(i) => Some(NumericVal::Int(i).to_query_value()),
                NumericVal::Float(f) => Some(NumericVal::Int(f.ceil() as i128).to_query_value()),
            }
        }
        ValueExpr::Floor(inner) => {
            let n = NumericVal::from_value(&eval_value_expr(inner, row, interner)?)?;
            match n {
                NumericVal::Int(i) => Some(NumericVal::Int(i).to_query_value()),
                NumericVal::Float(f) => Some(NumericVal::Int(f.floor() as i128).to_query_value()),
            }
        }
        ValueExpr::Add(a, b) => {
            let na = NumericVal::from_value(&eval_value_expr(a, row, interner)?)?;
            let nb = NumericVal::from_value(&eval_value_expr(b, row, interner)?)?;
            match (na, nb) {
                (NumericVal::Int(x), NumericVal::Int(y)) => {
                    x.checked_add(y).map(|v| NumericVal::Int(v).to_query_value())
                }
                _ => Some(NumericVal::Float(na.as_f64() + nb.as_f64()).to_query_value()),
            }
        }
        ValueExpr::Sub(a, b) => {
            let na = NumericVal::from_value(&eval_value_expr(a, row, interner)?)?;
            let nb = NumericVal::from_value(&eval_value_expr(b, row, interner)?)?;
            match (na, nb) {
                (NumericVal::Int(x), NumericVal::Int(y)) => {
                    x.checked_sub(y).map(|v| NumericVal::Int(v).to_query_value())
                }
                _ => Some(NumericVal::Float(na.as_f64() - nb.as_f64()).to_query_value()),
            }
        }
        ValueExpr::Mul(a, b) => {
            let na = NumericVal::from_value(&eval_value_expr(a, row, interner)?)?;
            let nb = NumericVal::from_value(&eval_value_expr(b, row, interner)?)?;
            match (na, nb) {
                (NumericVal::Int(x), NumericVal::Int(y)) => {
                    x.checked_mul(y).map(|v| NumericVal::Int(v).to_query_value())
                }
                _ => Some(NumericVal::Float(na.as_f64() * nb.as_f64()).to_query_value()),
            }
        }
        ValueExpr::Div(a, b) => {
            let na = NumericVal::from_value(&eval_value_expr(a, row, interner)?)?;
            let nb = NumericVal::from_value(&eval_value_expr(b, row, interner)?)?;
            let denom = nb.as_f64();
            if denom == 0.0 {
                return None;
            }
            let res = na.as_f64() / denom;
            if !res.is_finite() {
                return None;
            }
            Some(NumericVal::Float(res).to_query_value())
        }
        ValueExpr::Str(inner) => {
            let v = eval_value_expr(inner, row, interner)?;
            Some(QueryValue::Literal(Literal::string_literal(
                query_value_as_string(&v, interner),
            )))
        }
        ValueExpr::Lang(inner) => {
            let v = eval_value_expr(inner, row, interner)?;
            Some(QueryValue::Literal(Literal::string_literal(
                query_value_as_lang(&v)?,
            )))
        }
        ValueExpr::Datatype(inner) => {
            let v = eval_value_expr(inner, row, interner)?;
            let QueryValue::Literal(lit) = v else {
                return None;
            };
            Some(QueryValue::Literal(Literal::string_literal(
                lit.datatype.iri(),
            )))
        }
        ValueExpr::SubStr {
            text,
            start,
            length,
        } => {
            let s = query_value_as_string(&eval_value_expr(text, row, interner)?, interner);
            let start_num = NumericVal::from_value(&eval_value_expr(start, row, interner)?)?.as_f64();
            let start_1 = start_num.round() as isize;
            let chars: Vec<char> = s.chars().collect();
            let from_idx = (start_1 - 1).max(0) as usize;
            let slice = if from_idx >= chars.len() {
                String::new()
            } else if let Some(len_expr) = length {
                let len_num = NumericVal::from_value(&eval_value_expr(len_expr, row, interner)?)?.as_f64();
                let end_1 = start_1 + (len_num.round() as isize);
                let to_idx = (end_1 - 1).max(from_idx as isize) as usize;
                chars[from_idx..to_idx.min(chars.len())].iter().collect()
            } else {
                chars[from_idx..].iter().collect()
            };
            Some(QueryValue::Literal(Literal::string_literal(slice)))
        }
        ValueExpr::StrBefore(a, b) => {
            let sa = query_value_as_string(&eval_value_expr(a, row, interner)?, interner);
            let sb = query_value_as_string(&eval_value_expr(b, row, interner)?, interner);
            let out = sa
                .find(&sb)
                .map(|i| sa[..i].to_owned())
                .unwrap_or_default();
            Some(QueryValue::Literal(Literal::string_literal(out)))
        }
        ValueExpr::StrAfter(a, b) => {
            let sa = query_value_as_string(&eval_value_expr(a, row, interner)?, interner);
            let sb = query_value_as_string(&eval_value_expr(b, row, interner)?, interner);
            let out = sa
                .find(&sb)
                .map(|i| sa[i + sb.len()..].to_owned())
                .unwrap_or_default();
            Some(QueryValue::Literal(Literal::string_literal(out)))
        }
        ValueExpr::LCase(inner) => {
            let v = eval_value_expr(inner, row, interner)?;
            Some(QueryValue::Literal(Literal::string_literal(
                query_value_as_string(&v, interner).to_lowercase(),
            )))
        }
        ValueExpr::UCase(inner) => {
            let v = eval_value_expr(inner, row, interner)?;
            Some(QueryValue::Literal(Literal::string_literal(
                query_value_as_string(&v, interner).to_uppercase(),
            )))
        }
        ValueExpr::StrLen(inner) => {
            let v = eval_value_expr(inner, row, interner)?;
            let len = query_value_as_string(&v, interner).chars().count();
            Some(QueryValue::Literal(Literal::int_literal(len.to_string())))
        }
        ValueExpr::Concat(parts) => {
            let mut buf = String::new();
            for p in parts {
                let v = eval_value_expr(p, row, interner)?;
                buf.push_str(&query_value_as_string(&v, interner));
            }
            Some(QueryValue::Literal(Literal::string_literal(buf)))
        }
        ValueExpr::Coalesce(parts) => {
            for p in parts {
                if let Some(v) = eval_value_expr(p, row, interner) {
                    return Some(v);
                }
            }
            None
        }
        ValueExpr::If(cond, then_expr, else_expr) => {
            if eval_filter(cond, row, interner) {
                eval_value_expr(then_expr, row, interner)
            } else {
                eval_value_expr(else_expr, row, interner)
            }
        }
    }
}

fn eval_aggregate(
    op: &AggregateOp,
    group_rows: &[BTreeMap<QueryVar, QueryValue>],
    interner: &sroiq_syntax::Interner,
) -> Option<QueryValue> {
    match op {
        AggregateOp::Count { expr, distinct } => {
            let count = match expr {
                None => {
                    if *distinct {
                        let uniq: BTreeSet<Vec<(QueryVar, QueryValue)>> = group_rows
                            .iter()
                            .map(|r| r.iter().map(|(&k, v)| (k, v.clone())).collect())
                            .collect();
                        uniq.len()
                    } else {
                        group_rows.len()
                    }
                }
                Some(e) => {
                    let mut vals: Vec<QueryValue> = group_rows
                        .iter()
                        .filter_map(|r| eval_value_expr(e, r, interner))
                        .collect();
                    if *distinct {
                        let uniq: BTreeSet<QueryValue> = vals.drain(..).collect();
                        uniq.len()
                    } else {
                        vals.len()
                    }
                }
            };
            Some(QueryValue::Literal(Literal::int_literal(count.to_string())))
        }
        AggregateOp::Sum { expr, distinct } => {
            let mut vals: Vec<QueryValue> = group_rows
                .iter()
                .filter_map(|r| eval_value_expr(expr, r, interner))
                .collect();
            if *distinct {
                let uniq: BTreeSet<QueryValue> = vals.drain(..).collect();
                vals = uniq.into_iter().collect();
            }
            if vals.is_empty() {
                return Some(QueryValue::Literal(Literal::int_literal("0")));
            }
            let mut int_sum: Option<i128> = Some(0);
            let mut float_sum = 0.0f64;
            for v in &vals {
                let num = NumericVal::from_value(v)?;
                match (int_sum, num) {
                    (Some(acc), NumericVal::Int(n)) => {
                        int_sum = acc.checked_add(n);
                        float_sum += n as f64;
                    }
                    _ => {
                        int_sum = None;
                        float_sum += num.as_f64();
                    }
                }
            }
            match int_sum {
                Some(n) => Some(NumericVal::Int(n).to_query_value()),
                None => Some(NumericVal::Float(float_sum).to_query_value()),
            }
        }
        AggregateOp::Avg { expr, distinct } => {
            let mut vals: Vec<QueryValue> = group_rows
                .iter()
                .filter_map(|r| eval_value_expr(expr, r, interner))
                .collect();
            if *distinct {
                let uniq: BTreeSet<QueryValue> = vals.drain(..).collect();
                vals = uniq.into_iter().collect();
            }
            if vals.is_empty() {
                return Some(QueryValue::Literal(Literal::int_literal("0")));
            }
            let mut sum = 0.0f64;
            for v in &vals {
                sum += NumericVal::from_value(v)?.as_f64();
            }
            Some(NumericVal::Float(sum / vals.len() as f64).to_query_value())
        }
        AggregateOp::Min { expr, distinct } => {
            let mut vals: Vec<QueryValue> = group_rows
                .iter()
                .filter_map(|r| eval_value_expr(expr, r, interner))
                .collect();
            if *distinct {
                let uniq: BTreeSet<QueryValue> = vals.drain(..).collect();
                vals = uniq.into_iter().collect();
            }
            vals.into_iter().min_by(|a, b| {
                compare_query_values_semantic(a, b, interner).unwrap_or_else(|| a.cmp(b))
            })
        }
        AggregateOp::Max { expr, distinct } => {
            let mut vals: Vec<QueryValue> = group_rows
                .iter()
                .filter_map(|r| eval_value_expr(expr, r, interner))
                .collect();
            if *distinct {
                let uniq: BTreeSet<QueryValue> = vals.drain(..).collect();
                vals = uniq.into_iter().collect();
            }
            vals.into_iter().max_by(|a, b| {
                compare_query_values_semantic(a, b, interner).unwrap_or_else(|| a.cmp(b))
            })
        }
        AggregateOp::GroupConcat {
            expr,
            separator,
            distinct,
        } => {
            let mut parts: Vec<String> = group_rows
                .iter()
                .filter_map(|r| eval_value_expr(expr, r, interner))
                .map(|v| query_value_as_string(&v, interner))
                .collect();
            // Sort deterministically for byte-identical output across threads!
            parts.sort();
            if *distinct {
                parts.dedup();
            }
            Some(QueryValue::Literal(Literal::string_literal(
                parts.join(separator),
            )))
        }
        AggregateOp::Sample { expr, distinct } => {
            let mut vals: Vec<QueryValue> = group_rows
                .iter()
                .filter_map(|r| eval_value_expr(expr, r, interner))
                .collect();
            if *distinct {
                let uniq: BTreeSet<QueryValue> = vals.drain(..).collect();
                vals = uniq.into_iter().collect();
            }
            vals.sort_by(|a, b| {
                compare_query_values_semantic(a, b, interner).unwrap_or_else(|| a.cmp(b))
            });
            vals.into_iter().next()
        }
    }
}

fn merge_compatible(
    left: &BTreeMap<QueryVar, QueryValue>,
    right: &BTreeMap<QueryVar, QueryValue>,
) -> Option<BTreeMap<QueryVar, QueryValue>> {
    for (k, v) in right {
        if let Some(existing) = left.get(k)
            && existing != v
        {
            return None;
        }
    }
    let mut merged = left.clone();
    for (k, v) in right {
        merged.entry(*k).or_insert_with(|| v.clone());
    }
    Some(merged)
}

impl ReasonerSession {
    /// Execute a structured [`SparqlQuery`] (`SELECT` or `ASK` with `FILTER`,
    /// `OPTIONAL`, `UNION`, `DISTINCT`, `ORDER BY`, `OFFSET`, `LIMIT`) over the
    /// inferred SROIQ knowledge graph.
    pub fn execute_sparql_query(
        &self,
        query: &SparqlQuery,
    ) -> Result<SparqlResult, ReasonerError> {
        self.execute_sparql_query_with_cancel(query, &CancellationToken::new())
    }

    /// Cooperative-cancellation variant of
    /// [`ReasonerSession::execute_sparql_query`].
    pub fn execute_sparql_query_with_cancel(
        &self,
        query: &SparqlQuery,
        token: &CancellationToken,
    ) -> Result<SparqlResult, ReasonerError> {
        check_cancelled(token)?;
        let rows = self.eval_graph_pattern(&query.pattern, token)?;
        match &query.kind {
            SparqlQueryKind::Ask => Ok(SparqlResult::Boolean(!rows.is_empty())),
            SparqlQueryKind::Select {
                projected,
                distinct,
                order_by,
                offset,
                limit,
            } => {
                let interner = self.compiled().source_ontology.interner();
                let mut rows = rows;

                // ORDER BY before projection so ordering can reference any
                // variable bound in the pattern.
                if !order_by.is_empty() {
                    rows.sort_by(|a, b| {
                        for key in order_by {
                            let ord = match (a.get(&key.var), b.get(&key.var)) {
                                (None, None) => Ordering::Equal,
                                (None, Some(_)) => Ordering::Less,
                                (Some(_), None) => Ordering::Greater,
                                (Some(va), Some(vb)) => {
                                    compare_query_values_semantic(va, vb, interner)
                                        .unwrap_or_else(|| va.cmp(vb))
                                }
                            };
                            let ord = if key.descending { ord.reverse() } else { ord };
                            if ord != Ordering::Equal {
                                return ord;
                            }
                        }
                        Ordering::Equal
                    });
                }

                // Project onto `projected` variables.
                let mut projected_rows: Vec<BTreeMap<QueryVar, QueryValue>> = rows
                    .into_iter()
                    .map(|row| {
                        let mut out = BTreeMap::new();
                        for &v in projected {
                            if let Some(val) = row.get(&v) {
                                out.insert(v, val.clone());
                            }
                        }
                        out
                    })
                    .collect();

                if *distinct {
                    let mut seen: BTreeSet<Vec<(QueryVar, QueryValue)>> = BTreeSet::new();
                    projected_rows.retain(|row| {
                        let key: Vec<(QueryVar, QueryValue)> =
                            row.iter().map(|(&k, v)| (k, v.clone())).collect();
                        seen.insert(key)
                    });
                }

                if *offset > 0 {
                    if *offset >= projected_rows.len() {
                        projected_rows.clear();
                    } else {
                        projected_rows.drain(0..*offset);
                    }
                }
                if let Some(lim) = limit {
                    projected_rows.truncate(*lim);
                }

                let vars: Vec<(QueryVar, String)> = projected
                    .iter()
                    .map(|&v| {
                        let name = query
                            .var_names
                            .get(&v)
                            .cloned()
                            .unwrap_or_else(|| format!("v{}", v.0));
                        (v, name)
                    })
                    .collect();

                Ok(SparqlResult::Solutions {
                    vars,
                    rows: projected_rows,
                })
            }
        }
    }

    /// Parse and execute a SPARQL-OWL 2 DL query string (`SELECT` or `ASK`)
    /// directly against this session's inferred SROIQ knowledge graph.
    pub fn query_sparql(&self, sparql: &str) -> Result<SparqlResult, ReasonerError> {
        self.query_sparql_with_cancel(sparql, &CancellationToken::new())
    }

    /// Cooperative-cancellation variant of [`ReasonerSession::query_sparql`].
    pub fn query_sparql_with_cancel(
        &self,
        sparql: &str,
        token: &CancellationToken,
    ) -> Result<SparqlResult, ReasonerError> {
        check_cancelled(token)?;
        let interner = self.compiled().source_ontology.interner();
        let parsed = super::sparql::parse_sparql_owl(sparql, interner)?;
        self.execute_sparql_query_with_cancel(&parsed, token)
    }

    /// Parse and execute a SPARQL-OWL 2 DL `CONSTRUCT` query string, returning
    /// the deterministic deduplicated set of instantiated RDF triples.
    pub fn query_sparql_construct(
        &self,
        sparql: &str,
    ) -> Result<Vec<ConstructTriple>, ReasonerError> {
        self.query_sparql_construct_with_cancel(sparql, &CancellationToken::new())
    }

    /// Cooperative-cancellation variant of [`ReasonerSession::query_sparql_construct`].
    pub fn query_sparql_construct_with_cancel(
        &self,
        sparql: &str,
        token: &CancellationToken,
    ) -> Result<Vec<ConstructTriple>, ReasonerError> {
        check_cancelled(token)?;
        let interner = self.compiled().source_ontology.interner();
        let (template, select_query) = super::sparql::parse_sparql_construct(sparql, interner)?;
        let rows = match self.execute_sparql_query_with_cancel(&select_query, token)? {
            SparqlResult::Solutions { rows, .. } => rows,
            SparqlResult::Boolean(true) => vec![BTreeMap::new()],
            SparqlResult::Boolean(false) => Vec::new(),
        };
        let mut seen: FxSet<ConstructTriple> = FxSet::default();
        let mut triples: Vec<ConstructTriple> = Vec::new();
        for row in &rows {
            check_cancelled(token)?;
            for tmpl in &template {
                let Some(subj) = resolve_construct_iri(&tmpl.subject, row, interner) else {
                    continue;
                };
                let Some(pred) = resolve_construct_iri(&tmpl.predicate, row, interner) else {
                    continue;
                };
                let Some(obj) = resolve_construct_object(&tmpl.object, row, interner) else {
                    continue;
                };
                let triple = ConstructTriple {
                    subject: subj,
                    predicate: pred,
                    object: obj,
                };
                if seen.insert(triple.clone()) {
                    triples.push(triple);
                }
            }
        }
        triples.sort_by(|a, b| {
            a.subject
                .cmp(&b.subject)
                .then_with(|| a.predicate.cmp(&b.predicate))
                .then_with(|| match (&a.object, &b.object) {
                    (ConstructObject::Iri(x), ConstructObject::Iri(y)) => x.cmp(y),
                    (ConstructObject::Iri(_), ConstructObject::Literal(_)) => Ordering::Less,
                    (ConstructObject::Literal(_), ConstructObject::Iri(_)) => Ordering::Greater,
                    (ConstructObject::Literal(x), ConstructObject::Literal(y)) => cmp_literal(x, y),
                })
        });
        Ok(triples)
    }

    /// Parse and execute a SPARQL-OWL 2 DL `DESCRIBE` query string
    /// (`DESCRIBE <iri>`, `DESCRIBE ?x WHERE { ... }`), returning the
    /// deterministic deduplicated Concise Bounded Description (CBD) over live
    /// SROIQ entailments (entailed `rdf:type`, outgoing & incoming object
    /// properties, data properties, and distinct `owl:sameAs` peers).
    pub fn query_sparql_describe(
        &self,
        sparql: &str,
    ) -> Result<Vec<ConstructTriple>, ReasonerError> {
        self.query_sparql_describe_with_cancel(sparql, &CancellationToken::new())
    }

    /// Cooperative-cancellation variant of [`ReasonerSession::query_sparql_describe`].
    pub fn query_sparql_describe_with_cancel(
        &self,
        sparql: &str,
        token: &CancellationToken,
    ) -> Result<Vec<ConstructTriple>, ReasonerError> {
        check_cancelled(token)?;
        let interner = self.compiled().source_ontology.interner();
        let (direct_iris, maybe_query) = super::sparql::parse_sparql_describe(sparql, interner)?;
        let mut target_inds: BTreeSet<IndividualName> = BTreeSet::new();
        for iri in direct_iris {
            if let Some(ind) = interner.get_individual(&iri) {
                target_inds.insert(ind);
            }
        }
        if let Some(select_query) = maybe_query
            && let SparqlResult::Solutions { vars, rows } =
                self.execute_sparql_query_with_cancel(&select_query, token)?
        {
            for row in &rows {
                for (var, _) in &vars {
                    if let Some(QueryValue::Individual(ind)) = row.get(var) {
                        target_inds.insert(*ind);
                    }
                }
            }
        }
        if target_inds.is_empty() {
            return Ok(Vec::new());
        }

        const RDF_TYPE_IRI: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
        const OWL_SAME_AS_IRI: &str = "http://www.w3.org/2002/07/owl#sameAs";

        // Compute entailed public types using realization + classification closure.
        let realization = self.realize_inner(super::ThreadPolicy::Global, token)?;
        let hierarchy = self.classify_inner(super::ThreadPolicy::Global, token)?;
        // Build transitive superclass + equivalence closure per concept once.
        let mut supers_map: FxMap<sroiq_syntax::ConceptName, Vec<sroiq_syntax::ConceptName>> =
            FxMap::default();
        for &(sub, sup) in &hierarchy.direct_subsumptions {
            supers_map.entry(sub).or_default().push(sup);
        }
        for eq_class in &hierarchy.equivalence_classes {
            for &a in eq_class {
                for &b in eq_class {
                    if a != b {
                        supers_map.entry(a).or_default().push(b);
                    }
                }
            }
        }

        let public_roles: Vec<(RoleName, String)> = (0..interner.role_count())
            .filter_map(|raw| {
                let rn = RoleName::from_raw(raw as u32);
                if interner.is_public_role(rn) {
                    interner.resolve_role(rn).map(|s| (rn, s.to_owned()))
                } else {
                    None
                }
            })
            .collect();
        let data_props: Vec<(DataPropertyName, String)> = (0..interner.data_property_count())
            .filter_map(|raw| {
                let dp = DataPropertyName::from_raw(raw as u32);
                interner
                    .resolve_data_property(dp)
                    .map(|s| (dp, s.to_owned()))
            })
            .collect();

        let mut seen: FxSet<ConstructTriple> = FxSet::default();
        let mut triples: Vec<ConstructTriple> = Vec::new();
        let mut emit = |subject: String, predicate: String, object: ConstructObject| {
            let triple = ConstructTriple {
                subject,
                predicate,
                object,
            };
            if seen.insert(triple.clone()) {
                triples.push(triple);
            }
        };

        for ind in target_inds {
            check_cancelled(token)?;
            let Some(ind_iri) = interner.resolve_individual(ind).map(str::to_owned) else {
                continue;
            };

            // 1. All entailed public `rdf:type` classes (direct types + superclasses).
            let mut visited_cls: FxSet<sroiq_syntax::ConceptName> = FxSet::default();
            let mut cls_q: VecDeque<sroiq_syntax::ConceptName> = VecDeque::new();
            for &(c, i) in &realization.assertions {
                if i == ind && visited_cls.insert(c) {
                    cls_q.push_back(c);
                }
            }
            while let Some(c) = cls_q.pop_front() {
                if interner.is_public_concept(c)
                    && let Some(c_iri) = interner.resolve_concept(c)
                {
                    emit(
                        ind_iri.clone(),
                        RDF_TYPE_IRI.to_owned(),
                        ConstructObject::Iri(c_iri.to_owned()),
                    );
                }
                if let Some(nexts) = supers_map.get(&c) {
                    for &sup in nexts {
                        if visited_cls.insert(sup) {
                            cls_q.push_back(sup);
                        }
                    }
                }
            }

            // 2. Entailed outgoing & incoming public object properties.
            for (rn, role_iri) in &public_roles {
                check_cancelled(token)?;
                for obj in self.object_property_values(ind, Role::Atomic(*rn))? {
                    if let Some(obj_iri) = interner.resolve_individual(obj) {
                        emit(
                            ind_iri.clone(),
                            role_iri.clone(),
                            ConstructObject::Iri(obj_iri.to_owned()),
                        );
                    }
                }
                for subj in self.object_property_values(ind, Role::Inverse(*rn))? {
                    if let Some(subj_iri) = interner.resolve_individual(subj) {
                        emit(
                            subj_iri.to_owned(),
                            role_iri.clone(),
                            ConstructObject::Iri(ind_iri.clone()),
                        );
                    }
                }
            }

            // 3. Entailed outgoing data properties.
            for (dp, dp_iri) in &data_props {
                check_cancelled(token)?;
                for lit in self.data_property_values(ind, *dp)? {
                    emit(
                        ind_iri.clone(),
                        dp_iri.clone(),
                        ConstructObject::Literal(lit),
                    );
                }
            }

            // 4. Distinct entailed `owl:sameAs` peers.
            for peer in self.same_individuals(ind)? {
                if peer != ind
                    && let Some(peer_iri) = interner.resolve_individual(peer)
                {
                    emit(
                        ind_iri.clone(),
                        OWL_SAME_AS_IRI.to_owned(),
                        ConstructObject::Iri(peer_iri.to_owned()),
                    );
                }
            }
        }

        triples.sort_by(|a, b| {
            a.subject
                .cmp(&b.subject)
                .then_with(|| a.predicate.cmp(&b.predicate))
                .then_with(|| match (&a.object, &b.object) {
                    (ConstructObject::Iri(x), ConstructObject::Iri(y)) => x.cmp(y),
                    (ConstructObject::Iri(_), ConstructObject::Literal(_)) => Ordering::Less,
                    (ConstructObject::Literal(_), ConstructObject::Iri(_)) => Ordering::Greater,
                    (ConstructObject::Literal(x), ConstructObject::Literal(y)) => cmp_literal(x, y),
                })
        });
        Ok(triples)
    }

    fn eval_graph_pattern(
        &self,
        pattern: &GraphPattern,
        token: &CancellationToken,
    ) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
        self.eval_graph_pattern_with_outer(pattern, None, token)
    }

    /// Evaluate a self-contained `right` pattern of a `Join` or `LeftJoin`,
    /// pushing exact individual semi-join domains from `left_rows` into a
    /// non-RL `Bgp` so unbound right-hand scans (especially `DataProperty`
    /// atoms) only evaluate over individuals present in `left_rows`.
    ///
    /// Soundness (Theorem 15a): for any variable `v` bound to an `Individual`
    /// in EVERY row of `left_rows`, any right-hand row binding `v` outside
    /// `D(v) = { lrow[v] | lrow ∈ left_rows }` is incompatible with every
    /// `lrow ∈ left_rows`, so restricting `v` to `D(v)` preserves the exact
    /// inner-join and left-join results.
    fn eval_right_with_semijoin(
        &self,
        right: &GraphPattern,
        left_rows: &[BTreeMap<QueryVar, QueryValue>],
        token: &CancellationToken,
    ) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
        if let GraphPattern::Bgp(atoms) = right
            && !left_rows.is_empty()
            && self.rl_program_if_exact(Some(token))?.is_none()
        {
            let right_vars = collect_atom_vars(atoms);
            let mut semi_domains: BTreeMap<QueryVar, BTreeSet<IndividualName>> = BTreeMap::new();
            for &var in &right_vars {
                let mut vals = BTreeSet::new();
                let mut all_bound_ind = true;
                for lrow in left_rows {
                    match lrow.get(&var) {
                        Some(QueryValue::Individual(ind)) => {
                            vals.insert(*ind);
                        }
                        _ => {
                            all_bound_ind = false;
                            break;
                        }
                    }
                }
                if all_bound_ind && !vals.is_empty() {
                    semi_domains.insert(var, vals);
                }
            }
            if !semi_domains.is_empty() {
                let cq = ConjunctiveQuery::new(right_vars, atoms.clone());
                return self.run_conjunctive_query_with_domains(
                    &cq,
                    token,
                    false,
                    Some(&semi_domains),
                );
            }
        }
        self.eval_graph_pattern_with_outer(right, None, token)
    }

    fn eval_graph_pattern_with_outer(
        &self,
        pattern: &GraphPattern,
        outer_row: Option<&BTreeMap<QueryVar, QueryValue>>,
        token: &CancellationToken,
    ) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
        check_cancelled(token)?;
        let interner = self.compiled().source_ontology.interner();
        match pattern {
            GraphPattern::Bgp(atoms) => {
                let vars = collect_atom_vars(atoms);
                let cq = ConjunctiveQuery::new(vars, atoms.clone());
                self.answer_conjunctive_query_with_cancel(&cq, token)
            }
            // A single `ReasonerSession` represents a default graph with no
            // named graphs; per W3C SPARQL 1.1 §13.3, evaluating `GRAPH` over
            // an empty named-graph map produces zero solutions. Use
            // [`NamedGraphDataset::query_sparql`] for multi-graph datasets.
            GraphPattern::Graph { .. } => Ok(Vec::new()),
            GraphPattern::Join(left, right) => {
                let left_rows = self.eval_graph_pattern_with_outer(left, outer_row, token)?;
                if left_rows.is_empty() {
                    return Ok(Vec::new());
                }
                // Hash Join fast path: when `right` is self-contained (no correlated
                // `FILTER`/`BIND`/`EXISTS` referencing left-only variables), evaluate
                // `right` ONCE (pushing exact semi-join individual domains from `left_rows`
                // on non-RL BGPs) and join in `O(|L| + |R| + |out|)` via key hashing!
                if outer_row.is_none() && pattern_is_self_contained(right) {
                    let right_rows = self.eval_right_with_semijoin(right, &left_rows, token)?;
                    if right_rows.is_empty() {
                        return Ok(Vec::new());
                    }
                    return hash_inner_join(&left_rows, &right_rows, token);
                }
                if left_rows.len() >= 64 && rayon::current_num_threads() > 1 {
                    let batches: Result<Vec<Vec<BTreeMap<QueryVar, QueryValue>>>, ReasonerError> =
                        left_rows
                            .par_iter()
                            .map(|lrow| {
                                check_cancelled(token)?;
                                let mut local = Vec::new();
                                let Some(sub_right) = substitute_pattern(right, lrow) else {
                                    return Ok(local);
                                };
                                let combined_outer = with_outer_fallback(lrow, outer_row);
                                let right_rows = self.eval_graph_pattern_with_outer(
                                    &sub_right,
                                    Some(&combined_outer),
                                    token,
                                )?;
                                for rrow in &right_rows {
                                    if let Some(merged) = merge_compatible(lrow, rrow) {
                                        local.push(merged);
                                    }
                                }
                                Ok(local)
                            })
                            .collect();
                    let mut out = Vec::new();
                    for batch in batches? {
                        out.extend(batch);
                    }
                    return Ok(out);
                }
                let mut out = Vec::new();
                for lrow in &left_rows {
                    check_cancelled(token)?;
                    let Some(sub_right) = substitute_pattern(right, lrow) else {
                        continue;
                    };
                    let combined_outer = with_outer_fallback(lrow, outer_row);
                    let right_rows = self.eval_graph_pattern_with_outer(
                        &sub_right,
                        Some(&combined_outer),
                        token,
                    )?;
                    for rrow in &right_rows {
                        if let Some(merged) = merge_compatible(lrow, rrow) {
                            out.push(merged);
                        }
                    }
                }
                Ok(out)
            }
            GraphPattern::LeftJoin {
                left,
                right,
                filter,
            } => {
                let left_rows = self.eval_graph_pattern_with_outer(left, outer_row, token)?;
                if left_rows.is_empty() {
                    return Ok(Vec::new());
                }
                // Hash LeftJoin fast path: evaluate independent `right` ONCE
                // (pushing exact semi-join individual domains from `left_rows` on
                // non-RL BGPs) and probe in `O(|L| + |R| + |out|)`!
                if outer_row.is_none() && pattern_is_self_contained(right) {
                    let right_rows = self.eval_right_with_semijoin(right, &left_rows, token)?;
                    if right_rows.is_empty() {
                        return Ok(left_rows);
                    }
                    return self.hash_left_join(
                        &left_rows,
                        &right_rows,
                        filter.as_ref(),
                        token,
                    );
                }
                if left_rows.len() >= 64 && rayon::current_num_threads() > 1 {
                    let batches: Result<Vec<Vec<BTreeMap<QueryVar, QueryValue>>>, ReasonerError> =
                        left_rows
                            .par_iter()
                            .map(|lrow| {
                                check_cancelled(token)?;
                                let mut local = Vec::new();
                                let mut matched_any = false;
                                if let Some(sub_right) = substitute_pattern(right, lrow) {
                                    let combined_outer = with_outer_fallback(lrow, outer_row);
                                    let right_rows = self.eval_graph_pattern_with_outer(
                                        &sub_right,
                                        Some(&combined_outer),
                                        token,
                                    )?;
                                    for rrow in &right_rows {
                                        if let Some(merged) = merge_compatible(lrow, rrow) {
                                            let passes = match filter {
                                                None => true,
                                                Some(f) => {
                                                    let eval_row =
                                                        with_outer_fallback(&merged, outer_row);
                                                    eval_filter_with_session(
                                                        f, &eval_row, self, token,
                                                    )?
                                                }
                                            };
                                            if passes {
                                                local.push(merged);
                                                matched_any = true;
                                            }
                                        }
                                    }
                                }
                                if !matched_any {
                                    local.push(lrow.clone());
                                }
                                Ok(local)
                            })
                            .collect();
                    let mut out = Vec::new();
                    for batch in batches? {
                        out.extend(batch);
                    }
                    return Ok(out);
                }
                let mut out = Vec::new();
                for lrow in &left_rows {
                    check_cancelled(token)?;
                    let mut matched_any = false;
                    if let Some(sub_right) = substitute_pattern(right, lrow) {
                        let combined_outer = with_outer_fallback(lrow, outer_row);
                        let right_rows = self.eval_graph_pattern_with_outer(
                            &sub_right,
                            Some(&combined_outer),
                            token,
                        )?;
                        for rrow in &right_rows {
                            if let Some(merged) = merge_compatible(lrow, rrow) {
                                let passes = match filter {
                                    None => true,
                                    Some(f) => {
                                        let eval_row = with_outer_fallback(&merged, outer_row);
                                        eval_filter_with_session(f, &eval_row, self, token)?
                                    }
                                };
                                if passes {
                                    out.push(merged);
                                    matched_any = true;
                                }
                            }
                        }
                    }
                    if !matched_any {
                        out.push(lrow.clone());
                    }
                }
                Ok(out)
            }
            GraphPattern::Minus { left, right } => {
                // W3C SPARQL 1.1 §8.2 exact `MINUS` semantics via O(|L| + |R|) Hash Anti-Join:
                // Retain `lrow` iff for every `rrow` in `right`, either
                // `lrow` and `rrow` are incompatible OR their domains are disjoint.
                let left_rows = self.eval_graph_pattern_with_outer(left, outer_row, token)?;
                if left_rows.is_empty() {
                    return Ok(left_rows);
                }
                let right_rows = self.eval_graph_pattern_with_outer(right, outer_row, token)?;
                if right_rows.is_empty() {
                    return Ok(left_rows);
                }
                hash_anti_join_minus(left_rows, &right_rows, token)
            }
            GraphPattern::Union(branches) => {
                if branches.len() >= 2 && rayon::current_num_threads() > 1 {
                    let parts: Result<Vec<Vec<BTreeMap<QueryVar, QueryValue>>>, ReasonerError> =
                        branches
                            .par_iter()
                            .map(|branch| {
                                self.eval_graph_pattern_with_outer(branch, outer_row, token)
                            })
                            .collect();
                    let mut out = Vec::new();
                    for part in parts? {
                        out.extend(part);
                    }
                    return Ok(out);
                }
                let mut out = Vec::new();
                for branch in branches {
                    check_cancelled(token)?;
                    out.extend(self.eval_graph_pattern_with_outer(branch, outer_row, token)?);
                }
                Ok(out)
            }
            GraphPattern::Subquery(sub) => match self.execute_sparql_query_with_cancel(sub, token)? {
                SparqlResult::Solutions { rows, .. } => Ok(rows),
                SparqlResult::Boolean(true) => Ok(vec![BTreeMap::new()]),
                SparqlResult::Boolean(false) => Ok(Vec::new()),
            },
            GraphPattern::Filter { pattern, filter } => {
                let rows = self.eval_graph_pattern_with_outer(pattern, outer_row, token)?;
                let mut out = Vec::with_capacity(rows.len());
                for row in rows {
                    check_cancelled(token)?;
                    let passes = if let Some(outer) = outer_row {
                        let combined = with_outer_fallback(&row, Some(outer));
                        eval_filter_with_session(filter, &combined, self, token)?
                    } else {
                        eval_filter_with_session(filter, &row, self, token)?
                    };
                    if passes {
                        out.push(row);
                    }
                }
                Ok(out)
            }
            GraphPattern::Values { rows, .. } => Ok(rows.clone()),
            GraphPattern::Extend { pattern, var, expr } => {
                let rows = self.eval_graph_pattern_with_outer(pattern, outer_row, token)?;
                let mut out = Vec::with_capacity(rows.len());
                for mut row in rows {
                    check_cancelled(token)?;
                    let eval_row = with_outer_fallback(&row, outer_row);
                    if let Some(val) = eval_value_expr(expr, &eval_row, interner) {
                        if let Some(existing) = row.get(var) {
                            if existing != &val {
                                continue;
                            }
                        } else {
                            row.insert(*var, val);
                        }
                    }
                    out.push(row);
                }
                Ok(out)
            }
            GraphPattern::Group {
                pattern,
                group_vars,
                aggregates,
            } => {
                let rows = self.eval_graph_pattern_with_outer(pattern, outer_row, token)?;
                let mut groups: BTreeMap<Vec<Option<QueryValue>>, Vec<BTreeMap<QueryVar, QueryValue>>> =
                    BTreeMap::new();
                for row in rows {
                    let key: Vec<Option<QueryValue>> =
                        group_vars.iter().map(|v| row.get(v).cloned()).collect();
                    groups.entry(key).or_default().push(row);
                }
                // W3C SPARQL 1.1 §18.2.4: an aggregate query with no GROUP BY
                // over an empty solution multiset still yields one empty group.
                if groups.is_empty() && group_vars.is_empty() {
                    groups.insert(Vec::new(), Vec::new());
                }
                let mut out = Vec::with_capacity(groups.len());
                for (key, group_rows) in groups {
                    check_cancelled(token)?;
                    let mut row = BTreeMap::new();
                    for (&gv, val) in group_vars.iter().zip(key) {
                        if let Some(v) = val {
                            row.insert(gv, v);
                        }
                    }
                    for agg in aggregates {
                        if let Some(val) = eval_aggregate(&agg.op, &group_rows, interner) {
                            row.insert(agg.var, val);
                        }
                    }
                    out.push(row);
                }
                Ok(out)
            }
        }
    }

    fn hash_left_join(
        &self,
        left_rows: &[BTreeMap<QueryVar, QueryValue>],
        right_rows: &[BTreeMap<QueryVar, QueryValue>],
        filter: Option<&QueryFilter>,
        token: &CancellationToken,
    ) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
        let keys = shared_always_bound_vars(left_rows, right_rows);
        if keys.is_empty() {
            let mut out = Vec::with_capacity(left_rows.len());
            for lrow in left_rows {
                check_cancelled(token)?;
                let mut matched_any = false;
                for rrow in right_rows {
                    if let Some(merged) = merge_compatible(lrow, rrow) {
                        let passes = match filter {
                            None => true,
                            Some(f) => eval_filter_with_session(f, &merged, self, token)?,
                        };
                        if passes {
                            out.push(merged);
                            matched_any = true;
                        }
                    }
                }
                if !matched_any {
                    out.push(lrow.clone());
                }
            }
            return Ok(out);
        }

        let mut index: FxMap<Vec<QueryValue>, Vec<usize>> = FxMap::default();
        for (ri, rrow) in right_rows.iter().enumerate() {
            let key: Vec<QueryValue> = keys.iter().map(|v| rrow[v].clone()).collect();
            index.entry(key).or_default().push(ri);
        }

        let mut out = Vec::with_capacity(left_rows.len());
        let mut probe_key = Vec::with_capacity(keys.len());
        for lrow in left_rows {
            check_cancelled(token)?;
            probe_key.clear();
            for v in &keys {
                probe_key.push(lrow[v].clone());
            }
            let mut matched_any = false;
            if let Some(bucket) = index.get(&probe_key) {
                for &ri in bucket {
                    if let Some(merged) = merge_compatible(lrow, &right_rows[ri]) {
                        let passes = match filter {
                            None => true,
                            Some(f) => eval_filter_with_session(f, &merged, self, token)?,
                        };
                        if passes {
                            out.push(merged);
                            matched_any = true;
                        }
                    }
                }
            }
            if !matched_any {
                out.push(lrow.clone());
            }
        }
        Ok(out)
    }
}

fn with_outer_fallback<'a>(
    row: &'a BTreeMap<QueryVar, QueryValue>,
    outer: Option<&'a BTreeMap<QueryVar, QueryValue>>,
) -> std::borrow::Cow<'a, BTreeMap<QueryVar, QueryValue>> {
    match outer {
        None => std::borrow::Cow::Borrowed(row),
        Some(o) if o.is_empty() => std::borrow::Cow::Borrowed(row),
        Some(o) => {
            let mut combined = row.clone();
            for (&k, v) in o {
                combined.entry(k).or_insert_with(|| v.clone());
            }
            std::borrow::Cow::Owned(combined)
        }
    }
}

fn resolve_construct_iri(
    term: &ConstructTerm,
    row: &BTreeMap<QueryVar, QueryValue>,
    interner: &sroiq_syntax::Interner,
) -> Option<String> {
    match term {
        ConstructTerm::Iri(iri) => Some(iri.clone()),
        ConstructTerm::Var(v) => match row.get(v) {
            Some(QueryValue::Individual(ind)) => interner.resolve_individual(*ind).map(str::to_owned),
            _ => None,
        },
        ConstructTerm::Literal(_) => None,
    }
}

fn resolve_construct_object(
    term: &ConstructTerm,
    row: &BTreeMap<QueryVar, QueryValue>,
    interner: &sroiq_syntax::Interner,
) -> Option<ConstructObject> {
    match term {
        ConstructTerm::Iri(iri) => Some(ConstructObject::Iri(iri.clone())),
        ConstructTerm::Literal(lit) => Some(ConstructObject::Literal(lit.clone())),
        ConstructTerm::Var(v) => match row.get(v) {
            Some(QueryValue::Individual(ind)) => interner
                .resolve_individual(*ind)
                .map(|s| ConstructObject::Iri(s.to_owned())),
            Some(QueryValue::Literal(lit)) => Some(ConstructObject::Literal(lit.clone())),
            None => None,
        },
    }
}

/// Compute the deterministic sorted list of variables bound in EVERY row of
/// both `left_rows` and `right_rows`.
fn shared_always_bound_vars(
    left_rows: &[BTreeMap<QueryVar, QueryValue>],
    right_rows: &[BTreeMap<QueryVar, QueryValue>],
) -> Vec<QueryVar> {
    if left_rows.is_empty() || right_rows.is_empty() {
        return Vec::new();
    }
    let mut cands: Vec<QueryVar> = left_rows[0]
        .keys()
        .copied()
        .filter(|v| right_rows[0].contains_key(v))
        .collect();
    if cands.is_empty() {
        return cands;
    }
    for row in &left_rows[1..] {
        cands.retain(|v| row.contains_key(v));
        if cands.is_empty() {
            return cands;
        }
    }
    for row in &right_rows[1..] {
        cands.retain(|v| row.contains_key(v));
        if cands.is_empty() {
            return cands;
        }
    }
    cands
}

/// Deterministic `O(|L| + |R| + |out|)` key-indexed Hash Inner Join.
fn hash_inner_join(
    left_rows: &[BTreeMap<QueryVar, QueryValue>],
    right_rows: &[BTreeMap<QueryVar, QueryValue>],
    token: &CancellationToken,
) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
    let keys = shared_always_bound_vars(left_rows, right_rows);
    if keys.is_empty() {
        let mut out = Vec::new();
        for lrow in left_rows {
            check_cancelled(token)?;
            for rrow in right_rows {
                if let Some(merged) = merge_compatible(lrow, rrow) {
                    out.push(merged);
                }
            }
        }
        return Ok(out);
    }

    let mut index: FxMap<Vec<QueryValue>, Vec<usize>> = FxMap::default();
    for (ri, rrow) in right_rows.iter().enumerate() {
        let key: Vec<QueryValue> = keys.iter().map(|v| rrow[v].clone()).collect();
        index.entry(key).or_default().push(ri);
    }

    let mut out = Vec::new();
    let mut probe_key = Vec::with_capacity(keys.len());
    for lrow in left_rows {
        check_cancelled(token)?;
        probe_key.clear();
        for v in &keys {
            probe_key.push(lrow[v].clone());
        }
        if let Some(bucket) = index.get(&probe_key) {
            for &ri in bucket {
                if let Some(merged) = merge_compatible(lrow, &right_rows[ri]) {
                    out.push(merged);
                }
            }
        }
    }
    Ok(out)
}

/// Always-exact W3C SPARQL 1.1 §8.2 `MINUS` via `O(|L| + |R|)` Hash Anti-Join.
///
/// - When `shared_always_bound_vars(L, R)` is non-empty, hashes `R` on that
///   composite key and checks only colliding buckets (domain overlap is
///   guaranteed by the shared key).
/// - Otherwise (sparse `OPTIONAL` variables), builds an inverted
///   `(QueryVar, QueryValue) -> Vec<usize>` index over `R`: any `rrow` that
///   shares at least one domain variable AND is compatible with `lrow` MUST
///   match `lrow` on at least one `(k, v)` pair!
fn hash_anti_join_minus(
    left_rows: Vec<BTreeMap<QueryVar, QueryValue>>,
    right_rows: &[BTreeMap<QueryVar, QueryValue>],
    token: &CancellationToken,
) -> Result<Vec<BTreeMap<QueryVar, QueryValue>>, ReasonerError> {
    let keys = shared_always_bound_vars(&left_rows, right_rows);
    if !keys.is_empty() {
        let mut index: FxMap<Vec<QueryValue>, Vec<usize>> = FxMap::default();
        for (ri, rrow) in right_rows.iter().enumerate() {
            let key: Vec<QueryValue> = keys.iter().map(|v| rrow[v].clone()).collect();
            index.entry(key).or_default().push(ri);
        }
        let mut out = Vec::with_capacity(left_rows.len());
        let mut probe_key = Vec::with_capacity(keys.len());
        for lrow in left_rows {
            check_cancelled(token)?;
            probe_key.clear();
            for v in &keys {
                probe_key.push(lrow[v].clone());
            }
            let subtracted = index.get(&probe_key).is_some_and(|bucket| {
                bucket
                    .iter()
                    .any(|&ri| merge_compatible(&lrow, &right_rows[ri]).is_some())
            });
            if !subtracted {
                out.push(lrow);
            }
        }
        return Ok(out);
    }

    // Sparse fallback: inverted `(QueryVar, QueryValue) -> Vec<usize>` index.
    let mut inverted: FxMap<(QueryVar, QueryValue), Vec<usize>> = FxMap::default();
    for (ri, rrow) in right_rows.iter().enumerate() {
        for (&k, v) in rrow {
            inverted.entry((k, v.clone())).or_default().push(ri);
        }
    }
    let mut seen_stamp: Vec<u32> = vec![0; right_rows.len()];
    let mut cur_stamp: u32 = 0;
    let mut out = Vec::with_capacity(left_rows.len());
    for lrow in left_rows {
        check_cancelled(token)?;
        cur_stamp = cur_stamp.wrapping_add(1);
        if cur_stamp == 0 {
            seen_stamp.fill(0);
            cur_stamp = 1;
        }
        let mut subtracted = false;
        'outer: for (&k, v) in &lrow {
            if let Some(bucket) = inverted.get(&(k, v.clone())) {
                for &ri in bucket {
                    if seen_stamp[ri] == cur_stamp {
                        continue;
                    }
                    seen_stamp[ri] = cur_stamp;
                    if merge_compatible(&lrow, &right_rows[ri]).is_some() {
                        subtracted = true;
                        break 'outer;
                    }
                }
            }
        }
        if !subtracted {
            out.push(lrow);
        }
    }
    Ok(out)
}

fn filter_has_exists(f: &QueryFilter) -> bool {
    match f {
        QueryFilter::Exists(_) => true,
        QueryFilter::And(a, b) | QueryFilter::Or(a, b) => {
            filter_has_exists(a) || filter_has_exists(b)
        }
        QueryFilter::Not(inner) => filter_has_exists(inner),
        _ => false,
    }
}

fn collect_value_expr_vars(expr: &ValueExpr, out: &mut FxSet<QueryVar>) {
    match expr {
        ValueExpr::Var(v) => {
            out.insert(*v);
        }
        ValueExpr::Value(_) => {}
        ValueExpr::Add(a, b)
        | ValueExpr::Sub(a, b)
        | ValueExpr::Mul(a, b)
        | ValueExpr::Div(a, b)
        | ValueExpr::StrBefore(a, b)
        | ValueExpr::StrAfter(a, b) => {
            collect_value_expr_vars(a, out);
            collect_value_expr_vars(b, out);
        }
        ValueExpr::Neg(a)
        | ValueExpr::Abs(a)
        | ValueExpr::Round(a)
        | ValueExpr::Ceil(a)
        | ValueExpr::Floor(a)
        | ValueExpr::Str(a)
        | ValueExpr::Lang(a)
        | ValueExpr::Datatype(a)
        | ValueExpr::LCase(a)
        | ValueExpr::UCase(a)
        | ValueExpr::StrLen(a) => collect_value_expr_vars(a, out),
        ValueExpr::SubStr {
            text,
            start,
            length,
        } => {
            collect_value_expr_vars(text, out);
            collect_value_expr_vars(start, out);
            if let Some(l) = length {
                collect_value_expr_vars(l, out);
            }
        }
        ValueExpr::Concat(parts) | ValueExpr::Coalesce(parts) => {
            for p in parts {
                collect_value_expr_vars(p, out);
            }
        }
        ValueExpr::If(cond, t, e) => {
            collect_filter_vars(cond, out);
            collect_value_expr_vars(t, out);
            collect_value_expr_vars(e, out);
        }
    }
}

fn collect_filter_expr_vars(expr: &FilterExpr, out: &mut FxSet<QueryVar>) {
    match expr {
        FilterExpr::Var(v) => {
            out.insert(*v);
        }
        FilterExpr::Value(_) => {}
        FilterExpr::Expr(ve) => collect_value_expr_vars(ve, out),
    }
}

fn collect_filter_vars(f: &QueryFilter, out: &mut FxSet<QueryVar>) {
    match f {
        QueryFilter::Equals(a, b)
        | QueryFilter::NotEquals(a, b)
        | QueryFilter::LessThan(a, b)
        | QueryFilter::LessOrEqual(a, b)
        | QueryFilter::GreaterThan(a, b)
        | QueryFilter::GreaterOrEqual(a, b) => {
            collect_filter_expr_vars(a, out);
            collect_filter_expr_vars(b, out);
        }
        QueryFilter::Bound(v)
        | QueryFilter::IsIri(v)
        | QueryFilter::IsLiteral(v)
        | QueryFilter::LangMatches { var: v, .. }
        | QueryFilter::Contains { var: v, .. }
        | QueryFilter::StartsWith { var: v, .. }
        | QueryFilter::EndsWith { var: v, .. } => {
            out.insert(*v);
        }
        QueryFilter::Regex { expr, .. } => collect_value_expr_vars(expr, out),
        QueryFilter::In(lhs, items) | QueryFilter::NotIn(lhs, items) => {
            collect_filter_expr_vars(lhs, out);
            for it in items {
                collect_filter_expr_vars(it, out);
            }
        }
        QueryFilter::And(a, b) | QueryFilter::Or(a, b) => {
            collect_filter_vars(a, out);
            collect_filter_vars(b, out);
        }
        QueryFilter::Not(inner) => collect_filter_vars(inner, out),
        QueryFilter::Exists(_) => {}
    }
}

fn collect_pattern_bound_vars(pat: &GraphPattern, out: &mut FxSet<QueryVar>) {
    match pat {
        GraphPattern::Bgp(atoms) => {
            for v in collect_atom_vars(atoms) {
                out.insert(v);
            }
        }
        GraphPattern::Graph { graph, pattern } => {
            if let GraphTerm::Var(v) = graph {
                out.insert(*v);
            }
            collect_pattern_bound_vars(pattern, out);
        }
        GraphPattern::Join(l, r)
        | GraphPattern::LeftJoin {
            left: l, right: r, ..
        } => {
            collect_pattern_bound_vars(l, out);
            collect_pattern_bound_vars(r, out);
        }
        GraphPattern::Minus { left, .. } => collect_pattern_bound_vars(left, out),
        GraphPattern::Union(branches) => {
            for b in branches {
                collect_pattern_bound_vars(b, out);
            }
        }
        GraphPattern::Filter { pattern, .. } => collect_pattern_bound_vars(pattern, out),
        GraphPattern::Values { vars, .. } => {
            for &v in vars {
                out.insert(v);
            }
        }
        GraphPattern::Extend { pattern, var, .. } => {
            collect_pattern_bound_vars(pattern, out);
            out.insert(*var);
        }
        GraphPattern::Group {
            group_vars,
            aggregates,
            ..
        } => {
            for &v in group_vars {
                out.insert(v);
            }
            for agg in aggregates {
                out.insert(agg.var);
            }
        }
        GraphPattern::Subquery(sub) => {
            if let SparqlQueryKind::Select { projected, .. } = &sub.kind {
                for &v in projected {
                    out.insert(v);
                }
            }
        }
    }
}

/// `true` iff `pattern` can be evaluated bottom-up independently of any outer
/// `left` bindings (no `FILTER`/`BIND`/`EXISTS` referencing variables outside
/// `pattern`'s own bound domain).
fn pattern_is_self_contained(pat: &GraphPattern) -> bool {
    match pat {
        GraphPattern::Bgp(_) | GraphPattern::Values { .. } | GraphPattern::Subquery(_) => true,
        GraphPattern::Graph { pattern, .. } => pattern_is_self_contained(pattern),
        GraphPattern::Join(l, r) | GraphPattern::Minus { left: l, right: r } => {
            pattern_is_self_contained(l) && pattern_is_self_contained(r)
        }
        GraphPattern::LeftJoin {
            left,
            right,
            filter,
        } => {
            if !pattern_is_self_contained(left) || !pattern_is_self_contained(right) {
                return false;
            }
            if let Some(f) = filter {
                if filter_has_exists(f) {
                    return false;
                }
                let mut bound = FxSet::default();
                collect_pattern_bound_vars(left, &mut bound);
                collect_pattern_bound_vars(right, &mut bound);
                let mut fvars = FxSet::default();
                collect_filter_vars(f, &mut fvars);
                if !fvars.iter().all(|v| bound.contains(v)) {
                    return false;
                }
            }
            true
        }
        GraphPattern::Union(branches) => branches.iter().all(pattern_is_self_contained),
        GraphPattern::Filter { pattern, filter } => {
            if !pattern_is_self_contained(pattern) || filter_has_exists(filter) {
                return false;
            }
            let mut bound = FxSet::default();
            collect_pattern_bound_vars(pattern, &mut bound);
            let mut fvars = FxSet::default();
            collect_filter_vars(filter, &mut fvars);
            fvars.iter().all(|v| bound.contains(v))
        }
        GraphPattern::Extend { pattern, expr, .. } => {
            if !pattern_is_self_contained(pattern) {
                return false;
            }
            let mut bound = FxSet::default();
            collect_pattern_bound_vars(pattern, &mut bound);
            let mut evars = FxSet::default();
            collect_value_expr_vars(expr, &mut evars);
            evars.iter().all(|v| bound.contains(v))
        }
        GraphPattern::Group { pattern, .. } => pattern_is_self_contained(pattern),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{Axiom, Datatype, Ontology, SubRoleExpression};

    #[test]
    fn cq_multi_hop_role_chain_inverse_functional_equality_and_data_join() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("Person");
        let elder = o.interner_mut().intern_concept("Elder");
        let has_father = o.interner_mut().intern_role("hasFather");
        let has_parent = o.interner_mut().intern_role("hasParent");
        let has_grandparent = o.interner_mut().intern_role("hasGrandparent");
        let is_parent_of = o.interner_mut().intern_role("isParentOf");
        let has_age = o.interner_mut().intern_data_property("hasAge");
        let alice = o.interner_mut().intern_individual("alice");
        let bob = o.interner_mut().intern_individual("bob");
        let robert = o.interner_mut().intern_individual("robert");
        let charlie = o.interner_mut().intern_individual("charlie");
        let age_70 = Literal::typed("70", Datatype::Integer);

        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(elder), Concept::named(person)),
            Axiom::FunctionalObjectProperty(Role::Atomic(has_father)),
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(has_father)),
                Role::Atomic(has_parent),
            ),
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Chain(vec![
                    Role::Atomic(has_parent),
                    Role::Atomic(has_parent),
                ]),
                Role::Atomic(has_grandparent),
            ),
            Axiom::InverseObjectProperties(Role::Atomic(has_parent), Role::Atomic(is_parent_of)),
            Axiom::ObjectPropertyDomain(Role::Atomic(has_parent), Concept::named(person)),
            Axiom::ClassAssertion(Concept::named(elder), charlie),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_father), alice, bob),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_father), alice, robert),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_parent), robert, charlie),
            Axiom::DataPropertyAssertion(has_age, charlie, age_70.clone()),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        // SELECT ?x ?gp ?age WHERE {
        //   Person(?x) . hasGrandparent(?x, ?gp) . Elder(?gp) . hasAge(?gp, ?age)
        // }
        let x = QueryVar(0);
        let gp = QueryVar(1);
        let age = QueryVar(2);
        let query = ConjunctiveQuery::new(
            vec![x, gp, age],
            vec![
                QueryAtom::Class(Concept::named(person), IndividualTerm::Var(x)),
                QueryAtom::ObjectProperty(
                    Role::Atomic(has_grandparent),
                    IndividualTerm::Var(x),
                    IndividualTerm::Var(gp),
                ),
                QueryAtom::Class(Concept::named(elder), IndividualTerm::Var(gp)),
                QueryAtom::DataProperty(has_age, IndividualTerm::Var(gp), DataTerm::Var(age)),
            ],
        );

        let rows = session.answer_conjunctive_query(&query).unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0][&x], QueryValue::Individual(alice));
        assert_eq!(rows[0][&gp], QueryValue::Individual(charlie));
        assert_eq!(rows[0][&age], QueryValue::Literal(age_70));

        // Undistinguished existential variable + inverse role + SameAs deduplication:
        // SELECT ?child WHERE { isParentOf(?p, ?child) . SameAs(?p, bob) }
        // Both ?p = bob and ?p = robert satisfy the body, projecting to 1 unique ?child = alice.
        let p = QueryVar(10);
        let child = QueryVar(11);
        let proj_query = ConjunctiveQuery::new(
            vec![child],
            vec![
                QueryAtom::ObjectProperty(
                    Role::Atomic(is_parent_of),
                    IndividualTerm::Var(p),
                    IndividualTerm::Var(child),
                ),
                QueryAtom::SameAs(IndividualTerm::Var(p), IndividualTerm::Constant(bob)),
            ],
        );
        let proj_rows = session.answer_conjunctive_query(&proj_query).unwrap();
        assert_eq!(proj_rows.len(), 1);
        assert_eq!(proj_rows[0][&child], QueryValue::Individual(alice));
        assert!(session.ask_conjunctive_query(&proj_query).unwrap());
    }

    #[test]
    fn cq_handles_complex_concepts_different_from_empty_and_inconsistent() {
        let mut o = Ontology::new();
        let cat = o.interner_mut().intern_concept("Cat");
        let dog = o.interner_mut().intern_concept("Dog");
        let pet = o.interner_mut().intern_concept("Pet");
        let owns = o.interner_mut().intern_role("owns");
        let alice = o.interner_mut().intern_individual("alice");
        let fido = o.interner_mut().intern_individual("fido");
        let whiskers = o.interner_mut().intern_individual("whiskers");

        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(cat), Concept::named(pet)),
            Axiom::SubClassOf(Concept::named(dog), Concept::named(pet)),
            Axiom::DisjointClasses(vec![Concept::named(cat), Concept::named(dog)]),
            Axiom::ClassAssertion(Concept::named(dog), fido),
            Axiom::ClassAssertion(Concept::named(cat), whiskers),
            Axiom::ObjectPropertyAssertion(Role::Atomic(owns), alice, fido),
            Axiom::ObjectPropertyAssertion(Role::Atomic(owns), alice, whiskers),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        // Complex concept atom (∃owns.Dog)(?owner) + DifferentFrom(?p1, ?p2)
        let owner = QueryVar(0);
        let p1 = QueryVar(1);
        let p2 = QueryVar(2);
        let query = ConjunctiveQuery::new(
            vec![owner, p1, p2],
            vec![
                QueryAtom::Class(
                    Concept::exists(Role::Atomic(owns), Concept::named(dog)),
                    IndividualTerm::Var(owner),
                ),
                QueryAtom::ObjectProperty(
                    Role::Atomic(owns),
                    IndividualTerm::Var(owner),
                    IndividualTerm::Var(p1),
                ),
                QueryAtom::ObjectProperty(
                    Role::Atomic(owns),
                    IndividualTerm::Var(owner),
                    IndividualTerm::Var(p2),
                ),
                QueryAtom::DifferentFrom(IndividualTerm::Var(p1), IndividualTerm::Var(p2)),
            ],
        );

        let rows = session.answer_conjunctive_query(&query).unwrap();
        // Ordered pairs (fido, whiskers) and (whiskers, fido)
        assert_eq!(rows.len(), 2);
        assert!(rows.iter().all(|r| r[&owner] == QueryValue::Individual(alice)));

        // Unsatisfiable query returns empty and ask == false
        let impossible = ConjunctiveQuery::ask(vec![
            QueryAtom::Class(Concept::named(cat), IndividualTerm::Var(p1)),
            QueryAtom::Class(Concept::named(dog), IndividualTerm::Var(p1)),
        ]);
        assert!(!session.ask_conjunctive_query(&impossible).unwrap());
        assert!(session.answer_conjunctive_query(&impossible).unwrap().is_empty());

        // Cancellation returns ReasonerError::Cancelled
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.answer_conjunctive_query_with_cancel(&query, &token),
            Err(ReasonerError::Cancelled)
        ));

        // Inconsistent ontology entails boolean ASK queries (ex falso quodlibet)
        let mut inc = Ontology::new();
        let a = inc.interner_mut().intern_concept("A");
        let x_ind = inc.interner_mut().intern_individual("x");
        inc.extend_axioms([
            Axiom::ClassAssertion(Concept::named(a), x_ind),
            Axiom::ClassAssertion(Concept::not(Concept::named(a)), x_ind),
        ]);
        let inc_session = ReasonerSession::from_ontology(inc).unwrap();
        let ask_q = ConjunctiveQuery::ask(vec![QueryAtom::Class(
            Concept::named(a),
            IndividualTerm::Var(QueryVar(0)),
        )]);
        assert!(inc_session.ask_conjunctive_query(&ask_q).unwrap());
    }

    #[test]
    fn cq_rejects_invalid_mixed_or_unbound_distinguished_variables() {
        let mut o = Ontology::new();
        let a = o.interner_mut().intern_concept("A");
        let p = o.interner_mut().intern_data_property("p");
        let session = ReasonerSession::from_ontology(o).unwrap();

        // Mixed individual + data variable
        let v = QueryVar(0);
        let mixed = ConjunctiveQuery::new(
            vec![v],
            vec![
                QueryAtom::Class(Concept::named(a), IndividualTerm::Var(v)),
                QueryAtom::DataProperty(p, IndividualTerm::Var(QueryVar(1)), DataTerm::Var(v)),
            ],
        );
        assert!(matches!(
            session.answer_conjunctive_query(&mixed),
            Err(ReasonerError::InvalidArgument(_))
        ));

        // Distinguished variable not present in any atom
        let unbound = ConjunctiveQuery::new(
            vec![QueryVar(99)],
            vec![QueryAtom::Class(
                Concept::named(a),
                IndividualTerm::Var(QueryVar(0)),
            )],
        );
        assert!(matches!(
            session.answer_conjunctive_query(&unbound),
            Err(ReasonerError::InvalidArgument(_))
        ));
    }
}
