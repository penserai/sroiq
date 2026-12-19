//! Production W3C SPARQL 1.1 parser (backed by [`spargebra`]) and OWL 2 DL
//! Entailment Regime query lowering for
//! [`ReasonerSession::query_sparql`](crate::ReasonerSession::query_sparql).
//!
//! - [`parse_sparql_syntax`] parses arbitrary W3C SPARQL 1.1 queries (`SELECT`,
//!   `CONSTRUCT`, `DESCRIBE`, `ASK`, property paths, blank nodes, collections,
//!   `OPTIONAL`, `UNION`, `MINUS`, `BIND`, `VALUES`, `GRAPH`, `SERVICE`,
//!   subqueries, `GROUP BY`, `HAVING`, `ORDER BY`, `LIMIT`, `OFFSET`, full
//!   `FILTER` expressions, Unicode escapes, triple-quoted literals, etc.).
//! - [`parse_sparql_owl`] lowers parsed `SELECT` and `ASK` queries into a
//!   [`SparqlQuery`] over an ontology's [`Interner`] for exact SROIQ entailment
//!   evaluation.

use std::collections::{BTreeMap, BTreeSet};

use spargebra::SparqlParser;
use spargebra::algebra::{
    AggregateExpression as SpAggregate, AggregateFunction as SpAggFunc, Expression as SpExpr,
    Function as SpFunc, GraphPattern as SpGraphPattern, OrderExpression as SpOrder,
    PropertyPathExpression as SpPath,
};
use spargebra::term::{
    GraphName as SpGraphName, GraphNamePattern as SpGraphNamePattern,
    GroundTerm as SpGroundTerm, GroundTermPattern as SpGroundTermPattern, Literal as SpLiteral,
    NamedNodePattern as SpPredPattern, NamedOrBlankNode as SpSubject, Term as SpTerm,
    TermPattern as SpTermPattern, Variable as SpVar,
};
use spargebra::GraphUpdateOperation;
use sroiq_syntax::{Axiom, Concept, Datatype, Interner, Literal, Role};

use super::cq::{
    AggregateBinding, AggregateOp, ConstructObject, ConstructTerm, ConstructTriple,
    ConstructTripleTemplate, DataTerm, FilterExpr, GraphPattern, GraphTerm, IndividualTerm,
    OrderBy, QueryAtom, QueryFilter, QueryValue, QueryVar, SparqlPropertyPath, SparqlQuery,
    SparqlQueryKind, SparqlResult, ValueExpr,
};
use super::{RealizationDelta, ReasonerSession};
use crate::cancel::CancellationToken;
use crate::precondition::AboxDelta;
use crate::reasoner::ReasonerError;

const RDF_TYPE: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";
const OWL_SAME_AS: &str = "http://www.w3.org/2002/07/owl#sameAs";
const OWL_DIFFERENT_FROM: &str = "http://www.w3.org/2002/07/owl#differentFrom";
const OWL_THING: &str = "http://www.w3.org/2002/07/owl#Thing";
const OWL_NOTHING: &str = "http://www.w3.org/2002/07/owl#Nothing";

/// Parse any W3C SPARQL 1.1 query string into a [`spargebra::Query`] AST.
pub fn parse_sparql_syntax(sparql: &str) -> Result<spargebra::Query, ReasonerError> {
    parse_sparql_syntax_with_base(sparql, None)
}

/// Parse any W3C SPARQL 1.1 query string with an optional base IRI for
/// resolving relative IRI references (e.g. `FROM <data.ttl>`).
pub fn parse_sparql_syntax_with_base(
    sparql: &str,
    base_iri: Option<&str>,
) -> Result<spargebra::Query, ReasonerError> {
    let mut parser = SparqlParser::new();
    if let Some(base) = base_iri {
        parser = parser
            .with_base_iri(base)
            .map_err(|e| ReasonerError::InvalidArgument(format!("invalid SPARQL base IRI: {e}")))?;
    }
    parser
        .parse_query(sparql)
        .map_err(|e| ReasonerError::InvalidArgument(format!("SPARQL syntax error: {e}")))
}

struct Lowerer<'a> {
    interner: &'a Interner,
    var_to_id: BTreeMap<String, QueryVar>,
    bnode_to_id: BTreeMap<String, QueryVar>,
    id_to_var: BTreeMap<QueryVar, String>,
    next_var_id: u32,
}

impl<'a> Lowerer<'a> {
    fn new(interner: &'a Interner) -> Self {
        Self {
            interner,
            var_to_id: BTreeMap::new(),
            bnode_to_id: BTreeMap::new(),
            id_to_var: BTreeMap::new(),
            next_var_id: 0,
        }
    }

    fn intern_var(&mut self, v: &SpVar) -> QueryVar {
        let name = v.as_str();
        if let Some(&id) = self.var_to_id.get(name) {
            return id;
        }
        let id = QueryVar(self.next_var_id);
        self.next_var_id += 1;
        self.var_to_id.insert(name.to_string(), id);
        self.id_to_var.insert(id, name.to_string());
        id
    }

    /// Lower a SPARQL blank node (e.g. `_:b0`, `[ ... ]`, or `spargebra`'s
    /// desugared sequence property path bridge node) into an undistinguished
    /// existential [`QueryVar`] that is excluded from `SELECT *` projection.
    fn intern_bnode(&mut self, bn_label: &str) -> QueryVar {
        if let Some(&id) = self.bnode_to_id.get(bn_label) {
            return id;
        }
        let id = QueryVar(self.next_var_id);
        self.next_var_id += 1;
        self.bnode_to_id.insert(bn_label.to_string(), id);
        id
    }

    fn lower_literal(&self, lit: &SpLiteral) -> Literal {
        if let Some(lang) = lit.language() {
            Literal::typed(format!("{}@{}", lit.value(), lang), Datatype::PlainLiteral)
        } else {
            let dt = Datatype::from_iri(lit.datatype().as_str());
            Literal::typed(lit.value(), dt)
        }
    }

    fn lower_ind_term(&mut self, term: &SpTermPattern) -> Result<IndividualTerm, ReasonerError> {
        match term {
            SpTermPattern::Variable(v) => Ok(IndividualTerm::Var(self.intern_var(v))),
            SpTermPattern::NamedNode(nn) => {
                let iri = nn.as_str();
                let ind = self.interner.get_individual(iri).ok_or_else(|| {
                    ReasonerError::InvalidArgument(format!(
                        "SPARQL query references unknown individual IRI <{iri}>"
                    ))
                })?;
                Ok(IndividualTerm::Constant(ind))
            }
            SpTermPattern::BlankNode(bn) => Ok(IndividualTerm::Var(self.intern_bnode(bn.as_str()))),
            other => Err(ReasonerError::InvalidArgument(format!(
                "SPARQL-OWL: term {other} not allowed in individual position"
            ))),
        }
    }

    fn lower_data_term(&mut self, term: &SpTermPattern) -> Result<DataTerm, ReasonerError> {
        match term {
            SpTermPattern::Variable(v) => Ok(DataTerm::Var(self.intern_var(v))),
            SpTermPattern::Literal(l) => Ok(DataTerm::Constant(self.lower_literal(l))),
            SpTermPattern::BlankNode(bn) => Ok(DataTerm::Var(self.intern_bnode(bn.as_str()))),
            other => Err(ReasonerError::InvalidArgument(format!(
                "SPARQL-OWL: term {other} not allowed in data-property value position"
            ))),
        }
    }

    fn lower_predicate_triple(
        &mut self,
        subj: &SpTermPattern,
        pred_iri: &str,
        inverted: bool,
        obj: &SpTermPattern,
    ) -> Result<QueryAtom, ReasonerError> {
        let s_ind = self.lower_ind_term(subj)?;

        if !inverted && pred_iri == RDF_TYPE {
            let SpTermPattern::NamedNode(class_nn) = obj else {
                return Err(ReasonerError::InvalidArgument(format!(
                    "SPARQL-OWL: rdf:type object must be a named class IRI, got {obj}"
                )));
            };
            let class_iri = class_nn.as_str();
            let concept = if class_iri == OWL_THING {
                Concept::Top
            } else if class_iri == OWL_NOTHING {
                Concept::Bottom
            } else {
                let c = self.interner.get_concept(class_iri).ok_or_else(|| {
                    ReasonerError::InvalidArgument(format!(
                        "SPARQL query references unknown class IRI <{class_iri}>"
                    ))
                })?;
                Concept::Named(c)
            };
            return Ok(QueryAtom::Class(concept, s_ind));
        }

        if !inverted && pred_iri == OWL_SAME_AS {
            let o_ind = self.lower_ind_term(obj)?;
            return Ok(QueryAtom::SameAs(s_ind, o_ind));
        }

        if !inverted && pred_iri == OWL_DIFFERENT_FROM {
            let o_ind = self.lower_ind_term(obj)?;
            return Ok(QueryAtom::DifferentFrom(s_ind, o_ind));
        }

        if let Some(rn) = self.interner.get_role(pred_iri) {
            let role = if inverted {
                Role::Inverse(rn)
            } else {
                Role::Atomic(rn)
            };
            let o_ind = self.lower_ind_term(obj)?;
            return Ok(QueryAtom::ObjectProperty(role, s_ind, o_ind));
        }

        if !inverted
            && let Some(dp) = self.interner.get_data_property(pred_iri)
        {
            let d_term = self.lower_data_term(obj)?;
            return Ok(QueryAtom::DataProperty(dp, s_ind, d_term));
        }

        Err(ReasonerError::InvalidArgument(format!(
            "SPARQL query references unknown property IRI <{pred_iri}>"
        )))
    }

    fn lower_path_expr(&self, path: &SpPath) -> Result<SparqlPropertyPath, ReasonerError> {
        match path {
            SpPath::NamedNode(nn) => {
                let iri = nn.as_str();
                let rn = self.interner.get_role(iri).ok_or_else(|| {
                    ReasonerError::InvalidArgument(format!(
                        "SPARQL property path references unknown object property IRI <{iri}>"
                    ))
                })?;
                Ok(SparqlPropertyPath::Role(Role::Atomic(rn)))
            }
            SpPath::Reverse(inner) => match inner.as_ref() {
                SpPath::NamedNode(nn) => {
                    let iri = nn.as_str();
                    let rn = self.interner.get_role(iri).ok_or_else(|| {
                        ReasonerError::InvalidArgument(format!(
                            "SPARQL property path references unknown object property IRI <{iri}>"
                        ))
                    })?;
                    Ok(SparqlPropertyPath::Role(Role::Inverse(rn)))
                }
                other => Ok(SparqlPropertyPath::Inverse(Box::new(
                    self.lower_path_expr(other)?,
                ))),
            },
            SpPath::Sequence(a, b) => Ok(SparqlPropertyPath::Sequence(
                Box::new(self.lower_path_expr(a)?),
                Box::new(self.lower_path_expr(b)?),
            )),
            SpPath::Alternative(a, b) => Ok(SparqlPropertyPath::Alternative(
                Box::new(self.lower_path_expr(a)?),
                Box::new(self.lower_path_expr(b)?),
            )),
            SpPath::ZeroOrMore(inner) => Ok(SparqlPropertyPath::ZeroOrMore(Box::new(
                self.lower_path_expr(inner)?,
            ))),
            SpPath::OneOrMore(inner) => Ok(SparqlPropertyPath::OneOrMore(Box::new(
                self.lower_path_expr(inner)?,
            ))),
            SpPath::ZeroOrOne(inner) => Ok(SparqlPropertyPath::ZeroOrOne(Box::new(
                self.lower_path_expr(inner)?,
            ))),
            SpPath::NegatedPropertySet(nodes) => {
                let mut excluded = Vec::with_capacity(nodes.len());
                for nn in nodes {
                    if let Some(rn) = self.interner.get_role(nn.as_str()) {
                        excluded.push(rn);
                    }
                }
                Ok(SparqlPropertyPath::NegatedPropertySet(excluded))
            }
        }
    }

    fn lower_path(
        &mut self,
        subj: &SpTermPattern,
        path: &SpPath,
        obj: &SpTermPattern,
    ) -> Result<QueryAtom, ReasonerError> {
        match path {
            SpPath::NamedNode(nn) => self.lower_predicate_triple(subj, nn.as_str(), false, obj),
            SpPath::Reverse(inner) if matches!(inner.as_ref(), SpPath::NamedNode(_)) => {
                let SpPath::NamedNode(nn) = inner.as_ref() else {
                    unreachable!()
                };
                self.lower_predicate_triple(subj, nn.as_str(), true, obj)
            }
            other => {
                let s_ind = self.lower_ind_term(subj)?;
                let o_ind = self.lower_ind_term(obj)?;
                let lowered = self.lower_path_expr(other)?;
                Ok(QueryAtom::PropertyPath(lowered, s_ind, o_ind))
            }
        }
    }

    fn lower_filter_expr(&mut self, expr: &SpExpr) -> Result<FilterExpr, ReasonerError> {
        match expr {
            SpExpr::Variable(v) => Ok(FilterExpr::Var(self.intern_var(v))),
            SpExpr::Literal(l) => Ok(FilterExpr::Value(QueryValue::Literal(
                self.lower_literal(l),
            ))),
            SpExpr::NamedNode(nn) => {
                let iri = nn.as_str();
                let ind = self.interner.get_individual(iri).ok_or_else(|| {
                    ReasonerError::InvalidArgument(format!(
                        "SPARQL FILTER references unknown individual IRI <{iri}>"
                    ))
                })?;
                Ok(FilterExpr::Value(QueryValue::Individual(ind)))
            }
            other => Ok(FilterExpr::Expr(Box::new(self.lower_value_expr(other)?))),
        }
    }

    fn lower_filter(&mut self, expr: &SpExpr) -> Result<QueryFilter, ReasonerError> {
        match expr {
            SpExpr::Or(a, b) => Ok(QueryFilter::Or(
                Box::new(self.lower_filter(a)?),
                Box::new(self.lower_filter(b)?),
            )),
            SpExpr::And(a, b) => Ok(QueryFilter::And(
                Box::new(self.lower_filter(a)?),
                Box::new(self.lower_filter(b)?),
            )),
            SpExpr::Not(inner) => match inner.as_ref() {
                SpExpr::Equal(a, b) => Ok(QueryFilter::NotEquals(
                    self.lower_filter_expr(a)?,
                    self.lower_filter_expr(b)?,
                )),
                SpExpr::In(lhs, items) => {
                    let l = self.lower_filter_expr(lhs)?;
                    let rs: Result<Vec<_>, _> =
                        items.iter().map(|i| self.lower_filter_expr(i)).collect();
                    Ok(QueryFilter::NotIn(l, rs?))
                }
                other => Ok(QueryFilter::Not(Box::new(self.lower_filter(other)?))),
            },
            SpExpr::In(lhs, items) => {
                let l = self.lower_filter_expr(lhs)?;
                let rs: Result<Vec<_>, _> =
                    items.iter().map(|i| self.lower_filter_expr(i)).collect();
                Ok(QueryFilter::In(l, rs?))
            }
            SpExpr::Equal(a, b) | SpExpr::SameTerm(a, b) => Ok(QueryFilter::Equals(
                self.lower_filter_expr(a)?,
                self.lower_filter_expr(b)?,
            )),
            SpExpr::Less(a, b) => Ok(QueryFilter::LessThan(
                self.lower_filter_expr(a)?,
                self.lower_filter_expr(b)?,
            )),
            SpExpr::LessOrEqual(a, b) => Ok(QueryFilter::LessOrEqual(
                self.lower_filter_expr(a)?,
                self.lower_filter_expr(b)?,
            )),
            SpExpr::Greater(a, b) => Ok(QueryFilter::GreaterThan(
                self.lower_filter_expr(a)?,
                self.lower_filter_expr(b)?,
            )),
            SpExpr::GreaterOrEqual(a, b) => Ok(QueryFilter::GreaterOrEqual(
                self.lower_filter_expr(a)?,
                self.lower_filter_expr(b)?,
            )),
            SpExpr::Bound(v) => Ok(QueryFilter::Bound(self.intern_var(v))),
            SpExpr::Exists(pat) => Ok(QueryFilter::Exists(Box::new(
                self.lower_graph_pattern(pat)?,
            ))),
            SpExpr::FunctionCall(func, args) => match (func, args.as_slice()) {
                (SpFunc::IsIri, [SpExpr::Variable(v)]) => {
                    Ok(QueryFilter::IsIri(self.intern_var(v)))
                }
                (SpFunc::IsLiteral, [SpExpr::Variable(v)]) => {
                    Ok(QueryFilter::IsLiteral(self.intern_var(v)))
                }
                (SpFunc::Contains, [SpExpr::Variable(v), SpExpr::Literal(lit)]) => {
                    Ok(QueryFilter::Contains {
                        var: self.intern_var(v),
                        needle: lit.value().to_string(),
                    })
                }
                (SpFunc::StrStarts, [SpExpr::Variable(v), SpExpr::Literal(lit)]) => {
                    Ok(QueryFilter::StartsWith {
                        var: self.intern_var(v),
                        prefix: lit.value().to_string(),
                    })
                }
                (SpFunc::StrEnds, [SpExpr::Variable(v), SpExpr::Literal(lit)]) => {
                    Ok(QueryFilter::EndsWith {
                        var: self.intern_var(v),
                        suffix: lit.value().to_string(),
                    })
                }
                (SpFunc::Regex, [target, SpExpr::Literal(pat)]) => Ok(QueryFilter::Regex {
                    expr: self.lower_value_expr(target)?,
                    pattern: pat.value().to_string(),
                    flags: None,
                }),
                (SpFunc::Regex, [target, SpExpr::Literal(pat), SpExpr::Literal(fl)]) => {
                    Ok(QueryFilter::Regex {
                        expr: self.lower_value_expr(target)?,
                        pattern: pat.value().to_string(),
                        flags: Some(fl.value().to_string()),
                    })
                }
                (
                    SpFunc::LangMatches,
                    [
                        SpExpr::FunctionCall(SpFunc::Lang, lang_args),
                        SpExpr::Literal(tag_lit),
                    ],
                ) => {
                    let [SpExpr::Variable(v)] = lang_args.as_slice() else {
                        return Err(ReasonerError::InvalidArgument(
                            "SPARQL-OWL FILTER LANGMATCHES expects LANG(?var)".into(),
                        ));
                    };
                    Ok(QueryFilter::LangMatches {
                        var: self.intern_var(v),
                        tag: tag_lit.value().to_string(),
                    })
                }
                _ => Err(ReasonerError::InvalidArgument(format!(
                    "SPARQL-OWL FILTER does not yet support function call '{expr}'"
                ))),
            },
            other => Err(ReasonerError::InvalidArgument(format!(
                "SPARQL-OWL FILTER does not yet support expression '{other}'"
            ))),
        }
    }

    #[allow(unreachable_patterns)]
    fn lower_ground_term(&self, term: &SpGroundTerm) -> Result<QueryValue, ReasonerError> {
        match term {
            SpGroundTerm::NamedNode(nn) => {
                let iri = nn.as_str();
                let ind = self.interner.get_individual(iri).ok_or_else(|| {
                    ReasonerError::InvalidArgument(format!(
                        "SPARQL VALUES references unknown individual IRI <{iri}>"
                    ))
                })?;
                Ok(QueryValue::Individual(ind))
            }
            SpGroundTerm::Literal(l) => Ok(QueryValue::Literal(self.lower_literal(l))),
            other => Err(ReasonerError::InvalidArgument(format!(
                "SPARQL-OWL VALUES does not support term '{other}'"
            ))),
        }
    }

    fn lower_value_expr(&mut self, expr: &SpExpr) -> Result<ValueExpr, ReasonerError> {
        match expr {
            SpExpr::Variable(v) => Ok(ValueExpr::Var(self.intern_var(v))),
            SpExpr::Literal(l) => Ok(ValueExpr::Value(QueryValue::Literal(
                self.lower_literal(l),
            ))),
            SpExpr::NamedNode(nn) => {
                let iri = nn.as_str();
                let ind = self.interner.get_individual(iri).ok_or_else(|| {
                    ReasonerError::InvalidArgument(format!(
                        "SPARQL expression references unknown individual IRI <{iri}>"
                    ))
                })?;
                Ok(ValueExpr::Value(QueryValue::Individual(ind)))
            }
            SpExpr::Add(a, b) => Ok(ValueExpr::Add(
                Box::new(self.lower_value_expr(a)?),
                Box::new(self.lower_value_expr(b)?),
            )),
            SpExpr::Subtract(a, b) => Ok(ValueExpr::Sub(
                Box::new(self.lower_value_expr(a)?),
                Box::new(self.lower_value_expr(b)?),
            )),
            SpExpr::Multiply(a, b) => Ok(ValueExpr::Mul(
                Box::new(self.lower_value_expr(a)?),
                Box::new(self.lower_value_expr(b)?),
            )),
            SpExpr::Divide(a, b) => Ok(ValueExpr::Div(
                Box::new(self.lower_value_expr(a)?),
                Box::new(self.lower_value_expr(b)?),
            )),
            SpExpr::UnaryMinus(a) => Ok(ValueExpr::Neg(Box::new(self.lower_value_expr(a)?))),
            SpExpr::UnaryPlus(a) => self.lower_value_expr(a),
            SpExpr::Coalesce(args) => {
                let lowered: Result<Vec<_>, _> =
                    args.iter().map(|a| self.lower_value_expr(a)).collect();
                Ok(ValueExpr::Coalesce(lowered?))
            }
            SpExpr::If(cond, then_e, else_e) => Ok(ValueExpr::If(
                Box::new(self.lower_filter(cond)?),
                Box::new(self.lower_value_expr(then_e)?),
                Box::new(self.lower_value_expr(else_e)?),
            )),
            SpExpr::FunctionCall(func, args) => match (func, args.as_slice()) {
                (SpFunc::Str, [a]) => Ok(ValueExpr::Str(Box::new(self.lower_value_expr(a)?))),
                (SpFunc::Lang, [a]) => Ok(ValueExpr::Lang(Box::new(self.lower_value_expr(a)?))),
                (SpFunc::Datatype, [a]) => {
                    Ok(ValueExpr::Datatype(Box::new(self.lower_value_expr(a)?)))
                }
                (SpFunc::LCase, [a]) => Ok(ValueExpr::LCase(Box::new(self.lower_value_expr(a)?))),
                (SpFunc::UCase, [a]) => Ok(ValueExpr::UCase(Box::new(self.lower_value_expr(a)?))),
                (SpFunc::StrLen, [a]) => Ok(ValueExpr::StrLen(Box::new(self.lower_value_expr(a)?))),
                (SpFunc::Abs, [a]) => Ok(ValueExpr::Abs(Box::new(self.lower_value_expr(a)?))),
                (SpFunc::Round, [a]) => Ok(ValueExpr::Round(Box::new(self.lower_value_expr(a)?))),
                (SpFunc::Ceil, [a]) => Ok(ValueExpr::Ceil(Box::new(self.lower_value_expr(a)?))),
                (SpFunc::Floor, [a]) => Ok(ValueExpr::Floor(Box::new(self.lower_value_expr(a)?))),
                (SpFunc::SubStr, [text, start]) => Ok(ValueExpr::SubStr {
                    text: Box::new(self.lower_value_expr(text)?),
                    start: Box::new(self.lower_value_expr(start)?),
                    length: None,
                }),
                (SpFunc::SubStr, [text, start, length]) => Ok(ValueExpr::SubStr {
                    text: Box::new(self.lower_value_expr(text)?),
                    start: Box::new(self.lower_value_expr(start)?),
                    length: Some(Box::new(self.lower_value_expr(length)?)),
                }),
                (SpFunc::StrBefore, [a, b]) => Ok(ValueExpr::StrBefore(
                    Box::new(self.lower_value_expr(a)?),
                    Box::new(self.lower_value_expr(b)?),
                )),
                (SpFunc::StrAfter, [a, b]) => Ok(ValueExpr::StrAfter(
                    Box::new(self.lower_value_expr(a)?),
                    Box::new(self.lower_value_expr(b)?),
                )),
                (SpFunc::Concat, items) => {
                    let lowered: Result<Vec<_>, _> =
                        items.iter().map(|a| self.lower_value_expr(a)).collect();
                    Ok(ValueExpr::Concat(lowered?))
                }
                _ => Err(ReasonerError::InvalidArgument(format!(
                    "SPARQL-OWL BIND/SELECT expression does not yet support function '{expr}'"
                ))),
            },
            other => Err(ReasonerError::InvalidArgument(format!(
                "SPARQL-OWL BIND/SELECT does not yet support expression '{other}'"
            ))),
        }
    }

    fn lower_aggregate(&mut self, agg: &SpAggregate) -> Result<AggregateOp, ReasonerError> {
        match agg {
            SpAggregate::CountSolutions { distinct } => Ok(AggregateOp::Count {
                expr: None,
                distinct: *distinct,
            }),
            SpAggregate::FunctionCall {
                name,
                expr,
                distinct,
            } => {
                let lowered = self.lower_value_expr(expr)?;
                match name {
                    SpAggFunc::Count => Ok(AggregateOp::Count {
                        expr: Some(lowered),
                        distinct: *distinct,
                    }),
                    SpAggFunc::Sum => Ok(AggregateOp::Sum {
                        expr: lowered,
                        distinct: *distinct,
                    }),
                    SpAggFunc::Avg => Ok(AggregateOp::Avg {
                        expr: lowered,
                        distinct: *distinct,
                    }),
                    SpAggFunc::Min => Ok(AggregateOp::Min {
                        expr: lowered,
                        distinct: *distinct,
                    }),
                    SpAggFunc::Max => Ok(AggregateOp::Max {
                        expr: lowered,
                        distinct: *distinct,
                    }),
                    SpAggFunc::GroupConcat { separator } => Ok(AggregateOp::GroupConcat {
                        expr: lowered,
                        separator: separator.clone().unwrap_or_else(|| " ".to_owned()),
                        distinct: *distinct,
                    }),
                    SpAggFunc::Sample => Ok(AggregateOp::Sample {
                        expr: lowered,
                        distinct: *distinct,
                    }),
                    other => Err(ReasonerError::InvalidArgument(format!(
                        "SPARQL-OWL GROUP BY does not yet support aggregate '{other}'"
                    ))),
                }
            }
        }
    }

    fn lower_graph_pattern(
        &mut self,
        pat: &SpGraphPattern,
    ) -> Result<GraphPattern, ReasonerError> {
        match pat {
            SpGraphPattern::Bgp { patterns } => {
                let mut atoms = Vec::with_capacity(patterns.len());
                for tp in patterns {
                    let SpPredPattern::NamedNode(nn) = &tp.predicate else {
                        return Err(ReasonerError::InvalidArgument(format!(
                            "SPARQL-OWL: predicate variables are not supported in triple '{tp}'"
                        )));
                    };
                    atoms.push(self.lower_predicate_triple(
                        &tp.subject,
                        nn.as_str(),
                        false,
                        &tp.object,
                    )?);
                }
                Ok(GraphPattern::Bgp(atoms))
            }
            SpGraphPattern::Path {
                subject,
                path,
                object,
            } => {
                let atom = self.lower_path(subject, path, object)?;
                Ok(GraphPattern::Bgp(vec![atom]))
            }
            SpGraphPattern::Join { left, right } => Ok(GraphPattern::Join(
                Box::new(self.lower_graph_pattern(left)?),
                Box::new(self.lower_graph_pattern(right)?),
            )),
            SpGraphPattern::LeftJoin {
                left,
                right,
                expression,
            } => {
                let filter = expression
                    .as_ref()
                    .map(|e| self.lower_filter(e))
                    .transpose()?;
                Ok(GraphPattern::LeftJoin {
                    left: Box::new(self.lower_graph_pattern(left)?),
                    right: Box::new(self.lower_graph_pattern(right)?),
                    filter,
                })
            }
            SpGraphPattern::Minus { left, right } => Ok(GraphPattern::Minus {
                left: Box::new(self.lower_graph_pattern(left)?),
                right: Box::new(self.lower_graph_pattern(right)?),
            }),
            SpGraphPattern::Project { .. }
            | SpGraphPattern::Slice { .. }
            | SpGraphPattern::Distinct { .. }
            | SpGraphPattern::Reduced { .. }
            | SpGraphPattern::OrderBy { .. } => {
                let sub = self.lower_select(pat)?;
                Ok(GraphPattern::Subquery(Box::new(sub)))
            }
            SpGraphPattern::Union { left, right } => {
                let mut branches = Vec::new();
                fn flatten_union<'a>(
                    lowerer: &mut Lowerer<'a>,
                    p: &SpGraphPattern,
                    out: &mut Vec<GraphPattern>,
                ) -> Result<(), ReasonerError> {
                    if let SpGraphPattern::Union { left, right } = p {
                        flatten_union(lowerer, left, out)?;
                        flatten_union(lowerer, right, out)?;
                    } else {
                        out.push(lowerer.lower_graph_pattern(p)?);
                    }
                    Ok(())
                }
                flatten_union(self, left, &mut branches)?;
                flatten_union(self, right, &mut branches)?;
                Ok(GraphPattern::Union(branches))
            }
            SpGraphPattern::Filter { expr, inner } => Ok(GraphPattern::Filter {
                pattern: Box::new(self.lower_graph_pattern(inner)?),
                filter: self.lower_filter(expr)?,
            }),
            SpGraphPattern::Values {
                variables,
                bindings,
            } => {
                let vars: Vec<QueryVar> = variables.iter().map(|v| self.intern_var(v)).collect();
                let mut rows = Vec::with_capacity(bindings.len());
                for tuple in bindings {
                    let mut row = BTreeMap::new();
                    for (&var, cell) in vars.iter().zip(tuple.iter()) {
                        if let Some(gt) = cell {
                            row.insert(var, self.lower_ground_term(gt)?);
                        }
                    }
                    rows.push(row);
                }
                Ok(GraphPattern::Values { vars, rows })
            }
            SpGraphPattern::Graph { name, inner } => {
                let graph = match name {
                    SpPredPattern::NamedNode(nn) => GraphTerm::Iri(nn.as_str().to_owned()),
                    SpPredPattern::Variable(v) => GraphTerm::Var(self.intern_var(v)),
                };
                let pattern = Box::new(self.lower_graph_pattern(inner)?);
                Ok(GraphPattern::Graph { graph, pattern })
            }
            SpGraphPattern::Extend {
                inner,
                variable,
                expression,
            } => {
                let pattern = Box::new(self.lower_graph_pattern(inner)?);
                let var = self.intern_var(variable);
                let expr = self.lower_value_expr(expression)?;
                Ok(GraphPattern::Extend { pattern, var, expr })
            }
            SpGraphPattern::Group {
                inner,
                variables,
                aggregates,
            } => {
                let pattern = Box::new(self.lower_graph_pattern(inner)?);
                let group_vars: Vec<QueryVar> =
                    variables.iter().map(|v| self.intern_var(v)).collect();
                let mut agg_bindings = Vec::with_capacity(aggregates.len());
                for (var, agg_expr) in aggregates {
                    let qv = self.intern_var(var);
                    let op = self.lower_aggregate(agg_expr)?;
                    agg_bindings.push(AggregateBinding { var: qv, op });
                }
                Ok(GraphPattern::Group {
                    pattern,
                    group_vars,
                    aggregates: agg_bindings,
                })
            }
            other => Err(ReasonerError::InvalidArgument(format!(
                "SPARQL-OWL lowering does not yet support graph pattern '{other}'"
            ))),
        }
    }

    fn lower_select(
        &mut self,
        mut pat: &SpGraphPattern,
    ) -> Result<SparqlQuery, ReasonerError> {
        let mut distinct = false;
        let mut order_by = Vec::new();
        let mut offset = 0usize;
        let mut limit = None;
        let mut projected: Option<Vec<QueryVar>> = None;

        // Unwrap outer SPARQL solution modifiers in standard algebra order:
        // Slice -> Distinct/Reduced -> Project -> OrderBy -> body
        loop {
            match pat {
                SpGraphPattern::Slice {
                    inner,
                    start,
                    length,
                } => {
                    offset = *start;
                    limit = *length;
                    pat = inner;
                }
                SpGraphPattern::Distinct { inner } | SpGraphPattern::Reduced { inner } => {
                    distinct = true;
                    pat = inner;
                }
                SpGraphPattern::Project { inner, variables } => {
                    projected = Some(variables.iter().map(|v| self.intern_var(v)).collect());
                    pat = inner;
                }
                SpGraphPattern::OrderBy { inner, expression } => {
                    for ord in expression {
                        match ord {
                            SpOrder::Asc(SpExpr::Variable(v)) => order_by.push(OrderBy {
                                var: self.intern_var(v),
                                descending: false,
                            }),
                            SpOrder::Desc(SpExpr::Variable(v)) => order_by.push(OrderBy {
                                var: self.intern_var(v),
                                descending: true,
                            }),
                            other => {
                                return Err(ReasonerError::InvalidArgument(format!(
                                    "SPARQL-OWL ORDER BY only supports variable keys, got '{other}'"
                                )));
                            }
                        }
                    }
                    pat = inner;
                }
                _ => break,
            }
        }

        let body = self.lower_graph_pattern(pat)?;
        let projected = projected.unwrap_or_else(|| self.id_to_var.keys().copied().collect());
        Ok(SparqlQuery {
            kind: SparqlQueryKind::Select {
                projected,
                distinct,
                order_by,
                offset,
                limit,
            },
            pattern: body,
            var_names: self.id_to_var.clone(),
        })
    }
}

/// Parse a SPARQL-OWL 2 DL query string (`SELECT` or `ASK`) using
/// [`spargebra::SparqlParser`] and lower it against `interner`.
pub fn parse_sparql_owl(sparql: &str, interner: &Interner) -> Result<SparqlQuery, ReasonerError> {
    let parsed = parse_sparql_syntax(sparql)?;
    let mut lowerer = Lowerer::new(interner);
    match parsed {
        spargebra::Query::Select { pattern, .. } => lowerer.lower_select(&pattern),
        spargebra::Query::Ask { mut pattern, .. } => {
            // spargebra wraps ASK bodies in an outer `Slice`/`Project` node.
            loop {
                match pattern {
                    SpGraphPattern::Slice { inner, .. }
                    | SpGraphPattern::Distinct { inner }
                    | SpGraphPattern::Reduced { inner }
                    | SpGraphPattern::Project { inner, .. }
                    | SpGraphPattern::OrderBy { inner, .. } => pattern = *inner,
                    other => {
                        pattern = other;
                        break;
                    }
                }
            }
            let body = lowerer.lower_graph_pattern(&pattern)?;
            Ok(SparqlQuery {
                kind: SparqlQueryKind::Ask,
                pattern: body,
                var_names: lowerer.id_to_var,
            })
        }
        spargebra::Query::Construct { .. } => Err(ReasonerError::InvalidArgument(
            "SPARQL-OWL parse_sparql_owl supports SELECT and ASK queries (use parse_sparql_construct / query_sparql_construct for CONSTRUCT)".into(),
        )),
        spargebra::Query::Describe { .. } => Err(ReasonerError::InvalidArgument(
            "SPARQL-OWL parse_sparql_owl supports SELECT and ASK queries (use parse_sparql_describe / query_sparql_describe for DESCRIBE)".into(),
        )),
    }
}

/// Parse a SPARQL-OWL 2 DL `DESCRIBE` query string using
/// [`spargebra::SparqlParser`], extracting direct resource IRIs plus an
/// optional `SELECT` query for any `WHERE` clause variables.
pub fn parse_sparql_describe(
    sparql: &str,
    interner: &Interner,
) -> Result<(Vec<String>, Option<SparqlQuery>), ReasonerError> {
    let parsed = parse_sparql_syntax(sparql)?;
    let spargebra::Query::Describe { pattern, .. } = parsed else {
        return Err(ReasonerError::InvalidArgument(
            "parse_sparql_describe expects a SPARQL DESCRIBE query".into(),
        ));
    };

    // `spargebra` lowers `DESCRIBE <iri1> <iri2> ?v WHERE { ... }` into
    // `Project { inner: Extend(Extend(where_pat, _v0, NamedNode(iri1)), ...), variables: [_v0, ..., ?v] }`.
    // Extract direct NamedNode bindings without failing on unknown IRIs so
    // describing a resource absent from the ontology returns an empty CBD.
    let mut direct_iris: Vec<String> = Vec::new();
    let mut direct_vars: BTreeSet<String> = BTreeSet::new();
    fn strip_direct_extends(
        pat: &SpGraphPattern,
        direct_iris: &mut Vec<String>,
        direct_vars: &mut BTreeSet<String>,
    ) -> SpGraphPattern {
        match pat {
            SpGraphPattern::Extend {
                inner,
                variable,
                expression: SpExpr::NamedNode(nn),
            } => {
                direct_iris.push(nn.as_str().to_owned());
                direct_vars.insert(variable.as_str().to_owned());
                strip_direct_extends(inner, direct_iris, direct_vars)
            }
            SpGraphPattern::Project { inner, variables } => {
                let stripped = strip_direct_extends(inner, direct_iris, direct_vars);
                let kept: Vec<SpVar> = variables
                    .iter()
                    .filter(|v| !direct_vars.contains(v.as_str()))
                    .cloned()
                    .collect();
                SpGraphPattern::Project {
                    inner: Box::new(stripped),
                    variables: kept,
                }
            }
            SpGraphPattern::Distinct { inner } => SpGraphPattern::Distinct {
                inner: Box::new(strip_direct_extends(inner, direct_iris, direct_vars)),
            },
            SpGraphPattern::Reduced { inner } => SpGraphPattern::Reduced {
                inner: Box::new(strip_direct_extends(inner, direct_iris, direct_vars)),
            },
            SpGraphPattern::Slice {
                inner,
                start,
                length,
            } => SpGraphPattern::Slice {
                inner: Box::new(strip_direct_extends(inner, direct_iris, direct_vars)),
                start: *start,
                length: *length,
            },
            SpGraphPattern::OrderBy { inner, expression } => SpGraphPattern::OrderBy {
                inner: Box::new(strip_direct_extends(inner, direct_iris, direct_vars)),
                expression: expression.clone(),
            },
            other => other.clone(),
        }
    }

    let cleaned = strip_direct_extends(&pattern, &mut direct_iris, &mut direct_vars);
    // Check if any projected variable remains (i.e. `DESCRIBE ?x ...` or `DESCRIBE *`).
    fn has_projected_vars(pat: &SpGraphPattern) -> bool {
        match pat {
            SpGraphPattern::Project { variables, .. } => !variables.is_empty(),
            SpGraphPattern::Slice { inner, .. }
            | SpGraphPattern::Distinct { inner }
            | SpGraphPattern::Reduced { inner }
            | SpGraphPattern::OrderBy { inner, .. } => has_projected_vars(inner),
            SpGraphPattern::Bgp { patterns } => !patterns.is_empty(),
            _ => true,
        }
    }

    if !has_projected_vars(&cleaned) {
        return Ok((direct_iris, None));
    }
    let mut lowerer = Lowerer::new(interner);
    let select_query = lowerer.lower_select(&cleaned)?;
    Ok((direct_iris, Some(select_query)))
}

/// Parse any W3C SPARQL 1.1 Update string (`INSERT DATA`, `DELETE DATA`,
/// `DELETE ... INSERT ... WHERE ...`, `CLEAR`) into a [`spargebra::Update`].
pub fn parse_sparql_update(sparql: &str) -> Result<spargebra::Update, ReasonerError> {
    parse_sparql_update_with_base(sparql, None)
}

/// Parse a SPARQL 1.1 Update string with an optional base IRI.
pub fn parse_sparql_update_with_base(
    sparql: &str,
    base_iri: Option<&str>,
) -> Result<spargebra::Update, ReasonerError> {
    let mut parser = SparqlParser::new();
    if let Some(base) = base_iri {
        parser = parser
            .with_base_iri(base)
            .map_err(|e| ReasonerError::InvalidArgument(format!("invalid SPARQL base IRI: {e}")))?;
    }
    parser
        .parse_update(sparql)
        .map_err(|e| ReasonerError::InvalidArgument(format!("SPARQL Update syntax error: {e}")))
}

/// Summary outcome of executing a SPARQL 1.1 Update against a
/// [`ReasonerSession`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SparqlUpdateOutcome {
    /// Number of SROIQ ABox axioms queued for insertion across the update.
    pub axioms_inserted: usize,
    /// Number of SROIQ ABox axioms queued for retraction across the update.
    pub axioms_deleted: usize,
    /// Realization delta returned by incremental ABox application (if any axioms changed).
    pub realization_delta: Option<RealizationDelta>,
}

/// A ground RDF triple extracted from a SPARQL 1.1 Update operation.
#[derive(Debug, Clone, PartialEq, Eq)]
enum GroundTripleObj {
    Iri(String),
    Literal(Literal),
}

fn lower_sp_literal(lit: &SpLiteral) -> Literal {
    if let Some(lang) = lit.language() {
        Literal::typed(format!("{}@{}", lit.value(), lang), Datatype::PlainLiteral)
    } else {
        let dt = Datatype::from_iri(lit.datatype().as_str());
        Literal::typed(lit.value(), dt)
    }
}

fn resolve_update_triple_to_axiom(
    session: &mut ReasonerSession,
    subj_iri: &str,
    pred_iri: &str,
    obj: &GroundTripleObj,
    create_missing: bool,
) -> Result<Option<Axiom>, ReasonerError> {
    let subj = {
        let existing = session
            .compiled()
            .source_ontology
            .interner()
            .get_individual(subj_iri);
        match existing {
            Some(ind) => ind,
            None if create_missing => session.intern_individuals(&[subj_iri])[0],
            None => return Ok(None),
        }
    };

    if pred_iri == RDF_TYPE {
        let GroundTripleObj::Iri(class_iri) = obj else {
            return Err(ReasonerError::InvalidArgument(
                "SPARQL Update: rdf:type object must be a named class IRI".into(),
            ));
        };
        if class_iri == OWL_THING {
            return Ok(Some(Axiom::ClassAssertion(Concept::Top, subj)));
        }
        if class_iri == OWL_NOTHING {
            return Ok(Some(Axiom::ClassAssertion(Concept::Bottom, subj)));
        }
        let existing = session
            .compiled()
            .source_ontology
            .interner()
            .get_concept(class_iri);
        let cls = match existing {
            Some(c) => c,
            None if create_missing => session.intern_concepts(&[class_iri])[0],
            None => return Ok(None),
        };
        return Ok(Some(Axiom::ClassAssertion(Concept::named(cls), subj)));
    }

    if pred_iri == OWL_SAME_AS || pred_iri == OWL_DIFFERENT_FROM {
        let GroundTripleObj::Iri(obj_iri) = obj else {
            return Err(ReasonerError::InvalidArgument(format!(
                "SPARQL Update: <{pred_iri}> object must be an individual IRI"
            )));
        };
        let existing = session
            .compiled()
            .source_ontology
            .interner()
            .get_individual(obj_iri);
        let other = match existing {
            Some(ind) => ind,
            None if create_missing => session.intern_individuals(&[obj_iri])[0],
            None => return Ok(None),
        };
        return if pred_iri == OWL_SAME_AS {
            Ok(Some(Axiom::SameIndividual(vec![subj, other])))
        } else {
            Ok(Some(Axiom::DifferentIndividuals(vec![subj, other])))
        };
    }

    match obj {
        GroundTripleObj::Iri(obj_iri) => {
            let role = {
                let existing = session
                    .compiled()
                    .source_ontology
                    .interner()
                    .get_role(pred_iri);
                match existing {
                    Some(r) => r,
                    None if create_missing => session.intern_roles(&[pred_iri])[0],
                    None => return Ok(None),
                }
            };
            let other = {
                let existing = session
                    .compiled()
                    .source_ontology
                    .interner()
                    .get_individual(obj_iri);
                match existing {
                    Some(ind) => ind,
                    None if create_missing => session.intern_individuals(&[obj_iri])[0],
                    None => return Ok(None),
                }
            };
            Ok(Some(Axiom::ObjectPropertyAssertion(
                Role::Atomic(role),
                subj,
                other,
            )))
        }
        GroundTripleObj::Literal(lit) => {
            let dp = {
                let existing = session
                    .compiled()
                    .source_ontology
                    .interner()
                    .get_data_property(pred_iri);
                match existing {
                    Some(d) => d,
                    None if create_missing => session.intern_data_properties(&[pred_iri])[0],
                    None => return Ok(None),
                }
            };
            Ok(Some(Axiom::DataPropertyAssertion(dp, subj, lit.clone())))
        }
    }
}

fn instantiate_iri_from_term_pattern(
    tp: &SpTermPattern,
    row: &BTreeMap<QueryVar, QueryValue>,
    var_to_id: &BTreeMap<String, QueryVar>,
    interner: &Interner,
) -> Option<String> {
    match tp {
        SpTermPattern::NamedNode(nn) => Some(nn.as_str().to_owned()),
        SpTermPattern::Variable(v) => {
            let qv = var_to_id.get(v.as_str())?;
            match row.get(qv)? {
                QueryValue::Individual(ind) => interner.resolve_individual(*ind).map(str::to_owned),
                QueryValue::Literal(_) => None,
            }
        }
        _ => None,
    }
}

fn instantiate_iri_from_ground_term_pattern(
    tp: &SpGroundTermPattern,
    row: &BTreeMap<QueryVar, QueryValue>,
    var_to_id: &BTreeMap<String, QueryVar>,
    interner: &Interner,
) -> Option<String> {
    match tp {
        SpGroundTermPattern::NamedNode(nn) => Some(nn.as_str().to_owned()),
        SpGroundTermPattern::Variable(v) => {
            let qv = var_to_id.get(v.as_str())?;
            match row.get(qv)? {
                QueryValue::Individual(ind) => interner.resolve_individual(*ind).map(str::to_owned),
                QueryValue::Literal(_) => None,
            }
        }
        _ => None,
    }
}

fn instantiate_pred_pattern(
    pp: &SpPredPattern,
    row: &BTreeMap<QueryVar, QueryValue>,
    var_to_id: &BTreeMap<String, QueryVar>,
    interner: &Interner,
) -> Option<String> {
    match pp {
        SpPredPattern::NamedNode(nn) => Some(nn.as_str().to_owned()),
        SpPredPattern::Variable(v) => {
            let qv = var_to_id.get(v.as_str())?;
            match row.get(qv)? {
                QueryValue::Individual(ind) => interner.resolve_individual(*ind).map(str::to_owned),
                QueryValue::Literal(_) => None,
            }
        }
    }
}

fn instantiate_obj_from_term_pattern(
    tp: &SpTermPattern,
    row: &BTreeMap<QueryVar, QueryValue>,
    var_to_id: &BTreeMap<String, QueryVar>,
    interner: &Interner,
) -> Option<GroundTripleObj> {
    match tp {
        SpTermPattern::NamedNode(nn) => Some(GroundTripleObj::Iri(nn.as_str().to_owned())),
        SpTermPattern::Literal(l) => Some(GroundTripleObj::Literal(lower_sp_literal(l))),
        SpTermPattern::Variable(v) => {
            let qv = var_to_id.get(v.as_str())?;
            match row.get(qv)? {
                QueryValue::Individual(ind) => interner
                    .resolve_individual(*ind)
                    .map(|s| GroundTripleObj::Iri(s.to_owned())),
                QueryValue::Literal(lit) => Some(GroundTripleObj::Literal(lit.clone())),
            }
        }
        _ => None,
    }
}

#[allow(unreachable_patterns)]
fn instantiate_obj_from_ground_term_pattern(
    tp: &SpGroundTermPattern,
    row: &BTreeMap<QueryVar, QueryValue>,
    var_to_id: &BTreeMap<String, QueryVar>,
    interner: &Interner,
) -> Option<GroundTripleObj> {
    match tp {
        SpGroundTermPattern::NamedNode(nn) => Some(GroundTripleObj::Iri(nn.as_str().to_owned())),
        SpGroundTermPattern::Literal(l) => Some(GroundTripleObj::Literal(lower_sp_literal(l))),
        SpGroundTermPattern::Variable(v) => {
            let qv = var_to_id.get(v.as_str())?;
            match row.get(qv)? {
                QueryValue::Individual(ind) => interner
                    .resolve_individual(*ind)
                    .map(|s| GroundTripleObj::Iri(s.to_owned())),
                QueryValue::Literal(lit) => Some(GroundTripleObj::Literal(lit.clone())),
            }
        }
        _ => None,
    }
}

impl ReasonerSession {
    /// Execute a W3C SPARQL 1.1 Update (`INSERT DATA`, `DELETE DATA`,
    /// `DELETE { ... } INSERT { ... } WHERE { ... }`, `CLEAR`) incrementally
    /// against this live SROIQ session.
    pub fn apply_sparql_update(
        &mut self,
        sparql: &str,
    ) -> Result<SparqlUpdateOutcome, ReasonerError> {
        self.apply_sparql_update_with_cancel(sparql, &CancellationToken::new())
    }

    /// Cooperative-cancellation variant of [`ReasonerSession::apply_sparql_update`].
    pub fn apply_sparql_update_with_cancel(
        &mut self,
        sparql: &str,
        token: &CancellationToken,
    ) -> Result<SparqlUpdateOutcome, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let update = parse_sparql_update(sparql)?;
        let mut total_inserted = 0usize;
        let mut total_deleted = 0usize;
        let mut last_delta: Option<RealizationDelta> = None;

        for op in &update.operations {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            let mut adds: Vec<Axiom> = Vec::new();
            let mut removes: Vec<Axiom> = Vec::new();

            match op {
                GraphUpdateOperation::InsertData { data } => {
                    for quad in data {
                        if quad.graph_name != SpGraphName::DefaultGraph {
                            return Err(ReasonerError::InvalidArgument(
                                "SPARQL Update on single ReasonerSession only supports the default graph (use NamedGraphDataset::apply_sparql_update for named graphs)".into(),
                            ));
                        }
                        let SpSubject::NamedNode(subj_nn) = &quad.subject else {
                            return Err(ReasonerError::InvalidArgument(
                                "SPARQL Update INSERT DATA requires named node subjects".into(),
                            ));
                        };
                        let obj = match &quad.object {
                            SpTerm::NamedNode(nn) => GroundTripleObj::Iri(nn.as_str().to_owned()),
                            SpTerm::Literal(l) => GroundTripleObj::Literal(lower_sp_literal(l)),
                            other => {
                                return Err(ReasonerError::InvalidArgument(format!(
                                    "SPARQL Update INSERT DATA unsupported object term '{other}'"
                                )));
                            }
                        };
                        if let Some(ax) = resolve_update_triple_to_axiom(
                            self,
                            subj_nn.as_str(),
                            quad.predicate.as_str(),
                            &obj,
                            true,
                        )? {
                            adds.push(ax);
                        }
                    }
                }
                GraphUpdateOperation::DeleteData { data } => {
                    for quad in data {
                        if quad.graph_name != SpGraphName::DefaultGraph {
                            return Err(ReasonerError::InvalidArgument(
                                "SPARQL Update on single ReasonerSession only supports the default graph (use NamedGraphDataset::apply_sparql_update for named graphs)".into(),
                            ));
                        }
                        #[allow(unreachable_patterns)]
                        let obj = match &quad.object {
                            SpGroundTerm::NamedNode(nn) => {
                                GroundTripleObj::Iri(nn.as_str().to_owned())
                            }
                            SpGroundTerm::Literal(l) => {
                                GroundTripleObj::Literal(lower_sp_literal(l))
                            }
                            other => {
                                return Err(ReasonerError::InvalidArgument(format!(
                                    "SPARQL Update DELETE DATA unsupported object term '{other}'"
                                )));
                            }
                        };
                        if let Some(ax) = resolve_update_triple_to_axiom(
                            self,
                            quad.subject.as_str(),
                            quad.predicate.as_str(),
                            &obj,
                            false,
                        )? {
                            removes.push(ax);
                        }
                    }
                }
                GraphUpdateOperation::DeleteInsert {
                    delete,
                    insert,
                    pattern,
                    ..
                } => {
                    // Evaluate WHERE clause against the live entailed session.
                    let (rows, var_to_id) = {
                        let interner = self.compiled().source_ontology.interner();
                        let mut lowerer = Lowerer::new(interner);
                        let select_query = lowerer.lower_select(pattern)?;
                        let rows = match self.execute_sparql_query_with_cancel(&select_query, token)?
                        {
                            SparqlResult::Solutions { rows, .. } => rows,
                            SparqlResult::Boolean(true) => vec![BTreeMap::new()],
                            SparqlResult::Boolean(false) => Vec::new(),
                        };
                        (rows, lowerer.var_to_id)
                    };

                    // Materialize ground triple strings before mutating interners.
                    let mut del_triples: Vec<(String, String, GroundTripleObj)> = Vec::new();
                    let mut ins_triples: Vec<(String, String, GroundTripleObj)> = Vec::new();
                    {
                        let interner = self.compiled().source_ontology.interner();
                        for row in &rows {
                            for qp in delete {
                                if !matches!(qp.graph_name, SpGraphNamePattern::NamedNode(_))
                                    && !matches!(qp.graph_name, SpGraphNamePattern::Variable(_))
                                {
                                    if let (Some(s), Some(p), Some(o)) = (
                                        instantiate_iri_from_ground_term_pattern(
                                            &qp.subject,
                                            row,
                                            &var_to_id,
                                            interner,
                                        ),
                                        instantiate_pred_pattern(
                                            &qp.predicate,
                                            row,
                                            &var_to_id,
                                            interner,
                                        ),
                                        instantiate_obj_from_ground_term_pattern(
                                            &qp.object,
                                            row,
                                            &var_to_id,
                                            interner,
                                        ),
                                    ) {
                                        del_triples.push((s, p, o));
                                    }
                                } else {
                                    return Err(ReasonerError::InvalidArgument(
                                        "SPARQL Update DELETE/INSERT on single ReasonerSession only supports the default graph".into(),
                                    ));
                                }
                            }
                            for qp in insert {
                                if !matches!(qp.graph_name, SpGraphNamePattern::NamedNode(_))
                                    && !matches!(qp.graph_name, SpGraphNamePattern::Variable(_))
                                {
                                    if let (Some(s), Some(p), Some(o)) = (
                                        instantiate_iri_from_term_pattern(
                                            &qp.subject,
                                            row,
                                            &var_to_id,
                                            interner,
                                        ),
                                        instantiate_pred_pattern(
                                            &qp.predicate,
                                            row,
                                            &var_to_id,
                                            interner,
                                        ),
                                        instantiate_obj_from_term_pattern(
                                            &qp.object,
                                            row,
                                            &var_to_id,
                                            interner,
                                        ),
                                    ) {
                                        ins_triples.push((s, p, o));
                                    }
                                } else {
                                    return Err(ReasonerError::InvalidArgument(
                                        "SPARQL Update DELETE/INSERT on single ReasonerSession only supports the default graph".into(),
                                    ));
                                }
                            }
                        }
                    }

                    for (s, p, o) in &del_triples {
                        if let Some(ax) = resolve_update_triple_to_axiom(self, s, p, o, false)? {
                            removes.push(ax);
                        }
                    }
                    for (s, p, o) in &ins_triples {
                        if let Some(ax) = resolve_update_triple_to_axiom(self, s, p, o, true)? {
                            adds.push(ax);
                        }
                    }
                }
                GraphUpdateOperation::Clear { .. } => {
                    for (_, ax) in self.compiled().source_ontology.axioms() {
                        if matches!(
                            ax,
                            Axiom::ClassAssertion(..)
                                | Axiom::ObjectPropertyAssertion(..)
                                | Axiom::DataPropertyAssertion(..)
                                | Axiom::SameIndividual(..)
                                | Axiom::DifferentIndividuals(..)
                        ) {
                            removes.push(ax.clone());
                        }
                    }
                }
                other => {
                    return Err(ReasonerError::InvalidArgument(format!(
                        "SPARQL Update operation '{other}' is not supported on ReasonerSession"
                    )));
                }
            }

            if !adds.is_empty() || !removes.is_empty() {
                total_inserted += adds.len();
                total_deleted += removes.len();
                let delta = AboxDelta { adds, removes };
                let rdelta = self.apply_abox_delta_with_cancel(&delta, token)?;
                last_delta = Some(rdelta);
            }
        }

        Ok(SparqlUpdateOutcome {
            axioms_inserted: total_inserted,
            axioms_deleted: total_deleted,
            realization_delta: last_delta,
        })
    }
}

type DatasetSelectRows = (Vec<String>, Vec<BTreeMap<String, ConstructObject>>);

/// Interner-independent SPARQL 1.1 query result produced by
/// [`NamedGraphDataset::query_sparql`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DatasetSparqlResult {
    /// `SELECT` solutions keyed by variable name (without leading `?`),
    /// with values represented as IRIs or typed literals.
    Solutions {
        vars: Vec<String>,
        rows: Vec<BTreeMap<String, ConstructObject>>,
    },
    /// Boolean `ASK` result.
    Boolean(bool),
    /// `CONSTRUCT` or `DESCRIBE` RDF graph result.
    Graph(Vec<ConstructTriple>),
}

/// Multi-graph SPARQL 1.1 RDF Dataset backed by independent SROIQ
/// [`ReasonerSession`]s (one default graph plus arbitrarily many named graphs
/// addressable via `GRAPH <iri> { ... }` and `GRAPH ?g { ... }`).
#[derive(Debug, Clone)]
pub struct NamedGraphDataset {
    default_graph: ReasonerSession,
    named_graphs: BTreeMap<String, ReasonerSession>,
}

impl NamedGraphDataset {
    /// Create a dataset with the given default-graph [`ReasonerSession`].
    pub fn new(default_graph: ReasonerSession) -> Self {
        Self {
            default_graph,
            named_graphs: BTreeMap::new(),
        }
    }

    /// Builder method registering a named graph IRI and its [`ReasonerSession`].
    pub fn with_named_graph(
        mut self,
        graph_iri: impl Into<String>,
        session: ReasonerSession,
    ) -> Self {
        self.named_graphs.insert(graph_iri.into(), session);
        self
    }

    /// Insert or replace a named graph [`ReasonerSession`].
    pub fn insert_named_graph(
        &mut self,
        graph_iri: impl Into<String>,
        session: ReasonerSession,
    ) {
        self.named_graphs.insert(graph_iri.into(), session);
    }

    /// Access the default graph session.
    pub fn default_graph(&self) -> &ReasonerSession {
        &self.default_graph
    }

    /// Mutable access to the default graph session.
    pub fn default_graph_mut(&mut self) -> &mut ReasonerSession {
        &mut self.default_graph
    }

    /// Look up a named graph session by IRI.
    pub fn named_graph(&self, graph_iri: &str) -> Option<&ReasonerSession> {
        self.named_graphs.get(graph_iri)
    }

    /// Mutable lookup of a named graph session by IRI.
    pub fn named_graph_mut(&mut self, graph_iri: &str) -> Option<&mut ReasonerSession> {
        self.named_graphs.get_mut(graph_iri)
    }

    /// Execute a SPARQL 1.1 query (`SELECT`, `ASK`, `CONSTRUCT`, `DESCRIBE`)
    /// with full `GRAPH <iri>` and `GRAPH ?g` support across the dataset.
    pub fn query_sparql(&self, sparql: &str) -> Result<DatasetSparqlResult, ReasonerError> {
        self.query_sparql_with_cancel(sparql, &CancellationToken::new())
    }

    /// Cooperative-cancellation variant of [`NamedGraphDataset::query_sparql`].
    pub fn query_sparql_with_cancel(
        &self,
        sparql: &str,
        token: &CancellationToken,
    ) -> Result<DatasetSparqlResult, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let parsed = parse_sparql_syntax(sparql)?;
        match parsed {
            spargebra::Query::Select { pattern, .. } => {
                let (vars, rows) = self.eval_dataset_select(&pattern, token)?;
                Ok(DatasetSparqlResult::Solutions { vars, rows })
            }
            spargebra::Query::Ask { mut pattern, .. } => {
                loop {
                    match pattern {
                        SpGraphPattern::Slice { inner, .. }
                        | SpGraphPattern::Distinct { inner }
                        | SpGraphPattern::Reduced { inner }
                        | SpGraphPattern::Project { inner, .. }
                        | SpGraphPattern::OrderBy { inner, .. } => pattern = *inner,
                        other => {
                            pattern = other;
                            break;
                        }
                    }
                }
                let rows = self.eval_dataset_pattern(&pattern, None, false, token)?;
                Ok(DatasetSparqlResult::Boolean(!rows.is_empty()))
            }
            spargebra::Query::Construct {
                template, pattern, ..
            } => {
                let (_, rows) = self.eval_dataset_select(&pattern, token)?;
                let mut seen: BTreeSet<(String, String, String, bool)> = BTreeSet::new();
                let mut triples: Vec<ConstructTriple> = Vec::new();
                for row in &rows {
                    for tp in &template {
                        let subj = match &tp.subject {
                            SpTermPattern::NamedNode(nn) => Some(nn.as_str().to_owned()),
                            SpTermPattern::Variable(v) => match row.get(v.as_str()) {
                                Some(ConstructObject::Iri(iri)) => Some(iri.clone()),
                                _ => None,
                            },
                            _ => None,
                        };
                        let pred = match &tp.predicate {
                            SpPredPattern::NamedNode(nn) => Some(nn.as_str().to_owned()),
                            SpPredPattern::Variable(v) => match row.get(v.as_str()) {
                                Some(ConstructObject::Iri(iri)) => Some(iri.clone()),
                                _ => None,
                            },
                        };
                        let obj = match &tp.object {
                            SpTermPattern::NamedNode(nn) => {
                                Some(ConstructObject::Iri(nn.as_str().to_owned()))
                            }
                            SpTermPattern::Literal(l) => {
                                Some(ConstructObject::Literal(lower_sp_literal(l)))
                            }
                            SpTermPattern::Variable(v) => row.get(v.as_str()).cloned(),
                            _ => None,
                        };
                        if let (Some(subject), Some(predicate), Some(object)) = (subj, pred, obj) {
                            let key = match &object {
                                ConstructObject::Iri(s) => {
                                    (subject.clone(), predicate.clone(), s.clone(), false)
                                }
                                ConstructObject::Literal(l) => (
                                    subject.clone(),
                                    predicate.clone(),
                                    format!("{l:?}"),
                                    true,
                                ),
                            };
                            if seen.insert(key) {
                                triples.push(ConstructTriple {
                                    subject,
                                    predicate,
                                    object,
                                });
                            }
                        }
                    }
                }
                Ok(DatasetSparqlResult::Graph(triples))
            }
            spargebra::Query::Describe { .. } => {
                let triples = self
                    .default_graph
                    .query_sparql_describe_with_cancel(sparql, token)?;
                Ok(DatasetSparqlResult::Graph(triples))
            }
        }
    }

    /// Execute a SPARQL 1.1 Update targeting the default graph or named graphs
    /// (`INSERT DATA { GRAPH <g> { ... } }`, `DELETE DATA { GRAPH <g> { ... } }`).
    pub fn apply_sparql_update(
        &mut self,
        sparql: &str,
    ) -> Result<SparqlUpdateOutcome, ReasonerError> {
        self.apply_sparql_update_with_cancel(sparql, &CancellationToken::new())
    }

    /// Cooperative-cancellation variant of [`NamedGraphDataset::apply_sparql_update`].
    pub fn apply_sparql_update_with_cancel(
        &mut self,
        sparql: &str,
        token: &CancellationToken,
    ) -> Result<SparqlUpdateOutcome, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        let update = parse_sparql_update(sparql)?;
        let mut total_inserted = 0usize;
        let mut total_deleted = 0usize;

        for op in &update.operations {
            if token.is_cancelled() {
                return Err(ReasonerError::Cancelled);
            }
            match op {
                GraphUpdateOperation::InsertData { data } => {
                    let mut by_graph: BTreeMap<Option<String>, Vec<(String, String, GroundTripleObj)>> =
                        BTreeMap::new();
                    for quad in data {
                        let g = match &quad.graph_name {
                            SpGraphName::DefaultGraph => None,
                            SpGraphName::NamedNode(nn) => Some(nn.as_str().to_owned()),
                        };
                        let SpSubject::NamedNode(subj_nn) = &quad.subject else {
                            return Err(ReasonerError::InvalidArgument(
                                "SPARQL Update INSERT DATA requires named node subjects".into(),
                            ));
                        };
                        let obj = match &quad.object {
                            SpTerm::NamedNode(nn) => GroundTripleObj::Iri(nn.as_str().to_owned()),
                            SpTerm::Literal(l) => GroundTripleObj::Literal(lower_sp_literal(l)),
                            other => {
                                return Err(ReasonerError::InvalidArgument(format!(
                                    "SPARQL Update INSERT DATA unsupported object term '{other}'"
                                )));
                            }
                        };
                        by_graph
                            .entry(g)
                            .or_default()
                            .push((subj_nn.as_str().to_owned(), quad.predicate.as_str().to_owned(), obj));
                    }
                    for (graph_opt, triples) in by_graph {
                        let target = match &graph_opt {
                            None => &mut self.default_graph,
                            Some(g_iri) => self.named_graphs.get_mut(g_iri).ok_or_else(|| {
                                ReasonerError::InvalidArgument(format!(
                                    "SPARQL Update references unknown named graph <{g_iri}>"
                                ))
                            })?,
                        };
                        let mut adds = Vec::new();
                        for (s, p, o) in &triples {
                            if let Some(ax) = resolve_update_triple_to_axiom(target, s, p, o, true)?
                            {
                                adds.push(ax);
                            }
                        }
                        if !adds.is_empty() {
                            total_inserted += adds.len();
                            let delta = AboxDelta {
                                adds,
                                removes: Vec::new(),
                            };
                            let _ = target.apply_abox_delta_with_cancel(&delta, token)?;
                        }
                    }
                }
                GraphUpdateOperation::DeleteData { data } => {
                    let mut by_graph: BTreeMap<Option<String>, Vec<(String, String, GroundTripleObj)>> =
                        BTreeMap::new();
                    for quad in data {
                        let g = match &quad.graph_name {
                            SpGraphName::DefaultGraph => None,
                            SpGraphName::NamedNode(nn) => Some(nn.as_str().to_owned()),
                        };
                        #[allow(unreachable_patterns)]
                        let obj = match &quad.object {
                            SpGroundTerm::NamedNode(nn) => {
                                GroundTripleObj::Iri(nn.as_str().to_owned())
                            }
                            SpGroundTerm::Literal(l) => {
                                GroundTripleObj::Literal(lower_sp_literal(l))
                            }
                            other => {
                                return Err(ReasonerError::InvalidArgument(format!(
                                    "SPARQL Update DELETE DATA unsupported object term '{other}'"
                                )));
                            }
                        };
                        by_graph.entry(g).or_default().push((
                            quad.subject.as_str().to_owned(),
                            quad.predicate.as_str().to_owned(),
                            obj,
                        ));
                    }
                    for (graph_opt, triples) in by_graph {
                        let target = match &graph_opt {
                            None => &mut self.default_graph,
                            Some(g_iri) => match self.named_graphs.get_mut(g_iri) {
                                Some(s) => s,
                                None => continue,
                            },
                        };
                        let mut removes = Vec::new();
                        for (s, p, o) in &triples {
                            if let Some(ax) =
                                resolve_update_triple_to_axiom(target, s, p, o, false)?
                            {
                                removes.push(ax);
                            }
                        }
                        if !removes.is_empty() {
                            total_deleted += removes.len();
                            let delta = AboxDelta {
                                adds: Vec::new(),
                                removes,
                            };
                            let _ = target.apply_abox_delta_with_cancel(&delta, token)?;
                        }
                    }
                }
                _ => {
                    // Delegate default-graph DELETE/INSERT WHERE and CLEAR to default_graph.
                    let outcome = self
                        .default_graph
                        .apply_sparql_update_with_cancel(sparql, token)?;
                    return Ok(outcome);
                }
            }
        }

        Ok(SparqlUpdateOutcome {
            axioms_inserted: total_inserted,
            axioms_deleted: total_deleted,
            realization_delta: None,
        })
    }

    #[allow(unreachable_patterns)]
    fn pattern_contains_graph(pat: &SpGraphPattern) -> bool {
        match pat {
            SpGraphPattern::Graph { .. } => true,
            SpGraphPattern::Bgp { .. }
            | SpGraphPattern::Path { .. }
            | SpGraphPattern::Values { .. } => false,
            SpGraphPattern::Join { left, right }
            | SpGraphPattern::LeftJoin { left, right, .. }
            | SpGraphPattern::Union { left, right }
            | SpGraphPattern::Minus { left, right } => {
                Self::pattern_contains_graph(left) || Self::pattern_contains_graph(right)
            }
            SpGraphPattern::Filter { inner, .. }
            | SpGraphPattern::Extend { inner, .. }
            | SpGraphPattern::OrderBy { inner, .. }
            | SpGraphPattern::Project { inner, .. }
            | SpGraphPattern::Distinct { inner }
            | SpGraphPattern::Reduced { inner }
            | SpGraphPattern::Slice { inner, .. }
            | SpGraphPattern::Group { inner, .. }
            | SpGraphPattern::Service { inner, .. } => Self::pattern_contains_graph(inner),
            _ => false,
        }
    }

    fn eval_session_subtree(
        session: &ReasonerSession,
        pat: &SpGraphPattern,
        ignore_unknown_iris: bool,
        token: &CancellationToken,
    ) -> Result<Vec<BTreeMap<String, ConstructObject>>, ReasonerError> {
        let interner = session.compiled().source_ontology.interner();
        let mut lowerer = Lowerer::new(interner);
        let select_query = match lowerer.lower_select(pat) {
            Ok(q) => q,
            Err(ReasonerError::InvalidArgument(_)) if ignore_unknown_iris => {
                return Ok(Vec::new());
            }
            Err(e) => return Err(e),
        };
        let rows = match session.execute_sparql_query_with_cancel(&select_query, token)? {
            SparqlResult::Solutions { rows, .. } => rows,
            SparqlResult::Boolean(true) => vec![BTreeMap::new()],
            SparqlResult::Boolean(false) => Vec::new(),
        };
        let mut out = Vec::with_capacity(rows.len());
        for row in rows {
            let mut named_row = BTreeMap::new();
            for (qv, val) in row {
                let Some(vname) = select_query.var_names.get(&qv) else {
                    continue;
                };
                match val {
                    QueryValue::Individual(ind) => {
                        if let Some(iri) = interner.resolve_individual(ind) {
                            named_row.insert(vname.clone(), ConstructObject::Iri(iri.to_owned()));
                        }
                    }
                    QueryValue::Literal(lit) => {
                        named_row.insert(vname.clone(), ConstructObject::Literal(lit));
                    }
                }
            }
            out.push(named_row);
        }
        Ok(out)
    }

    fn merge_dataset_rows(
        a: &BTreeMap<String, ConstructObject>,
        b: &BTreeMap<String, ConstructObject>,
    ) -> Option<BTreeMap<String, ConstructObject>> {
        for (k, v) in b {
            if let Some(existing) = a.get(k)
                && existing != v
            {
                return None;
            }
        }
        let mut merged = a.clone();
        for (k, v) in b {
            merged.entry(k.clone()).or_insert_with(|| v.clone());
        }
        Some(merged)
    }

    fn eval_dataset_select(
        &self,
        mut pat: &SpGraphPattern,
        token: &CancellationToken,
    ) -> Result<DatasetSelectRows, ReasonerError> {
        let mut distinct = false;
        let mut offset = 0usize;
        let mut limit = None;
        let mut projected: Option<Vec<String>> = None;
        let mut order_by: Vec<(String, bool)> = Vec::new();

        loop {
            match pat {
                SpGraphPattern::Slice {
                    inner,
                    start,
                    length,
                } => {
                    offset = *start;
                    limit = *length;
                    pat = inner;
                }
                SpGraphPattern::Distinct { inner } | SpGraphPattern::Reduced { inner } => {
                    distinct = true;
                    pat = inner;
                }
                SpGraphPattern::Project { inner, variables } => {
                    projected = Some(variables.iter().map(|v| v.as_str().to_owned()).collect());
                    pat = inner;
                }
                SpGraphPattern::OrderBy { inner, expression } => {
                    for ord in expression {
                        match ord {
                            SpOrder::Asc(SpExpr::Variable(v)) => {
                                order_by.push((v.as_str().to_owned(), false));
                            }
                            SpOrder::Desc(SpExpr::Variable(v)) => {
                                order_by.push((v.as_str().to_owned(), true));
                            }
                            other => {
                                return Err(ReasonerError::InvalidArgument(format!(
                                    "SPARQL dataset ORDER BY only supports variable keys, got '{other}'"
                                )));
                            }
                        }
                    }
                    pat = inner;
                }
                _ => break,
            }
        }

        let mut rows = self.eval_dataset_pattern(pat, None, false, token)?;
        let vars = projected.unwrap_or_else(|| {
            let mut all_vars: BTreeSet<String> = BTreeSet::new();
            for row in &rows {
                for k in row.keys() {
                    all_vars.insert(k.clone());
                }
            }
            all_vars.into_iter().collect()
        });

        // Apply ORDER BY deterministically.
        if !order_by.is_empty() {
            rows.sort_by(|a, b| {
                for (var, desc) in &order_by {
                    let ord = match (a.get(var), b.get(var)) {
                        (None, None) => std::cmp::Ordering::Equal,
                        (None, Some(_)) => std::cmp::Ordering::Less,
                        (Some(_), None) => std::cmp::Ordering::Greater,
                        (Some(ConstructObject::Iri(x)), Some(ConstructObject::Iri(y))) => x.cmp(y),
                        (Some(ConstructObject::Iri(_)), Some(ConstructObject::Literal(_))) => {
                            std::cmp::Ordering::Less
                        }
                        (Some(ConstructObject::Literal(_)), Some(ConstructObject::Iri(_))) => {
                            std::cmp::Ordering::Greater
                        }
                        (
                            Some(ConstructObject::Literal(x)),
                            Some(ConstructObject::Literal(y)),
                        ) => x.lexical.cmp(&y.lexical),
                    };
                    let ord = if *desc { ord.reverse() } else { ord };
                    if ord != std::cmp::Ordering::Equal {
                        return ord;
                    }
                }
                std::cmp::Ordering::Equal
            });
        }

        // Project requested variables.
        let mut projected_rows: Vec<BTreeMap<String, ConstructObject>> = rows
            .into_iter()
            .map(|row| {
                let mut out = BTreeMap::new();
                for v in &vars {
                    if let Some(val) = row.get(v) {
                        out.insert(v.clone(), val.clone());
                    }
                }
                out
            })
            .collect();

        if distinct {
            let mut seen: BTreeSet<Vec<(String, String)>> = BTreeSet::new();
            projected_rows.retain(|row| {
                let key: Vec<(String, String)> = row
                    .iter()
                    .map(|(k, v)| (k.clone(), format!("{v:?}")))
                    .collect();
                seen.insert(key)
            });
        }

        if offset > 0 {
            if offset >= projected_rows.len() {
                projected_rows.clear();
            } else {
                projected_rows.drain(..offset);
            }
        }
        if let Some(lim) = limit {
            projected_rows.truncate(lim);
        }

        Ok((vars, projected_rows))
    }

    fn eval_dataset_pattern(
        &self,
        pat: &SpGraphPattern,
        active: Option<&ReasonerSession>,
        ignore_unknown_iris: bool,
        token: &CancellationToken,
    ) -> Result<Vec<BTreeMap<String, ConstructObject>>, ReasonerError> {
        if token.is_cancelled() {
            return Err(ReasonerError::Cancelled);
        }
        if !Self::pattern_contains_graph(pat) {
            let session = active.unwrap_or(&self.default_graph);
            return Self::eval_session_subtree(session, pat, ignore_unknown_iris, token);
        }

        match pat {
            SpGraphPattern::Graph { name, inner } => match name {
                SpPredPattern::NamedNode(nn) => {
                    let Some(gs) = self.named_graphs.get(nn.as_str()) else {
                        return Ok(Vec::new());
                    };
                    self.eval_dataset_pattern(inner, Some(gs), true, token)
                }
                SpPredPattern::Variable(v) => {
                    let vname = v.as_str().to_owned();
                    let mut out = Vec::new();
                    for (g_iri, gs) in &self.named_graphs {
                        if token.is_cancelled() {
                            return Err(ReasonerError::Cancelled);
                        }
                        let g_val = ConstructObject::Iri(g_iri.clone());
                        let sub_rows = self.eval_dataset_pattern(inner, Some(gs), true, token)?;
                        for mut row in sub_rows {
                            if let Some(existing) = row.get(&vname) {
                                if existing != &g_val {
                                    continue;
                                }
                            } else {
                                row.insert(vname.clone(), g_val.clone());
                            }
                            out.push(row);
                        }
                    }
                    Ok(out)
                }
            },
            SpGraphPattern::Join { left, right } => {
                let left_rows =
                    self.eval_dataset_pattern(left, active, ignore_unknown_iris, token)?;
                if left_rows.is_empty() {
                    return Ok(Vec::new());
                }
                let right_rows =
                    self.eval_dataset_pattern(right, active, ignore_unknown_iris, token)?;
                let mut out = Vec::new();
                for lr in &left_rows {
                    for rr in &right_rows {
                        if let Some(merged) = Self::merge_dataset_rows(lr, rr) {
                            out.push(merged);
                        }
                    }
                }
                Ok(out)
            }
            SpGraphPattern::LeftJoin {
                left,
                right,
                expression,
            } => {
                let left_rows =
                    self.eval_dataset_pattern(left, active, ignore_unknown_iris, token)?;
                if left_rows.is_empty() {
                    return Ok(Vec::new());
                }
                let right_rows =
                    self.eval_dataset_pattern(right, active, ignore_unknown_iris, token)?;
                let mut out = Vec::new();
                for lr in &left_rows {
                    let mut matched = false;
                    for rr in &right_rows {
                        if let Some(merged) = Self::merge_dataset_rows(lr, rr) {
                            let passes = expression
                                .as_ref()
                                .is_none_or(|expr| eval_dataset_filter(expr, &merged));
                            if passes {
                                out.push(merged);
                                matched = true;
                            }
                        }
                    }
                    if !matched {
                        out.push(lr.clone());
                    }
                }
                Ok(out)
            }
            SpGraphPattern::Union { left, right } => {
                let mut out =
                    self.eval_dataset_pattern(left, active, ignore_unknown_iris, token)?;
                out.extend(self.eval_dataset_pattern(right, active, ignore_unknown_iris, token)?);
                Ok(out)
            }
            SpGraphPattern::Minus { left, right } => {
                let left_rows =
                    self.eval_dataset_pattern(left, active, ignore_unknown_iris, token)?;
                let right_rows =
                    self.eval_dataset_pattern(right, active, ignore_unknown_iris, token)?;
                let out = left_rows
                    .into_iter()
                    .filter(|lr| {
                        !right_rows.iter().any(|rr| {
                            let shares_var = lr.keys().any(|k| rr.contains_key(k));
                            shares_var && Self::merge_dataset_rows(lr, rr).is_some()
                        })
                    })
                    .collect();
                Ok(out)
            }
            SpGraphPattern::Filter { expr, inner } => {
                let rows = self.eval_dataset_pattern(inner, active, ignore_unknown_iris, token)?;
                Ok(rows
                    .into_iter()
                    .filter(|r| eval_dataset_filter(expr, r))
                    .collect())
            }
            SpGraphPattern::Project { .. }
            | SpGraphPattern::Distinct { .. }
            | SpGraphPattern::Reduced { .. }
            | SpGraphPattern::Slice { .. }
            | SpGraphPattern::OrderBy { .. } => {
                let (_, rows) = self.eval_dataset_select(pat, token)?;
                Ok(rows)
            }
            other => Err(ReasonerError::InvalidArgument(format!(
                "SPARQL dataset evaluation does not support outer pattern '{other}' wrapping GRAPH"
            ))),
        }
    }
}

fn eval_dataset_filter(expr: &SpExpr, row: &BTreeMap<String, ConstructObject>) -> bool {
    match expr {
        SpExpr::Bound(v) => row.contains_key(v.as_str()),
        SpExpr::Not(inner) => !eval_dataset_filter(inner, row),
        SpExpr::And(a, b) => eval_dataset_filter(a, row) && eval_dataset_filter(b, row),
        SpExpr::Or(a, b) => eval_dataset_filter(a, row) || eval_dataset_filter(b, row),
        SpExpr::Equal(a, b) => eval_dataset_val(a, row) == eval_dataset_val(b, row),
        SpExpr::SameTerm(a, b) => eval_dataset_val(a, row) == eval_dataset_val(b, row),
        _ => true,
    }
}

fn eval_dataset_val(expr: &SpExpr, row: &BTreeMap<String, ConstructObject>) -> Option<ConstructObject> {
    match expr {
        SpExpr::Variable(v) => row.get(v.as_str()).cloned(),
        SpExpr::NamedNode(nn) => Some(ConstructObject::Iri(nn.as_str().to_owned())),
        SpExpr::Literal(l) => Some(ConstructObject::Literal(lower_sp_literal(l))),
        _ => None,
    }
}

/// Parse a SPARQL-OWL 2 DL `CONSTRUCT` query string using
/// [`spargebra::SparqlParser`] and lower it into its triple templates plus an
/// underlying `SELECT *` [`SparqlQuery`] over `interner`.
pub fn parse_sparql_construct(
    sparql: &str,
    interner: &Interner,
) -> Result<(Vec<ConstructTripleTemplate>, SparqlQuery), ReasonerError> {
    let parsed = parse_sparql_syntax(sparql)?;
    let spargebra::Query::Construct {
        template, pattern, ..
    } = parsed
    else {
        return Err(ReasonerError::InvalidArgument(
            "parse_sparql_construct expects a SPARQL CONSTRUCT query".into(),
        ));
    };

    let mut lowerer = Lowerer::new(interner);
    let select_query = lowerer.lower_select(&pattern)?;

    let mut lowered_templates = Vec::with_capacity(template.len());
    for tp in &template {
        let subject = match &tp.subject {
            SpTermPattern::Variable(v) => ConstructTerm::Var(lowerer.intern_var(v)),
            SpTermPattern::NamedNode(nn) => ConstructTerm::Iri(nn.as_str().to_owned()),
            other => {
                return Err(ReasonerError::InvalidArgument(format!(
                    "SPARQL-OWL CONSTRUCT subject must be a variable or IRI, got '{other}'"
                )));
            }
        };
        let predicate = match &tp.predicate {
            SpPredPattern::Variable(v) => ConstructTerm::Var(lowerer.intern_var(v)),
            SpPredPattern::NamedNode(nn) => ConstructTerm::Iri(nn.as_str().to_owned()),
        };
        let object = match &tp.object {
            SpTermPattern::Variable(v) => ConstructTerm::Var(lowerer.intern_var(v)),
            SpTermPattern::NamedNode(nn) => ConstructTerm::Iri(nn.as_str().to_owned()),
            SpTermPattern::Literal(l) => ConstructTerm::Literal(lowerer.lower_literal(l)),
            other => {
                return Err(ReasonerError::InvalidArgument(format!(
                    "SPARQL-OWL CONSTRUCT object must be a variable, IRI, or literal, got '{other}'"
                )));
            }
        };
        lowered_templates.push(ConstructTripleTemplate {
            subject,
            predicate,
            object,
        });
    }

    Ok((lowered_templates, select_query))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cancel::CancellationToken;
    use crate::services::ReasonerSession;
    use crate::services::cq::SparqlResult;
    use sroiq_syntax::{Axiom, Ontology, SubRoleExpression};

    fn build_family_session() -> ReasonerSession {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("http://example.org/Person");
        let student = o.interner_mut().intern_concept("http://example.org/Student");
        let professor = o
            .interner_mut()
            .intern_concept("http://example.org/Professor");
        let has_parent = o.interner_mut().intern_role("http://example.org/hasParent");
        let has_ancestor = o
            .interner_mut()
            .intern_role("http://example.org/hasAncestor");
        let has_age = o
            .interner_mut()
            .intern_data_property("http://example.org/hasAge");
        let has_label = o
            .interner_mut()
            .intern_data_property("http://example.org/hasLabel");
        let alice = o
            .interner_mut()
            .intern_individual("http://example.org/alice");
        let bob = o
            .interner_mut()
            .intern_individual("http://example.org/bob");
        let carol = o
            .interner_mut()
            .intern_individual("http://example.org/carol");

        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(student), Concept::named(person)),
            Axiom::SubClassOf(Concept::named(professor), Concept::named(person)),
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(has_parent)),
                Role::Atomic(has_ancestor),
            ),
            Axiom::TransitiveObjectProperty(Role::Atomic(has_ancestor)),
            Axiom::ClassAssertion(Concept::named(student), alice),
            Axiom::ClassAssertion(Concept::named(professor), bob),
            Axiom::ClassAssertion(Concept::named(professor), carol),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_parent), alice, bob),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_parent), bob, carol),
            Axiom::DataPropertyAssertion(has_age, alice, Literal::typed("22", Datatype::Integer)),
            Axiom::DataPropertyAssertion(has_age, bob, Literal::typed("45", Datatype::Integer)),
            Axiom::DataPropertyAssertion(has_age, carol, Literal::typed("70", Datatype::Integer)),
            Axiom::DataPropertyAssertion(
                has_label,
                alice,
                Literal::typed("Alice Smith@en-US", Datatype::PlainLiteral),
            ),
            Axiom::DataPropertyAssertion(
                has_label,
                carol,
                Literal::typed("Carol Jones@en", Datatype::PlainLiteral),
            ),
        ]);
        ReasonerSession::from_ontology(o).unwrap()
    }

    #[test]
    fn sparql_select_filter_optional_union_order_by_offset_limit() {
        let session = build_family_session();

        // 1. FILTER numeric >= + ORDER BY DESC + LIMIT / OFFSET over inferred Person
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p ?age
                WHERE {
                    ?p a ex:Person ;
                       ex:hasAge ?age .
                    FILTER (?age >= 30)
                }
                ORDER BY DESC(?age)
                LIMIT 1
                OFFSET 1
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(vars.len(), 2);
        assert_eq!(rows.len(), 1);
        let age_var = vars[1].0;
        assert_eq!(
            rows[0][&age_var],
            QueryValue::Literal(Literal::typed("45", Datatype::Integer))
        );

        // 2. OPTIONAL left-outer join + !BOUND filter (bob has no hasLabel)
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p ?lbl
                WHERE {
                    ?p a ex:Professor .
                    OPTIONAL { ?p ex:hasLabel ?lbl }
                    FILTER (!BOUND(?lbl))
                }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);
        let p_var = vars[0].0;
        let lbl_var = vars[1].0;
        let bob = session
            .compiled()
            .source_ontology
            .interner()
            .get_individual("http://example.org/bob")
            .unwrap();
        assert_eq!(rows[0][&p_var], QueryValue::Individual(bob));
        assert!(!rows[0].contains_key(&lbl_var));

        // 3. UNION + DISTINCT + inverse property path `^ex:hasParent` + LANGMATCHES/STRSTARTS
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT DISTINCT ?x
                WHERE {
                    {
                        ?x a ex:Student .
                        ?x ex:hasLabel ?l .
                        FILTER (LANGMATCHES(LANG(?l), "en") && STRSTARTS(?l, "Alice"))
                    }
                    UNION
                    {
                        ex:alice ex:hasAncestor ?x .
                        ?x ^ex:hasParent ex:bob .
                    }
                }
                ORDER BY ?x
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { rows, .. } = res else {
            panic!("expected Solutions");
        };
        // Matches alice (first branch) and carol (second branch via transitive hasAncestor + ^hasParent)
        assert_eq!(rows.len(), 2);
    }

    #[test]
    fn sparql_ask_inferred_transitivity_and_cancellation() {
        let session = build_family_session();

        let ask_true = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                ASK WHERE {
                    ex:alice ex:hasAncestor ex:carol .
                }
                "#,
            )
            .unwrap();
        assert_eq!(ask_true, SparqlResult::Boolean(true));

        let ask_false = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                ASK {
                    ex:carol ex:hasAncestor ex:alice .
                }
                "#,
            )
            .unwrap();
        assert_eq!(ask_false, SparqlResult::Boolean(false));

        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.query_sparql_with_cancel(
                "PREFIX ex: <http://example.org/> ASK { ex:alice a ex:Person }",
                &token
            ),
            Err(ReasonerError::Cancelled)
        ));
    }

    #[test]
    fn sparql_values_single_and_multi_variable_with_undef() {
        let session = build_family_session();

        // Single-variable VALUES joined with inferred Person + hasAge
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p ?age WHERE {
                    VALUES ?p { ex:alice ex:carol }
                    ?p a ex:Person ;
                       ex:hasAge ?age .
                }
                ORDER BY ASC(?age)
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 2);
        let age_var = vars[1].0;
        assert_eq!(
            rows[0].get(&age_var),
            Some(&QueryValue::Literal(Literal::typed("22", Datatype::Integer)))
        );
        assert_eq!(
            rows[1].get(&age_var),
            Some(&QueryValue::Literal(Literal::typed("70", Datatype::Integer)))
        );

        // Multi-variable VALUES with UNDEF wildcard joined with transitive hasAncestor
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?x ?y WHERE {
                    VALUES (?x ?y) {
                        (ex:alice ex:carol)
                        (ex:bob UNDEF)
                        (ex:carol ex:alice)
                    }
                    ?x ex:hasAncestor ?y .
                }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { rows, .. } = res else {
            panic!("expected Solutions");
        };
        // (alice, carol) matches via transitivity; (bob, UNDEF) matches (bob, carol); (carol, alice) fails
        assert_eq!(rows.len(), 2);
    }

    #[test]
    fn sparql_bind_arithmetic_string_coalesce_and_if() {
        let session = build_family_session();

        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p ?nextAge ?display ?tier WHERE {
                    ?p a ex:Person ;
                       ex:hasAge ?age .
                    OPTIONAL { ?p ex:hasLabel ?lbl }
                    BIND (?age + 1 AS ?nextAge)
                    BIND (UCASE(COALESCE(?lbl, "unknown")) AS ?display)
                    BIND (IF(?age >= 40, "senior", "junior") AS ?tier)
                }
                ORDER BY ASC(?nextAge)
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 3);
        let next_var = vars[1].0;
        let disp_var = vars[2].0;
        let tier_var = vars[3].0;

        // alice: 22+1=23, "ALICE SMITH", "junior"
        assert_eq!(
            rows[0].get(&next_var),
            Some(&QueryValue::Literal(Literal::int_literal("23")))
        );
        assert_eq!(
            rows[0].get(&disp_var),
            Some(&QueryValue::Literal(Literal::string_literal("ALICE SMITH")))
        );
        assert_eq!(
            rows[0].get(&tier_var),
            Some(&QueryValue::Literal(Literal::string_literal("junior")))
        );
        // bob: 45+1=46, "UNKNOWN" (COALESCE fallback), "senior"
        assert_eq!(
            rows[1].get(&next_var),
            Some(&QueryValue::Literal(Literal::int_literal("46")))
        );
        assert_eq!(
            rows[1].get(&disp_var),
            Some(&QueryValue::Literal(Literal::string_literal("UNKNOWN")))
        );
        assert_eq!(
            rows[1].get(&tier_var),
            Some(&QueryValue::Literal(Literal::string_literal("senior")))
        );
    }

    #[test]
    fn sparql_group_by_aggregates_having_and_empty_group_count() {
        let session = build_family_session();

        // Global aggregates (no GROUP BY): COUNT, SUM, AVG, MIN, MAX over inferred Person
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT (COUNT(?p) AS ?cnt) (SUM(?age) AS ?sumAge) (MIN(?age) AS ?minAge) (MAX(?age) AS ?maxAge)
                WHERE {
                    ?p a ex:Person ;
                       ex:hasAge ?age .
                }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);
        assert_eq!(
            rows[0].get(&vars[0].0),
            Some(&QueryValue::Literal(Literal::int_literal("3")))
        );
        // 22 + 45 + 70 = 137
        assert_eq!(
            rows[0].get(&vars[1].0),
            Some(&QueryValue::Literal(Literal::int_literal("137")))
        );
        assert_eq!(
            rows[0].get(&vars[2].0),
            Some(&QueryValue::Literal(Literal::typed("22", Datatype::Integer)))
        );
        assert_eq!(
            rows[0].get(&vars[3].0),
            Some(&QueryValue::Literal(Literal::typed("70", Datatype::Integer)))
        );

        // GROUP BY ?anc with HAVING COUNT(?desc) >= 2 (carol has 2 descendants: alice & bob)
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?anc (COUNT(DISTINCT ?desc) AS ?n) (AVG(?age) AS ?avgAge)
                WHERE {
                    ?desc ex:hasAncestor ?anc ;
                          ex:hasAge ?age .
                }
                GROUP BY ?anc
                HAVING (COUNT(DISTINCT ?desc) >= 2)
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);
        let carol = session
            .compiled()
            .source_ontology
            .interner()
            .get_individual("http://example.org/carol")
            .unwrap();
        assert_eq!(rows[0].get(&vars[0].0), Some(&QueryValue::Individual(carol)));
        assert_eq!(
            rows[0].get(&vars[1].0),
            Some(&QueryValue::Literal(Literal::int_literal("2")))
        );
        // AVG(22, 45) = 33.5
        assert_eq!(
            rows[0].get(&vars[2].0),
            Some(&QueryValue::Literal(Literal::typed("33.5", Datatype::Decimal)))
        );

        // W3C SPARQL 1.1 empty-group rule: COUNT(*) with no matching rows returns 0
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT (COUNT(*) AS ?n) WHERE {
                    ?p a ex:Person ;
                       ex:hasAge ?age .
                    FILTER (?age > 999)
                }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);
        assert_eq!(
            rows[0].get(&vars[0].0),
            Some(&QueryValue::Literal(Literal::int_literal("0")))
        );
    }

    #[test]
    fn sparql11_minus_property_paths_regex_in_group_concat_and_subqueries() {
        let session = build_family_session();

        // 1. MINUS: Persons minus Professors => only alice!
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p WHERE {
                    ?p a ex:Person .
                    MINUS { ?p a ex:Professor }
                }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);
        let alice = session
            .compiled()
            .source_ontology
            .interner()
            .get_individual("http://example.org/alice")
            .unwrap();
        assert_eq!(rows[0][&vars[0].0], QueryValue::Individual(alice));

        // 2. Property Paths: sequence `hasParent / hasParent` (alice -> carol),
        //    `hasParent+` (alice -> {bob, carol}), `hasParent*` (alice -> {alice, bob, carol}),
        //    inverse `^hasParent+` (carol -> {bob, alice})!
        let res_seq = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?gp WHERE { ex:alice ex:hasParent/ex:hasParent ?gp }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { rows, .. } = res_seq else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);

        let res_star = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?x WHERE { ex:alice ex:hasParent* ?x }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { rows, .. } = res_star else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 3);

        let res_inv_plus = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?d WHERE { ex:carol (^ex:hasParent)+ ?d }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { rows, .. } = res_inv_plus else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 2);

        // 3. FILTER with REGEX + IN + arithmetic expression + STRENDS!
        let res_filter = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p ?lbl WHERE {
                    ?p a ex:Person ;
                       ex:hasAge ?age ;
                       ex:hasLabel ?lbl .
                    FILTER (REGEX(?lbl, "^(alice|carol)", "i") && (?age + 5) IN (27, 75))
                }
                ORDER BY ASC(?age)
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { rows, .. } = res_filter else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 2);

        // 4. GROUP_CONCAT + SAMPLE + Nested Subquery!
        let res_agg = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT (GROUP_CONCAT(?lbl; SEPARATOR=", ") AS ?names) (SAMPLE(?age) AS ?sampleAge)
                WHERE {
                    {
                        SELECT ?p ?lbl ?age WHERE {
                            ?p a ex:Person ;
                               ex:hasLabel ?lbl ;
                               ex:hasAge ?age .
                        }
                    }
                }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res_agg else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);
        assert_eq!(
            rows[0][&vars[0].0],
            QueryValue::Literal(Literal::string_literal("Alice Smith, Carol Jones"))
        );
        assert!(rows[0].contains_key(&vars[1].0));
    }

    #[test]
    fn csr_acyclic_same_as_bidirectional_paths_hash_joins_exists_and_construct() {
        let mut o = Ontology::new();
        let person = o.interner_mut().intern_concept("http://example.org/Person");
        let manager = o.interner_mut().intern_concept("http://example.org/Manager");
        let active = o.interner_mut().intern_concept("http://example.org/Active");
        let archived = o.interner_mut().intern_concept("http://example.org/Archived");
        let reports_to = o.interner_mut().intern_role("http://example.org/reportsTo");
        let blocks = o.interner_mut().intern_role("http://example.org/blocks");

        let alice = o.interner_mut().intern_individual("http://example.org/alice");
        let alice_alias = o
            .interner_mut()
            .intern_individual("http://example.org/alice_alias");
        let bob = o.interner_mut().intern_individual("http://example.org/bob");
        let carol = o.interner_mut().intern_individual("http://example.org/carol");
        let dave = o.interner_mut().intern_individual("http://example.org/dave");

        o.extend_axioms([
            Axiom::SubClassOf(Concept::named(manager), Concept::named(person)),
            Axiom::ClassAssertion(Concept::named(person), alice),
            Axiom::ClassAssertion(Concept::named(active), alice),
            Axiom::SameIndividual(vec![alice, alice_alias]),
            Axiom::ClassAssertion(Concept::named(manager), bob),
            Axiom::ClassAssertion(Concept::named(active), bob),
            Axiom::ClassAssertion(Concept::named(manager), carol),
            Axiom::ClassAssertion(Concept::named(archived), carol),
            Axiom::ClassAssertion(Concept::named(person), dave),
            Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), alice, bob),
            Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), bob, carol),
            Axiom::ObjectPropertyAssertion(Role::Atomic(reports_to), carol, dave),
            Axiom::ObjectPropertyAssertion(Role::Atomic(blocks), alice, carol),
        ]);

        let session = ReasonerSession::from_ontology(o).unwrap();

        // 1. Acyclic zero-copy CSR join WITH active `owl:sameAs` expansion:
        //    both `alice` and `alice_alias` report to `bob`.
        let res_same = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?s ?m WHERE {
                    ?s a ex:Person ;
                       ex:reportsTo ?m .
                    ?m a ex:Manager .
                }
                ORDER BY ASC(?s) ASC(?m)
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res_same else {
            panic!("expected Solutions");
        };
        let pairs: Vec<_> = rows
            .iter()
            .map(|r| (r[&vars[0].0].clone(), r[&vars[1].0].clone()))
            .collect();
        assert!(pairs.contains(&(QueryValue::Individual(alice), QueryValue::Individual(bob))));
        assert!(pairs.contains(&(
            QueryValue::Individual(alice_alias),
            QueryValue::Individual(bob)
        )));
        assert!(pairs.contains(&(QueryValue::Individual(bob), QueryValue::Individual(carol))));
        assert_eq!(pairs.len(), 3);

        // 2. Zero-copy CSR bidirectional property path (`reportsTo+` / `reportsTo*`).
        assert_eq!(
            session
                .query_sparql(
                    r#"
                    PREFIX ex: <http://example.org/>
                    ASK { ex:alice_alias ex:reportsTo+ ex:dave }
                    "#,
                )
                .unwrap(),
            SparqlResult::Boolean(true)
        );
        assert_eq!(
            session
                .query_sparql(
                    r#"
                    PREFIX ex: <http://example.org/>
                    ASK { ex:dave ex:reportsTo+ ex:alice }
                    "#,
                )
                .unwrap(),
            SparqlResult::Boolean(false)
        );

        // 3. Correlated FILTER EXISTS & FILTER NOT EXISTS (including inner FILTER
        //    referencing an outer variable `?m`!).
        let res_exists = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p WHERE {
                    ?p a ex:Person .
                    FILTER EXISTS { ?p ex:reportsTo ?m . ?m a ex:Archived }
                    FILTER NOT EXISTS {
                        ?p ex:blocks ?z .
                        FILTER (?z = ex:carol)
                    }
                }
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res_exists else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0][&vars[0].0], QueryValue::Individual(bob));

        // 4. Hash Join + Hash LeftJoin + Always-Exact Hash Anti-Join (`MINUS`)
        //    with sparse optional domains.
        let res_minus_sparse = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p WHERE {
                    { ?p a ex:Person }
                    OPTIONAL { ?p ex:reportsTo ?boss }
                    MINUS {
                        { ?p a ex:Archived }
                        UNION
                        { ?boss a ex:Archived }
                    }
                }
                ORDER BY ASC(?p)
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res_minus_sparse else {
            panic!("expected Solutions");
        };
        let kept: Vec<_> = rows.iter().map(|r| r[&vars[0].0].clone()).collect();
        // `carol` is subtracted by `?p a ex:Archived`, `bob` is subtracted by `?boss a ex:Archived`;
        // `alice`, `alice_alias`, and `dave` (unbound `?boss`) survive!
        assert_eq!(
            kept,
            vec![
                QueryValue::Individual(alice),
                QueryValue::Individual(alice_alias),
                QueryValue::Individual(dave),
            ]
        );

        // 5. CONSTRUCT graph emission over inferred OWL 2 RL facts.
        let triples = session
            .query_sparql_construct(
                r#"
                PREFIX ex: <http://example.org/>
                CONSTRUCT {
                    ?p ex:hasTransitiveManager ?m .
                }
                WHERE {
                    ?p a ex:Active ;
                       ex:reportsTo+ ?m .
                    ?m a ex:Manager .
                }
                "#,
            )
            .unwrap();
        assert!(triples.iter().any(|t| {
            t.subject == "http://example.org/alice"
                && t.predicate == "http://example.org/hasTransitiveManager"
                && t.object
                    == crate::services::ConstructObject::Iri("http://example.org/carol".into())
        }));
        assert!(triples.iter().any(|t| {
            t.subject == "http://example.org/alice_alias"
                && t.predicate == "http://example.org/hasTransitiveManager"
                && t.object
                    == crate::services::ConstructObject::Iri("http://example.org/bob".into())
        }));
    }

    #[test]
    fn sparql_describe_direct_where_and_unknown_over_entailments() {
        let session = build_family_session();

        // 1. Direct DESCRIBE <ex:alice>: includes entailed superclass ex:Person,
        //    transitive ex:hasAncestor ex:carol, outgoing ex:hasAge, and ex:hasLabel.
        let triples = session
            .query_sparql_describe("PREFIX ex: <http://example.org/> DESCRIBE ex:alice")
            .unwrap();
        assert!(triples.iter().any(|t| {
            t.subject == "http://example.org/alice"
                && t.predicate == RDF_TYPE
                && t.object == ConstructObject::Iri("http://example.org/Person".into())
        }));
        assert!(triples.iter().any(|t| {
            t.subject == "http://example.org/alice"
                && t.predicate == "http://example.org/hasAncestor"
                && t.object == ConstructObject::Iri("http://example.org/carol".into())
        }));
        assert!(triples.iter().any(|t| {
            t.subject == "http://example.org/alice"
                && t.predicate == "http://example.org/hasAge"
                && t.object == ConstructObject::Literal(Literal::typed("22", Datatype::Integer))
        }));

        // 2. DESCRIBE ?p WHERE { ... } includes incoming edges (`alice hasParent bob`).
        let prof_cbd = session
            .query_sparql_describe(
                r#"
                PREFIX ex: <http://example.org/>
                DESCRIBE ?p WHERE {
                    ?p a ex:Professor ;
                       ex:hasAge 45 .
                }
                "#,
            )
            .unwrap();
        assert!(prof_cbd.iter().any(|t| {
            t.subject == "http://example.org/alice"
                && t.predicate == "http://example.org/hasParent"
                && t.object == ConstructObject::Iri("http://example.org/bob".into())
        }));
        assert!(prof_cbd.iter().any(|t| {
            t.subject == "http://example.org/bob"
                && t.predicate == RDF_TYPE
                && t.object == ConstructObject::Iri("http://example.org/Person".into())
        }));

        // 3. DESCRIBE unknown IRI returns empty graph (W3C SPARQL 1.1 §16.4).
        let empty = session
            .query_sparql_describe("PREFIX ex: <http://example.org/> DESCRIBE ex:nobody")
            .unwrap();
        assert!(empty.is_empty());
    }

    #[test]
    fn sparql_correlated_bind_inside_optional() {
        let session = build_family_session();

        // `?age` is bound on the LHS of OPTIONAL; `BIND(?age + 10 AS ?labeledFutureAge)`
        // inside OPTIONAL must read outer `?age` ONLY for rows where `?p ex:hasLabel ?lbl`
        // matched (alice & carol) and remain unbound for bob!
        let res = session
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p ?optAge WHERE {
                    ?p a ex:Person ;
                       ex:hasAge ?age .
                    OPTIONAL {
                        ?p ex:hasLabel ?lbl .
                        BIND (?age + 10 AS ?optAge)
                    }
                }
                ORDER BY ASC(?p)
                "#,
            )
            .unwrap();
        let SparqlResult::Solutions { vars, rows } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 3);
        let p_var = vars[0].0;
        let opt_var = vars[1].0;
        let interner = session.compiled().source_ontology.interner();
        let alice = interner.get_individual("http://example.org/alice").unwrap();
        let bob = interner.get_individual("http://example.org/bob").unwrap();
        let carol = interner.get_individual("http://example.org/carol").unwrap();

        let by_ind: BTreeMap<_, _> = rows
            .iter()
            .map(|r| (r[&p_var].clone(), r.get(&opt_var).cloned()))
            .collect();
        assert_eq!(
            by_ind[&QueryValue::Individual(alice)],
            Some(QueryValue::Literal(Literal::int_literal("32")))
        );
        assert_eq!(by_ind[&QueryValue::Individual(bob)], None);
        assert_eq!(
            by_ind[&QueryValue::Individual(carol)],
            Some(QueryValue::Literal(Literal::int_literal("80")))
        );
    }

    #[test]
    fn sparql_named_graph_dataset_queries_and_updates() {
        // Build two independent sessions with DIFFERENT interner ID orders!
        let mut g1 = Ontology::new();
        let g1_person = g1.interner_mut().intern_concept("http://example.org/Person");
        let g1_student = g1.interner_mut().intern_concept("http://example.org/Student");
        let g1_alice = g1.interner_mut().intern_individual("http://example.org/alice");
        g1.extend_axioms([
            Axiom::SubClassOf(Concept::named(g1_student), Concept::named(g1_person)),
            Axiom::ClassAssertion(Concept::named(g1_student), g1_alice),
        ]);

        let mut g2 = Ontology::new();
        let g2_dummy = g2.interner_mut().intern_individual("http://example.org/dummy_pad");
        let g2_alice = g2.interner_mut().intern_individual("http://example.org/alice");
        let g2_dept = g2.interner_mut().intern_individual("http://example.org/cs_dept");
        let g2_works = g2.interner_mut().intern_role("http://example.org/memberOf");
        let g2_org = g2.interner_mut().intern_concept("http://example.org/Org");
        g2.extend_axioms([
            Axiom::ClassAssertion(Concept::named(g2_org), g2_dummy),
            Axiom::ObjectPropertyAssertion(Role::Atomic(g2_works), g2_alice, g2_dept),
        ]);

        let default_sess = ReasonerSession::from_ontology(Ontology::new()).unwrap();
        let mut dataset = NamedGraphDataset::new(default_sess)
            .with_named_graph(
                "http://example.org/g/people",
                ReasonerSession::from_ontology(g1).unwrap(),
            )
            .with_named_graph(
                "http://example.org/g/orgs",
                ReasonerSession::from_ontology(g2).unwrap(),
            );

        // 1. Cross-graph JOIN (`GRAPH <g1>` joined with `GRAPH <g2>`) over inferred ex:Person!
        let res = dataset
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?p ?org WHERE {
                    GRAPH <http://example.org/g/people> { ?p a ex:Person }
                    GRAPH <http://example.org/g/orgs> { ?p ex:memberOf ?org }
                }
                "#,
            )
            .unwrap();
        let DatasetSparqlResult::Solutions { rows, .. } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);
        assert_eq!(
            rows[0].get("p"),
            Some(&ConstructObject::Iri("http://example.org/alice".into()))
        );
        assert_eq!(
            rows[0].get("org"),
            Some(&ConstructObject::Iri("http://example.org/cs_dept".into()))
        );

        // 2. Variable `GRAPH ?g { ?p a ex:Person }` binds `?g` to the matching named graph.
        let res = dataset
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                SELECT ?g ?p WHERE {
                    GRAPH ?g { ?p a ex:Person }
                }
                "#,
            )
            .unwrap();
        let DatasetSparqlResult::Solutions { rows, .. } = res else {
            panic!("expected Solutions");
        };
        assert_eq!(rows.len(), 1);
        assert_eq!(
            rows[0].get("g"),
            Some(&ConstructObject::Iri("http://example.org/g/people".into()))
        );

        // 3. Named-graph SPARQL 1.1 Update: INSERT DATA into g/people, verify live entailment!
        let upd = dataset
            .apply_sparql_update(
                r#"
                PREFIX ex: <http://example.org/>
                INSERT DATA {
                    GRAPH <http://example.org/g/people> {
                        ex:dave a ex:Student .
                    }
                }
                "#,
            )
            .unwrap();
        assert_eq!(upd.axioms_inserted, 1);
        let ask = dataset
            .query_sparql(
                r#"
                PREFIX ex: <http://example.org/>
                ASK { GRAPH <http://example.org/g/people> { ex:dave a ex:Person } }
                "#,
            )
            .unwrap();
        assert_eq!(ask, DatasetSparqlResult::Boolean(true));
    }

    #[test]
    fn sparql_update_insert_delete_where_and_cancellation() {
        let mut session = build_family_session();

        // 1. INSERT DATA with a brand-new individual `ex:dave` -> auto-interned + inferred Person!
        let ins = session
            .apply_sparql_update(
                r#"
                PREFIX ex: <http://example.org/>
                INSERT DATA {
                    ex:dave a ex:Student .
                    ex:dave ex:hasParent ex:alice .
                }
                "#,
            )
            .unwrap();
        assert_eq!(ins.axioms_inserted, 2);
        assert_eq!(
            session
                .query_sparql("PREFIX ex: <http://example.org/> ASK { ex:dave a ex:Person }")
                .unwrap(),
            SparqlResult::Boolean(true)
        );
        assert_eq!(
            session
                .query_sparql(
                    "PREFIX ex: <http://example.org/> ASK { ex:dave ex:hasAncestor ex:carol }"
                )
                .unwrap(),
            SparqlResult::Boolean(true)
        );

        // 2. DELETE { ... } INSERT { ... } WHERE { ... } driven by inferred facts!
        let mut_res = session
            .apply_sparql_update(
                r#"
                PREFIX ex: <http://example.org/>
                DELETE { ?s a ex:Student }
                INSERT { ?s a ex:Professor }
                WHERE {
                    ?s a ex:Student ;
                       ex:hasAncestor ex:carol .
                }
                "#,
            )
            .unwrap();
        assert!(mut_res.axioms_deleted >= 2);
        assert!(mut_res.axioms_inserted >= 2);
        assert_eq!(
            session
                .query_sparql("PREFIX ex: <http://example.org/> ASK { ex:dave a ex:Professor }")
                .unwrap(),
            SparqlResult::Boolean(true)
        );
        assert_eq!(
            session
                .query_sparql("PREFIX ex: <http://example.org/> ASK { ex:dave a ex:Student }")
                .unwrap(),
            SparqlResult::Boolean(false)
        );

        // 3. DELETE DATA retracts link and transitive consequence cleanly.
        let del = session
            .apply_sparql_update(
                r#"
                PREFIX ex: <http://example.org/>
                DELETE DATA { ex:dave ex:hasParent ex:alice . }
                "#,
            )
            .unwrap();
        assert_eq!(del.axioms_deleted, 1);
        assert_eq!(
            session
                .query_sparql(
                    "PREFIX ex: <http://example.org/> ASK { ex:dave ex:hasAncestor ex:carol }"
                )
                .unwrap(),
            SparqlResult::Boolean(false)
        );

        // 4. Cooperative cancellation leaves session untouched.
        let cancel = CancellationToken::new();
        cancel.cancel();
        assert!(matches!(
            session.apply_sparql_update_with_cancel(
                "PREFIX ex: <http://example.org/> INSERT DATA { ex:eve a ex:Student . }",
                &cancel
            ),
            Err(ReasonerError::Cancelled)
        ));
    }
}
