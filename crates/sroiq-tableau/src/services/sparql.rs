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

use std::collections::BTreeMap;

use spargebra::SparqlParser;
use spargebra::algebra::{
    AggregateExpression as SpAggregate, AggregateFunction as SpAggFunc, Expression as SpExpr,
    Function as SpFunc, GraphPattern as SpGraphPattern, OrderExpression as SpOrder,
    PropertyPathExpression as SpPath,
};
use spargebra::term::{
    GroundTerm as SpGroundTerm, Literal as SpLiteral, NamedNodePattern as SpPredPattern,
    TermPattern as SpTermPattern, Variable as SpVar,
};
use sroiq_syntax::{Concept, Datatype, Interner, Literal, Role};

use super::cq::{
    AggregateBinding, AggregateOp, ConstructTerm, ConstructTripleTemplate, DataTerm, FilterExpr,
    GraphPattern, IndividualTerm, OrderBy, QueryAtom, QueryFilter, QueryValue, QueryVar,
    SparqlPropertyPath, SparqlQuery, SparqlQueryKind, ValueExpr,
};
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
            "SPARQL-OWL execution supports SELECT, ASK, and CONSTRUCT queries (got DESCRIBE)".into(),
        )),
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
}
