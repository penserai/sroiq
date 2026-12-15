//! Independent proof checker: reads the original AST, never the search closure.
use super::*;
use sroiq_syntax::expr::{ExprNode, OwnedExprArena};
use sroiq_syntax::{Axiom, Concept, Polarity, Role};

struct Checker<'a> {
    arena: &'a OwnedExprArena,
    expressions: &'a [SignedExpr],
    steps: &'a [Step],
}
impl Checker<'_> {
    fn expression(&self, id: usize) -> Result<SignedExpr, ImplicationMiss> {
        self.expressions
            .get(id)
            .copied()
            .ok_or(ImplicationMiss::InvalidProof)
    }
    fn positive(&self, id: usize) -> Result<Option<&ExprNode>, ImplicationMiss> {
        let e = self.expression(id)?;
        if e.polarity != Polarity::Pos {
            return Ok(None);
        }
        Ok(Some(self.arena.node(e.id)?))
    }
    fn quantifier(
        &self,
        id: usize,
        exists: bool,
    ) -> Result<Option<(Role, SignedExpr)>, ImplicationMiss> {
        Ok(match self.positive(id)? {
            Some(ExprNode::Exists(r, f)) if exists => Some((*r, *f)),
            Some(ExprNode::Forall(r, f)) if !exists => Some((*r, *f)),
            _ => None,
        })
    }
    fn premise(&self, p: u32, before: usize) -> Result<&Step, ImplicationMiss> {
        if p as usize >= before {
            return Err(ImplicationMiss::InvalidProof);
        }
        self.steps
            .get(p as usize)
            .ok_or(ImplicationMiss::InvalidProof)
    }
    fn endpoints(&self, step: &Step) -> Result<(SignedExpr, SignedExpr), ImplicationMiss> {
        Ok((self.expression(step.left)?, self.expression(step.right)?))
    }
    // Import and normalization are intentionally not reused here. Match source
    // concepts directly to canonical DAG nodes, accounting for signed Not and
    // sorted/deduplicated Boolean operands without changing OWL semantics.
    fn matches(
        &self,
        e: SignedExpr,
        c: &Concept,
        budget: &mut Budget<'_>,
        depth: usize,
    ) -> Result<bool, ImplicationMiss> {
        budget.work(1)?;
        if depth > 128 {
            return Err(ImplicationMiss::Resource);
        }
        if let Concept::Not(c) = c {
            return self.matches(e.complement(), c, budget, depth + 1);
        }
        if e.polarity != Polarity::Pos {
            return Ok(false);
        }
        Ok(match (self.arena.node(e.id)?, c) {
            (ExprNode::Top, Concept::Top) | (ExprNode::Bottom, Concept::Bottom) => true,
            (ExprNode::Named(a), Concept::Named(b)) => a == b,
            (ExprNode::Nominal(a), Concept::Nominal(b)) => a == b,
            (ExprNode::HasSelf(a), Concept::HasSelf(b)) => a == b,
            (ExprNode::And(es), Concept::And(cs)) | (ExprNode::Or(es), Concept::Or(cs)) => {
                // Both directions matter: duplicates may disappear; omitted
                // source operands or invented DAG children must be rejected.
                for c in cs {
                    let mut found = false;
                    for &e in es {
                        if self.matches(e, c, budget, depth + 1)? {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return Ok(false);
                    }
                }
                for &e in es {
                    let mut found = false;
                    for c in cs {
                        if self.matches(e, c, budget, depth + 1)? {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return Ok(false);
                    }
                }
                true
            }
            (ExprNode::Exists(r, f), Concept::Exists(s, g))
            | (ExprNode::Forall(r, f), Concept::Forall(s, g)) => {
                r == s && self.matches(*f, g, budget, depth + 1)?
            }
            (ExprNode::AtLeast(n, r, f), Concept::AtLeast(m, s, g))
            | (ExprNode::AtMost(n, r, f), Concept::AtMost(m, s, g)) => {
                *n == u64::from(*m) && r == s && self.matches(*f, g, budget, depth + 1)?
            }
            _ => false,
        })
    }
    fn nominal(&self, e: SignedExpr, n: IndividualName) -> Result<bool, ImplicationMiss> {
        Ok(e.polarity == Polarity::Pos
            && matches!(self.arena.node(e.id)?, ExprNode::Nominal(o) if *o == n))
    }
    fn check(
        &self,
        id: usize,
        source: &Ontology,
        budget: &mut Budget<'_>,
    ) -> Result<bool, ImplicationMiss> {
        budget.work(1)?;
        let step = &self.steps[id];
        let (a, b) = self.endpoints(step)?;
        let valid = match &step.rule {
            Rule::Reflexive => a == b,
            Rule::Top => matches!(self.positive(step.right)?, Some(ExprNode::Top)),
            Rule::Bottom => matches!(self.positive(step.left)?, Some(ExprNode::Bottom)),
            Rule::Inclusion { axiom, left, right } => {
                let pair = match source.axiom(*axiom) {
                    Some(Axiom::SubClassOf(c, d)) if *left == 0 && *right == 1 => Some((c, d)),
                    Some(Axiom::EquivalentClasses(cs)) if left != right => {
                        cs.get(*left).zip(cs.get(*right))
                    }
                    _ => None,
                };
                if let Some((c, d)) = pair {
                    self.matches(a, c, budget, 0)? && self.matches(b, d, budget, 0)?
                } else {
                    false
                }
            }
            Rule::ClassAssertion { axiom } => match source.axiom(*axiom) {
                Some(Axiom::ClassAssertion(c, o)) => {
                    self.nominal(a, *o)? && self.matches(b, c, budget, 0)?
                }
                _ => false,
            },
            Rule::RoleAssertion { axiom } => {
                match (source.axiom(*axiom), self.quantifier(step.right, true)?) {
                    (Some(Axiom::ObjectPropertyAssertion(r, x, y)), Some((s, f))) => {
                        *r == s && self.nominal(a, *x)? && self.nominal(f, *y)?
                    }
                    _ => false,
                }
            }
            Rule::GroundForall {
                premise,
                assertion,
                reversed,
            } => {
                let p = self.premise(*premise, id)?;
                match (source.axiom(*assertion), self.quantifier(p.right, false)?) {
                    (Some(Axiom::ObjectPropertyAssertion(r, x, y)), Some((s, f))) => {
                        let (role, origin, target) = if *reversed {
                            (r.invert(), *y, *x)
                        } else {
                            (*r, *x, *y)
                        };
                        role == s
                            && self.nominal(self.expression(p.left)?, origin)?
                            && self.nominal(a, target)?
                            && b == f
                    }
                    _ => false,
                }
            }
            Rule::Same { axiom, left, right } => match source.axiom(*axiom) {
                Some(Axiom::SameIndividual(ns)) => {
                    if let Some((&x, &y)) = ns.get(*left).zip(ns.get(*right)) {
                        self.nominal(a, x)? && self.nominal(b, y)?
                    } else {
                        false
                    }
                }
                _ => false,
            },
            Rule::Domain { axiom } => {
                match (source.axiom(*axiom), self.quantifier(step.left, true)?) {
                    (Some(Axiom::ObjectPropertyDomain(r, c)), Some((s, f))) => {
                        *r == s
                            && f.polarity == Polarity::Pos
                            && matches!(self.arena.node(f.id)?, ExprNode::Top)
                            && self.matches(b, c, budget, 0)?
                    }
                    _ => false,
                }
            }
            Rule::TransitiveAssertion {
                transitive,
                assertion,
            } => {
                match (
                    source.axiom(*transitive),
                    source.axiom(*assertion),
                    self.quantifier(step.left, true)?,
                    self.quantifier(step.right, true)?,
                ) {
                    (
                        Some(Axiom::TransitiveObjectProperty(r)),
                        Some(Axiom::ObjectPropertyAssertion(s, x, y)),
                        Some((t, f)),
                        Some((u, g)),
                    ) => {
                        r == s
                            && *r == t
                            && t == u
                            && self.nominal(f, *x)?
                            && self.nominal(g, *y)?
                    }
                    _ => false,
                }
            }
            Rule::Compose { first, second } => {
                let x = self.premise(*first, id)?;
                let y = self.premise(*second, id)?;
                step.left == x.left && x.right == y.left && step.right == y.right
            }
            Rule::AndEliminate => {
                matches!(self.positive(step.left)?, Some(ExprNode::And(cs)) if cs.contains(&b))
            }
            Rule::OrIntroduce => {
                matches!(self.positive(step.right)?, Some(ExprNode::Or(cs)) if cs.contains(&a))
            }
            Rule::AndIntroduce { premises } => {
                if let Some(ExprNode::And(cs)) = self.positive(step.right)? {
                    if premises.len() != cs.len() {
                        return Ok(false);
                    }
                    for (&p, &child) in premises.iter().zip(cs.iter()) {
                        budget.work(1)?;
                        let p = self.premise(p, id)?;
                        if p.left != step.left || self.expression(p.right)? != child {
                            return Ok(false);
                        }
                    }
                    true
                } else {
                    false
                }
            }
            Rule::OrEliminate { premises } => {
                if let Some(ExprNode::Or(cs)) = self.positive(step.left)? {
                    if premises.len() != cs.len() {
                        return Ok(false);
                    }
                    for (&p, &child) in premises.iter().zip(cs.iter()) {
                        budget.work(1)?;
                        let p = self.premise(p, id)?;
                        if p.right != step.right || self.expression(p.left)? != child {
                            return Ok(false);
                        }
                    }
                    true
                } else {
                    false
                }
            }
            Rule::ExistsMonotone { premise }
            | Rule::ForallMonotone { premise }
            | Rule::Functional { premise, .. } => {
                let p = self.premise(*premise, id)?;
                let (f, g) = self.endpoints(p)?;
                let left_exists = !matches!(step.rule, Rule::ForallMonotone { .. });
                let right_exists = matches!(step.rule, Rule::ExistsMonotone { .. });
                match (
                    self.quantifier(step.left, left_exists)?,
                    self.quantifier(step.right, right_exists)?,
                ) {
                    (Some((r, x)), Some((s, y))) if r == s && x == f && y == g => {
                        if let Rule::Functional { axiom, .. } = step.rule {
                            matches!(source.axiom(axiom), Some(Axiom::FunctionalObjectProperty(t)) if *t == r)
                        } else {
                            true
                        }
                    }
                    _ => false,
                }
            }
            Rule::LocalMaximum {
                bound,
                existence,
                filler,
            } => {
                let m = self.premise(*bound, id)?;
                let e = self.premise(*existence, id)?;
                let f = self.premise(*filler, id)?;
                let (x, y) = self.endpoints(f)?;
                match (
                    self.positive(m.right)?,
                    self.quantifier(e.right, true)?,
                    self.quantifier(step.right, false)?,
                ) {
                    (Some(ExprNode::AtMost(1, r, top)), Some((s, g)), Some((t, h))) => {
                        m.left == step.left
                            && e.left == step.left
                            && *r == s
                            && s == t
                            && g == x
                            && h == y
                            && top.polarity == Polarity::Pos
                            && matches!(self.arena.node(top.id)?, ExprNode::Top)
                    }
                    _ => false,
                }
            }
            Rule::DatatypeBridge { bridge } => {
                matches!(self.positive(step.left)?, Some(ExprNode::Named(name)) if *name == bridge.sub)
                    && matches!(self.positive(step.right)?, Some(ExprNode::Named(name)) if *name == bridge.sup)
                    && super::datatype::verify_bridge(source, bridge, budget)?
            }
        };
        Ok(valid)
    }
}

pub(super) fn verify(
    program: &CheckedProgram,
    source: &Arc<Ontology>,
    budget: &mut Budget<'_>,
) -> Result<(), ImplicationMiss> {
    let (arena, expressions, steps, relation) = super::program::parts(program);
    if !Arc::ptr_eq(arena.source(), source) {
        return Err(ImplicationMiss::ForeignSource);
    }
    let c = Checker {
        arena,
        expressions,
        steps,
    };
    let n = expressions.len();
    if n > budget.limits.nodes
        || steps.len() > budget.limits.edges
        || relation.len() != n.checked_mul(n).ok_or(ImplicationMiss::Resource)?
    {
        return Err(ImplicationMiss::InvalidProof);
    }
    for e in expressions {
        budget.work(1)?;
        arena.node(e.id)?;
    }
    for id in 0..steps.len() {
        if !c.check(id, source, budget)? {
            return Err(ImplicationMiss::InvalidProof);
        }
    }
    for (index, &p) in relation.iter().enumerate() {
        budget.work(1)?;
        if p == u32::MAX {
            continue;
        }
        let s = steps.get(p as usize).ok_or(ImplicationMiss::InvalidProof)?;
        if s.left != index / n || s.right != index % n {
            return Err(ImplicationMiss::InvalidProof);
        }
    }
    super::program::verify_names(program, budget)?;
    Ok(())
}
