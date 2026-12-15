//! Bounded proposals over exact source expression equalities.
use super::certificate::*;
use crate::population::Limits;
use sroiq_syntax::{Axiom, AxiomId, Concept, Ontology, Role, collections::FxMap};
use std::{collections::VecDeque, sync::Arc};

struct Work {
    used: usize,
    limits: Limits,
}
impl Work {
    fn charge(&mut self, n: usize) -> Result<(), ()> {
        self.used = self.used.checked_add(n).ok_or(())?;
        if self.used > self.limits.work {
            Err(())
        } else {
            Ok(())
        }
    }
    fn selected(&mut self, expression: &Concept) -> Result<bool, ()> {
        let mut stack = vec![expression];
        let mut n = 0usize;
        while let Some(next) = stack.pop() {
            self.charge(1)?;
            n = n.checked_add(1).ok_or(())?;
            if n > self.limits.expression_nodes {
                return Err(());
            }
            match next {
                Concept::Named(_) | Concept::Nominal(_) | Concept::Top => {}
                Concept::Exists(role, filler) if role.name().is_some() => stack.push(filler),
                Concept::And(parts) | Concept::Or(parts) if parts.len() == 1 => {
                    stack.push(&parts[0]);
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }
}

#[derive(Default)]
struct Graph {
    expressions: Vec<Concept>,
    ids: FxMap<Concept, usize>,
    edges: Vec<Vec<(usize, EqualityReason)>>,
    unary_linked: Vec<bool>,
    equalities: usize,
}
impl Graph {
    fn intern(&mut self, expression: &Concept, work: &mut Work) -> Result<usize, ()> {
        if !work.selected(expression)? {
            return Err(());
        }
        if let Some(id) = self.ids.get(expression) {
            return Ok(*id);
        }
        if self.expressions.len() >= work.limits.sets {
            return Err(());
        }
        let id = self.expressions.len();
        self.expressions.push(expression.clone());
        self.edges.push(Vec::new());
        self.unary_linked.push(false);
        self.ids.insert(expression.clone(), id);
        Ok(id)
    }
    fn collect(&mut self, expression: &Concept, work: &mut Work) -> Result<(), ()> {
        if !work.selected(expression)? {
            return Ok(());
        }
        let mut current = expression;
        loop {
            let parent = self.intern(current, work)?;
            match current {
                Concept::Exists(_, filler) => current = filler,
                Concept::And(parts) | Concept::Or(parts) if parts.len() == 1 => {
                    let child = self.intern(&parts[0], work)?;
                    if !self.unary_linked[parent] {
                        self.link(parent, child, EqualityReason::UnaryBoolean, work)?;
                        self.unary_linked[parent] = true;
                    }
                    current = &parts[0];
                }
                _ => break,
            }
        }
        Ok(())
    }
    fn equal(
        &mut self,
        a: &Concept,
        b: &Concept,
        axiom: AxiomId,
        work: &mut Work,
    ) -> Result<(), ()> {
        if !work.selected(a)? || !work.selected(b)? {
            return Ok(());
        }
        self.collect(a, work)?;
        self.collect(b, work)?;
        self.link(
            self.ids[a],
            self.ids[b],
            EqualityReason::Source(axiom),
            work,
        )
    }
    fn link(
        &mut self,
        a: usize,
        b: usize,
        reason: EqualityReason,
        work: &mut Work,
    ) -> Result<(), ()> {
        work.charge(1)?;
        self.equalities = self.equalities.checked_add(1).ok_or(())?;
        if self.equalities > work.limits.facts {
            return Err(());
        }
        self.edges[a].push((b, reason));
        self.edges[b].push((a, reason));
        Ok(())
    }
    fn path(
        &self,
        from: &Concept,
        to: &Concept,
        work: &mut Work,
    ) -> Result<Option<EqualityPath>, ()> {
        let (Some(&start), Some(&goal)) = (self.ids.get(from), self.ids.get(to)) else {
            return Ok(None);
        };
        let mut queue = VecDeque::from([start]);
        let mut parents: Vec<Option<(usize, EqualityReason)>> = vec![None; self.expressions.len()];
        let mut seen = vec![false; self.expressions.len()];
        seen[start] = true;
        while let Some(current) = queue.pop_front() {
            work.charge(1)?;
            if current == goal {
                let mut steps = Vec::new();
                let mut cursor = goal;
                while cursor != start {
                    if steps.len() >= work.limits.certificate_steps {
                        return Err(());
                    }
                    let (parent, reason) = parents[cursor].ok_or(())?;
                    steps.push(EqualityStep {
                        reason,
                        from: self.expressions[parent].clone(),
                        to: self.expressions[cursor].clone(),
                    });
                    cursor = parent;
                }
                steps.reverse();
                return Ok(Some(EqualityPath {
                    from: from.clone(),
                    to: to.clone(),
                    steps,
                }));
            }
            for &(next, reason) in &self.edges[current] {
                work.charge(1)?;
                if !seen[next] {
                    seen[next] = true;
                    parents[next] = Some((current, reason));
                    queue.push_back(next);
                }
            }
        }
        Ok(None)
    }
}

type DegreePair = (Vec<usize>, Vec<usize>, Role, u64);

fn degree_pairs(root: &Concept, work: &mut Work) -> Result<Vec<DegreePair>, ()> {
    let mut stack = vec![(root, Vec::new())];
    let mut minimum = Vec::new();
    let mut maximum = Vec::new();
    let mut nodes = 0usize;
    while let Some((next, path)) = stack.pop() {
        work.charge(1)?;
        nodes = nodes.checked_add(1).ok_or(())?;
        if nodes > work.limits.expression_nodes || path.len() > work.limits.certificate_steps {
            return Err(());
        }
        match next {
            Concept::And(parts) if parts.len() <= work.limits.expression_nodes => {
                for (index, part) in parts.iter().enumerate() {
                    let mut child = path.clone();
                    child.push(index);
                    stack.push((part, child));
                }
            }
            Concept::AtLeast(n, r, c) if *n > 0 && r.name().is_some() && **c == Concept::Top => {
                minimum.push((path, *r, *n))
            }
            Concept::AtMost(n, r, c) if *n > 0 && r.name().is_some() && **c == Concept::Top => {
                maximum.push((path, *r, *n))
            }
            _ => {}
        }
    }
    let mut pairs = Vec::new();
    for (min_path, r, n) in &minimum {
        for (max_path, s, m) in &maximum {
            work.charge(1)?;
            if r == s && n == m {
                pairs.push((min_path.clone(), max_path.clone(), *r, u64::from(*n)));
            }
        }
    }
    Ok(pairs)
}

fn role_equality(
    from: Role,
    to: Role,
    inverses: &[(AxiomId, Role, Role)],
    work: &mut Work,
) -> Result<Option<RoleEquality>, ()> {
    if from == to {
        return Ok(Some(RoleEquality {
            from,
            to,
            inverse_axiom: None,
        }));
    }
    for &(id, a, b) in inverses {
        work.charge(1)?;
        if [
            (a, b.invert()),
            (a.invert(), b),
            (b, a.invert()),
            (b.invert(), a),
        ]
        .contains(&(from, to))
        {
            return Ok(Some(RoleEquality {
                from,
                to,
                inverse_axiom: Some(id),
            }));
        }
    }
    Ok(None)
}

fn add_degrees(
    degrees: &mut Vec<Degree>,
    graph: &mut Graph,
    subject: &Concept,
    restriction: &Concept,
    axiom: AxiomId,
    source: DegreeSource,
    work: &mut Work,
) -> Result<(), ()> {
    if !work.selected(subject)? {
        return Ok(());
    }
    graph.collect(subject, work)?;
    for (minimum_path, maximum_path, role, count) in degree_pairs(restriction, work)? {
        if degrees.len() >= work.limits.facts {
            return Err(());
        }
        degrees.push(Degree {
            axiom,
            source: source.clone(),
            subject: subject.clone(),
            minimum_path,
            maximum_path,
            role,
            filler: Concept::Top,
            count,
        });
    }
    Ok(())
}

pub(super) fn propose(source: Arc<Ontology>, limits: Limits) -> Result<Option<Certificate>, ()> {
    if source.len() > limits.axioms {
        return Err(());
    }
    let mut work = Work { used: 0, limits };
    let mut graph = Graph::default();
    let mut degrees = Vec::new();
    let mut inverses = Vec::new();
    let mut functionality = Vec::new();
    for (id, axiom) in source.axioms() {
        work.charge(1)?;
        match axiom {
            Axiom::EquivalentClasses(parts)
                if (2..=limits.expression_nodes).contains(&parts.len()) =>
            {
                for pair in parts.windows(2) {
                    work.charge(1)?;
                    graph.equal(&pair[0], &pair[1], id, &mut work)?;
                }
                for (subject, expression) in parts.iter().enumerate() {
                    if !work.selected(expression)? {
                        continue;
                    }
                    for (restriction, rhs) in parts.iter().enumerate() {
                        if subject == restriction {
                            continue;
                        }
                        work.charge(1)?;
                        add_degrees(
                            &mut degrees,
                            &mut graph,
                            expression,
                            rhs,
                            id,
                            DegreeSource::Equivalent {
                                subject,
                                restriction,
                            },
                            &mut work,
                        )?;
                    }
                }
            }
            Axiom::SubClassOf(subject, restriction) => {
                graph.collect(subject, &mut work)?;
                graph.collect(restriction, &mut work)?;
                add_degrees(
                    &mut degrees,
                    &mut graph,
                    subject,
                    restriction,
                    id,
                    DegreeSource::SubClass,
                    &mut work,
                )?;
            }
            Axiom::ClassAssertion(restriction, individual) => {
                add_degrees(
                    &mut degrees,
                    &mut graph,
                    &Concept::Nominal(*individual),
                    restriction,
                    id,
                    DegreeSource::Assertion,
                    &mut work,
                )?;
            }
            Axiom::InverseObjectProperties(a, b) if a.name().is_some() && b.name().is_some() => {
                inverses.push((id, *a, *b))
            }
            Axiom::FunctionalObjectProperty(role) if role.name().is_some() => {
                functionality.push((id, *role))
            }
            Axiom::InverseFunctionalObjectProperty(role) if role.name().is_some() => {
                functionality.push((id, role.invert()))
            }
            _ => {}
        }
        let facts = inverses
            .len()
            .checked_add(functionality.len())
            .and_then(|n| n.checked_add(degrees.len()))
            .and_then(|n| n.checked_add(graph.equalities))
            .ok_or(())?;
        if facts > limits.facts {
            return Err(());
        }
    }
    if degrees.len() < 2 {
        return Ok(None);
    }
    let nominals: Vec<_> = graph
        .expressions
        .iter()
        .filter(|e| matches!(e, Concept::Nominal(_)))
        .collect();
    let existentials: Vec<_> = graph
        .expressions
        .iter()
        .filter(|e| matches!(e, Concept::Exists(..)))
        .collect();
    for point_degree in &degrees {
        for nominal in &nominals {
            work.charge(1)?;
            let Some(point_is_singleton) = graph.path(&point_degree.subject, nominal, &mut work)?
            else {
                continue;
            };
            for fibre in &existentials {
                let Concept::Exists(r, point) = fibre else {
                    unreachable!()
                };
                work.charge(1)?;
                let Some(fibre_role) =
                    role_equality(*r, point_degree.role.invert(), &inverses, &mut work)?
                else {
                    continue;
                };
                let Some(fibre_filler_is_singleton) = graph.path(point, nominal, &mut work)? else {
                    continue;
                };
                for group_degree in &degrees {
                    work.charge(1)?;
                    let Some(remainder) = point_degree.count.checked_rem(group_degree.count) else {
                        continue;
                    };
                    if remainder == 0 {
                        continue;
                    }
                    for grouping in &existentials {
                        let Concept::Exists(q, group) = grouping else {
                            unreachable!()
                        };
                        work.charge(1)?;
                        let Some(group_role) =
                            role_equality(group_degree.role.invert(), *q, &inverses, &mut work)?
                        else {
                            continue;
                        };
                        let Some(group_equality) =
                            graph.path(group, &group_degree.subject, &mut work)?
                        else {
                            continue;
                        };
                        let Some(partition) = graph.path(fibre, grouping, &mut work)? else {
                            continue;
                        };
                        for &(axiom, functional_role) in &functionality {
                            work.charge(1)?;
                            let Some(role_equality) =
                                role_equality(*q, functional_role, &inverses, &mut work)?
                            else {
                                continue;
                            };
                            return Ok(Some(Certificate {
                                source: source.clone(),
                                point_degree: point_degree.clone(),
                                point_is_singleton,
                                partition,
                                fibre_filler_is_singleton,
                                fibre_role,
                                group_degree: group_degree.clone(),
                                group_equality,
                                group_role,
                                functionality: Functionality {
                                    axiom,
                                    role_equality,
                                },
                                dividend: point_degree.count,
                                divisor: group_degree.count,
                                remainder,
                            }));
                        }
                    }
                }
            }
        }
    }
    Ok(None)
}
