//! Re-read source equalities and degree facts, then check the finite partition.
use super::certificate::*;
use crate::population::{Limits, verify::Rejected};
use sroiq_syntax::{Axiom, AxiomId, Concept, Ontology, Role, collections::FxSet};
use std::{collections::BTreeSet, sync::Arc};

struct Replay<'a> {
    source: &'a Ontology,
    limits: Limits,
    work: usize,
    support: BTreeSet<AxiomId>,
    expressions: FxSet<Concept>,
}

impl<'a> Replay<'a> {
    fn charge(&mut self, n: usize) -> Result<(), Rejected> {
        self.work = self.work.checked_add(n).ok_or(Rejected::Budget)?;
        if self.work > self.limits.work {
            Err(Rejected::Budget)
        } else {
            Ok(())
        }
    }

    fn axiom(&mut self, id: AxiomId) -> Result<&'a Axiom, Rejected> {
        self.charge(1)?;
        self.support.insert(id);
        if self.support.len() > self.limits.certificate_steps
            || self.support.len() > self.limits.facts
        {
            return Err(Rejected::Budget);
        }
        self.source
            .axiom(id)
            .ok_or(Rejected::UnsupportedOrMalformed)
    }

    fn role(&self, role: Role) -> Result<(), Rejected> {
        if role
            .name()
            .is_some_and(|name| self.source.interner().resolve_role(name).is_some())
        {
            Ok(())
        } else {
            Err(Rejected::UnsupportedOrMalformed)
        }
    }

    fn expression(&mut self, expression: &Concept) -> Result<(), Rejected> {
        let mut stack = vec![expression];
        let mut nodes = 0usize;
        while let Some(next) = stack.pop() {
            self.charge(1)?;
            nodes = nodes.checked_add(1).ok_or(Rejected::Budget)?;
            if nodes > self.limits.expression_nodes {
                return Err(Rejected::Budget);
            }
            match next {
                Concept::Named(name) if self.source.interner().resolve_concept(*name).is_some() => {
                }
                Concept::Nominal(name)
                    if self.source.interner().resolve_individual(*name).is_some() => {}
                Concept::Top | Concept::Bottom => {}
                Concept::Not(c) => stack.push(c),
                Concept::And(cs) | Concept::Or(cs) if cs.len() <= self.limits.expression_nodes => {
                    stack.extend(cs)
                }
                Concept::Exists(r, c)
                | Concept::Forall(r, c)
                | Concept::AtLeast(_, r, c)
                | Concept::AtMost(_, r, c) => {
                    self.role(*r)?;
                    stack.push(c);
                }
                _ => return Err(Rejected::UnsupportedOrMalformed),
            }
        }
        self.charge(nodes)?;
        self.expressions.insert(expression.clone());
        if self.expressions.len() > self.limits.sets {
            return Err(Rejected::Budget);
        }
        Ok(())
    }

    fn equality(&mut self, path: &EqualityPath) -> Result<(), Rejected> {
        if path.steps.len() > self.limits.certificate_steps {
            return Err(Rejected::Budget);
        }
        self.expression(&path.from)?;
        self.expression(&path.to)?;
        let mut current = &path.from;
        for step in &path.steps {
            self.expression(&step.from)?;
            self.expression(&step.to)?;
            if current != &step.from {
                return Err(Rejected::UnsupportedOrMalformed);
            }
            match step.reason {
                EqualityReason::Source(id) => {
                    let Axiom::EquivalentClasses(parts) = self.axiom(id)? else {
                        return Err(Rejected::UnsupportedOrMalformed);
                    };
                    if parts.len() < 2 || parts.len() > self.limits.expression_nodes {
                        return Err(Rejected::Budget);
                    }
                    for part in parts {
                        self.expression(part)?;
                    }
                    if !parts.contains(&step.from) || !parts.contains(&step.to) {
                        return Err(Rejected::UnsupportedOrMalformed);
                    }
                }
                EqualityReason::UnaryBoolean => {
                    let unwraps = |outer: &Concept, inner: &Concept| {
                        matches!(outer, Concept::And(parts) | Concept::Or(parts)
                            if parts.len() == 1 && parts[0] == *inner)
                    };
                    if !unwraps(&step.from, &step.to) && !unwraps(&step.to, &step.from) {
                        return Err(Rejected::UnsupportedOrMalformed);
                    }
                }
            }
            current = &step.to;
        }
        if current == &path.to {
            Ok(())
        } else {
            Err(Rejected::UnsupportedOrMalformed)
        }
    }

    fn role_equality(&mut self, equality: &RoleEquality) -> Result<(), Rejected> {
        self.role(equality.from)?;
        self.role(equality.to)?;
        if let Some(id) = equality.inverse_axiom {
            let Axiom::InverseObjectProperties(a, b) = self.axiom(id)? else {
                return Err(Rejected::UnsupportedOrMalformed);
            };
            let valid = (equality.from == *a && equality.to == b.invert())
                || (equality.from == a.invert() && equality.to == *b)
                || (equality.from == *b && equality.to == a.invert())
                || (equality.from == b.invert() && equality.to == *a);
            if !valid {
                return Err(Rejected::UnsupportedOrMalformed);
            }
        } else if equality.from != equality.to {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        Ok(())
    }

    fn conjunct(&mut self, root: &'a Concept, path: &[usize]) -> Result<&'a Concept, Rejected> {
        if path.len() > self.limits.certificate_steps {
            return Err(Rejected::Budget);
        }
        let mut current = root;
        for &index in path {
            self.charge(1)?;
            let Concept::And(parts) = current else {
                return Err(Rejected::UnsupportedOrMalformed);
            };
            current = parts.get(index).ok_or(Rejected::UnsupportedOrMalformed)?;
        }
        Ok(current)
    }

    fn degree(&mut self, degree: &Degree) -> Result<(), Rejected> {
        self.expression(&degree.subject)?;
        self.expression(&degree.filler)?;
        self.role(degree.role)?;
        let (subject, restriction) = match (self.axiom(degree.axiom)?, &degree.source) {
            (Axiom::SubClassOf(subject, restriction), DegreeSource::SubClass) => {
                self.expression(subject)?;
                (subject.clone(), restriction)
            }
            (
                Axiom::EquivalentClasses(parts),
                DegreeSource::Equivalent {
                    subject,
                    restriction,
                },
            ) if subject != restriction => {
                if !(2..=self.limits.expression_nodes).contains(&parts.len()) {
                    return Err(Rejected::Budget);
                }
                let lhs = parts
                    .get(*subject)
                    .ok_or(Rejected::UnsupportedOrMalformed)?;
                self.expression(lhs)?;
                (
                    lhs.clone(),
                    parts
                        .get(*restriction)
                        .ok_or(Rejected::UnsupportedOrMalformed)?,
                )
            }
            (Axiom::ClassAssertion(restriction, individual), DegreeSource::Assertion) => {
                (Concept::Nominal(*individual), restriction)
            }
            _ => return Err(Rejected::UnsupportedOrMalformed),
        };
        self.expression(&subject)?;
        self.expression(restriction)?;
        if degree.subject != subject {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        let minimum = self.conjunct(restriction, &degree.minimum_path)?;
        let maximum = self.conjunct(restriction, &degree.maximum_path)?;
        let valid = matches!((minimum, maximum), (Concept::AtLeast(n,r,f), Concept::AtMost(m,s,g))
            if n == m && u64::from(*n) == degree.count && *r == degree.role && r == s
                && **f == degree.filler && f == g);
        if valid {
            Ok(())
        } else {
            Err(Rejected::UnsupportedOrMalformed)
        }
    }
}

pub fn verify(
    source: &Arc<Ontology>,
    certificate: Certificate,
    limits: Limits,
) -> Result<Verified, Rejected> {
    if !Arc::ptr_eq(source, &certificate.source) {
        return Err(Rejected::WrongSource);
    }
    if source.len() > limits.axioms {
        return Err(Rejected::Budget);
    }
    let mut replay = Replay {
        source,
        limits,
        work: 0,
        support: BTreeSet::new(),
        expressions: FxSet::default(),
    };
    let paths = [
        &certificate.point_is_singleton,
        &certificate.partition,
        &certificate.fibre_filler_is_singleton,
        &certificate.group_equality,
    ];
    let steps = paths
        .iter()
        .try_fold(0usize, |n, p| n.checked_add(p.steps.len()))
        .ok_or(Rejected::Budget)?;
    if steps > limits.certificate_steps {
        return Err(Rejected::Budget);
    }
    for path in paths {
        replay.equality(path)?;
    }
    replay.degree(&certificate.point_degree)?;
    replay.degree(&certificate.group_degree)?;
    for equality in [
        &certificate.fibre_role,
        &certificate.group_role,
        &certificate.functionality.role_equality,
    ] {
        replay.role_equality(equality)?;
    }
    let Concept::Nominal(_) = &certificate.point_is_singleton.to else {
        return Err(Rejected::UnsupportedOrMalformed);
    };
    if certificate.point_is_singleton.from != certificate.point_degree.subject
        || certificate.fibre_filler_is_singleton.to != certificate.point_is_singleton.to
        || certificate.point_degree.filler != Concept::Top
        || certificate.group_degree.filler != Concept::Top
    {
        return Err(Rejected::UnsupportedOrMalformed);
    }
    let (Concept::Exists(r, point), Concept::Exists(q, group)) =
        (&certificate.partition.from, &certificate.partition.to)
    else {
        return Err(Rejected::UnsupportedOrMalformed);
    };
    if certificate.fibre_filler_is_singleton.from != **point
        || certificate.fibre_role.from != *r
        || certificate.fibre_role.to != certificate.point_degree.role.invert()
        || certificate.group_equality.from != **group
        || certificate.group_equality.to != certificate.group_degree.subject
        || certificate.group_role.from != certificate.group_degree.role.invert()
        || certificate.group_role.to != *q
        || certificate.functionality.role_equality.from != *q
    {
        return Err(Rejected::UnsupportedOrMalformed);
    }
    let functional_role = match replay.axiom(certificate.functionality.axiom)? {
        Axiom::FunctionalObjectProperty(role) => *role,
        Axiom::InverseFunctionalObjectProperty(role) => role.invert(),
        _ => return Err(Rejected::UnsupportedOrMalformed),
    };
    if functional_role != certificate.functionality.role_equality.to {
        return Err(Rejected::UnsupportedOrMalformed);
    }
    let (m, n) = (
        certificate.point_degree.count,
        certificate.group_degree.count,
    );
    if m == 0 || n == 0 || certificate.dividend != m || certificate.divisor != n {
        return Err(Rejected::UnsupportedOrMalformed);
    }
    let remainder = m.checked_rem(n).ok_or(Rejected::UnsupportedOrMalformed)?;
    if remainder == 0 || remainder != certificate.remainder {
        return Err(Rejected::UnsupportedOrMalformed);
    }
    // L is exactly the r-predecessor fibre of one object, so |L|=M is finite.
    // L=exists(q,G) supplies totality AND puts every q-predecessor of G in L.
    // Functionality partitions L into disjoint predecessor blocks of size N>0.
    // Hence G is finite and M=N*|G|. A nonzero exact remainder is impossible.
    Ok(Verified {
        certificate,
        support: replay.support.into_iter().collect(),
    })
}
