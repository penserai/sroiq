//! Independent original-AST replay, without extractor or normalized facts.
use super::{Certificate, Limits};
use crate::population::certificate::{Direction, Implication};
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, Ontology};
use std::{collections::BTreeSet, sync::Arc};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rejected {
    WrongSource,
    UnsupportedOrMalformed,
    Budget,
}

/// Only the independent verifier can construct an accepted bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Verified {
    certificate: Certificate,
    support: Vec<AxiomId>,
}
impl Verified {
    pub fn certificate(&self) -> &Certificate {
        &self.certificate
    }
    pub fn support(&self) -> &[AxiomId] {
        &self.support
    }
}

struct Replay<'a> {
    source: &'a Ontology,
    limits: Limits,
    work: usize,
    support: BTreeSet<AxiomId>,
}
impl<'a> Replay<'a> {
    fn charge(&mut self, n: usize) -> Result<(), Rejected> {
        self.work = self.work.checked_add(n).ok_or(Rejected::Budget)?;
        if self.work > self.limits.work {
            return Err(Rejected::Budget);
        }
        Ok(())
    }
    fn implication(&mut self, p: &Implication, root: ConceptName) -> Result<&'a Concept, Rejected> {
        if p.conjuncts.len() > self.limits.certificate_steps {
            return Err(Rejected::Budget);
        }
        self.charge(1)?;
        self.support.insert(p.axiom);
        if self.support.len() > self.limits.certificate_steps
            || self.support.len() > self.limits.facts
        {
            return Err(Rejected::Budget);
        }
        let (lhs, mut rhs) = match (self.source.axiom(p.axiom), p.direction) {
            (Some(Axiom::SubClassOf(a, b)), Direction::Forward) => (a, b),
            (Some(Axiom::EquivalentClasses(parts)), d) if parts.len() == 2 => match d {
                Direction::Forward => (&parts[0], &parts[1]),
                Direction::Reverse => (&parts[1], &parts[0]),
            },
            _ => return Err(Rejected::UnsupportedOrMalformed),
        };
        if !matches!(lhs, Concept::Named(c) if *c == root) {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        for &index in &p.conjuncts {
            self.charge(1)?;
            let Concept::And(parts) = rhs else {
                return Err(Rejected::UnsupportedOrMalformed);
            };
            rhs = parts.get(index).ok_or(Rejected::UnsupportedOrMalformed)?;
        }
        Ok(rhs)
    }
}

pub fn verify(
    source: &Arc<Ontology>,
    c: Certificate,
    limits: Limits,
) -> Result<Verified, Rejected> {
    if !Arc::ptr_eq(source, &c.source) {
        return Err(Rejected::WrongSource);
    }
    if source.len() > limits.axioms || limits.sets == 0 || c.uppers.len() > limits.union_members {
        return Err(Rejected::Budget);
    }
    let malformed = Rejected::UnsupportedOrMalformed;
    if source.interner().resolve_concept(c.class).is_none()
        || source.interner().resolve_concept(c.filler).is_none()
        || c.role
            .name()
            .is_none_or(|n| source.interner().resolve_role(n).is_none())
    {
        return Err(malformed);
    }
    let mut replay = Replay {
        source,
        limits,
        work: 0,
        support: BTreeSet::new(),
    };
    let minimum = match replay.implication(&c.minimum, c.class)? {
        Concept::AtLeast(k, role, filler)
            if *role == c.role && matches!(&**filler, Concept::Top) =>
        {
            *k
        }
        _ => return Err(malformed),
    };
    let Concept::Forall(role, filler) = replay.implication(&c.cover, c.class)? else {
        return Err(malformed);
    };
    if *role != c.role {
        return Err(malformed);
    }
    let parts = match &**filler {
        Concept::Or(parts) => parts.as_slice(),
        named @ Concept::Named(_) => std::slice::from_ref(named),
        _ => return Err(malformed),
    };
    if parts.is_empty()
        || parts.len() > limits.union_members
        || parts.len() > limits.expression_nodes
        || parts.len().saturating_add(1) > limits.sets
    {
        return Err(Rejected::Budget);
    }
    replay.charge(parts.len())?;
    let mut uncovered = BTreeSet::new();
    for part in parts {
        let Concept::Named(name) = part else {
            return Err(malformed);
        };
        if source.interner().resolve_concept(*name).is_none() || !uncovered.insert(*name) {
            return Err(malformed);
        }
    }
    if !uncovered.remove(&c.filler) || c.uppers.len() != uncovered.len() {
        return Err(malformed);
    }
    let mut total = 0u64;
    for upper in &c.uppers {
        let Concept::AtMost(k, role, filler) = replay.implication(upper, c.class)? else {
            return Err(malformed);
        };
        let Concept::Named(name) = &**filler else {
            return Err(malformed);
        };
        if *role != c.role || !uncovered.remove(name) {
            return Err(malformed);
        }
        total = total.checked_add(u64::from(*k)).ok_or(malformed)?;
    }
    let lower = u64::from(minimum).saturating_sub(total);
    if !uncovered.is_empty() || lower == 0 || u64::from(c.lower) != lower {
        return Err(malformed);
    }
    Ok(Verified {
        certificate: c,
        support: replay.support.into_iter().collect(),
    })
}
