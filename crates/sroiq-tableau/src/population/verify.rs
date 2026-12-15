//! Independent source replay. No extractor, inferred facts or solver ledger.
use super::{Limits, certificate::*};
use sroiq_syntax::{Axiom, AxiomId, Concept, ConceptName, Ontology};
use std::{collections::BTreeSet, sync::Arc};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rejected {
    WrongSource,
    UnsupportedOrMalformed,
    Budget,
}

struct Replay<'a> {
    source: &'a Ontology,
    limits: Limits,
    work: usize,
    support: BTreeSet<AxiomId>,
    sets: BTreeSet<ConceptName>,
}

impl<'a> Replay<'a> {
    fn charge(&mut self, amount: usize) -> Result<(), Rejected> {
        self.work = self.work.checked_add(amount).ok_or(Rejected::Budget)?;
        if self.work > self.limits.work {
            return Err(Rejected::Budget);
        }
        Ok(())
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

    fn name(&mut self, name: ConceptName) -> Result<(), Rejected> {
        self.sets.insert(name);
        if self.sets.len() > self.limits.sets {
            return Err(Rejected::Budget);
        }
        self.source
            .interner()
            .resolve_concept(name)
            .map(|_| ())
            .ok_or(Rejected::UnsupportedOrMalformed)
    }

    fn implication(
        &mut self,
        premise: &Implication,
    ) -> Result<(ConceptName, &'a Concept), Rejected> {
        if premise.conjuncts.len() > self.limits.certificate_steps {
            return Err(Rejected::Budget);
        }
        let (lhs, mut rhs) = match (self.axiom(premise.axiom)?, premise.direction) {
            (Axiom::SubClassOf(a, b), Direction::Forward) => (a, b),
            (Axiom::EquivalentClasses(parts), direction) if parts.len() == 2 => match direction {
                Direction::Forward => (&parts[0], &parts[1]),
                Direction::Reverse => (&parts[1], &parts[0]),
            },
            _ => return Err(Rejected::UnsupportedOrMalformed),
        };
        let Concept::Named(class) = lhs else {
            return Err(Rejected::UnsupportedOrMalformed);
        };
        self.name(*class)?;
        for &index in &premise.conjuncts {
            self.charge(1)?;
            let Concept::And(parts) = rhs else {
                return Err(Rejected::UnsupportedOrMalformed);
            };
            rhs = parts.get(index).ok_or(Rejected::UnsupportedOrMalformed)?;
        }
        Ok((*class, rhs))
    }

    fn requirement(&mut self, requirement: &Requirement) -> Result<(), Rejected> {
        self.name(requirement.to)?;
        let (from, rhs) = self.implication(&requirement.implication)?;
        if from != requirement.from {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        let valid = match (requirement.role, rhs) {
            (None, Concept::Named(to)) => *to == requirement.to,
            (
                Some(role),
                Concept::Exists(actual, filler) | Concept::AtLeast(1.., actual, filler),
            ) => {
                role == *actual
                    && matches!(&**filler, Concept::Named(to) if *to == requirement.to)
                    && role
                        .name()
                        .is_some_and(|n| self.source.interner().resolve_role(n).is_some())
            }
            _ => false,
        };
        if valid {
            Ok(())
        } else {
            Err(Rejected::UnsupportedOrMalformed)
        }
    }

    fn injection(&mut self, edge: &Injection) -> Result<(), Rejected> {
        self.requirement(&edge.requirement)?;
        match (edge.requirement.role, &edge.injectivity) {
            (None, None) => Ok(()),
            (Some(mut role), Some(evidence)) => {
                if let Some(id) = evidence.inverse {
                    let Axiom::InverseObjectProperties(a, b) = self.axiom(id)? else {
                        return Err(Rejected::UnsupportedOrMalformed);
                    };
                    role = if role == *a {
                        b.invert()
                    } else if role == a.invert() {
                        *b
                    } else if role == *b {
                        a.invert()
                    } else if role == b.invert() {
                        *a
                    } else {
                        return Err(Rejected::UnsupportedOrMalformed);
                    };
                }
                let valid = match self.axiom(evidence.characteristic)? {
                    Axiom::InverseFunctionalObjectProperty(actual) => role == *actual,
                    Axiom::FunctionalObjectProperty(actual) => role.invert() == *actual,
                    _ => false,
                };
                if valid {
                    Ok(())
                } else {
                    Err(Rejected::UnsupportedOrMalformed)
                }
            }
            _ => Err(Rejected::UnsupportedOrMalformed),
        }
    }

    fn path(&mut self, start: ConceptName, edges: &[Injection]) -> Result<ConceptName, Rejected> {
        if edges.len() > self.limits.certificate_steps {
            return Err(Rejected::Budget);
        }
        let mut current = start;
        let mut seen = BTreeSet::from([start]);
        for edge in edges {
            self.injection(edge)?;
            if edge.requirement.from != current || !seen.insert(edge.requirement.to) {
                return Err(Rejected::UnsupportedOrMalformed);
            }
            current = edge.requirement.to;
        }
        Ok(current)
    }

    fn finite_bound(&mut self, bound: &Bound) -> Result<(), Rejected> {
        let (class, rhs) = self.implication(&bound.implication)?;
        if class != bound.class {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        let mut stack = vec![rhs];
        let mut names = BTreeSet::new();
        let mut nodes = 0usize;
        while let Some(next) = stack.pop() {
            self.charge(1)?;
            nodes = nodes.checked_add(1).ok_or(Rejected::Budget)?;
            if nodes > self.limits.expression_nodes {
                return Err(Rejected::Budget);
            }
            match next {
                Concept::Nominal(name)
                    if self.source.interner().resolve_individual(*name).is_some() =>
                {
                    names.insert(*name);
                }
                Concept::Or(parts)
                    if !parts.is_empty() && parts.len() <= self.limits.expression_nodes =>
                {
                    stack.extend(parts)
                }
                _ => return Err(Rejected::UnsupportedOrMalformed),
            }
        }
        if u64::try_from(names.len()).ok() != Some(bound.upper) {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        Ok(())
    }

    fn union(&mut self, union: &DisjointUnion) -> Result<(), Rejected> {
        self.name(union.whole)?;
        if !(2..=self.limits.union_members).contains(&union.members.len())
            || union.members.iter().copied().collect::<BTreeSet<_>>().len() != union.members.len()
        {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        let Axiom::EquivalentClasses(parts) = self.axiom(union.axiom)? else {
            return Err(Rejected::UnsupportedOrMalformed);
        };
        let ([Concept::Named(whole), Concept::Or(members)]
        | [Concept::Or(members), Concept::Named(whole)]) = parts.as_slice()
        else {
            return Err(Rejected::UnsupportedOrMalformed);
        };
        if *whole != union.whole
            || members.len() != union.members.len()
            || !members
                .iter()
                .zip(&union.members)
                .all(|(actual, name)| matches!(actual, Concept::Named(c) if c == name))
        {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        let pair_count = union
            .members
            .len()
            .checked_mul(union.members.len() - 1)
            .ok_or(Rejected::Budget)?
            / 2;
        if union.disjointness.len() != pair_count {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        let mut pair = 0;
        for (index, &a) in union.members.iter().enumerate() {
            self.name(a)?;
            for &b in &union.members[index + 1..] {
                let Axiom::DisjointClasses(parts) = self.axiom(union.disjointness[pair])? else {
                    return Err(Rejected::UnsupportedOrMalformed);
                };
                if parts.len() > self.limits.expression_nodes {
                    return Err(Rejected::Budget);
                }
                self.charge(parts.len())?;
                if !parts.contains(&Concept::Named(a)) || !parts.contains(&Concept::Named(b)) {
                    return Err(Rejected::UnsupportedOrMalformed);
                }
                pair += 1;
            }
        }
        Ok(())
    }
}

pub fn verify(
    source: &Arc<Ontology>,
    certificate: Certificate,
    limits: Limits,
) -> Result<VerifiedEmpty, Rejected> {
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
        sets: BTreeSet::new(),
    };
    let seed = &certificate.cancellation;
    let steps = seed
        .finite_path
        .len()
        .checked_add(seed.cancellation_path.len())
        .and_then(|n| n.checked_add(certificate.propagation.len()))
        .ok_or(Rejected::Budget)?;
    if steps > limits.certificate_steps {
        return Err(Rejected::Budget);
    }
    replay.union(&seed.union)?;
    replay.finite_bound(&seed.finite_bound)?;
    if replay.path(seed.union.whole, &seed.finite_path)? != seed.finite_bound.class {
        return Err(Rejected::UnsupportedOrMalformed);
    }
    let survivor = replay.path(seed.union.whole, &seed.cancellation_path)?;
    if !seed.union.members.contains(&survivor)
        || !seed.union.members.contains(&seed.empty_member)
        || survivor == seed.empty_member
    {
        return Err(Rejected::UnsupportedOrMalformed);
    }
    // Every member is a subset of finite U. Thus |U| <= |B| and
    // |U| = |B| + sum(other members) force all other members empty.
    let mut current = seed.empty_member;
    let mut seen = BTreeSet::from([current]);
    for requirement in &certificate.propagation {
        replay.requirement(requirement)?;
        if requirement.to != current || !seen.insert(requirement.from) {
            return Err(Rejected::UnsupportedOrMalformed);
        }
        current = requirement.from;
    }
    if current != certificate.claim {
        return Err(Rejected::UnsupportedOrMalformed);
    }
    Ok(VerifiedEmpty {
        certificate,
        support: replay.support.into_iter().collect(),
    })
}
