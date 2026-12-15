//! Bounded proposal extraction. The verifier does not consume this ledger.
use super::{Limits, certificate::*};
use sroiq_syntax::{Axiom, Concept, Ontology};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct Ledger {
    pub bounds: Vec<Bound>,
    pub requirements: Vec<Requirement>,
    pub injections: Vec<Injection>,
    pub unions: Vec<DisjointUnion>,
}

fn charge(steps: &mut usize, limits: Limits) -> Result<(), ()> {
    *steps = steps.checked_add(1).ok_or(())?;
    if *steps > limits.work {
        Err(())
    } else {
        Ok(())
    }
}

fn nominal_bound(
    expression: &Concept,
    cap: usize,
    steps: &mut usize,
    limits: Limits,
) -> Result<Option<u64>, ()> {
    let mut todo = vec![expression];
    let mut names = BTreeSet::new();
    let mut visited = 0usize;
    while let Some(next) = todo.pop() {
        charge(steps, limits)?;
        visited = visited.checked_add(1).ok_or(())?;
        if visited > cap {
            return Err(());
        }
        match next {
            Concept::Nominal(name) => {
                names.insert(*name);
            }
            Concept::Or(parts) if !parts.is_empty() && parts.len() <= cap => todo.extend(parts),
            _ => return Ok(None),
        }
    }
    Ok(u64::try_from(names.len()).ok())
}

pub(super) fn extract(source: &Ontology, limits: Limits) -> Result<Ledger, ()> {
    if source.len() > limits.axioms {
        return Err(());
    }
    let mut ledger = Ledger::default();
    let mut direct_characteristics = BTreeMap::new();
    let mut disjoint = BTreeMap::new();
    let mut steps = 0usize;
    for (id, axiom) in source.axioms() {
        steps = steps.checked_add(1).ok_or(())?;
        if steps > limits.work {
            return Err(());
        }
        match axiom {
            Axiom::InverseFunctionalObjectProperty(role) if role.name().is_some() => {
                direct_characteristics.insert(
                    *role,
                    Injectivity {
                        characteristic: id,
                        inverse: None,
                    },
                );
            }
            Axiom::FunctionalObjectProperty(role) if role.name().is_some() => {
                direct_characteristics.insert(
                    role.invert(),
                    Injectivity {
                        characteristic: id,
                        inverse: None,
                    },
                );
            }
            Axiom::DisjointClasses(parts) if parts.len() <= limits.union_members => {
                let names: Option<Vec<_>> = parts
                    .iter()
                    .map(|p| {
                        if let Concept::Named(c) = p {
                            Some(*c)
                        } else {
                            None
                        }
                    })
                    .collect();
                if let Some(names) = names {
                    for (i, &a) in names.iter().enumerate() {
                        for &b in &names[i + 1..] {
                            charge(&mut steps, limits)?;
                            if a != b {
                                disjoint.insert((a.min(b), a.max(b)), id);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        let implications: Vec<_> = match axiom {
            Axiom::SubClassOf(a, b) => vec![(Direction::Forward, a, b)],
            Axiom::EquivalentClasses(parts) if parts.len() == 2 => vec![
                (Direction::Forward, &parts[0], &parts[1]),
                (Direction::Reverse, &parts[1], &parts[0]),
            ],
            _ => Vec::new(),
        };
        for (direction, lhs, rhs) in implications {
            let Concept::Named(from) = lhs else {
                continue;
            };
            let mut todo = vec![(rhs, Vec::new())];
            let mut nodes = 0usize;
            while let Some((next, path)) = todo.pop() {
                nodes = nodes.checked_add(1).ok_or(())?;
                steps = steps.checked_add(1).ok_or(())?;
                if nodes > limits.expression_nodes
                    || steps > limits.work
                    || path.len() > limits.certificate_steps
                {
                    return Err(());
                }
                let implication = Implication {
                    axiom: id,
                    direction,
                    conjuncts: path.clone(),
                };
                match next {
                    Concept::And(parts) if parts.len() <= limits.expression_nodes => {
                        for (index, part) in parts.iter().enumerate() {
                            let mut child = path.clone();
                            child.push(index);
                            todo.push((part, child));
                        }
                    }
                    Concept::Named(to) => ledger.requirements.push(Requirement {
                        from: *from,
                        to: *to,
                        role: None,
                        implication,
                    }),
                    Concept::Exists(role, filler) | Concept::AtLeast(1.., role, filler)
                        if role.name().is_some() =>
                    {
                        if let Concept::Named(to) = &**filler {
                            ledger.requirements.push(Requirement {
                                from: *from,
                                to: *to,
                                role: Some(*role),
                                implication,
                            });
                        }
                    }
                    _ => {
                        if let Some(upper) =
                            nominal_bound(next, limits.expression_nodes, &mut steps, limits)?
                        {
                            ledger.bounds.push(Bound {
                                class: *from,
                                upper,
                                implication,
                            });
                        }
                    }
                }
                if ledger.requirements.len() + ledger.bounds.len() > limits.facts {
                    return Err(());
                }
            }
        }
        if let Axiom::EquivalentClasses(parts) = axiom {
            if let [Concept::Named(whole), Concept::Or(members)]
            | [Concept::Or(members), Concept::Named(whole)] = parts.as_slice()
            {
                if (2..=limits.union_members).contains(&members.len()) {
                    let names: Option<Vec<_>> = members
                        .iter()
                        .map(|p| {
                            if let Concept::Named(c) = p {
                                Some(*c)
                            } else {
                                None
                            }
                        })
                        .collect();
                    if let Some(members) = names {
                        if members.iter().copied().collect::<BTreeSet<_>>().len() == members.len() {
                            ledger.unions.push(DisjointUnion {
                                axiom: id,
                                whole: *whole,
                                members,
                                disjointness: Vec::new(),
                            });
                        }
                    }
                }
            }
        }
        if direct_characteristics.len() + disjoint.len() + ledger.unions.len() > limits.facts {
            return Err(());
        }
    }
    let mut characteristics = direct_characteristics.clone();
    for (id, axiom) in source.axioms() {
        charge(&mut steps, limits)?;
        if let Axiom::InverseObjectProperties(a, b) = axiom {
            for (role, other) in [
                (*a, b.invert()),
                (a.invert(), *b),
                (*b, a.invert()),
                (b.invert(), *a),
            ] {
                charge(&mut steps, limits)?;
                if let Some(evidence) = direct_characteristics.get(&other) {
                    characteristics.entry(role).or_insert(Injectivity {
                        characteristic: evidence.characteristic,
                        inverse: Some(id),
                    });
                    if characteristics.len() > limits.facts {
                        return Err(());
                    }
                }
            }
        }
    }
    for requirement in &ledger.requirements {
        charge(&mut steps, limits)?;
        let injectivity = match requirement.role {
            None => None,
            Some(role) => {
                let Some(evidence) = characteristics.get(&role) else {
                    continue;
                };
                Some(evidence.clone())
            }
        };
        ledger.injections.push(Injection {
            requirement: requirement.clone(),
            injectivity,
        });
    }
    for mut union in std::mem::take(&mut ledger.unions) {
        let mut supported = true;
        for (i, &a) in union.members.iter().enumerate() {
            for &b in &union.members[i + 1..] {
                charge(&mut steps, limits)?;
                if let Some(id) = disjoint.get(&(a.min(b), a.max(b))) {
                    union.disjointness.push(*id);
                } else {
                    supported = false;
                }
            }
        }
        if supported {
            ledger.unions.push(union);
        }
    }
    let mut sets = BTreeSet::new();
    for requirement in &ledger.requirements {
        sets.extend([requirement.from, requirement.to]);
    }
    for bound in &ledger.bounds {
        sets.insert(bound.class);
    }
    for union in &ledger.unions {
        sets.insert(union.whole);
        sets.extend(&union.members);
    }
    if sets.len() > limits.sets
        || ledger.injections.len()
            + ledger.requirements.len()
            + ledger.bounds.len()
            + ledger.unions.len()
            > limits.facts
    {
        return Err(());
    }
    Ok(ledger)
}
