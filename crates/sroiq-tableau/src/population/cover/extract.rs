//! Bounded proposals. Nothing in this module can mint a verified lemma.
use super::{Certificate, Limits};
use crate::population::certificate::{Direction, Implication};
use sroiq_syntax::{Axiom, Concept, ConceptName, Ontology, Role};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

#[derive(Default)]
struct Rows {
    minimum: Option<(u32, Implication)>,
    covers: Vec<(Vec<ConceptName>, Implication)>,
    uppers: BTreeMap<ConceptName, (u32, Implication)>,
}
fn charge(work: &mut usize, limits: Limits, n: usize) -> Result<(), ()> {
    *work = work.checked_add(n).ok_or(())?;
    if *work > limits.work {
        return Err(());
    }
    Ok(())
}
pub(super) fn propose(source: Arc<Ontology>, limits: Limits) -> Result<Vec<Certificate>, ()> {
    if source.len() > limits.axioms {
        return Err(());
    }
    let mut rows: BTreeMap<(ConceptName, Role), Rows> = BTreeMap::new();
    let mut work = 0;
    let mut facts = 0usize;
    for (axiom, value) in source.axioms() {
        charge(&mut work, limits, 1)?;
        let directions = match value {
            Axiom::SubClassOf(a, b) => vec![(Direction::Forward, a, b)],
            Axiom::EquivalentClasses(parts) if parts.len() == 2 => vec![
                (Direction::Forward, &parts[0], &parts[1]),
                (Direction::Reverse, &parts[1], &parts[0]),
            ],
            _ => continue,
        };
        for (direction, lhs, rhs) in directions {
            let Concept::Named(root) = lhs else {
                continue;
            };
            let mut todo = vec![(rhs, Vec::new())];
            let mut nodes = 0usize;
            while let Some((value, path)) = todo.pop() {
                charge(&mut work, limits, 1)?;
                nodes += 1;
                if nodes > limits.expression_nodes || path.len() > limits.certificate_steps {
                    return Err(());
                }
                if let Concept::And(parts) = value {
                    if parts.len() > limits.expression_nodes {
                        return Err(());
                    }
                    for (i, part) in parts.iter().enumerate() {
                        let mut next = path.clone();
                        next.push(i);
                        todo.push((part, next));
                    }
                    continue;
                }
                let premise = Implication {
                    axiom,
                    direction,
                    conjuncts: path,
                };
                match value {
                    Concept::AtLeast(k, role, filler)
                        if matches!(&**filler, Concept::Top) && role.name().is_some() =>
                    {
                        let entry = rows.entry((*root, *role)).or_default();
                        if entry.minimum.as_ref().is_none_or(|(old, _)| k > old) {
                            entry.minimum = Some((*k, premise));
                        }
                    }
                    Concept::AtMost(k, role, filler) if role.name().is_some() => {
                        let Concept::Named(name) = &**filler else {
                            continue;
                        };
                        let entry = rows.entry((*root, *role)).or_default();
                        if entry.uppers.get(name).is_none_or(|(old, _)| k < old) {
                            entry.uppers.insert(*name, (*k, premise));
                        }
                    }
                    Concept::Forall(role, filler) if role.name().is_some() => {
                        let parts = match &**filler {
                            Concept::Or(parts) => parts.as_slice(),
                            named @ Concept::Named(_) => std::slice::from_ref(named),
                            _ => continue,
                        };
                        if parts.is_empty() || parts.len() > limits.union_members {
                            continue;
                        }
                        charge(&mut work, limits, parts.len())?;
                        let names: Option<BTreeSet<_>> = parts
                            .iter()
                            .map(|p| match p {
                                Concept::Named(c) => Some(*c),
                                _ => None,
                            })
                            .collect();
                        let Some(names) = names else {
                            continue;
                        };
                        if names.len() != parts.len() {
                            continue;
                        }
                        rows.entry((*root, *role))
                            .or_default()
                            .covers
                            .push((names.into_iter().collect(), premise));
                    }
                    _ => continue,
                }
                facts += 1;
                if facts > limits.facts || rows.len() > limits.sets {
                    return Err(());
                }
            }
        }
    }
    let mut candidates = Vec::new();
    for ((class, role), row) in rows {
        let Some((minimum, min_premise)) = row.minimum else {
            continue;
        };
        for (parts, cover) in row.covers {
            for &filler in &parts {
                let mut upper_sum = 0u64;
                let mut uppers = Vec::new();
                let mut complete = true;
                for &other in &parts {
                    charge(&mut work, limits, 1)?;
                    if other == filler {
                        continue;
                    }
                    let Some((bound, premise)) = row.uppers.get(&other) else {
                        complete = false;
                        break;
                    };
                    upper_sum = upper_sum.checked_add(u64::from(*bound)).ok_or(())?;
                    uppers.push(premise.clone());
                }
                let lower = u64::from(minimum).saturating_sub(upper_sum);
                if complete && lower > 0 {
                    candidates.push(Certificate {
                        source: source.clone(),
                        class,
                        role,
                        filler,
                        minimum: min_premise.clone(),
                        cover: cover.clone(),
                        uppers,
                        lower: lower as u32,
                    });
                    if candidates.len() > limits.facts {
                        return Err(());
                    }
                }
            }
        }
    }
    Ok(candidates)
}
