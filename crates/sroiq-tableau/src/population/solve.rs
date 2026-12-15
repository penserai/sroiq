//! Propose finite cancellation, then propagate empty classes backwards.
use super::{Limits, certificate::*, extract::Ledger};
use sroiq_syntax::{ConceptName, Ontology};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::Arc,
};

fn charge(work: &mut usize, amount: usize, limits: Limits) -> Result<(), ()> {
    *work = work.checked_add(amount).ok_or(())?;
    if *work > limits.work { Err(()) } else { Ok(()) }
}

fn path_to(
    start: ConceptName,
    goals: &BTreeSet<ConceptName>,
    edges: &[Injection],
    outgoing: &BTreeMap<ConceptName, Vec<usize>>,
    work: &mut usize,
    limits: Limits,
) -> Result<Option<(ConceptName, Vec<Injection>)>, ()> {
    let mut queue = VecDeque::from([start]);
    let mut previous: BTreeMap<ConceptName, Option<(ConceptName, usize)>> =
        BTreeMap::from([(start, None)]);
    while let Some(current) = queue.pop_front() {
        charge(work, 1, limits)?;
        if goals.contains(&current) {
            let mut path = Vec::new();
            let mut vertex = current;
            while let Some(Some((parent, edge))) = previous.get(&vertex) {
                if path.len() >= limits.certificate_steps {
                    return Err(());
                }
                path.push(edges[*edge].clone());
                vertex = *parent;
            }
            path.reverse();
            return Ok(Some((current, path)));
        }
        if let Some(indices) = outgoing.get(&current) {
            for &index in indices {
                charge(work, 1, limits)?;
                let target = edges[index].requirement.to;
                if let std::collections::btree_map::Entry::Vacant(entry) = previous.entry(target) {
                    entry.insert(Some((current, index)));
                    queue.push_back(target);
                }
            }
        }
    }
    Ok(None)
}

pub(super) fn propose(
    source: Arc<Ontology>,
    ledger: &Ledger,
    limits: Limits,
) -> Result<Vec<Certificate>, ()> {
    let mut work = 0;
    let mut outgoing: BTreeMap<_, Vec<usize>> = BTreeMap::new();
    let mut incoming: BTreeMap<_, Vec<usize>> = BTreeMap::new();
    for (index, edge) in ledger.injections.iter().enumerate() {
        outgoing
            .entry(edge.requirement.from)
            .or_default()
            .push(index);
    }
    for (index, requirement) in ledger.requirements.iter().enumerate() {
        incoming.entry(requirement.to).or_default().push(index);
    }
    let bounds: BTreeMap<_, _> = ledger.bounds.iter().map(|b| (b.class, b)).collect();
    let bounded = bounds.keys().copied().collect();
    let mut candidates = BTreeMap::new();
    let mut queue = VecDeque::new();
    for union in &ledger.unions {
        let Some((bounded_class, finite_path)) = path_to(
            union.whole,
            &bounded,
            &ledger.injections,
            &outgoing,
            &mut work,
            limits,
        )?
        else {
            continue;
        };
        let members = union.members.iter().copied().collect();
        let Some((survivor, cancellation_path)) = path_to(
            union.whole,
            &members,
            &ledger.injections,
            &outgoing,
            &mut work,
            limits,
        )?
        else {
            continue;
        };
        for &empty_member in &union.members {
            charge(&mut work, 1, limits)?;
            if empty_member == survivor || candidates.contains_key(&empty_member) {
                continue;
            }
            let certificate = Certificate {
                source: source.clone(),
                cancellation: Cancellation {
                    union: union.clone(),
                    finite_bound: (*bounds[&bounded_class]).clone(),
                    finite_path: finite_path.clone(),
                    cancellation_path: cancellation_path.clone(),
                    empty_member,
                },
                propagation: Vec::new(),
                claim: empty_member,
            };
            candidates.insert(empty_member, certificate);
            queue.push_back(empty_member);
        }
    }
    while let Some(empty) = queue.pop_front() {
        if let Some(indices) = incoming.get(&empty) {
            for &index in indices {
                charge(&mut work, 1, limits)?;
                let requirement = &ledger.requirements[index];
                if candidates.contains_key(&requirement.from) {
                    continue;
                }
                let mut certificate = candidates[&empty].clone();
                if certificate.propagation.len() >= limits.certificate_steps {
                    return Err(());
                }
                certificate.propagation.push(requirement.clone());
                certificate.claim = requirement.from;
                candidates.insert(requirement.from, certificate);
                queue.push_back(requirement.from);
                if candidates.len() > limits.sets {
                    return Err(());
                }
            }
        }
    }
    Ok(candidates.into_values().collect())
}
