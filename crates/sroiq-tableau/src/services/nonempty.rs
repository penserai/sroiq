//! A result-only theorem. No interpretation or model witness is fabricated.
use super::*;
use crate::implication::ImplicationCertificate;
use rustc_hash::FxHasher;
use sroiq_syntax::datatype::{DataRange, Datatype, Literal};
use sroiq_syntax::{Atom, AxiomId, Role, RoleName, SubRoleExpression};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::hash::{Hash, Hasher};

const MAX_ASSERTED_NONEMPTY_SOURCES: usize = 4096;
const MAX_ASSERTION_INDEX_AXIOMS: usize = 4096;
const MAX_SYMMETRY_CACHE_PAIRS: usize = 4096;
const MAX_SYMMETRY_AXIOMS: usize = 4096;
const MAX_SYMMETRY_DEPTH: usize = 128;
const MAX_SYMMETRY_WORK: usize = 1_000_000;
const MAX_SYMMETRY_BYTES: usize = 64 * 1024 * 1024;
const MAX_INSTANCE_FRONTIER_CONCEPTS: usize = 512;
const MAX_INSTANCE_FRONTIER_INDIVIDUALS: usize = 512;
const MAX_INSTANCE_FRONTIER_CANDIDATES: usize = 128;
const MAX_INSTANCE_FRONTIER_BYTES: usize = 64 * 1024;
const MAX_CARDINALITY_WITNESS_AXIOMS: usize = 4096;
const MAX_CARDINALITY_ENUMERATION_SIZE: usize = 512;
const MAX_ANCHORED_EXTENSION_TARGETS: usize = 64;
const MAX_FREE_ROLE_EXTENSION_EDGES: usize = 64;
const MAX_RELOCATED_NOMINALS: usize = 64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ExactNamedCardinalityDefinition {
    base: ConceptName,
    bound: u32,
    role: Role,
    filler: ConceptName,
}

/// Per-`CompiledOntology` index that eliminates repeated `O(|O|)` axiom scans
/// from `checked_incompatible_cardinality_classes` and
/// `checked_named_class_can_be_empty` during classification's `O(|C|²)`
/// subsumption walk.
#[derive(Debug)]
pub(crate) struct NonemptyFastIndex {
    exact_cardinalities: sroiq_syntax::FxMap<ConceptName, ExactNamedCardinalityDefinition>,
    named_supers: sroiq_syntax::FxMap<ConceptName, Vec<ConceptName>>,
    empty_closure: dashmap::DashMap<
        ConceptName,
        Option<Arc<BTreeSet<ConceptName>>>,
        rustc_hash::FxBuildHasher,
    >,
    /// Per-concept count (saturated at 2) of binary `EquivalentClasses([c, _])`
    /// axioms, eliminating repeated `O(|O|)` `binary_named_definition_count`
    /// scans across all `checked_*` prechecks.
    binary_named_def_count: Vec<u8>,
    /// Concepts with at least one `SubClassOf(Named(c), Forall(Atomic(_), _))`.
    has_forall_subclass: Vec<bool>,
    /// Whether any binary `EquivalentClasses` defines a 1-individual nominal carrier.
    has_singleton_nominal_carrier: bool,
    /// Whether any binary `EquivalentClasses` defines a finite nominal enumeration.
    has_finite_nominal_def: bool,
    /// Concepts appearing as named members of any `DisjointClasses` axiom.
    has_disjoint_class: Vec<bool>,
    /// Concepts appearing in any `SubClassOf(_, Or([Named(_), Named(_)]))` axiom.
    has_binary_or_super: Vec<bool>,
}

impl NonemptyFastIndex {
    pub(crate) fn build(source: &Ontology) -> Self {
        let mut exact_cardinalities = sroiq_syntax::FxMap::default();
        let empty_closure = dashmap::DashMap::with_hasher(rustc_hash::FxBuildHasher);
        let concept_count = source.interner().concept_count();
        let mut binary_named_def_count = vec![0u8; concept_count];
        let mut has_forall_subclass = vec![false; concept_count];
        let mut has_disjoint_class = vec![false; concept_count];
        let mut has_binary_or_super = vec![false; concept_count];
        let mut has_singleton_nominal_carrier = false;
        let mut has_finite_nominal_def = false;

        let mut bump_binary_def = |c: ConceptName| {
            let idx = c.as_u32() as usize;
            if idx >= binary_named_def_count.len() {
                binary_named_def_count.resize(idx + 1, 0);
            }
            binary_named_def_count[idx] = binary_named_def_count[idx].saturating_add(1).min(2);
        };

        let check_nominal_rhs =
            |expr: &Concept, has_singleton: &mut bool, has_finite: &mut bool| match expr {
                Concept::Nominal(_) => {
                    *has_singleton = true;
                    *has_finite = true;
                }
                Concept::Or(options)
                    if !options.is_empty() && options.len() <= MAX_CARDINALITY_ENUMERATION_SIZE =>
                {
                    if options.iter().all(|o| matches!(o, Concept::Nominal(_))) {
                        *has_finite = true;
                        let first = match &options[0] {
                            Concept::Nominal(i) => Some(*i),
                            _ => None,
                        };
                        if options
                            .iter()
                            .all(|o| matches!(o, Concept::Nominal(i) if Some(*i) == first))
                        {
                            *has_singleton = true;
                        }
                    }
                }
                _ => {}
            };

        for (_, axiom) in source.axioms() {
            match axiom {
                Axiom::EquivalentClasses(expressions) => {
                    if let [left, right] = expressions.as_slice() {
                        if let Concept::Named(c) = left {
                            bump_binary_def(*c);
                            check_nominal_rhs(
                                right,
                                &mut has_singleton_nominal_carrier,
                                &mut has_finite_nominal_def,
                            );
                        }
                        if let Concept::Named(c) = right
                            && left != right
                        {
                            bump_binary_def(*c);
                            check_nominal_rhs(
                                left,
                                &mut has_singleton_nominal_carrier,
                                &mut has_finite_nominal_def,
                            );
                        }
                        if let Some((target, def)) = parse_exact_named_cardinality_pair(left, right)
                        {
                            exact_cardinalities.entry(target).or_insert(def);
                        }
                    }
                }
                Axiom::SubClassOf(Concept::Named(target), Concept::Forall(Role::Atomic(_), _)) => {
                    let idx = target.as_u32() as usize;
                    if idx >= has_forall_subclass.len() {
                        has_forall_subclass.resize(idx + 1, false);
                    }
                    has_forall_subclass[idx] = true;
                }
                Axiom::SubClassOf(_, Concept::Or(options)) if options.len() == 2 => {
                    if let (Concept::Named(left), Concept::Named(right)) =
                        (&options[0], &options[1])
                    {
                        for &c in &[left, right] {
                            let idx = c.as_u32() as usize;
                            if idx >= has_binary_or_super.len() {
                                has_binary_or_super.resize(idx + 1, false);
                            }
                            has_binary_or_super[idx] = true;
                        }
                    }
                }
                Axiom::DisjointClasses(classes) => {
                    for expr in classes {
                        if let Some(c) = expr.as_named() {
                            let idx = c.as_u32() as usize;
                            if idx >= has_disjoint_class.len() {
                                has_disjoint_class.resize(idx + 1, false);
                            }
                            has_disjoint_class[idx] = true;
                        }
                    }
                }
                Axiom::ClassAssertion(Concept::Named(c), _) => {
                    empty_closure.insert(*c, None);
                }
                _ => {}
            }
        }

        let mut named_supers: sroiq_syntax::FxMap<ConceptName, Vec<ConceptName>> =
            sroiq_syntax::FxMap::default();
        if !exact_cardinalities.is_empty() {
            for (_, axiom) in source.axioms() {
                match axiom {
                    Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup)) => {
                        named_supers.entry(*sub).or_default().push(*sup);
                    }
                    Axiom::EquivalentClasses(expressions) if expressions.len() == 2 => {
                        if let [Concept::Named(left), Concept::Named(right)] =
                            expressions.as_slice()
                        {
                            named_supers.entry(*left).or_default().push(*right);
                            named_supers.entry(*right).or_default().push(*left);
                        }
                    }
                    _ => {}
                }
            }
        }

        Self {
            exact_cardinalities,
            named_supers,
            empty_closure,
            binary_named_def_count,
            has_forall_subclass,
            has_singleton_nominal_carrier,
            has_finite_nominal_def,
            has_disjoint_class,
            has_binary_or_super,
        }
    }

    #[inline]
    fn binary_def_count(&self, class: ConceptName) -> u8 {
        self.binary_named_def_count
            .get(class.as_u32() as usize)
            .copied()
            .unwrap_or(0)
    }

    #[inline]
    fn has_forall_subclass(&self, class: ConceptName) -> bool {
        self.has_forall_subclass
            .get(class.as_u32() as usize)
            .copied()
            .unwrap_or(false)
    }

    #[inline]
    fn has_disjoint_class(&self, class: ConceptName) -> bool {
        self.has_disjoint_class
            .get(class.as_u32() as usize)
            .copied()
            .unwrap_or(false)
    }

    #[inline]
    fn has_binary_or_super(&self, class: ConceptName) -> bool {
        self.has_binary_or_super
            .get(class.as_u32() as usize)
            .copied()
            .unwrap_or(false)
    }

    fn inherited_exact_cardinalities(
        &self,
        target: ConceptName,
    ) -> Vec<ExactNamedCardinalityDefinition> {
        if self.exact_cardinalities.is_empty() {
            return Vec::new();
        }
        let mut found = Vec::new();
        let mut seen = BTreeSet::from([target]);
        let mut queue = VecDeque::from([target]);
        while let Some(current) = queue.pop_front() {
            if let Some(&definition) = self.exact_cardinalities.get(&current)
                && !found.contains(&definition)
            {
                found.push(definition);
            }
            if let Some(supers) = self.named_supers.get(&current) {
                for &next in supers {
                    if seen.insert(next) {
                        queue.push_back(next);
                    }
                }
            }
        }
        found
    }

    fn class_empty_closure(
        &self,
        source: &Ontology,
        class: ConceptName,
    ) -> Option<Arc<BTreeSet<ConceptName>>> {
        if let Some(cached) = self.empty_closure.get(&class) {
            return cached.clone();
        }
        let result = named_empty_class_closure(source, class).map(Arc::new);
        self.empty_closure.insert(class, result.clone());
        result
    }

    #[cfg(test)]
    fn class_can_be_empty(&self, source: &Ontology, class: ConceptName) -> bool {
        self.class_empty_closure(source, class).is_some()
    }

    fn class_can_be_empty_separating(
        &self,
        source: &Ontology,
        sub: ConceptName,
        sup: ConceptName,
    ) -> bool {
        self.class_empty_closure(source, sup)
            .is_some_and(|empty| !empty.contains(&sub))
    }
}

fn parse_exact_named_cardinality_pair(
    left: &Concept,
    right: &Concept,
) -> Option<(ConceptName, ExactNamedCardinalityDefinition)> {
    let (target, definition) = match (left, right) {
        (Concept::Named(name), definition) => (*name, definition),
        (definition, Concept::Named(name)) => (*name, definition),
        _ => return None,
    };
    let mut leaves = Vec::new();
    flatten_conjunction(definition, &mut leaves);
    if leaves.len() != 3 {
        return None;
    }
    let mut base = None;
    let mut minimum = None;
    let mut maximum = None;
    for leaf in leaves {
        match leaf {
            Concept::Named(name) if base.replace(*name).is_none() => {}
            Concept::AtLeast(bound, role, filler) => {
                let Concept::Named(filler) = filler.as_ref() else {
                    return None;
                };
                if minimum.replace((*bound, *role, *filler)).is_some() {
                    return None;
                }
            }
            Concept::AtMost(bound, role, filler) => {
                let Concept::Named(filler) = filler.as_ref() else {
                    return None;
                };
                if maximum.replace((*bound, *role, *filler)).is_some() {
                    return None;
                }
            }
            _ => return None,
        }
    }
    let (Some(base), Some(minimum), Some(maximum)) = (base, minimum, maximum) else {
        return None;
    };
    (minimum == maximum).then_some((
        target,
        ExactNamedCardinalityDefinition {
            base,
            bound: minimum.0,
            role: minimum.1,
            filler: minimum.2,
        },
    ))
}

#[derive(Clone, Copy)]
struct NominalExistentialDefinition {
    base: ConceptName,
    role: RoleName,
    nominal: IndividualName,
}

#[derive(Clone, Copy)]
struct NamedExistentialDefinition {
    base: ConceptName,
    role: RoleName,
    filler: ConceptName,
}

fn flatten_conjunction<'a>(concept: &'a Concept, leaves: &mut Vec<&'a Concept>) {
    if let Concept::And(children) = concept {
        for child in children {
            flatten_conjunction(child, leaves);
        }
    } else {
        leaves.push(concept);
    }
}

fn exact_named_cardinality_definition(
    source: &Ontology,
    target: ConceptName,
) -> Option<ExactNamedCardinalityDefinition> {
    for (_, axiom) in source.axioms() {
        let Axiom::EquivalentClasses(expressions) = axiom else {
            continue;
        };
        let [left, right] = expressions.as_slice() else {
            continue;
        };
        let definition = match (left, right) {
            (Concept::Named(name), definition) | (definition, Concept::Named(name))
                if *name == target =>
            {
                definition
            }
            _ => continue,
        };
        let mut leaves = Vec::new();
        flatten_conjunction(definition, &mut leaves);
        if leaves.len() != 3 {
            continue;
        }
        let mut base = None;
        let mut minimum = None;
        let mut maximum = None;
        for leaf in leaves {
            match leaf {
                Concept::Named(name) if base.replace(*name).is_none() => {}
                Concept::AtLeast(bound, role, filler) => {
                    let Concept::Named(filler) = filler.as_ref() else {
                        minimum = None;
                        break;
                    };
                    if minimum.replace((*bound, *role, *filler)).is_some() {
                        minimum = None;
                        break;
                    }
                }
                Concept::AtMost(bound, role, filler) => {
                    let Concept::Named(filler) = filler.as_ref() else {
                        maximum = None;
                        break;
                    };
                    if maximum.replace((*bound, *role, *filler)).is_some() {
                        maximum = None;
                        break;
                    }
                }
                _ => {
                    base = None;
                    break;
                }
            }
        }
        let (Some(base), Some(minimum), Some(maximum)) = (base, minimum, maximum) else {
            continue;
        };
        if minimum == maximum {
            return Some(ExactNamedCardinalityDefinition {
                base,
                bound: minimum.0,
                role: minimum.1,
                filler: minimum.2,
            });
        }
    }
    None
}

fn inherited_exact_named_cardinality_definitions(
    source: &Ontology,
    target: ConceptName,
) -> Vec<ExactNamedCardinalityDefinition> {
    let mut found = Vec::new();
    let mut seen = BTreeSet::from([target]);
    let mut queue = VecDeque::from([target]);
    while let Some(current) = queue.pop_front() {
        if let Some(definition) = exact_named_cardinality_definition(source, current)
            && !found.contains(&definition)
        {
            found.push(definition);
        }
        for (_, axiom) in source.axioms() {
            let next = match axiom {
                Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup)) if *sub == current => {
                    Some(*sup)
                }
                Axiom::EquivalentClasses(expressions) if expressions.len() == 2 => {
                    match expressions.as_slice() {
                        [Concept::Named(left), Concept::Named(right)] if *left == current => {
                            Some(*right)
                        }
                        [Concept::Named(left), Concept::Named(right)] if *right == current => {
                            Some(*left)
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(next) = next
                && seen.insert(next)
            {
                queue.push_back(next);
            }
        }
    }
    found
}

fn exact_cardinality_definitions_incompatible(
    source: &Ontology,
    left: ConceptName,
    right: ConceptName,
) -> bool {
    let left = inherited_exact_named_cardinality_definitions(source, left);
    let right = inherited_exact_named_cardinality_definitions(source, right);
    left.iter().any(|left| {
        right.iter().any(|right| {
            left.role == right.role && left.filler == right.filler && left.bound != right.bound
        })
    })
}

fn exact_cardinality_witness_target(source: &Ontology, class: ConceptName) -> Option<ConceptName> {
    if exact_named_cardinality_definition(source, class).is_some() {
        return Some(class);
    }
    let mut superclass = None;
    for (_, axiom) in source.axioms() {
        match axiom {
            Axiom::SubClassOf(Concept::Named(sub), Concept::Named(sup))
                if *sub == class && *sup != class && superclass.is_none() =>
            {
                superclass = Some(*sup);
            }
            _ if axiom_mentions_named(axiom, class) => return None,
            _ => {}
        }
    }
    superclass.filter(|target| exact_named_cardinality_definition(source, *target).is_some())
}

fn nominal_existential_definition(
    source: &Ontology,
    target: ConceptName,
) -> Option<NominalExistentialDefinition> {
    let definition = binary_named_definition(source, target)?;
    let mut leaves = Vec::new();
    flatten_conjunction(definition, &mut leaves);
    let [first, second] = leaves.as_slice() else {
        return None;
    };
    let (base, role, nominal) = match (*first, *second) {
        (Concept::Named(base), Concept::Exists(Role::Atomic(role), filler))
        | (Concept::Exists(Role::Atomic(role), filler), Concept::Named(base)) => {
            let Concept::Nominal(nominal) = filler.as_ref() else {
                return None;
            };
            (*base, *role, *nominal)
        }
        _ => return None,
    };
    Some(NominalExistentialDefinition {
        base,
        role,
        nominal,
    })
}

fn named_existential_definition(
    source: &Ontology,
    target: ConceptName,
) -> Option<NamedExistentialDefinition> {
    let definition = binary_named_definition(source, target)?;
    let mut leaves = Vec::new();
    flatten_conjunction(definition, &mut leaves);
    let [first, second] = leaves.as_slice() else {
        return None;
    };
    let (base, role, filler) = match (*first, *second) {
        (Concept::Named(base), Concept::Exists(Role::Atomic(role), filler))
        | (Concept::Exists(Role::Atomic(role), filler), Concept::Named(base)) => {
            let Concept::Named(filler) = filler.as_ref() else {
                return None;
            };
            (*base, *role, *filler)
        }
        _ => return None,
    };
    Some(NamedExistentialDefinition { base, role, filler })
}

fn finite_nominal_definition(
    source: &Ontology,
    target: ConceptName,
) -> Option<BTreeSet<IndividualName>> {
    for (_, axiom) in source.axioms() {
        let Axiom::EquivalentClasses(expressions) = axiom else {
            continue;
        };
        let [left, right] = expressions.as_slice() else {
            continue;
        };
        let enumeration = match (left, right) {
            (Concept::Named(name), enumeration) | (enumeration, Concept::Named(name))
                if *name == target =>
            {
                enumeration
            }
            _ => continue,
        };
        let individuals = match enumeration {
            Concept::Nominal(individual) => BTreeSet::from([*individual]),
            Concept::Or(options)
                if !options.is_empty() && options.len() <= MAX_CARDINALITY_ENUMERATION_SIZE =>
            {
                let individuals = options
                    .iter()
                    .map(|option| match option {
                        Concept::Nominal(individual) => Some(*individual),
                        _ => None,
                    })
                    .collect::<Option<BTreeSet<_>>>()?;
                if individuals.len() != options.len() {
                    continue;
                }
                individuals
            }
            _ => continue,
        };
        return Some(individuals);
    }
    None
}

struct FiniteFillerCarrier {
    individuals: BTreeSet<IndividualName>,
    qualifier: Option<(Role, IndividualName)>,
}

fn finite_filler_carrier(source: &Ontology, filler: ConceptName) -> Option<FiniteFillerCarrier> {
    if let Some(individuals) = finite_nominal_definition(source, filler) {
        return Some(FiniteFillerCarrier {
            individuals,
            qualifier: None,
        });
    }
    for (_, axiom) in source.axioms() {
        let Axiom::EquivalentClasses(expressions) = axiom else {
            continue;
        };
        let [left, right] = expressions.as_slice() else {
            continue;
        };
        let definition = match (left, right) {
            (Concept::Named(name), definition) | (definition, Concept::Named(name))
                if *name == filler =>
            {
                definition
            }
            _ => continue,
        };
        let mut leaves = Vec::new();
        flatten_conjunction(definition, &mut leaves);
        let [first, second] = leaves.as_slice() else {
            continue;
        };
        let (carrier, qualifier) = match (*first, *second) {
            (Concept::Named(carrier), Concept::Exists(role, value))
            | (Concept::Exists(role, value), Concept::Named(carrier)) => {
                let Concept::Nominal(value) = value.as_ref() else {
                    continue;
                };
                (*carrier, (*role, *value))
            }
            _ => continue,
        };
        let individuals = finite_nominal_definition(source, carrier)?;
        return Some(FiniteFillerCarrier {
            individuals,
            qualifier: Some(qualifier),
        });
    }
    None
}

fn complete_cardinality_witnesses(
    source: &Ontology,
    target: ConceptName,
    token: Option<&CancellationToken>,
    visiting: &mut BTreeSet<ConceptName>,
) -> Result<BTreeSet<IndividualName>, ReasonerError> {
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(ReasonerError::Cancelled);
    }
    if !visiting.insert(target) {
        return Ok(BTreeSet::new());
    }
    let result = (|| {
        let Some(definition) = exact_named_cardinality_definition(source, target) else {
            return Ok(BTreeSet::new());
        };
        let Some(carrier) = finite_filler_carrier(source, definition.filler) else {
            return Ok(BTreeSet::new());
        };
        if definition.bound as usize > carrier.individuals.len()
            || !source.axioms().any(|(_, axiom)| {
                matches!(axiom, Axiom::DifferentIndividuals(individuals)
                    if carrier.individuals.iter().all(|individual| individuals.contains(individual)))
            })
        {
            return Ok(BTreeSet::new());
        }

        let mut witnesses = source
            .axioms()
            .filter_map(|(_, axiom)| match axiom {
                Axiom::ClassAssertion(Concept::Named(base), individual)
                    if *base == definition.base =>
                {
                    Some(*individual)
                }
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        witnesses.extend(complete_cardinality_witnesses(
            source,
            definition.base,
            token,
            visiting,
        )?);
        let mut complete = BTreeSet::new();
        for witness in witnesses {
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(ReasonerError::Cancelled);
            }
            let mut positive = BTreeSet::new();
            let mut negative = BTreeSet::new();
            for (_, axiom) in source.axioms() {
                match axiom {
                    Axiom::ObjectPropertyAssertion(role, subject, object)
                        if *role == definition.role
                            && *subject == witness
                            && carrier.individuals.contains(object) =>
                    {
                        positive.insert(*object);
                    }
                    Axiom::NegativeObjectPropertyAssertion(role, subject, object)
                        if *role == definition.role
                            && *subject == witness
                            && carrier.individuals.contains(object) =>
                    {
                        negative.insert(*object);
                    }
                    _ => {}
                }
            }
            let qualifiers_hold = positive.iter().all(|individual| {
                carrier.qualifier.is_none_or(|(role, value)| {
                    source.axioms().any(|(_, axiom)| {
                        matches!(axiom,
                            Axiom::ClassAssertion(Concept::Named(class), actual)
                                if *class == definition.filler && *actual == *individual)
                    }) || source.axioms().any(|(_, axiom)| {
                        matches!(axiom,
                            Axiom::ObjectPropertyAssertion(actual_role, subject, object)
                                if *actual_role == role
                                    && *subject == *individual
                                    && *object == value)
                    })
                })
            });
            if qualifiers_hold
                && positive.is_disjoint(&negative)
                && positive.len() == definition.bound as usize
                && positive.len() + negative.len() == carrier.individuals.len()
            {
                complete.insert(witness);
            }
        }
        Ok(complete)
    })();
    visiting.remove(&target);
    result
}

fn concept_mentions_named(concept: &Concept, target: ConceptName) -> bool {
    match concept {
        Concept::Named(name) => *name == target,
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => concept_mentions_named(inner, target),
        Concept::And(children) | Concept::Or(children) => children
            .iter()
            .any(|child| concept_mentions_named(child, target)),
        Concept::Top
        | Concept::Bottom
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

fn axiom_mentions_named(axiom: &Axiom, target: ConceptName) -> bool {
    match axiom {
        Axiom::SubClassOf(left, right) => {
            concept_mentions_named(left, target) || concept_mentions_named(right, target)
        }
        Axiom::EquivalentClasses(expressions) | Axiom::DisjointClasses(expressions) => expressions
            .iter()
            .any(|expression| concept_mentions_named(expression, target)),
        Axiom::ObjectPropertyDomain(_, concept)
        | Axiom::ObjectPropertyRange(_, concept)
        | Axiom::ClassAssertion(concept, _)
        | Axiom::DataPropertyDomain(_, concept)
        | Axiom::HasKey(concept, _, _) => concept_mentions_named(concept, target),
        Axiom::DlSafeRule(rule) => rule
            .body
            .iter()
            .chain(&rule.head)
            .any(|atom| matches!(atom, Atom::Concept { c, .. } if *c == target)),
        _ => false,
    }
}

fn concept_mentions_individual(concept: &Concept, target: IndividualName) -> bool {
    match concept {
        Concept::Nominal(individual) => *individual == target,
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => concept_mentions_individual(inner, target),
        Concept::And(children) | Concept::Or(children) => children
            .iter()
            .any(|child| concept_mentions_individual(child, target)),
        _ => false,
    }
}

fn axiom_mentions_individual(axiom: &Axiom, target: IndividualName) -> bool {
    match axiom {
        Axiom::SubClassOf(left, right) => {
            concept_mentions_individual(left, target) || concept_mentions_individual(right, target)
        }
        Axiom::EquivalentClasses(expressions) | Axiom::DisjointClasses(expressions) => expressions
            .iter()
            .any(|expression| concept_mentions_individual(expression, target)),
        Axiom::ObjectPropertyDomain(_, concept)
        | Axiom::ObjectPropertyRange(_, concept)
        | Axiom::DataPropertyDomain(_, concept)
        | Axiom::HasKey(concept, _, _) => concept_mentions_individual(concept, target),
        Axiom::ClassAssertion(concept, individual) => {
            *individual == target || concept_mentions_individual(concept, target)
        }
        Axiom::ObjectPropertyAssertion(_, subject, object)
        | Axiom::NegativeObjectPropertyAssertion(_, subject, object) => {
            *subject == target || *object == target
        }
        Axiom::SameIndividual(individuals) | Axiom::DifferentIndividuals(individuals) => {
            individuals.contains(&target)
        }
        Axiom::DataPropertyAssertion(_, subject, _)
        | Axiom::NegativeDataPropertyAssertion(_, subject, _) => *subject == target,
        _ => false,
    }
}

fn concept_mentions_individuals(concept: &Concept, targets: &BTreeSet<IndividualName>) -> bool {
    targets
        .iter()
        .any(|target| concept_mentions_individual(concept, *target))
}

fn axiom_mentions_individuals(axiom: &Axiom, targets: &BTreeSet<IndividualName>) -> bool {
    targets
        .iter()
        .any(|target| axiom_mentions_individual(axiom, *target))
}

fn axiom_mentions_classes(axiom: &Axiom, targets: &BTreeSet<ConceptName>) -> bool {
    targets
        .iter()
        .any(|target| axiom_mentions_named(axiom, *target))
}

fn collect_nominal_has_value_families(
    source: &Ontology,
    concept: &Concept,
    visited: &mut BTreeSet<ConceptName>,
    families: &mut BTreeSet<(RoleName, Vec<IndividualName>)>,
) {
    match concept {
        Concept::Exists(Role::Atomic(role), filler) => {
            if let Concept::Nominal(individual) = filler.as_ref() {
                families.insert((*role, vec![*individual]));
            }
            collect_nominal_has_value_families(source, filler, visited, families);
        }
        Concept::Named(class) => {
            if visited.insert(*class)
                && let Some(definition) = binary_named_definition(source, *class)
            {
                collect_nominal_has_value_families(source, definition, visited, families);
            }
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => {
            collect_nominal_has_value_families(source, inner, visited, families);
        }
        Concept::And(children) | Concept::Or(children) => {
            if let Concept::Or(children) = concept {
                let mut role = None;
                let mut individuals = BTreeSet::new();
                let complete = !children.is_empty()
                    && children.len() <= MAX_RELOCATED_NOMINALS
                    && children.iter().all(|child| {
                        let Concept::Exists(Role::Atomic(actual), filler) = child else {
                            return false;
                        };
                        let Concept::Nominal(individual) = filler.as_ref() else {
                            return false;
                        };
                        if role.replace(*actual).is_some_and(|prior| prior != *actual) {
                            return false;
                        }
                        individuals.insert(*individual)
                    });
                if complete
                    && individuals.len() == children.len()
                    && let Some(role) = role
                {
                    families.insert((role, individuals.into_iter().collect()));
                }
            }
            for child in children {
                collect_nominal_has_value_families(source, child, visited, families);
            }
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => {}
    }
}

fn relocated_concept_forced_empty(
    concept: &Concept,
    moved: &BTreeSet<IndividualName>,
    empty: &BTreeSet<ConceptName>,
) -> bool {
    match concept {
        Concept::Bottom => true,
        Concept::Named(class) => empty.contains(class),
        Concept::And(children) => children
            .iter()
            .any(|child| relocated_concept_forced_empty(child, moved, empty)),
        Concept::Or(children) => {
            !children.is_empty()
                && children
                    .iter()
                    .all(|child| relocated_concept_forced_empty(child, moved, empty))
        }
        Concept::Exists(role, filler) => {
            (!matches!(role, Role::Top)
                && matches!(filler.as_ref(), Concept::Nominal(individual)
                    if moved.contains(individual)))
                || relocated_concept_forced_empty(filler, moved, empty)
        }
        Concept::AtLeast(bound, role, filler) => {
            *bound > 0
                && ((!matches!(role, Role::Top)
                    && matches!(filler.as_ref(), Concept::Nominal(individual)
                        if moved.contains(individual)))
                    || relocated_concept_forced_empty(filler, moved, empty))
        }
        Concept::Top
        | Concept::Nominal(_)
        | Concept::Not(_)
        | Concept::Forall(..)
        | Concept::AtMost(..)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

struct RelocatedNominalPlan {
    affected: BTreeSet<ConceptName>,
    empty: BTreeSet<ConceptName>,
    asserted_types: BTreeMap<IndividualName, ConceptName>,
    replayed_edges: PositiveRoleOverlay,
}

fn relocated_nominal_plan(
    source: &Ontology,
    moved: &BTreeSet<IndividualName>,
) -> Option<RelocatedNominalPlan> {
    if moved.is_empty() || moved.len() > MAX_RELOCATED_NOMINALS {
        return None;
    }
    let linked: BTreeSet<_> = source
        .axioms()
        .filter_map(|(_, axiom)| match axiom {
            Axiom::ObjectPropertyAssertion(_, subject, object) => Some([*subject, *object]),
            _ => None,
        })
        .flatten()
        .filter(|individual| moved.contains(individual))
        .collect();
    let isolated: BTreeSet<_> = moved.difference(&linked).copied().collect();

    let mut affected = BTreeSet::new();
    let mut empty = BTreeSet::new();
    loop {
        let mut changed = false;
        for raw in 0..source.interner().concept_count() {
            let class = ConceptName::from_raw(raw as u32);
            let Some(definition) = binary_named_definition(source, class) else {
                continue;
            };
            if concept_mentions_individuals(definition, moved)
                || concept_mentions_classes(definition, &affected)
            {
                changed |= affected.insert(class);
            }
            if affected.contains(&class)
                && relocated_concept_forced_empty(definition, &isolated, &empty)
            {
                changed |= empty.insert(class);
            }
        }
        for (_, axiom) in source.axioms() {
            let Axiom::SubClassOf(Concept::Named(owner), right) = axiom else {
                continue;
            };
            if relocated_concept_forced_empty(right, &isolated, &empty) {
                changed |= affected.insert(*owner);
                changed |= empty.insert(*owner);
            }
        }
        if !changed {
            break;
        }
    }
    if affected.is_empty()
        || affected.iter().any(|class| {
            let count = binary_named_definition_count(source, *class);
            count > 1
                || (count == 0 && !empty.contains(class))
                || (count == 1
                    && empty.contains(class)
                    && binary_named_definition(source, *class).is_none_or(|definition| {
                        !relocated_concept_forced_empty(definition, &isolated, &empty)
                    }))
        })
    {
        return None;
    }

    // Reinterpret changed definitions in dependency order. Cyclic changed
    // definitions need a separate fixed-point proof and therefore fail closed.
    // Primitive classes propagated empty by a GCI need no replay step.
    let mut remaining: BTreeSet<_> = affected
        .iter()
        .copied()
        .filter(|class| binary_named_definition_count(source, *class) == 1)
        .collect();
    while !remaining.is_empty() {
        let ready = remaining.iter().copied().find(|class| {
            binary_named_definition(source, *class).is_some_and(|definition| {
                let mut dependencies = remaining.clone();
                dependencies.remove(class);
                !concept_mentions_classes(definition, &dependencies)
                    && !concept_mentions_classes(definition, &BTreeSet::from([*class]))
            })
        });
        remaining.remove(&ready?);
    }

    let mut asserted = BTreeMap::<IndividualName, BTreeSet<ConceptName>>::new();
    let mut replayed_edges = PositiveRoleOverlay::new();
    for (_, axiom) in source.axioms() {
        let safe = match axiom {
            Axiom::EquivalentClasses(expressions) if expressions.len() == 2 => {
                let owner_and_definition = match expressions.as_slice() {
                    [Concept::Named(owner), definition] if affected.contains(owner) => {
                        Some((*owner, definition))
                    }
                    [definition, Concept::Named(owner)] if affected.contains(owner) => {
                        Some((*owner, definition))
                    }
                    _ => None,
                };
                if let Some((owner, definition)) = owner_and_definition {
                    binary_named_definition_count(source, owner) == 1
                        && (!empty.contains(&owner)
                            || relocated_concept_forced_empty(definition, &isolated, &empty))
                } else {
                    !axiom_mentions_individuals(axiom, moved)
                        && !axiom_mentions_classes(axiom, &affected)
                }
            }
            Axiom::SubClassOf(Concept::Named(owner), right) if affected.contains(owner) => {
                empty.contains(owner)
                    || binary_named_definition(source, *owner)
                        .is_some_and(|definition| definition_contains_conjunct(definition, right))
            }
            Axiom::DisjointClasses(expressions) => {
                !axiom_mentions_individuals(axiom, moved)
                    && expressions.iter().all(|expression| {
                        !concept_mentions_classes(expression, &affected)
                            || matches!(expression, Concept::Named(class) if empty.contains(class))
                    })
            }
            Axiom::HasKey(Concept::Named(class), _, _) if empty.contains(class) => false,
            Axiom::ClassAssertion(Concept::Named(class), individual)
                if moved.contains(individual) =>
            {
                !affected.contains(class) && {
                    asserted.entry(*individual).or_default().insert(*class);
                    true
                }
            }
            Axiom::ObjectPropertyAssertion(Role::Atomic(role), subject, object)
                if moved.contains(object) && !moved.contains(subject) =>
            {
                replayed_edges
                    .entry(*role)
                    .or_default()
                    .insert((*subject, *object));
                true
            }
            Axiom::DifferentIndividuals(_) => true,
            Axiom::HasKey(..) | Axiom::DlSafeRule(_) => false,
            _ => {
                !axiom_mentions_individuals(axiom, moved)
                    && !axiom_mentions_classes(axiom, &affected)
            }
        };
        if !safe {
            return None;
        }
    }

    let asserted_types = moved
        .iter()
        .map(|individual| {
            let types = asserted.get(individual)?;
            if types.len() != 1 {
                return None;
            }
            Some((*individual, *types.first()?))
        })
        .collect::<Option<BTreeMap<_, _>>>()?;
    Some(RelocatedNominalPlan {
        affected,
        empty,
        asserted_types,
        replayed_edges,
    })
}

fn relocated_concept_forced_false_at(
    source: &Ontology,
    replayed: &PositiveRoleOverlay,
    individual: IndividualName,
    concept: &Concept,
    moved: &BTreeSet<IndividualName>,
    affected: &BTreeSet<ConceptName>,
    empty: &BTreeSet<ConceptName>,
    visiting: &mut BTreeSet<(IndividualName, ConceptName)>,
) -> bool {
    match concept {
        Concept::Bottom => true,
        Concept::Named(class) if empty.contains(class) => true,
        Concept::Named(class) if affected.contains(class) => {
            if !visiting.insert((individual, *class)) {
                return false;
            }
            let result = binary_named_definition(source, *class).is_some_and(|definition| {
                relocated_concept_forced_false_at(
                    source, replayed, individual, definition, moved, affected, empty, visiting,
                )
            });
            visiting.remove(&(individual, *class));
            result
        }
        Concept::And(children) => children.iter().any(|child| {
            relocated_concept_forced_false_at(
                source, replayed, individual, child, moved, affected, empty, visiting,
            )
        }),
        Concept::Or(children) => {
            !children.is_empty()
                && children.iter().all(|child| {
                    relocated_concept_forced_false_at(
                        source, replayed, individual, child, moved, affected, empty, visiting,
                    )
                })
        }
        Concept::Exists(role, filler) => {
            if matches!(role, Role::Top) {
                return false;
            }
            if matches!(filler.as_ref(), Concept::Named(class) if empty.contains(class)) {
                return true;
            }
            let Concept::Nominal(target) = filler.as_ref() else {
                return false;
            };
            moved.contains(target)
                && !role_family_successors(source, replayed, *role, individual).contains(target)
        }
        Concept::AtLeast(bound, role, filler) if *bound > 0 => {
            if matches!(role, Role::Top) {
                return false;
            }
            if let Concept::Named(class) = filler.as_ref()
                && affected.contains(class)
                && let Some(carrier) = finite_filler_carrier(source, *class)
            {
                let successors = role_family_successors(source, replayed, *role, individual);
                let mut possible = 0_usize;
                for target in carrier.individuals {
                    let denied = source.axioms().any(|(_, axiom)| {
                        matches!(axiom,
                            Axiom::NegativeObjectPropertyAssertion(
                                actual_role,
                                subject,
                                object,
                            ) if *actual_role == *role
                                && *subject == individual
                                && *object == target)
                    });
                    let present = successors.contains(&target);
                    if denied == present {
                        // Both true is inconsistent; both false leaves an
                        // open-world edge.  Neither case supplies a closed
                        // upper bound for the qualified successor count.
                        return false;
                    }
                    if !denied
                        && !relocated_concept_forced_false_at(
                            source, replayed, target, filler, moved, affected, empty, visiting,
                        )
                    {
                        possible += 1;
                        if possible >= *bound as usize {
                            return false;
                        }
                    }
                }
                return true;
            }
            if matches!(filler.as_ref(), Concept::Named(class) if empty.contains(class)) {
                return true;
            }
            let Concept::Nominal(target) = filler.as_ref() else {
                return false;
            };
            moved.contains(target)
                && !role_family_successors(source, replayed, *role, individual).contains(target)
        }
        Concept::Top
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::Not(_)
        | Concept::Forall(..)
        | Concept::AtLeast(..)
        | Concept::AtMost(..)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

fn definition_closure_avoids_relocation(
    source: &Ontology,
    concept: &Concept,
    moved: &BTreeSet<IndividualName>,
    affected: &BTreeSet<ConceptName>,
    visiting: &mut BTreeSet<ConceptName>,
) -> bool {
    if concept_mentions_individuals(concept, moved) {
        return false;
    }
    match concept {
        Concept::Named(class) => {
            if affected.contains(class) {
                return false;
            }
            if !visiting.insert(*class) {
                return true;
            }
            let safe = binary_named_definition(source, *class).is_none_or(|definition| {
                definition_closure_avoids_relocation(source, definition, moved, affected, visiting)
            });
            visiting.remove(class);
            safe
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => {
            definition_closure_avoids_relocation(source, inner, moved, affected, visiting)
        }
        Concept::And(children) | Concept::Or(children) => children.iter().all(|child| {
            definition_closure_avoids_relocation(source, child, moved, affected, visiting)
        }),
        Concept::Top
        | Concept::Bottom
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => true,
    }
}

fn named_empty_class_closure_from(
    source: &Ontology,
    seeds: BTreeSet<ConceptName>,
) -> Option<BTreeSet<ConceptName>> {
    if seeds.is_empty() {
        return None;
    }
    let mut empty = seeds;
    loop {
        let mut changed = false;
        for (_, axiom) in source.axioms() {
            let Axiom::SubClassOf(left, right) = axiom else {
                continue;
            };
            if !concept_mentions_classes(right, &empty)
                || matches!(left, Concept::Named(owner) if empty.contains(owner))
            {
                continue;
            }
            let Concept::Named(owner) = left else {
                return None;
            };
            changed |= empty.insert(*owner);
        }
        if !changed {
            break;
        }
    }

    for (_, axiom) in source.axioms() {
        let safe = match axiom {
            Axiom::SubClassOf(Concept::Named(owner), _) if empty.contains(owner) => true,
            Axiom::SubClassOf(left, right) => {
                !concept_mentions_classes(left, &empty) && !concept_mentions_classes(right, &empty)
            }
            Axiom::DisjointClasses(expressions) => expressions.iter().all(|expression| {
                !concept_mentions_classes(expression, &empty)
                    || matches!(expression, Concept::Named(class) if empty.contains(class))
            }),
            Axiom::HasKey(Concept::Named(class), _, _) if empty.contains(class) => true,
            _ => !empty
                .iter()
                .any(|class| axiom_mentions_named(axiom, *class)),
        };
        if !safe {
            return None;
        }
    }
    Some(empty)
}

fn named_empty_class_closure(
    source: &Ontology,
    target: ConceptName,
) -> Option<BTreeSet<ConceptName>> {
    named_empty_class_closure_from(source, BTreeSet::from([target]))
}

#[cfg(test)]
fn named_class_can_be_empty(source: &Ontology, target: ConceptName) -> bool {
    named_empty_class_closure(source, target).is_some()
}

fn checked_positive_instance(
    source: &Ontology,
    individual: IndividualName,
    concept: &Concept,
    token: Option<&CancellationToken>,
    visiting: &mut BTreeSet<ConceptName>,
) -> Result<bool, ReasonerError> {
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(ReasonerError::Cancelled);
    }
    match concept {
        Concept::Top => Ok(true),
        Concept::Bottom | Concept::Forall(..) => Ok(false),
        Concept::Not(inner) => {
            let Concept::Exists(role, filler) = inner.as_ref() else {
                return Ok(false);
            };
            let targets = match filler.as_ref() {
                Concept::Nominal(target) => BTreeSet::from([*target]),
                Concept::Named(class) => {
                    let Some(targets) = finite_nominal_definition(source, *class) else {
                        return Ok(false);
                    };
                    targets
                }
                _ => return Ok(false),
            };
            // OWL is open-world, so a missing positive edge is never enough.
            // If the filler is exactly a finite nominal enumeration, however,
            // explicit negative assertions for every possible target prove the
            // negative existential without completing any other role facts.
            for target in targets {
                if token.is_some_and(CancellationToken::is_cancelled) {
                    return Err(ReasonerError::Cancelled);
                }
                if !source.axioms().any(|(_, axiom)| {
                    matches!(axiom,
                        Axiom::NegativeObjectPropertyAssertion(
                            actual_role,
                            subject,
                            object,
                        ) if *actual_role == *role
                            && *subject == individual
                            && *object == target)
                }) {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::Named(class) => {
            if source.axioms().any(|(_, axiom)| {
                matches!(axiom,
                    Axiom::ClassAssertion(Concept::Named(actual), owner)
                        if *actual == *class && *owner == individual)
            }) {
                return Ok(true);
            }
            if complete_cardinality_witnesses(source, *class, token, &mut BTreeSet::new())?
                .contains(&individual)
            {
                return Ok(true);
            }
            if !visiting.insert(*class) {
                return Ok(false);
            }
            let mut result = false;
            for (_, axiom) in source.axioms() {
                if let Axiom::SubClassOf(antecedent, Concept::Named(superclass)) = axiom
                    && *superclass == *class
                    && checked_positive_instance(source, individual, antecedent, token, visiting)?
                {
                    result = true;
                    break;
                }
                let Axiom::EquivalentClasses(expressions) = axiom else {
                    continue;
                };
                if !expressions
                    .iter()
                    .any(|expression| expression == &Concept::Named(*class))
                {
                    continue;
                }
                for definition in expressions {
                    if definition != &Concept::Named(*class)
                        && checked_positive_instance(
                            source, individual, definition, token, visiting,
                        )?
                    {
                        result = true;
                        break;
                    }
                }
                if result {
                    break;
                }
            }
            visiting.remove(class);
            Ok(result)
        }
        Concept::Nominal(owner) => Ok(*owner == individual),
        Concept::And(children) => {
            for child in children {
                if !checked_positive_instance(source, individual, child, token, visiting)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::Or(children) => {
            for child in children {
                if checked_positive_instance(source, individual, child, token, visiting)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Concept::Exists(role, filler) => {
            for (_, axiom) in source.axioms() {
                let Axiom::ObjectPropertyAssertion(actual_role, subject, object) = axiom else {
                    continue;
                };
                if *actual_role == *role
                    && *subject == individual
                    && checked_positive_instance(source, *object, filler, token, visiting)?
                {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Concept::AtLeast(bound, role, filler) => {
            if *bound == 0 {
                return Ok(true);
            }
            let mut witnesses = BTreeSet::new();
            for (_, axiom) in source.axioms() {
                let Axiom::ObjectPropertyAssertion(actual_role, subject, object) = axiom else {
                    continue;
                };
                if *actual_role == *role
                    && *subject == individual
                    && checked_positive_instance(source, *object, filler, token, visiting)?
                {
                    witnesses.insert(*object);
                }
            }
            if witnesses.len() < *bound as usize {
                return Ok(false);
            }
            Ok(source.axioms().any(|(_, axiom)| {
                matches!(axiom, Axiom::DifferentIndividuals(individuals)
                    if witnesses.iter().all(|witness| individuals.contains(witness)))
            }))
        }
        Concept::AtMost(bound, role, filler) => {
            let Some(universe) = source.axioms().find_map(|(_, axiom)| {
                let Axiom::ObjectPropertyRange(actual, Concept::Named(range)) = axiom else {
                    return None;
                };
                (*actual == *role)
                    .then(|| finite_nominal_definition(source, *range))
                    .flatten()
            }) else {
                return Ok(false);
            };
            let mut possible = 0_usize;
            for target in universe {
                if token.is_some_and(CancellationToken::is_cancelled) {
                    return Err(ReasonerError::Cancelled);
                }
                let explicitly_absent = source.axioms().any(|(_, axiom)| {
                    matches!(axiom,
                        Axiom::NegativeObjectPropertyAssertion(
                            actual_role,
                            subject,
                            object,
                        ) if *actual_role == *role
                            && *subject == individual
                            && *object == target)
                });
                if explicitly_absent
                    || checked_existing_exact(source, target, filler, token, 0)? == Some(false)
                {
                    continue;
                }
                possible += 1;
                if possible > *bound as usize {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::HasSelf(role) => Ok(source.axioms().any(|(_, axiom)| {
            matches!(axiom, Axiom::ObjectPropertyAssertion(actual, subject, object)
                if actual == role && *subject == individual && *object == individual)
        })),
        Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => Ok(false),
    }
}

fn binary_named_definition(source: &Ontology, class: ConceptName) -> Option<&Concept> {
    source.axioms().find_map(|(_, axiom)| {
        let Axiom::EquivalentClasses(expressions) = axiom else {
            return None;
        };
        if expressions.len() != 2 {
            return None;
        }
        if expressions[0] == Concept::Named(class) {
            Some(&expressions[1])
        } else if expressions[1] == Concept::Named(class) {
            Some(&expressions[0])
        } else {
            None
        }
    })
}

fn binary_named_definition_count(source: &Ontology, class: ConceptName) -> usize {
    source
        .axioms()
        .filter(|(_, axiom)| {
            matches!(axiom, Axiom::EquivalentClasses(expressions)
                if expressions.len() == 2
                    && expressions.contains(&Concept::Named(class)))
        })
        .count()
}

fn concept_mentions_role(concept: &Concept, target: RoleName) -> bool {
    match concept {
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
        Concept::Not(inner) => concept_mentions_role(inner, target),
        Concept::And(children) | Concept::Or(children) => children
            .iter()
            .any(|child| concept_mentions_role(child, target)),
        Concept::Exists(role, filler)
        | Concept::Forall(role, filler)
        | Concept::AtLeast(_, role, filler)
        | Concept::AtMost(_, role, filler) => {
            role.name() == Some(target) || concept_mentions_role(filler, target)
        }
        Concept::HasSelf(role) => role.name() == Some(target),
    }
}

fn concept_mentions_classes(concept: &Concept, classes: &BTreeSet<ConceptName>) -> bool {
    match concept {
        Concept::Named(class) => classes.contains(class),
        Concept::Not(inner) => concept_mentions_classes(inner, classes),
        Concept::And(children) | Concept::Or(children) => children
            .iter()
            .any(|child| concept_mentions_classes(child, classes)),
        Concept::Exists(_, filler)
        | Concept::Forall(_, filler)
        | Concept::AtLeast(_, _, filler)
        | Concept::AtMost(_, _, filler) => concept_mentions_classes(filler, classes),
        Concept::Top
        | Concept::Bottom
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => false,
    }
}

fn class_occurrences_positive(
    concept: &Concept,
    classes: &BTreeSet<ConceptName>,
    positive: bool,
) -> bool {
    match concept {
        Concept::Named(class) if classes.contains(class) => positive,
        Concept::Not(inner) => class_occurrences_positive(inner, classes, !positive),
        Concept::And(children) | Concept::Or(children) => children
            .iter()
            .all(|child| class_occurrences_positive(child, classes, positive)),
        Concept::Exists(_, filler) | Concept::Forall(_, filler) => {
            class_occurrences_positive(filler, classes, positive)
        }
        Concept::AtLeast(_, _, filler) => class_occurrences_positive(filler, classes, positive),
        Concept::AtMost(_, _, filler) => class_occurrences_positive(filler, classes, !positive),
        _ => true,
    }
}

fn role_occurrences_positive(concept: &Concept, role: RoleName, positive: bool) -> bool {
    match concept {
        Concept::Not(inner) => role_occurrences_positive(inner, role, !positive),
        Concept::And(children) | Concept::Or(children) => children
            .iter()
            .all(|child| role_occurrences_positive(child, role, positive)),
        Concept::Exists(actual, filler) | Concept::AtLeast(_, actual, filler) => {
            (actual.name() != Some(role) || positive)
                && role_occurrences_positive(filler, role, positive)
        }
        Concept::Forall(actual, filler) | Concept::AtMost(_, actual, filler) => {
            actual.name() != Some(role) && role_occurrences_positive(filler, role, positive)
        }
        Concept::HasSelf(actual) => actual.name() != Some(role) || positive,
        _ => true,
    }
}

fn definition_contains_conjunct(definition: &Concept, required: &Concept) -> bool {
    definition == required
        || matches!(definition, Concept::And(children)
            if children.iter().any(|child| definition_contains_conjunct(child, required)))
}

fn collect_free_role_affected_classes(
    source: &Ontology,
    role: RoleName,
) -> Option<BTreeSet<ConceptName>> {
    let mut affected = BTreeSet::new();
    loop {
        let mut changed = false;
        for raw in 0..source.interner().concept_count() {
            let class = ConceptName::from_raw(raw as u32);
            let Some(definition) = binary_named_definition(source, class) else {
                continue;
            };
            if concept_mentions_role(definition, role)
                || concept_mentions_classes(definition, &affected)
            {
                changed |= affected.insert(class);
            }
        }
        if !changed {
            break;
        }
    }
    if affected.is_empty() {
        return None;
    }

    // The model transformation reinterprets affected definitions in dependency
    // order. Cycles would require a separate fixed-point proof, so decline.
    let mut remaining = affected.clone();
    while !remaining.is_empty() {
        let ready = remaining.iter().copied().find(|class| {
            binary_named_definition(source, *class).is_some_and(|definition| {
                let mut dependencies = remaining.clone();
                dependencies.remove(class);
                !concept_mentions_classes(definition, &dependencies)
                    && !concept_mentions_classes(definition, &BTreeSet::from([*class]))
            })
        });
        remaining.remove(&ready?);
    }
    Some(affected)
}

fn free_positive_role_source_safe(
    source: &Ontology,
    role: RoleName,
) -> Option<BTreeSet<ConceptName>> {
    let affected = collect_free_role_affected_classes(source, role)?;
    for (_, axiom) in source.axioms() {
        let safe = match axiom {
            Axiom::SubClassOf(left, right) => {
                let left_role = concept_mentions_role(left, role);
                let left_affected = concept_mentions_classes(left, &affected);
                (!left_role
                    && (!left_affected
                        || matches!(left, Concept::Named(class)
                            if affected.contains(class)
                                && binary_named_definition(source, *class)
                                    .is_some_and(|definition| definition_contains_conjunct(definition, right)))))
                    && role_occurrences_positive(right, role, true)
                    && class_occurrences_positive(right, &affected, true)
            }
            Axiom::EquivalentClasses(expressions) => {
                let owners: Vec<_> = expressions
                    .iter()
                    .filter_map(|expression| match expression {
                        Concept::Named(class) if affected.contains(class) => Some(*class),
                        _ => None,
                    })
                    .collect();
                if expressions.iter().any(|expression| {
                    concept_mentions_role(expression, role)
                        || concept_mentions_classes(expression, &affected)
                }) {
                    owners.len() == 1
                        && expressions.len() == 2
                        && expressions.iter().all(|expression| {
                            role_occurrences_positive(expression, role, true)
                                && class_occurrences_positive(expression, &affected, true)
                        })
                } else {
                    true
                }
            }
            Axiom::DisjointClasses(expressions) => !expressions.iter().any(|expression| {
                concept_mentions_role(expression, role)
                    || concept_mentions_classes(expression, &affected)
            }),
            Axiom::SubObjectPropertyOf(sub, sup) => {
                let mentions = match sub {
                    SubRoleExpression::Role(sub) => sub.name() == Some(role),
                    SubRoleExpression::Chain(chain) => {
                        chain.iter().any(|member| member.name() == Some(role))
                    }
                } || sup.name() == Some(role);
                !mentions
            }
            Axiom::EquivalentObjectProperties(roles) | Axiom::DisjointObjectProperties(roles) => {
                !roles.iter().any(|member| member.name() == Some(role))
            }
            Axiom::InverseObjectProperties(left, right) => {
                left.name() != Some(role) && right.name() != Some(role)
            }
            Axiom::ObjectPropertyDomain(actual, concept)
            | Axiom::ObjectPropertyRange(actual, concept) => {
                !matches!(actual, Role::Top | Role::Inverse(_))
                    && role_occurrences_positive(concept, role, true)
                    && class_occurrences_positive(concept, &affected, true)
            }
            Axiom::FunctionalObjectProperty(actual)
            | Axiom::InverseFunctionalObjectProperty(actual)
            | Axiom::ReflexiveObjectProperty(actual)
            | Axiom::IrreflexiveObjectProperty(actual)
            | Axiom::SymmetricObjectProperty(actual)
            | Axiom::AsymmetricObjectProperty(actual)
            | Axiom::TransitiveObjectProperty(actual) => actual.name() != Some(role),
            Axiom::ClassAssertion(concept, _) | Axiom::DataPropertyDomain(_, concept) => {
                role_occurrences_positive(concept, role, true)
                    && class_occurrences_positive(concept, &affected, true)
            }
            Axiom::ObjectPropertyAssertion(..) => true,
            Axiom::NegativeObjectPropertyAssertion(actual, ..) => actual.name() != Some(role),
            Axiom::HasKey(concept, roles, _) => {
                !concept_mentions_classes(concept, &affected)
                    && !concept_mentions_role(concept, role)
                    && roles.iter().all(|actual| actual.name() != Some(role))
            }
            Axiom::DlSafeRule(_) => false,
            _ => true,
        };
        if !safe {
            return None;
        }
    }
    Some(affected)
}

fn collect_named_existentials(concept: &Concept, found: &mut Vec<(RoleName, ConceptName)>) {
    match concept {
        Concept::Exists(Role::Atomic(role), filler) => {
            if let Concept::Named(class) = filler.as_ref() {
                found.push((*role, *class));
            }
            collect_named_existentials(filler, found);
        }
        Concept::Not(inner)
        | Concept::Exists(_, inner)
        | Concept::Forall(_, inner)
        | Concept::AtLeast(_, _, inner)
        | Concept::AtMost(_, _, inner) => collect_named_existentials(inner, found),
        Concept::And(children) | Concept::Or(children) => {
            for child in children {
                collect_named_existentials(child, found);
            }
        }
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::HasSelf(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => {}
    }
}

fn asserted_role_requirement_holds(
    source: &Ontology,
    owner: ConceptName,
    role: RoleName,
    filler: &Concept,
) -> bool {
    let Some(members) = finite_nominal_definition(source, owner) else {
        return false;
    };
    !members.is_empty()
        && members.iter().all(|member| {
            source.axioms().any(|(_, axiom)| {
                let Axiom::ObjectPropertyAssertion(Role::Atomic(actual), subject, object) = axiom
                else {
                    return false;
                };
                *actual == role
                    && *subject == *member
                    && checked_positive_instance(
                        source,
                        *object,
                        filler,
                        None,
                        &mut BTreeSet::new(),
                    )
                    .unwrap_or(false)
            })
        })
}

/// Audit the model transformation that replaces one atomic role by exactly
/// its asserted edges and recomputes every acyclic, positive definition that
/// depends on it.  Positive definitions can only shrink; source GCIs that
/// require the role are accepted only when their finite nominal LHS has an
/// asserted witness satisfying the required filler.
fn asserted_role_minimization_source_safe(
    source: &Ontology,
    role: RoleName,
) -> Option<BTreeSet<ConceptName>> {
    let affected = collect_free_role_affected_classes(source, role)?;
    if affected.iter().any(|class| {
        binary_named_definition(source, *class).is_none_or(|definition| {
            !role_occurrences_positive(definition, role, true)
                || !class_occurrences_positive(definition, &affected, true)
        })
    }) {
        return None;
    }
    for (_, axiom) in source.axioms() {
        let safe = match axiom {
            Axiom::SubClassOf(left, right) => {
                let mentions = concept_mentions_role(left, role)
                    || concept_mentions_role(right, role)
                    || concept_mentions_classes(left, &affected)
                    || concept_mentions_classes(right, &affected);
                let retained_definition = matches!(left, Concept::Named(class)
                    if affected.contains(class)
                        && binary_named_definition(source, *class)
                            .is_some_and(|definition| definition_contains_conjunct(definition, right)));
                if !mentions || retained_definition {
                    true
                } else if let (
                    Concept::Named(owner),
                    Concept::Exists(Role::Atomic(actual), filler),
                ) = (left, right)
                {
                    *actual == role
                        && !concept_mentions_classes(filler, &affected)
                        && asserted_role_requirement_holds(source, *owner, role, filler)
                } else {
                    false
                }
            }
            Axiom::EquivalentClasses(expressions) => {
                let mentions = expressions.iter().any(|expression| {
                    concept_mentions_role(expression, role)
                        || concept_mentions_classes(expression, &affected)
                });
                !mentions
                    || (expressions.len() == 2
                        && expressions.iter().filter(|expression| {
                            matches!(expression, Concept::Named(class) if affected.contains(class))
                        }).count() == 1)
            }
            // Recomputed affected classes only shrink, so disjointness remains
            // true. Direct role expressions are not class expressions here.
            Axiom::DisjointClasses(_) => true,
            Axiom::SubObjectPropertyOf(sub, sup) => {
                let sub_mentions = match sub {
                    SubRoleExpression::Role(member) => member.name() == Some(role),
                    SubRoleExpression::Chain(chain) => {
                        chain.iter().any(|member| member.name() == Some(role))
                    }
                };
                !sub_mentions && sup.name() != Some(role)
            }
            Axiom::EquivalentObjectProperties(roles) | Axiom::DisjointObjectProperties(roles) => {
                !roles.iter().any(|member| member.name() == Some(role))
            }
            Axiom::InverseObjectProperties(left, right) => {
                left.name() != Some(role) && right.name() != Some(role)
            }
            Axiom::FunctionalObjectProperty(actual)
            | Axiom::InverseFunctionalObjectProperty(actual)
            | Axiom::ReflexiveObjectProperty(actual)
            | Axiom::IrreflexiveObjectProperty(actual)
            | Axiom::SymmetricObjectProperty(actual)
            | Axiom::AsymmetricObjectProperty(actual)
            | Axiom::TransitiveObjectProperty(actual) => actual.name() != Some(role),
            // Deleting role edges preserves domains and ranges.
            Axiom::ObjectPropertyDomain(_, concept) | Axiom::ObjectPropertyRange(_, concept) => {
                !concept_mentions_classes(concept, &affected)
            }
            Axiom::ClassAssertion(concept, _) | Axiom::DataPropertyDomain(_, concept) => {
                !concept_mentions_role(concept, role)
                    && !concept_mentions_classes(concept, &affected)
            }
            Axiom::ObjectPropertyAssertion(..) | Axiom::NegativeObjectPropertyAssertion(..) => true,
            Axiom::HasKey(..) | Axiom::DlSafeRule(_) => false,
            Axiom::SameIndividual(_)
            | Axiom::DifferentIndividuals(_)
            | Axiom::DataPropertyAssertion(..)
            | Axiom::NegativeDataPropertyAssertion(..)
            | Axiom::DataPropertyRange(..)
            | Axiom::FunctionalDataProperty(_)
            | Axiom::SubDataPropertyOf(..)
            | Axiom::EquivalentDataProperties(_)
            | Axiom::DisjointDataProperties(_)
            | Axiom::DatatypeDefinition(..) => true,
        };
        if !safe {
            return None;
        }
    }
    Some(affected)
}

fn role_subsumed_by(source: &Ontology, sub: Role, sup: Role) -> bool {
    if sub == sup || matches!(sup, Role::Top) {
        return true;
    }
    let mut seen = BTreeSet::from([sub]);
    let mut queue = VecDeque::from([sub]);
    while let Some(current) = queue.pop_front() {
        let mut next = Vec::new();
        for (_, axiom) in source.axioms() {
            match axiom {
                Axiom::SubObjectPropertyOf(SubRoleExpression::Role(left), right)
                    if *left == current =>
                {
                    next.push(*right)
                }
                Axiom::EquivalentObjectProperties(roles) if roles.contains(&current) => {
                    next.extend(roles.iter().copied());
                }
                Axiom::InverseObjectProperties(left, right) => {
                    if *left == current {
                        next.push(right.invert());
                    }
                    if right.invert() == current {
                        next.push(*left);
                    }
                    if *right == current {
                        next.push(left.invert());
                    }
                    if left.invert() == current {
                        next.push(*right);
                    }
                }
                Axiom::SymmetricObjectProperty(actual) if *actual == current => {
                    next.push(actual.invert());
                }
                _ => {}
            }
        }
        for candidate in next {
            if candidate == sup {
                return true;
            }
            if seen.insert(candidate) {
                queue.push_back(candidate);
            }
        }
    }
    false
}

fn cached_role_subsumed_by(
    source: &Ontology,
    sub: Role,
    sup: Role,
    cache: &mut BTreeMap<(Role, Role), bool>,
) -> bool {
    if let Some(&result) = cache.get(&(sub, sup)) {
        return result;
    }
    let result = role_subsumed_by(source, sub, sup);
    cache.insert((sub, sup), result);
    result
}

fn named_role_successors(
    source: &Ontology,
    overlay_role: RoleName,
    overlay: &BTreeSet<(IndividualName, IndividualName)>,
    role: Role,
    subject: IndividualName,
) -> BTreeSet<IndividualName> {
    let mut adjacency = BTreeMap::<IndividualName, BTreeSet<IndividualName>>::new();
    for (_, axiom) in source.axioms() {
        let Axiom::ObjectPropertyAssertion(actual, left, right) = axiom else {
            continue;
        };
        if role_subsumed_by(source, *actual, role) {
            adjacency.entry(*left).or_default().insert(*right);
        }
        if role_subsumed_by(source, actual.invert(), role) {
            adjacency.entry(*right).or_default().insert(*left);
        }
    }
    for &(left, right) in overlay {
        let actual = Role::Atomic(overlay_role);
        if role_subsumed_by(source, actual, role) {
            adjacency.entry(left).or_default().insert(right);
        }
        if role_subsumed_by(source, actual.invert(), role) {
            adjacency.entry(right).or_default().insert(left);
        }
    }
    let transitive = source.axioms().any(
        |(_, axiom)| matches!(axiom, Axiom::TransitiveObjectProperty(actual) if *actual == role),
    );
    let mut result = adjacency.get(&subject).cloned().unwrap_or_default();
    if transitive {
        let mut queue: VecDeque<_> = result.iter().copied().collect();
        while let Some(current) = queue.pop_front() {
            if let Some(next) = adjacency.get(&current) {
                for &target in next {
                    if result.insert(target) {
                        queue.push_back(target);
                    }
                }
            }
        }
    }
    result
}

fn free_role_value(
    source: &Ontology,
    overlay_role: RoleName,
    overlay: &BTreeSet<(IndividualName, IndividualName)>,
    individual: IndividualName,
    concept: &Concept,
    token: Option<&CancellationToken>,
    visiting: &mut BTreeSet<(IndividualName, ConceptName)>,
    depth: usize,
) -> Result<bool, ReasonerError> {
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(ReasonerError::Cancelled);
    }
    if depth > 128 {
        return Ok(false);
    }
    match concept {
        Concept::Top => Ok(true),
        Concept::Bottom => Ok(false),
        Concept::Nominal(owner) => Ok(*owner == individual),
        Concept::Named(class) => {
            if checked_positive_instance(source, individual, concept, token, &mut BTreeSet::new())?
            {
                return Ok(true);
            }
            let Some(definition) = binary_named_definition(source, *class) else {
                return Ok(false);
            };
            if !visiting.insert((individual, *class)) {
                return Ok(false);
            }
            let result = free_role_value(
                source,
                overlay_role,
                overlay,
                individual,
                definition,
                token,
                visiting,
                depth + 1,
            );
            visiting.remove(&(individual, *class));
            result
        }
        Concept::Not(_) => {
            checked_positive_instance(source, individual, concept, token, &mut BTreeSet::new())
        }
        Concept::And(children) => {
            for child in children {
                if !free_role_value(
                    source,
                    overlay_role,
                    overlay,
                    individual,
                    child,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::Or(children) => {
            for child in children {
                if free_role_value(
                    source,
                    overlay_role,
                    overlay,
                    individual,
                    child,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Concept::Exists(role, filler) => {
            for target in named_role_successors(source, overlay_role, overlay, *role, individual) {
                if free_role_value(
                    source,
                    overlay_role,
                    overlay,
                    target,
                    filler,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Concept::Forall(role, filler) => {
            let Some(universe) = source.axioms().find_map(|(_, axiom)| {
                let Axiom::ObjectPropertyRange(actual, Concept::Named(range)) = axiom else {
                    return None;
                };
                (*actual == *role)
                    .then(|| finite_nominal_definition(source, *range))
                    .flatten()
            }) else {
                return Ok(false);
            };
            for target in universe {
                if !free_role_value(
                    source,
                    overlay_role,
                    overlay,
                    target,
                    filler,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::HasSelf(role) => {
            Ok(
                named_role_successors(source, overlay_role, overlay, *role, individual)
                    .contains(&individual),
            )
        }
        _ => checked_positive_instance(source, individual, concept, token, &mut BTreeSet::new()),
    }
}

#[allow(clippy::too_many_arguments)]
fn make_free_role_true(
    source: &Ontology,
    overlay_role: RoleName,
    overlay: &mut BTreeSet<(IndividualName, IndividualName)>,
    individual: IndividualName,
    concept: &Concept,
    preferred_away_from: &BTreeSet<IndividualName>,
    token: Option<&CancellationToken>,
    visiting: &mut BTreeSet<(IndividualName, ConceptName)>,
    depth: usize,
) -> Result<bool, ReasonerError> {
    if free_role_value(
        source,
        overlay_role,
        overlay,
        individual,
        concept,
        token,
        &mut BTreeSet::new(),
        depth,
    )? {
        return Ok(true);
    }
    if depth > 128 || overlay.len() >= MAX_FREE_ROLE_EXTENSION_EDGES {
        return Ok(false);
    }
    match concept {
        Concept::Named(class) => {
            let Some(definition) = binary_named_definition(source, *class) else {
                return Ok(false);
            };
            if !visiting.insert((individual, *class)) {
                return Ok(false);
            }
            let result = make_free_role_true(
                source,
                overlay_role,
                overlay,
                individual,
                definition,
                preferred_away_from,
                token,
                visiting,
                depth + 1,
            );
            visiting.remove(&(individual, *class));
            result
        }
        Concept::And(children) => {
            for child in children {
                if !make_free_role_true(
                    source,
                    overlay_role,
                    overlay,
                    individual,
                    child,
                    preferred_away_from,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::Or(children) => {
            let mut choices: Vec<_> = children.iter().collect();
            choices.sort_by_key(|child| concept_mentions_individuals(child, preferred_away_from));
            for child in choices {
                let mut trial = overlay.clone();
                if make_free_role_true(
                    source,
                    overlay_role,
                    &mut trial,
                    individual,
                    child,
                    preferred_away_from,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    *overlay = trial;
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Concept::Exists(role, filler) => {
            for target in named_role_successors(source, overlay_role, overlay, *role, individual) {
                let mut trial = overlay.clone();
                if make_free_role_true(
                    source,
                    overlay_role,
                    &mut trial,
                    target,
                    filler,
                    preferred_away_from,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    *overlay = trial;
                    return Ok(true);
                }
            }
            if *role != Role::Atomic(overlay_role) {
                return Ok(false);
            }
            let mut targets: Vec<_> = (0..source.interner().individual_count())
                .map(|raw| IndividualName::from_raw(raw as u32))
                .collect();
            targets.sort_by_key(|target| preferred_away_from.contains(target));
            for target in targets {
                let mut trial = overlay.clone();
                if make_free_role_true(
                    source,
                    overlay_role,
                    &mut trial,
                    target,
                    filler,
                    preferred_away_from,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    trial.insert((individual, target));
                    if trial.len() <= MAX_FREE_ROLE_EXTENSION_EDGES {
                        *overlay = trial;
                        return Ok(true);
                    }
                }
            }
            Ok(false)
        }
        Concept::Forall(role, filler) => {
            let Some(universe) = source.axioms().find_map(|(_, axiom)| {
                let Axiom::ObjectPropertyRange(actual, Concept::Named(range)) = axiom else {
                    return None;
                };
                (*actual == *role)
                    .then(|| finite_nominal_definition(source, *range))
                    .flatten()
            }) else {
                return Ok(false);
            };
            for target in universe {
                if !make_free_role_true(
                    source,
                    overlay_role,
                    overlay,
                    target,
                    filler,
                    preferred_away_from,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn free_role_endpoints_safe(
    source: &Ontology,
    role: RoleName,
    overlay: &BTreeSet<(IndividualName, IndividualName)>,
    token: Option<&CancellationToken>,
) -> Result<bool, ReasonerError> {
    for &(subject, object) in overlay {
        for (_, axiom) in source.axioms() {
            let required = match axiom {
                Axiom::ObjectPropertyDomain(Role::Atomic(actual), domain) if *actual == role => {
                    Some((subject, domain))
                }
                Axiom::ObjectPropertyRange(Role::Atomic(actual), range) if *actual == role => {
                    Some((object, range))
                }
                _ => None,
            };
            if let Some((individual, concept)) = required
                && !checked_positive_instance(
                    source,
                    individual,
                    concept,
                    token,
                    &mut BTreeSet::new(),
                )?
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn collect_definition_roles(
    source: &Ontology,
    concept: &Concept,
    roles: &mut BTreeSet<RoleName>,
    visiting: &mut BTreeSet<ConceptName>,
) {
    match concept {
        Concept::Named(class) => {
            if visiting.insert(*class) {
                if let Some(definition) = binary_named_definition(source, *class) {
                    collect_definition_roles(source, definition, roles, visiting);
                }
                visiting.remove(class);
            }
        }
        Concept::Not(inner) => collect_definition_roles(source, inner, roles, visiting),
        Concept::And(children) | Concept::Or(children) => {
            for child in children {
                collect_definition_roles(source, child, roles, visiting);
            }
        }
        Concept::Exists(role, filler)
        | Concept::Forall(role, filler)
        | Concept::AtLeast(_, role, filler)
        | Concept::AtMost(_, role, filler) => {
            if let Some(name) = role.name() {
                roles.insert(name);
            }
            collect_definition_roles(source, filler, roles, visiting);
        }
        Concept::HasSelf(role) => {
            if let Some(name) = role.name() {
                roles.insert(name);
            }
        }
        _ => {}
    }
}

type PositiveRoleOverlay = BTreeMap<RoleName, BTreeSet<(IndividualName, IndividualName)>>;

fn overlay_edge_count(overlay: &PositiveRoleOverlay) -> usize {
    overlay.values().map(BTreeSet::len).sum()
}

fn concept_mentions_roles(concept: &Concept, roles: &BTreeSet<RoleName>) -> bool {
    roles
        .iter()
        .any(|role| concept_mentions_role(concept, *role))
}

fn collect_role_family(source: &Ontology, seeds: &BTreeSet<RoleName>) -> BTreeSet<RoleName> {
    let mut family = seeds.clone();
    loop {
        let mut changed = false;
        for (_, axiom) in source.axioms() {
            match axiom {
                Axiom::SubObjectPropertyOf(sub, sup) => {
                    let mut names = Vec::new();
                    match sub {
                        SubRoleExpression::Role(role) => names.extend(role.name()),
                        SubRoleExpression::Chain(chain) => {
                            names.extend(chain.iter().filter_map(|role| role.name()));
                        }
                    }
                    names.extend(sup.name());
                    if names.iter().any(|name| family.contains(name)) {
                        for name in names {
                            changed |= family.insert(name);
                        }
                    }
                }
                Axiom::EquivalentObjectProperties(roles)
                | Axiom::DisjointObjectProperties(roles) => {
                    let names: Vec<_> = roles.iter().filter_map(|role| role.name()).collect();
                    if names.iter().any(|name| family.contains(name)) {
                        for name in names {
                            changed |= family.insert(name);
                        }
                    }
                }
                Axiom::InverseObjectProperties(left, right) => {
                    let names: Vec<_> = [left.name(), right.name()].into_iter().flatten().collect();
                    if names.iter().any(|name| family.contains(name)) {
                        for name in names {
                            changed |= family.insert(name);
                        }
                    }
                }
                _ => {}
            }
        }
        if !changed {
            return family;
        }
    }
}

fn collect_role_family_affected_classes(
    source: &Ontology,
    roles: &BTreeSet<RoleName>,
) -> Option<BTreeSet<ConceptName>> {
    let mut affected = BTreeSet::new();
    loop {
        let mut changed = false;
        for raw in 0..source.interner().concept_count() {
            let class = ConceptName::from_raw(raw as u32);
            let Some(definition) = binary_named_definition(source, class) else {
                continue;
            };
            if concept_mentions_roles(definition, roles)
                || concept_mentions_classes(definition, &affected)
            {
                changed |= affected.insert(class);
            }
        }
        if !changed {
            break;
        }
    }
    if affected.is_empty() {
        return None;
    }
    let mut remaining = affected.clone();
    while !remaining.is_empty() {
        let ready = remaining.iter().copied().find(|class| {
            binary_named_definition(source, *class).is_some_and(|definition| {
                let mut dependencies = remaining.clone();
                dependencies.remove(class);
                !concept_mentions_classes(definition, &dependencies)
                    && !concept_mentions_classes(definition, &BTreeSet::from([*class]))
            })
        });
        remaining.remove(&ready?);
    }
    Some(affected)
}

fn range_guards_forall(source: &Ontology, role: Role, filler: &Concept) -> bool {
    source.axioms().any(|(_, axiom)| {
        matches!(axiom, Axiom::ObjectPropertyRange(actual, range)
            if *actual == role && range == filler)
    })
}

fn role_family_rhs_preserved(
    source: &Ontology,
    concept: &Concept,
    roles: &BTreeSet<RoleName>,
    positive: bool,
) -> bool {
    match concept {
        Concept::Not(inner) => role_family_rhs_preserved(source, inner, roles, !positive),
        Concept::And(children) | Concept::Or(children) => children
            .iter()
            .all(|child| role_family_rhs_preserved(source, child, roles, positive)),
        Concept::Exists(role, filler) | Concept::AtLeast(_, role, filler) => {
            (role.name().is_none_or(|name| !roles.contains(&name)) || positive)
                && role_family_rhs_preserved(source, filler, roles, positive)
        }
        Concept::Forall(role, filler) => {
            (role.name().is_none_or(|name| !roles.contains(&name))
                || (positive && range_guards_forall(source, *role, filler)))
                && role_family_rhs_preserved(source, filler, roles, positive)
        }
        Concept::AtMost(_, role, filler) => {
            role.name().is_none_or(|name| !roles.contains(&name))
                && role_family_rhs_preserved(source, filler, roles, !positive)
        }
        Concept::HasSelf(role) => role.name().is_none_or(|name| !roles.contains(&name)) || positive,
        _ => true,
    }
}

fn role_family_growth_preserved_classes(
    source: &Ontology,
    roles: &BTreeSet<RoleName>,
    affected: &BTreeSet<ConceptName>,
) -> BTreeSet<ConceptName> {
    let mut preserved = BTreeSet::new();
    loop {
        let mut changed = false;
        let not_preserved: BTreeSet<_> = affected.difference(&preserved).copied().collect();
        for &class in &not_preserved {
            let Some(definition) = binary_named_definition(source, class) else {
                continue;
            };
            if !concept_mentions_classes(definition, &not_preserved)
                && class_occurrences_positive(definition, &preserved, true)
                && role_family_rhs_preserved(source, definition, roles, true)
            {
                changed |= preserved.insert(class);
            }
        }
        if !changed {
            return preserved;
        }
    }
}

fn positive_role_family_source_safe(
    source: &Ontology,
    roles: &BTreeSet<RoleName>,
    target: ConceptName,
) -> Option<BTreeSet<ConceptName>> {
    let affected = collect_role_family_affected_classes(source, roles)?;
    if !affected.contains(&target) {
        return None;
    }
    // Reinterpreting a class can satisfy one acyclic binary definition. A
    // second definition would impose an independent equality that this model
    // transformation has not proved, so decline the entire family.
    if affected
        .iter()
        .any(|class| binary_named_definition_count(source, *class) != 1)
    {
        return None;
    }
    let preserved = role_family_growth_preserved_classes(source, roles, &affected);
    let unstable: BTreeSet<_> = affected.difference(&preserved).copied().collect();
    let rhs_preserved = |concept: &Concept| {
        role_family_rhs_preserved(source, concept, roles, true)
            && !concept_mentions_classes(concept, &unstable)
            && class_occurrences_positive(concept, &preserved, true)
    };
    for (_, axiom) in source.axioms() {
        let safe = match axiom {
            Axiom::SubClassOf(left, right) => {
                !concept_mentions_roles(left, roles)
                    && (!concept_mentions_classes(left, &affected)
                        || matches!(left, Concept::Named(class)
                            if affected.contains(class)
                                && binary_named_definition(source, *class)
                                    .is_some_and(|definition| definition_contains_conjunct(definition, right))))
                    && rhs_preserved(right)
            }
            Axiom::EquivalentClasses(expressions) => {
                let owners: Vec<_> = expressions
                    .iter()
                    .filter_map(|expression| match expression {
                        Concept::Named(class) if affected.contains(class) => Some(*class),
                        _ => None,
                    })
                    .collect();
                if expressions.iter().any(|expression| {
                    concept_mentions_roles(expression, roles)
                        || concept_mentions_classes(expression, &affected)
                }) {
                    owners.len() == 1 && expressions.len() == 2
                } else {
                    true
                }
            }
            Axiom::DisjointClasses(expressions) => !expressions.iter().any(|expression| {
                concept_mentions_roles(expression, roles)
                    || concept_mentions_classes(expression, &affected)
            }),
            Axiom::SubObjectPropertyOf(sub, sup) => {
                let mut names = Vec::new();
                match sub {
                    SubRoleExpression::Role(role) => names.extend(role.name()),
                    SubRoleExpression::Chain(chain) => {
                        if chain.len() != 1 {
                            return None;
                        }
                        names.extend(chain.iter().filter_map(|role| role.name()));
                    }
                }
                names.extend(sup.name());
                !names.iter().any(|name| roles.contains(name))
                    || names.iter().all(|name| roles.contains(name))
            }
            Axiom::EquivalentObjectProperties(members) => {
                let names: Vec<_> = members.iter().filter_map(|role| role.name()).collect();
                !names.iter().any(|name| roles.contains(name))
                    || names.iter().all(|name| roles.contains(name))
            }
            Axiom::InverseObjectProperties(left, right) => {
                let names: Vec<_> = [left.name(), right.name()].into_iter().flatten().collect();
                !names.iter().any(|name| roles.contains(name))
                    || names.iter().all(|name| roles.contains(name))
            }
            Axiom::TransitiveObjectProperty(role) => {
                role.name().is_none_or(|name| roles.contains(&name))
            }
            Axiom::DisjointObjectProperties(members) => !members
                .iter()
                .filter_map(|role| role.name())
                .any(|name| roles.contains(&name)),
            Axiom::FunctionalObjectProperty(role)
            | Axiom::InverseFunctionalObjectProperty(role)
            | Axiom::ReflexiveObjectProperty(role)
            | Axiom::IrreflexiveObjectProperty(role)
            | Axiom::SymmetricObjectProperty(role)
            | Axiom::AsymmetricObjectProperty(role) => {
                role.name().is_none_or(|name| !roles.contains(&name))
            }
            Axiom::ObjectPropertyDomain(_, concept)
            | Axiom::ObjectPropertyRange(_, concept)
            | Axiom::DataPropertyDomain(_, concept)
            | Axiom::ClassAssertion(concept, _) => rhs_preserved(concept),
            // Negative role assertions constrain individual ordered pairs,
            // not the role globally.  The concrete overlay is checked below
            // after hierarchy, inverse, and transitive closure have been
            // applied, so an unrelated negative edge is safe to preserve.
            Axiom::NegativeObjectPropertyAssertion(..) => true,
            Axiom::HasKey(concept, object_roles, _) => {
                !concept_mentions_roles(concept, roles)
                    && !concept_mentions_classes(concept, &affected)
                    && object_roles
                        .iter()
                        .filter_map(|role| role.name())
                        .all(|name| !roles.contains(&name))
            }
            Axiom::DlSafeRule(_) => false,
            _ => true,
        };
        if !safe {
            return None;
        }
    }
    Some(affected)
}

fn role_family_successors(
    source: &Ontology,
    overlay: &PositiveRoleOverlay,
    role: Role,
    subject: IndividualName,
) -> BTreeSet<IndividualName> {
    role_family_successors_cached(source, overlay, role, subject, &mut BTreeMap::new())
}

fn role_family_successors_cached(
    source: &Ontology,
    overlay: &PositiveRoleOverlay,
    role: Role,
    subject: IndividualName,
    role_subsumption: &mut BTreeMap<(Role, Role), bool>,
) -> BTreeSet<IndividualName> {
    let mut adjacency = BTreeMap::<IndividualName, BTreeSet<IndividualName>>::new();
    for (_, axiom) in source.axioms() {
        let Axiom::ObjectPropertyAssertion(actual, left, right) = axiom else {
            continue;
        };
        if cached_role_subsumed_by(source, *actual, role, role_subsumption) {
            adjacency.entry(*left).or_default().insert(*right);
        }
        if cached_role_subsumed_by(source, actual.invert(), role, role_subsumption) {
            adjacency.entry(*right).or_default().insert(*left);
        }
    }
    for (&name, edges) in overlay {
        let actual = Role::Atomic(name);
        for &(left, right) in edges {
            if cached_role_subsumed_by(source, actual, role, role_subsumption) {
                adjacency.entry(left).or_default().insert(right);
            }
            if cached_role_subsumed_by(source, actual.invert(), role, role_subsumption) {
                adjacency.entry(right).or_default().insert(left);
            }
        }
    }
    let transitive = source.axioms().any(
        |(_, axiom)| matches!(axiom, Axiom::TransitiveObjectProperty(actual) if *actual == role),
    );
    let mut result = adjacency.get(&subject).cloned().unwrap_or_default();
    if transitive {
        let mut queue: VecDeque<_> = result.iter().copied().collect();
        while let Some(current) = queue.pop_front() {
            if let Some(next) = adjacency.get(&current) {
                for &target in next {
                    if result.insert(target) {
                        queue.push_back(target);
                    }
                }
            }
        }
    }
    result
}

#[allow(clippy::too_many_arguments)]
fn role_family_value(
    source: &Ontology,
    overlay: &PositiveRoleOverlay,
    individual: IndividualName,
    concept: &Concept,
    token: Option<&CancellationToken>,
    visiting: &mut BTreeSet<(IndividualName, ConceptName)>,
    depth: usize,
) -> Result<bool, ReasonerError> {
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(ReasonerError::Cancelled);
    }
    if depth > 128 {
        return Ok(false);
    }
    match concept {
        Concept::Top => Ok(true),
        Concept::Bottom => Ok(false),
        Concept::Nominal(owner) => Ok(*owner == individual),
        Concept::Named(class) => {
            if checked_positive_instance(source, individual, concept, token, &mut BTreeSet::new())?
            {
                return Ok(true);
            }
            let Some(definition) = binary_named_definition(source, *class) else {
                return Ok(false);
            };
            if !visiting.insert((individual, *class)) {
                return Ok(false);
            }
            let value = role_family_value(
                source,
                overlay,
                individual,
                definition,
                token,
                visiting,
                depth + 1,
            );
            visiting.remove(&(individual, *class));
            value
        }
        Concept::Not(_) => {
            checked_positive_instance(source, individual, concept, token, &mut BTreeSet::new())
        }
        Concept::And(children) => {
            for child in children {
                if !role_family_value(
                    source,
                    overlay,
                    individual,
                    child,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::Or(children) => {
            for child in children {
                if role_family_value(
                    source,
                    overlay,
                    individual,
                    child,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Concept::Exists(role, filler) => {
            for target in role_family_successors(source, overlay, *role, individual) {
                if role_family_value(source, overlay, target, filler, token, visiting, depth + 1)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Concept::Forall(role, filler) => {
            let Some(universe) = source.axioms().find_map(|(_, axiom)| {
                let Axiom::ObjectPropertyRange(actual, Concept::Named(range)) = axiom else {
                    return None;
                };
                (*actual == *role)
                    .then(|| finite_nominal_definition(source, *range))
                    .flatten()
            }) else {
                return Ok(false);
            };
            for target in universe {
                if !role_family_value(source, overlay, target, filler, token, visiting, depth + 1)?
                {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::HasSelf(role) => {
            Ok(role_family_successors(source, overlay, *role, individual).contains(&individual))
        }
        _ => checked_positive_instance(source, individual, concept, token, &mut BTreeSet::new()),
    }
}

#[allow(clippy::too_many_arguments)]
fn make_role_family_true(
    source: &Ontology,
    overlay: &mut PositiveRoleOverlay,
    individual: IndividualName,
    concept: &Concept,
    token: Option<&CancellationToken>,
    visiting: &mut BTreeSet<(IndividualName, ConceptName)>,
    depth: usize,
) -> Result<bool, ReasonerError> {
    if role_family_value(
        source,
        overlay,
        individual,
        concept,
        token,
        &mut BTreeSet::new(),
        depth,
    )? {
        return Ok(true);
    }
    if depth > 128 || overlay_edge_count(overlay) >= MAX_FREE_ROLE_EXTENSION_EDGES {
        return Ok(false);
    }
    match concept {
        Concept::Named(class) => {
            let Some(definition) = binary_named_definition(source, *class) else {
                return Ok(false);
            };
            if !visiting.insert((individual, *class)) {
                return Ok(false);
            }
            let result = make_role_family_true(
                source,
                overlay,
                individual,
                definition,
                token,
                visiting,
                depth + 1,
            );
            visiting.remove(&(individual, *class));
            result
        }
        Concept::And(children) => {
            for child in children {
                if !make_role_family_true(
                    source,
                    overlay,
                    individual,
                    child,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Concept::Or(children) => {
            for child in children {
                let mut trial = overlay.clone();
                if make_role_family_true(
                    source,
                    &mut trial,
                    individual,
                    child,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    *overlay = trial;
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Concept::Exists(role, filler) => {
            for target in role_family_successors(source, overlay, *role, individual) {
                let mut trial = overlay.clone();
                if make_role_family_true(
                    source,
                    &mut trial,
                    target,
                    filler,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    *overlay = trial;
                    return Ok(true);
                }
            }
            let Role::Atomic(role) = role else {
                return Ok(false);
            };
            for raw in 0..source.interner().individual_count() {
                let target = IndividualName::from_raw(raw as u32);
                let mut trial = overlay.clone();
                if make_role_family_true(
                    source,
                    &mut trial,
                    target,
                    filler,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    trial.entry(*role).or_default().insert((individual, target));
                    if overlay_edge_count(&trial) <= MAX_FREE_ROLE_EXTENSION_EDGES {
                        *overlay = trial;
                        return Ok(true);
                    }
                }
            }
            Ok(false)
        }
        Concept::Forall(role, filler) => {
            let Some(universe) = source.axioms().find_map(|(_, axiom)| {
                let Axiom::ObjectPropertyRange(actual, Concept::Named(range)) = axiom else {
                    return None;
                };
                (*actual == *role)
                    .then(|| finite_nominal_definition(source, *range))
                    .flatten()
            }) else {
                return Ok(false);
            };
            for target in universe {
                if !make_role_family_true(
                    source,
                    overlay,
                    target,
                    filler,
                    token,
                    visiting,
                    depth + 1,
                )? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn role_family_endpoints_safe(
    source: &Ontology,
    overlay: &PositiveRoleOverlay,
    token: Option<&CancellationToken>,
) -> Result<bool, ReasonerError> {
    // Check the completed role-family relation rather than rejecting every
    // source ontology that contains a negative assertion on a related role.
    // This catches direct conflicts as well as conflicts introduced through
    // subroles, inverses, or transitive closure.
    let mut role_subsumption = BTreeMap::new();
    for (_, axiom) in source.axioms() {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let Axiom::NegativeObjectPropertyAssertion(role, subject, object) = axiom else {
            continue;
        };
        if role_family_successors_cached(source, overlay, *role, *subject, &mut role_subsumption)
            .contains(object)
        {
            return Ok(false);
        }
    }
    for (&role, edges) in overlay {
        for &(subject, object) in edges {
            for (_, axiom) in source.axioms() {
                let required = match axiom {
                    Axiom::ObjectPropertyDomain(actual, domain)
                        if cached_role_subsumed_by(
                            source,
                            Role::Atomic(role),
                            *actual,
                            &mut role_subsumption,
                        ) =>
                    {
                        Some((subject, domain))
                    }
                    Axiom::ObjectPropertyRange(actual, range)
                        if cached_role_subsumed_by(
                            source,
                            Role::Atomic(role),
                            *actual,
                            &mut role_subsumption,
                        ) =>
                    {
                        Some((object, range))
                    }
                    Axiom::ObjectPropertyDomain(actual, domain)
                        if cached_role_subsumed_by(
                            source,
                            Role::Inverse(role),
                            *actual,
                            &mut role_subsumption,
                        ) =>
                    {
                        Some((object, domain))
                    }
                    Axiom::ObjectPropertyRange(actual, range)
                        if cached_role_subsumed_by(
                            source,
                            Role::Inverse(role),
                            *actual,
                            &mut role_subsumption,
                        ) =>
                    {
                        Some((subject, range))
                    }
                    _ => None,
                };
                if let Some((individual, concept)) = required
                    && !checked_positive_instance(
                        source,
                        individual,
                        concept,
                        token,
                        &mut BTreeSet::new(),
                    )?
                {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

fn anchored_role_in_concept_safe(concept: &Concept, anchor: RoleName) -> bool {
    match concept {
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::Nominal(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => true,
        Concept::Not(inner) => anchored_role_in_concept_safe(inner, anchor),
        Concept::And(children) | Concept::Or(children) => children
            .iter()
            .all(|child| anchored_role_in_concept_safe(child, anchor)),
        Concept::Exists(role, filler)
        | Concept::Forall(role, filler)
        | Concept::AtLeast(_, role, filler)
        | Concept::AtMost(_, role, filler) => {
            !matches!(role, Role::Top)
                && !matches!(role, Role::Inverse(name) if *name == anchor)
                && anchored_role_in_concept_safe(filler, anchor)
        }
        Concept::HasSelf(role) => {
            !matches!(role, Role::Top) && !matches!(role, Role::Inverse(name) if *name == anchor)
        }
    }
}

fn role_is_top_or_anchor(role: Role, anchor: RoleName) -> bool {
    matches!(role, Role::Top) || role.name() == Some(anchor)
}

fn anchored_source_safe(source: &Ontology, anchor: RoleName) -> bool {
    source.axioms().all(|(_, axiom)| match axiom {
        Axiom::SubClassOf(left, right) => {
            anchored_role_in_concept_safe(left, anchor)
                && anchored_role_in_concept_safe(right, anchor)
        }
        Axiom::EquivalentClasses(expressions) | Axiom::DisjointClasses(expressions) => expressions
            .iter()
            .all(|expression| anchored_role_in_concept_safe(expression, anchor)),
        Axiom::SubObjectPropertyOf(sub, sup) => {
            let sub_safe = match sub {
                SubRoleExpression::Role(role) => !role_is_top_or_anchor(*role, anchor),
                SubRoleExpression::Chain(roles) => roles
                    .iter()
                    .all(|role| !role_is_top_or_anchor(*role, anchor)),
            };
            sub_safe && !role_is_top_or_anchor(*sup, anchor)
        }
        Axiom::EquivalentObjectProperties(roles) | Axiom::DisjointObjectProperties(roles) => roles
            .iter()
            .all(|role| !role_is_top_or_anchor(*role, anchor)),
        Axiom::InverseObjectProperties(left, right) => {
            !role_is_top_or_anchor(*left, anchor) && !role_is_top_or_anchor(*right, anchor)
        }
        Axiom::ObjectPropertyDomain(role, concept) | Axiom::ObjectPropertyRange(role, concept) => {
            !matches!(role, Role::Top)
                && !matches!(role, Role::Inverse(name) if *name == anchor)
                && anchored_role_in_concept_safe(concept, anchor)
        }
        Axiom::FunctionalObjectProperty(role)
        | Axiom::InverseFunctionalObjectProperty(role)
        | Axiom::IrreflexiveObjectProperty(role)
        | Axiom::SymmetricObjectProperty(role)
        | Axiom::AsymmetricObjectProperty(role)
        | Axiom::TransitiveObjectProperty(role) => !role_is_top_or_anchor(*role, anchor),
        // Any fresh domain point would require a self-edge for every reflexive
        // role, which this one-subject construction deliberately does not add.
        Axiom::ReflexiveObjectProperty(_) => false,
        Axiom::ClassAssertion(concept, _) | Axiom::DataPropertyDomain(_, concept) => {
            anchored_role_in_concept_safe(concept, anchor)
        }
        Axiom::ObjectPropertyAssertion(role, ..)
        | Axiom::NegativeObjectPropertyAssertion(role, ..) => !matches!(role, Role::Top),
        Axiom::HasKey(concept, roles, _) => {
            anchored_role_in_concept_safe(concept, anchor)
                && roles
                    .iter()
                    .all(|role| !role_is_top_or_anchor(*role, anchor))
        }
        Axiom::SameIndividual(_)
        | Axiom::DifferentIndividuals(_)
        | Axiom::DataPropertyAssertion(..)
        | Axiom::NegativeDataPropertyAssertion(..)
        | Axiom::DataPropertyRange(..)
        | Axiom::FunctionalDataProperty(_)
        | Axiom::SubDataPropertyOf(..)
        | Axiom::EquivalentDataProperties(_)
        | Axiom::DisjointDataProperties(_)
        | Axiom::DatatypeDefinition(..)
        | Axiom::DlSafeRule(_) => true,
    })
}

fn checked_existing_exact(
    source: &Ontology,
    individual: IndividualName,
    concept: &Concept,
    token: Option<&CancellationToken>,
    depth: usize,
) -> Result<Option<bool>, ReasonerError> {
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(ReasonerError::Cancelled);
    }
    if depth > 128 {
        return Ok(None);
    }
    match concept {
        Concept::Top => Ok(Some(true)),
        Concept::Bottom => Ok(Some(false)),
        Concept::Nominal(owner) => Ok(Some(*owner == individual)),
        Concept::Named(class) => {
            if checked_positive_instance(source, individual, concept, token, &mut BTreeSet::new())?
            {
                return Ok(Some(true));
            }
            Ok(finite_nominal_definition(source, *class)
                .map(|individuals| individuals.contains(&individual)))
        }
        Concept::Not(inner) => {
            Ok(
                checked_existing_exact(source, individual, inner, token, depth + 1)?
                    .map(|value| !value),
            )
        }
        Concept::And(children) => {
            let mut unknown = false;
            for child in children {
                match checked_existing_exact(source, individual, child, token, depth + 1)? {
                    Some(false) => return Ok(Some(false)),
                    Some(true) => {}
                    None => unknown = true,
                }
            }
            Ok((!unknown).then_some(true))
        }
        Concept::Or(children) => {
            let mut unknown = false;
            for child in children {
                match checked_existing_exact(source, individual, child, token, depth + 1)? {
                    Some(true) => return Ok(Some(true)),
                    Some(false) => {}
                    None => unknown = true,
                }
            }
            Ok((!unknown).then_some(false))
        }
        _ => Ok(None),
    }
}

fn anchored_fresh_value(
    source: &Ontology,
    classes: &BTreeSet<ConceptName>,
    anchor: RoleName,
    targets: &[IndividualName],
    concept: &Concept,
    token: Option<&CancellationToken>,
    depth: usize,
) -> Result<Option<bool>, ReasonerError> {
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(ReasonerError::Cancelled);
    }
    if depth > 128 {
        return Ok(None);
    }
    match concept {
        Concept::Top => Ok(Some(true)),
        Concept::Bottom | Concept::Nominal(_) => Ok(Some(false)),
        Concept::Named(class) => Ok(Some(classes.contains(class))),
        Concept::Not(inner) => {
            Ok(
                anchored_fresh_value(source, classes, anchor, targets, inner, token, depth + 1)?
                    .map(|value| !value),
            )
        }
        Concept::And(children) => {
            let mut unknown = false;
            for child in children {
                match anchored_fresh_value(
                    source,
                    classes,
                    anchor,
                    targets,
                    child,
                    token,
                    depth + 1,
                )? {
                    Some(false) => return Ok(Some(false)),
                    Some(true) => {}
                    None => unknown = true,
                }
            }
            Ok((!unknown).then_some(true))
        }
        Concept::Or(children) => {
            let mut unknown = false;
            for child in children {
                match anchored_fresh_value(
                    source,
                    classes,
                    anchor,
                    targets,
                    child,
                    token,
                    depth + 1,
                )? {
                    Some(true) => return Ok(Some(true)),
                    Some(false) => {}
                    None => unknown = true,
                }
            }
            Ok((!unknown).then_some(false))
        }
        Concept::Exists(role, filler)
        | Concept::Forall(role, filler)
        | Concept::AtLeast(_, role, filler)
        | Concept::AtMost(_, role, filler) => {
            if matches!(role, Role::Top) {
                return Ok(None);
            }
            let count = if *role == Role::Atomic(anchor) {
                let mut count = 0_usize;
                for target in targets {
                    match checked_existing_exact(source, *target, filler, token, depth + 1)? {
                        Some(true) => count += 1,
                        Some(false) => {}
                        None => return Ok(None),
                    }
                }
                count
            } else {
                0
            };
            Ok(Some(match concept {
                Concept::Exists(..) => count > 0,
                Concept::Forall(..) => count == targets.len() || *role != Role::Atomic(anchor),
                Concept::AtLeast(bound, ..) => count >= *bound as usize,
                Concept::AtMost(bound, ..) => count <= *bound as usize,
                _ => unreachable!(),
            }))
        }
        Concept::HasSelf(role) => {
            if matches!(role, Role::Top) {
                Ok(None)
            } else {
                Ok(Some(false))
            }
        }
        Concept::DataSomeValuesFrom(..) | Concept::DataHasValue(..) => Ok(Some(false)),
        Concept::DataAllValuesFrom(..) | Concept::DataMaxCardinality(..) => Ok(Some(true)),
        Concept::DataMinCardinality(bound, ..) => Ok(Some(*bound == 0)),
    }
}

fn make_anchored_fresh_true(
    source: &Ontology,
    classes: &mut BTreeSet<ConceptName>,
    anchor: RoleName,
    targets: &[IndividualName],
    concept: &Concept,
    token: Option<&CancellationToken>,
    depth: usize,
) -> Result<bool, ReasonerError> {
    match anchored_fresh_value(source, classes, anchor, targets, concept, token, depth)? {
        Some(true) => return Ok(false),
        Some(false) => {}
        None => return Ok(false),
    }
    if depth > 128 {
        return Ok(false);
    }
    match concept {
        Concept::Named(class) => Ok(classes.insert(*class)),
        Concept::And(children) => {
            let mut changed = false;
            for child in children {
                let child_changed = make_anchored_fresh_true(
                    source,
                    classes,
                    anchor,
                    targets,
                    child,
                    token,
                    depth + 1,
                )?;
                if !child_changed
                    && anchored_fresh_value(
                        source,
                        classes,
                        anchor,
                        targets,
                        child,
                        token,
                        depth + 1,
                    )? != Some(true)
                {
                    return Ok(false);
                }
                changed |= child_changed;
            }
            Ok(changed)
        }
        Concept::Or(children) => {
            for child in children {
                let mut trial = classes.clone();
                let changed = make_anchored_fresh_true(
                    source,
                    &mut trial,
                    anchor,
                    targets,
                    child,
                    token,
                    depth + 1,
                )?;
                if anchored_fresh_value(source, &trial, anchor, targets, child, token, depth + 1)?
                    == Some(true)
                {
                    *classes = trial;
                    return Ok(changed);
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

fn close_anchored_fresh_type(
    source: &Ontology,
    class: ConceptName,
    anchor: RoleName,
    targets: &[IndividualName],
    token: Option<&CancellationToken>,
) -> Result<Option<BTreeSet<ConceptName>>, ReasonerError> {
    let mut classes = BTreeSet::from([class]);
    for _ in 0..=source.interner().concept_count() {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let mut changed = false;
        for (_, axiom) in source.axioms() {
            match axiom {
                Axiom::SubClassOf(left, right) => {
                    let Some(left) =
                        anchored_fresh_value(source, &classes, anchor, targets, left, token, 0)?
                    else {
                        return Ok(None);
                    };
                    if !left {
                        continue;
                    }
                    let Some(right_value) =
                        anchored_fresh_value(source, &classes, anchor, targets, right, token, 0)?
                    else {
                        return Ok(None);
                    };
                    if !right_value {
                        let added = make_anchored_fresh_true(
                            source,
                            &mut classes,
                            anchor,
                            targets,
                            right,
                            token,
                            0,
                        )?;
                        if !added
                            && anchored_fresh_value(
                                source, &classes, anchor, targets, right, token, 0,
                            )? != Some(true)
                        {
                            return Ok(None);
                        }
                        changed |= added;
                    }
                }
                Axiom::EquivalentClasses(expressions) => {
                    let mut values = Vec::with_capacity(expressions.len());
                    for expression in expressions {
                        let Some(value) = anchored_fresh_value(
                            source, &classes, anchor, targets, expression, token, 0,
                        )?
                        else {
                            return Ok(None);
                        };
                        values.push(value);
                    }
                    if values.iter().any(|value| *value) {
                        for (expression, value) in expressions.iter().zip(values) {
                            if value {
                                continue;
                            }
                            let added = make_anchored_fresh_true(
                                source,
                                &mut classes,
                                anchor,
                                targets,
                                expression,
                                token,
                                0,
                            )?;
                            if !added
                                && anchored_fresh_value(
                                    source, &classes, anchor, targets, expression, token, 0,
                                )? != Some(true)
                            {
                                return Ok(None);
                            }
                            changed |= added;
                        }
                    }
                }
                Axiom::ObjectPropertyDomain(Role::Atomic(role), domain)
                    if *role == anchor && !targets.is_empty() =>
                {
                    let added = make_anchored_fresh_true(
                        source,
                        &mut classes,
                        anchor,
                        targets,
                        domain,
                        token,
                        0,
                    )?;
                    if !added
                        && anchored_fresh_value(
                            source, &classes, anchor, targets, domain, token, 0,
                        )? != Some(true)
                    {
                        return Ok(None);
                    }
                    changed |= added;
                }
                _ => {}
            }
        }
        if !changed {
            return Ok(Some(classes));
        }
    }
    Ok(None)
}

fn verify_anchored_fresh_type(
    source: &Ontology,
    classes: &BTreeSet<ConceptName>,
    anchor: RoleName,
    targets: &[IndividualName],
    token: Option<&CancellationToken>,
) -> Result<bool, ReasonerError> {
    for (_, axiom) in source.axioms() {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        match axiom {
            Axiom::SubClassOf(left, right) => {
                let Some(left) =
                    anchored_fresh_value(source, classes, anchor, targets, left, token, 0)?
                else {
                    return Ok(false);
                };
                if !left {
                    continue;
                }
                let Some(right) =
                    anchored_fresh_value(source, classes, anchor, targets, right, token, 0)?
                else {
                    return Ok(false);
                };
                if !right {
                    return Ok(false);
                }
            }
            Axiom::EquivalentClasses(expressions) => {
                let mut expected = None;
                for expression in expressions {
                    let Some(value) = anchored_fresh_value(
                        source, classes, anchor, targets, expression, token, 0,
                    )?
                    else {
                        return Ok(false);
                    };
                    if expected.replace(value).is_some_and(|prior| prior != value) {
                        return Ok(false);
                    }
                }
            }
            Axiom::DisjointClasses(expressions) => {
                let mut count = 0_usize;
                for expression in expressions {
                    let Some(value) = anchored_fresh_value(
                        source, classes, anchor, targets, expression, token, 0,
                    )?
                    else {
                        return Ok(false);
                    };
                    count += usize::from(value);
                }
                if count > 1 {
                    return Ok(false);
                }
            }
            Axiom::ObjectPropertyDomain(Role::Atomic(role), domain)
                if *role == anchor && !targets.is_empty() =>
            {
                if anchored_fresh_value(source, classes, anchor, targets, domain, token, 0)?
                    != Some(true)
                {
                    return Ok(false);
                }
            }
            Axiom::ObjectPropertyRange(Role::Atomic(role), range) if *role == anchor => {
                for target in targets {
                    if checked_existing_exact(source, *target, range, token, 0)? != Some(true) {
                        return Ok(false);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(true)
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct InstanceOrbitStats {
    pub enabled: bool,
    pub queries: u64,
    pub hits: u64,
    pub frontier_runs: u64,
    pub candidates: u64,
    pub verified_swaps: u64,
    pub derived_facts: u64,
    pub frontier_bytes: usize,
    pub verification_work: u64,
    pub verification_bytes: usize,
    pub budget_misses: u64,
    pub rejected_swaps: usize,
    pub cancellations: u64,
    pub skips: u64,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SymmetryQueryStats {
    pub queries: u64,
    pub verification_work: u64,
    pub verification_bytes: usize,
    pub budget_misses: u64,
    pub cancellations: u64,
    pub verified_full_swaps: usize,
    pub rejected_full_swaps: usize,
    pub verified_schema_swaps: usize,
    pub rejected_schema_swaps: usize,
    pub assertion_index_axioms: usize,
    pub assertion_index_entries: usize,
    pub assertion_index_truncated: bool,
    pub cache_limit_per_kind: usize,
    pub cache_admission_skips: u64,
    pub retained_index_bytes: usize,
}

#[derive(Debug)]
struct CheckedInstanceDenials {
    source: Arc<Ontology>,
    concepts: usize,
    individuals: usize,
    words: usize,
    denied: Vec<u64>,
}

impl CheckedInstanceDenials {
    fn new(source: &Arc<Ontology>) -> Option<Self> {
        let concepts = source.interner().concept_count();
        let individuals = source.interner().individual_count();
        if concepts == 0
            || individuals == 0
            || concepts > MAX_INSTANCE_FRONTIER_CONCEPTS
            || individuals > MAX_INSTANCE_FRONTIER_INDIVIDUALS
        {
            return None;
        }
        let words = concepts.div_ceil(64);
        let slots = individuals.checked_mul(words)?;
        let bytes = size_of::<Self>().checked_add(slots.checked_mul(size_of::<u64>())?)?;
        if bytes > MAX_INSTANCE_FRONTIER_BYTES {
            return None;
        }
        let mut denied = Vec::new();
        denied.try_reserve_exact(slots).ok()?;
        denied.resize(slots, 0);
        let facts = Self {
            source: Arc::clone(source),
            concepts,
            individuals,
            words,
            denied,
        };
        (facts.bytes() <= MAX_INSTANCE_FRONTIER_BYTES).then_some(facts)
    }

    fn observe_swap(&mut self, left: ConceptName, right: ConceptName) -> u64 {
        let mut added = 0;
        for individual in 0..self.individuals {
            for class in [left, right] {
                let class = class.as_u32() as usize;
                if class >= self.concepts {
                    continue;
                }
                let slot = individual * self.words + class / 64;
                let bit = 1 << (class % 64);
                if self.denied[slot] & bit == 0 {
                    self.denied[slot] |= bit;
                    added += 1;
                }
            }
        }
        added
    }

    fn contains(
        &self,
        source: &Arc<Ontology>,
        individual: IndividualName,
        class: ConceptName,
    ) -> bool {
        if !Arc::ptr_eq(source, &self.source) || !source.interner().is_public_concept(class) {
            return false;
        }
        let individual = individual.as_u32() as usize;
        let class = class.as_u32() as usize;
        if individual >= self.individuals || class >= self.concepts {
            return false;
        }
        self.denied[individual * self.words + class / 64] & (1 << (class % 64)) != 0
    }

    fn bytes(&self) -> usize {
        size_of::<Self>() + self.denied.capacity() * size_of::<u64>()
    }
}

const fn assertion_index_entry_bytes() -> usize {
    size_of::<ConceptName>() + size_of::<AxiomId>() + 3 * size_of::<usize>()
}

const fn symmetry_cache_entry_bytes() -> usize {
    size_of::<(ConceptName, ConceptName)>() + 3 * size_of::<usize>()
}

#[inline(never)]
fn admit_bounded_pair(
    cache: &Mutex<BTreeSet<(ConceptName, ConceptName)>>,
    pair: (ConceptName, ConceptName),
    limit: usize,
    admission_skips: &AtomicU64,
) -> bool {
    let mut cache = cache.lock().unwrap();
    if cache.len() < limit {
        cache.insert(pair);
        return true;
    }
    if !cache.contains(&pair) {
        admission_skips.fetch_add(1, Ordering::Relaxed);
        return false;
    }
    true
}

#[derive(Debug)]
pub(crate) struct CheckedConsistency {
    source: Arc<Ontology>,
    assertions: BTreeMap<ConceptName, AxiomId>,
    assertion_index_axioms: usize,
    assertion_index_truncated: bool,
    instance_frontier_enabled: bool,
    verified_swaps: Mutex<BTreeSet<(ConceptName, ConceptName)>>,
    rejected_swaps: Mutex<BTreeSet<(ConceptName, ConceptName)>>,
    verified_schema_swaps: Mutex<BTreeSet<(ConceptName, ConceptName)>>,
    rejected_schema_swaps: Mutex<BTreeSet<(ConceptName, ConceptName)>>,
    instance_frontier: OnceCell<Option<CheckedInstanceDenials>>,
    instance_queries: AtomicU64,
    instance_hits: AtomicU64,
    instance_frontier_runs: AtomicU64,
    instance_candidates: AtomicU64,
    instance_verified_swaps: AtomicU64,
    instance_derived_facts: AtomicU64,
    instance_frontier_bytes: AtomicU64,
    instance_verification_work: AtomicU64,
    instance_verification_bytes: AtomicU64,
    instance_budget_misses: AtomicU64,
    instance_cancellations: AtomicU64,
    instance_skips: AtomicU64,
    symmetry_queries: AtomicU64,
    symmetry_verification_work: AtomicU64,
    symmetry_verification_bytes: AtomicU64,
    symmetry_budget_misses: AtomicU64,
    symmetry_cancellations: AtomicU64,
    symmetry_cache_admission_skips: AtomicU64,
}
impl CheckedConsistency {
    pub(crate) fn is_for(&self, source: &Arc<Ontology>) -> bool {
        Arc::ptr_eq(&self.source, source)
    }
    /// Called only after a decided Consistent result for this exact source.
    #[cold]
    #[inline(never)]
    pub(super) fn new(source: Arc<Ontology>, instance_frontier_enabled: bool) -> Self {
        let assertion_index_axioms = source.len().min(MAX_ASSERTION_INDEX_AXIOMS);
        let mut assertion_index_truncated = source.len() > assertion_index_axioms;
        let mut assertions = BTreeMap::new();
        for (id, axiom) in source.axioms().take(assertion_index_axioms) {
            let Axiom::ClassAssertion(Concept::Named(class), _) = axiom else {
                continue;
            };
            if assertions.len() >= MAX_ASSERTED_NONEMPTY_SOURCES && !assertions.contains_key(class)
            {
                assertion_index_truncated = true;
                break;
            }
            assertions.insert(*class, id);
        }
        Self {
            source,
            assertions,
            assertion_index_axioms,
            assertion_index_truncated,
            instance_frontier_enabled,
            verified_swaps: Mutex::new(BTreeSet::new()),
            rejected_swaps: Mutex::new(BTreeSet::new()),
            verified_schema_swaps: Mutex::new(BTreeSet::new()),
            rejected_schema_swaps: Mutex::new(BTreeSet::new()),
            instance_frontier: OnceCell::new(),
            instance_queries: AtomicU64::new(0),
            instance_hits: AtomicU64::new(0),
            instance_frontier_runs: AtomicU64::new(0),
            instance_candidates: AtomicU64::new(0),
            instance_verified_swaps: AtomicU64::new(0),
            instance_derived_facts: AtomicU64::new(0),
            instance_frontier_bytes: AtomicU64::new(0),
            instance_verification_work: AtomicU64::new(0),
            instance_verification_bytes: AtomicU64::new(0),
            instance_budget_misses: AtomicU64::new(0),
            instance_cancellations: AtomicU64::new(0),
            instance_skips: AtomicU64::new(0),
            symmetry_queries: AtomicU64::new(0),
            symmetry_verification_work: AtomicU64::new(0),
            symmetry_verification_bytes: AtomicU64::new(0),
            symmetry_budget_misses: AtomicU64::new(0),
            symmetry_cancellations: AtomicU64::new(0),
            symmetry_cache_admission_skips: AtomicU64::new(0),
        }
    }

    #[cfg(test)]
    pub(crate) fn for_extension_test(source: Arc<Ontology>) -> Self {
        Self::new(source, true)
    }

    #[cfg(test)]
    fn verifies_swap(
        &self,
        source: &Arc<Ontology>,
        left: ConceptName,
        right: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        let mut budget = SymmetryBudget::new(token);
        self.verifies_swap_with_budget(source, left, right, &mut budget)
    }

    fn verifies_swap_with_budget(
        &self,
        source: &Arc<Ontology>,
        left: ConceptName,
        right: ConceptName,
        budget: &mut SymmetryBudget<'_>,
    ) -> Result<bool, ReasonerError> {
        if !self.is_for(source) {
            return Ok(false);
        }
        let pair = if left <= right {
            (left, right)
        } else {
            (right, left)
        };
        if self.verified_swaps.lock().unwrap().contains(&pair) {
            return Ok(true);
        }
        if self.rejected_swaps.lock().unwrap().contains(&pair) {
            return Ok(false);
        }
        if !verifies_class_swap_with_budget(source, left, right, budget)? {
            // A transaction-wide budget can expire only after earlier pairs
            // consumed capacity. Do not turn that contextual miss into a
            // permanent per-pair rejection: a later ordinary query receives
            // its own full verifier budget. Deterministic structural misses
            // are exact-source safe to memoize.
            if !budget.exhausted {
                admit_bounded_pair(
                    &self.rejected_swaps,
                    pair,
                    MAX_SYMMETRY_CACHE_PAIRS,
                    &self.symmetry_cache_admission_skips,
                );
            }
            return Ok(false);
        }
        admit_bounded_pair(
            &self.verified_swaps,
            pair,
            MAX_SYMMETRY_CACHE_PAIRS,
            &self.symmetry_cache_admission_skips,
        );
        Ok(true)
    }

    fn verifies_schema_swap_with_budget(
        &self,
        source: &Arc<Ontology>,
        left: ConceptName,
        right: ConceptName,
        budget: &mut SymmetryBudget<'_>,
    ) -> Result<bool, ReasonerError> {
        if !self.is_for(source) {
            return Ok(false);
        }
        let pair = if left <= right {
            (left, right)
        } else {
            (right, left)
        };
        if self.verified_schema_swaps.lock().unwrap().contains(&pair) {
            return Ok(true);
        }
        if self.rejected_schema_swaps.lock().unwrap().contains(&pair) {
            return Ok(false);
        }
        if !verifies_schema_class_swap_with_budget(source, left, right, budget)? {
            if !budget.exhausted {
                admit_bounded_pair(
                    &self.rejected_schema_swaps,
                    pair,
                    MAX_SYMMETRY_CACHE_PAIRS,
                    &self.symmetry_cache_admission_skips,
                );
            }
            return Ok(false);
        }
        admit_bounded_pair(
            &self.verified_schema_swaps,
            pair,
            MAX_SYMMETRY_CACHE_PAIRS,
            &self.symmetry_cache_admission_skips,
        );
        Ok(true)
    }

    fn verifies_schema_or_full_swap_with_budget(
        &self,
        source: &Arc<Ontology>,
        left: ConceptName,
        right: ConceptName,
        budget: &mut SymmetryBudget<'_>,
    ) -> Result<bool, ReasonerError> {
        if self.verifies_schema_swap_with_budget(source, left, right, budget)? {
            return Ok(true);
        }
        if budget.exhausted {
            return Ok(false);
        }
        self.verifies_swap_with_budget(source, left, right, budget)
    }

    fn instance_stats(&self) -> InstanceOrbitStats {
        InstanceOrbitStats {
            enabled: self.instance_frontier_enabled,
            queries: self.instance_queries.load(Ordering::Relaxed),
            hits: self.instance_hits.load(Ordering::Relaxed),
            frontier_runs: self.instance_frontier_runs.load(Ordering::Relaxed),
            candidates: self.instance_candidates.load(Ordering::Relaxed),
            verified_swaps: self.instance_verified_swaps.load(Ordering::Relaxed),
            derived_facts: self.instance_derived_facts.load(Ordering::Relaxed),
            frontier_bytes: self.instance_frontier_bytes.load(Ordering::Relaxed) as usize,
            verification_work: self.instance_verification_work.load(Ordering::Relaxed),
            verification_bytes: self.instance_verification_bytes.load(Ordering::Relaxed) as usize,
            budget_misses: self.instance_budget_misses.load(Ordering::Relaxed),
            rejected_swaps: self.rejected_swaps.lock().unwrap().len(),
            cancellations: self.instance_cancellations.load(Ordering::Relaxed),
            skips: self.instance_skips.load(Ordering::Relaxed),
        }
    }

    fn record_instance_verification(&self, budget: &SymmetryBudget<'_>) {
        self.instance_verification_work
            .fetch_add(budget.work as u64, Ordering::Relaxed);
        self.instance_verification_bytes
            .fetch_add(budget.bytes as u64, Ordering::Relaxed);
    }

    #[cold]
    #[inline(never)]
    fn symmetry_stats(&self) -> SymmetryQueryStats {
        let verified_full_swaps = self.verified_swaps.lock().unwrap().len();
        let rejected_full_swaps = self.rejected_swaps.lock().unwrap().len();
        let verified_schema_swaps = self.verified_schema_swaps.lock().unwrap().len();
        let rejected_schema_swaps = self.rejected_schema_swaps.lock().unwrap().len();
        let retained_index_bytes = self.assertions.len() * assertion_index_entry_bytes()
            + (verified_full_swaps
                + rejected_full_swaps
                + verified_schema_swaps
                + rejected_schema_swaps)
                * symmetry_cache_entry_bytes()
            + self
                .instance_frontier
                .get()
                .and_then(Option::as_ref)
                .map_or(0, CheckedInstanceDenials::bytes);
        SymmetryQueryStats {
            queries: self.symmetry_queries.load(Ordering::Relaxed),
            verification_work: self.symmetry_verification_work.load(Ordering::Relaxed),
            verification_bytes: self.symmetry_verification_bytes.load(Ordering::Relaxed) as usize,
            budget_misses: self.symmetry_budget_misses.load(Ordering::Relaxed),
            cancellations: self.symmetry_cancellations.load(Ordering::Relaxed),
            verified_full_swaps,
            rejected_full_swaps,
            verified_schema_swaps,
            rejected_schema_swaps,
            assertion_index_axioms: self.assertion_index_axioms,
            assertion_index_entries: self.assertions.len(),
            assertion_index_truncated: self.assertion_index_truncated,
            cache_limit_per_kind: MAX_SYMMETRY_CACHE_PAIRS,
            cache_admission_skips: self.symmetry_cache_admission_skips.load(Ordering::Relaxed),
            retained_index_bytes,
        }
    }

    fn run_symmetry_query<T>(
        &self,
        token: Option<&CancellationToken>,
        query: impl FnOnce(&mut SymmetryBudget<'_>) -> Result<T, ReasonerError>,
    ) -> Result<T, ReasonerError> {
        self.symmetry_queries.fetch_add(1, Ordering::Relaxed);
        let mut budget = SymmetryBudget::new(token);
        let result = query(&mut budget).and_then(|value| {
            budget.check()?;
            Ok(value)
        });
        self.symmetry_verification_work
            .fetch_add(budget.work as u64, Ordering::Relaxed);
        self.symmetry_verification_bytes
            .fetch_add(budget.bytes as u64, Ordering::Relaxed);
        if budget.exhausted {
            self.symmetry_budget_misses.fetch_add(1, Ordering::Relaxed);
        }
        if matches!(result, Err(ReasonerError::Cancelled)) {
            self.symmetry_cancellations.fetch_add(1, Ordering::Relaxed);
        }
        result
    }

    fn checked_instance_denial(
        &self,
        source: &Arc<Ontology>,
        individual: IndividualName,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        self.instance_queries.fetch_add(1, Ordering::Relaxed);
        if !self.instance_frontier_enabled
            || !self.is_for(source)
            || !source.interner().is_public_concept(class)
            || source.interner().resolve_individual(individual).is_none()
        {
            return Ok(false);
        }
        let frontier = self.instance_frontier.get_or_try_init(
            || -> Result<Option<CheckedInstanceDenials>, ReasonerError> {
                self.instance_frontier_runs.fetch_add(1, Ordering::Relaxed);
                // One budget covers discovery, scratch allocation, complete
                // source verification and the final pre-publication check.
                // No facts publish unless the complete transaction fits.
                let mut verification_budget = SymmetryBudget::new(token);
                let result = (|| -> Result<_, ReasonerError> {
                    let Some(mut facts) = CheckedInstanceDenials::new(source) else {
                        return Ok(None);
                    };
                    if !verification_budget.charge(facts.bytes()) {
                        return Ok(None);
                    }
                    let Some(candidates) =
                        instance_frontier_candidates(source, &mut verification_budget)?
                    else {
                        return Ok(None);
                    };
                    self.instance_candidates
                        .fetch_add(candidates.len() as u64, Ordering::Relaxed);
                    let mut verified_swaps = 0;
                    let mut derived_facts = 0;
                    for (left, right) in &candidates {
                        match self.verifies_swap_with_budget(
                            source,
                            *left,
                            *right,
                            &mut verification_budget,
                        ) {
                            Ok(true) => {
                                verified_swaps += 1;
                                derived_facts += facts.observe_swap(*left, *right);
                            }
                            Ok(false) if verification_budget.exhausted => return Ok(None),
                            Ok(false) => {}
                            Err(error) => return Err(error),
                        }
                    }
                    verification_budget.check()?;
                    Ok(Some((facts, verified_swaps, derived_facts)))
                })();
                self.record_instance_verification(&verification_budget);
                if verification_budget.exhausted {
                    self.instance_budget_misses.fetch_add(1, Ordering::Relaxed);
                    self.instance_skips.fetch_add(1, Ordering::Relaxed);
                    return Ok(None);
                }
                let (facts, verified_swaps, derived_facts) = match result {
                    Ok(Some(result)) => result,
                    Ok(None) => {
                        self.instance_skips.fetch_add(1, Ordering::Relaxed);
                        return Ok(None);
                    }
                    Err(ReasonerError::Cancelled) => {
                        self.instance_cancellations.fetch_add(1, Ordering::Relaxed);
                        return Err(ReasonerError::Cancelled);
                    }
                    Err(error) => return Err(error),
                };
                self.instance_verified_swaps
                    .fetch_add(verified_swaps, Ordering::Relaxed);
                self.instance_derived_facts
                    .fetch_add(derived_facts, Ordering::Relaxed);
                self.instance_frontier_bytes
                    .store(facts.bytes() as u64, Ordering::Relaxed);
                Ok(Some(facts))
            },
        )?;
        let hit = frontier
            .as_ref()
            .is_some_and(|facts| facts.contains(source, individual, class));
        if hit {
            self.instance_hits.fetch_add(1, Ordering::Relaxed);
        }
        Ok(hit)
    }
}

pub(super) fn instance_frontier_enabled_from_env() -> bool {
    instance_frontier_enabled_from_value(
        std::env::var("SROIQ_CHECKED_INSTANCE_FRONTIER")
            .ok()
            .as_deref(),
    )
}

fn instance_frontier_enabled_from_value(value: Option<&str>) -> bool {
    !matches!(value, Some("0" | "false"))
}

/// Explicit original assertion plus exact-source consistency authority.
/// Its lifetime is tied to that authority; it is not a model certificate.
pub(super) struct AssertedNonempty<'a> {
    _consistency: &'a CheckedConsistency,
    _assertion: AxiomId,
}

/// Exact-source consistency, an original named assertion and a separately
/// checked implication establish satisfiability without fabricating a model.
pub(super) struct DerivedNonempty<'a> {
    _consistency: &'a CheckedConsistency,
    _assertion: AxiomId,
    _implication: Arc<ImplicationCertificate>,
}

/// Exact-source consistency, an asserted nonempty cover root and a verified
/// whole-source class transposition establish nonemptiness of both cover arms.
/// This is result-only evidence: it is not a model of either arm.
pub(super) struct SymmetricNonempty<'a> {
    _consistency: &'a CheckedConsistency,
    _assertion: AxiomId,
    _cover: AxiomId,
    _other: ConceptName,
}

enum CheckedNonemptyBasis<'a> {
    Asserted { _evidence: AssertedNonempty<'a> },
    Derived { _evidence: DerivedNonempty<'a> },
    Symmetric { _evidence: SymmetricNonempty<'a> },
}

pub(super) struct SymmetricNonSubsumption<'a> {
    _nonempty: CheckedNonemptyBasis<'a>,
    _cover: AxiomId,
    _disjoint: AxiomId,
    _other: ConceptName,
}

pub(super) struct CheckedInstanceDenial<'a> {
    _consistency: &'a CheckedConsistency,
    _assertion: AxiomId,
    _disjoint: AxiomId,
}

pub(super) struct SymmetricInstanceDenial<'a> {
    _consistency: &'a CheckedConsistency,
    _class: ConceptName,
}

fn rename_class(name: ConceptName, left: ConceptName, right: ConceptName) -> ConceptName {
    if name == left {
        right
    } else if name == right {
        left
    } else {
        name
    }
}

struct SymmetryBudget<'a> {
    token: Option<&'a CancellationToken>,
    work: usize,
    bytes: usize,
    max_work: usize,
    max_bytes: usize,
    exhausted: bool,
}

impl SymmetryBudget<'_> {
    fn new(token: Option<&CancellationToken>) -> SymmetryBudget<'_> {
        SymmetryBudget::with_limits(token, MAX_SYMMETRY_WORK, MAX_SYMMETRY_BYTES)
    }

    fn with_limits(
        token: Option<&CancellationToken>,
        max_work: usize,
        max_bytes: usize,
    ) -> SymmetryBudget<'_> {
        SymmetryBudget {
            token,
            work: 0,
            bytes: 0,
            max_work,
            max_bytes,
            exhausted: false,
        }
    }

    fn step(&mut self, depth: usize) -> Result<bool, ReasonerError> {
        self.check()?;
        let Some(work) = self.work.checked_add(1) else {
            self.exhausted = true;
            return Ok(false);
        };
        self.work = work;
        if work > self.max_work {
            self.exhausted = true;
            return Ok(false);
        }
        Ok(depth <= MAX_SYMMETRY_DEPTH)
    }

    fn check(&self) -> Result<(), ReasonerError> {
        if self.token.is_some_and(CancellationToken::is_cancelled) {
            Err(ReasonerError::Cancelled)
        } else {
            Ok(())
        }
    }

    fn charge(&mut self, bytes: usize) -> bool {
        let Some(total) = self.bytes.checked_add(bytes) else {
            self.exhausted = true;
            return false;
        };
        if total > self.max_bytes {
            self.exhausted = true;
            return false;
        }
        self.bytes = total;
        true
    }
}

fn charge_array<T>(budget: &mut SymmetryBudget<'_>, len: usize) -> bool {
    len.checked_mul(std::mem::size_of::<T>())
        .is_some_and(|bytes| budget.charge(bytes))
}

fn instance_frontier_candidates(
    source: &Ontology,
    budget: &mut SymmetryBudget<'_>,
) -> Result<Option<BTreeSet<(ConceptName, ConceptName)>>, ReasonerError> {
    let mut candidates = BTreeSet::new();
    for axiom in source.axioms_slice() {
        if !budget.step(0)? {
            return Ok(None);
        }
        let Axiom::DisjointClasses(classes) = axiom else {
            continue;
        };
        for (offset, left) in classes.iter().enumerate() {
            if !budget.step(0)? {
                return Ok(None);
            }
            let Some(left) = left.as_named() else {
                continue;
            };
            if !source.interner().is_public_concept(left) {
                continue;
            }
            for right in &classes[offset + 1..] {
                if !budget.step(0)? {
                    return Ok(None);
                }
                let Some(right) = right.as_named() else {
                    continue;
                };
                if left == right || !source.interner().is_public_concept(right) {
                    continue;
                }
                let pair = if left < right {
                    (left, right)
                } else {
                    (right, left)
                };
                if !candidates.contains(&pair) {
                    if candidates.len() == MAX_INSTANCE_FRONTIER_CANDIDATES
                        || !budget.charge(
                            size_of::<(ConceptName, ConceptName)>() + 3 * size_of::<usize>(),
                        )
                    {
                        return Ok(None);
                    }
                    candidates.insert(pair);
                }
            }
        }
    }
    Ok(Some(candidates))
}

fn find_disjoint_axiom_with_budget(
    source: &Ontology,
    left: ConceptName,
    right: ConceptName,
    budget: &mut SymmetryBudget<'_>,
) -> Result<Option<AxiomId>, ReasonerError> {
    for (id, axiom) in source.axioms() {
        if !budget.step(0)? {
            return Ok(None);
        }
        let Axiom::DisjointClasses(classes) = axiom else {
            continue;
        };
        let mut has_left = false;
        let mut has_right = false;
        for class in classes {
            if !budget.step(0)? {
                return Ok(None);
            }
            let named = class.as_named();
            has_left |= named == Some(left);
            has_right |= named == Some(right);
            if has_left && has_right {
                return Ok(Some(id));
            }
        }
    }
    Ok(None)
}

fn charge_datatype(budget: &mut SymmetryBudget<'_>, datatype: &Datatype) -> bool {
    budget.charge(std::mem::size_of::<Datatype>())
        && match datatype {
            Datatype::Custom(iri) => budget.charge(iri.len()),
            _ => true,
        }
}

fn charge_literal(budget: &mut SymmetryBudget<'_>, literal: &Literal) -> bool {
    budget.charge(std::mem::size_of::<Literal>())
        && budget.charge(literal.lexical.len())
        && literal
            .lang
            .as_ref()
            .is_none_or(|language| budget.charge(language.len()))
        && charge_datatype(budget, &literal.datatype)
}

fn charge_data_range(
    budget: &mut SymmetryBudget<'_>,
    range: &DataRange,
    depth: usize,
) -> Result<bool, ReasonerError> {
    if !budget.step(depth)? || !budget.charge(std::mem::size_of::<DataRange>()) {
        return Ok(false);
    }
    match range {
        DataRange::Datatype(datatype) => Ok(charge_datatype(budget, datatype)),
        DataRange::Restriction { base, facets } => {
            if !charge_datatype(budget, base)
                || !charge_array::<(sroiq_syntax::Facet, Literal)>(budget, facets.len())
            {
                return Ok(false);
            }
            Ok(facets
                .iter()
                .all(|(_, literal)| charge_literal(budget, literal)))
        }
        DataRange::OneOf(literals) => {
            if !charge_array::<Literal>(budget, literals.len()) {
                return Ok(false);
            }
            Ok(literals
                .iter()
                .all(|literal| charge_literal(budget, literal)))
        }
        DataRange::Intersection(parts) | DataRange::Union(parts) => {
            if !charge_array::<DataRange>(budget, parts.len()) {
                return Ok(false);
            }
            for part in parts {
                if !charge_data_range(budget, part, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        DataRange::Complement(inner) => charge_data_range(budget, inner, depth + 1),
    }
}

fn charge_axiom_payload(
    budget: &mut SymmetryBudget<'_>,
    axiom: &Axiom,
) -> Result<bool, ReasonerError> {
    if !budget.charge(std::mem::size_of::<Axiom>()) {
        return Ok(false);
    }
    let charged = match axiom {
        Axiom::EquivalentClasses(values) | Axiom::DisjointClasses(values) => {
            charge_array::<Concept>(budget, values.len())
        }
        Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(roles), _) => {
            charge_array::<Role>(budget, roles.len())
        }
        Axiom::EquivalentObjectProperties(roles) | Axiom::DisjointObjectProperties(roles) => {
            charge_array::<Role>(budget, roles.len())
        }
        Axiom::SameIndividual(individuals) | Axiom::DifferentIndividuals(individuals) => {
            charge_array::<IndividualName>(budget, individuals.len())
        }
        Axiom::DataPropertyAssertion(_, _, literal)
        | Axiom::NegativeDataPropertyAssertion(_, _, literal) => charge_literal(budget, literal),
        Axiom::DataPropertyRange(_, range) => charge_data_range(budget, range, 0)?,
        Axiom::EquivalentDataProperties(properties) | Axiom::DisjointDataProperties(properties) => {
            charge_array::<sroiq_syntax::DataPropertyName>(budget, properties.len())
        }
        Axiom::DatatypeDefinition(datatype, range) => {
            charge_datatype(budget, datatype) && charge_data_range(budget, range, 0)?
        }
        Axiom::HasKey(_, object, data) => {
            charge_array::<Role>(budget, object.len())
                && charge_array::<sroiq_syntax::DataPropertyName>(budget, data.len())
        }
        _ => true,
    };
    Ok(charged)
}

fn canonical_children(
    values: &[Concept],
    left: ConceptName,
    right: ConceptName,
    budget: &mut SymmetryBudget<'_>,
    depth: usize,
) -> Result<Option<Vec<Concept>>, ReasonerError> {
    if !charge_array::<Concept>(budget, values.len()) {
        return Ok(None);
    }
    let mut out = Vec::with_capacity(values.len());
    for value in values {
        let Some(value) = canonical_concept(value, left, right, budget, depth + 1)? else {
            return Ok(None);
        };
        out.push(value);
    }
    // Hash keys are fixed-size and deterministic. Collisions may conservatively
    // reject a real symmetry because equal keys retain source order, but cannot
    // accept unequal multisets: final axiom equality still compares the full
    // concepts and multiplicities.
    if !charge_array::<(u64, Concept)>(budget, out.len()) {
        return Ok(None);
    }
    let mut keyed = Vec::with_capacity(out.len());
    for value in out {
        let mut hasher = FxHasher::default();
        value.hash(&mut hasher);
        keyed.push((hasher.finish(), value));
    }
    keyed.sort_by_key(|entry| entry.0);
    if !charge_array::<Concept>(budget, keyed.len()) {
        return Ok(None);
    }
    Ok(Some(keyed.into_iter().map(|(_, value)| value).collect()))
}

fn canonical_concept(
    concept: &Concept,
    left: ConceptName,
    right: ConceptName,
    budget: &mut SymmetryBudget<'_>,
    depth: usize,
) -> Result<Option<Concept>, ReasonerError> {
    if !budget.step(depth)? || !budget.charge(std::mem::size_of::<Concept>()) {
        return Ok(None);
    }
    let result = match concept {
        Concept::Top => Concept::Top,
        Concept::Bottom => Concept::Bottom,
        Concept::Named(name) => Concept::Named(rename_class(*name, left, right)),
        Concept::Nominal(individual) => Concept::Nominal(*individual),
        Concept::Not(inner) => {
            let Some(inner) = canonical_concept(inner, left, right, budget, depth + 1)? else {
                return Ok(None);
            };
            Concept::Not(Box::new(inner))
        }
        Concept::And(values) => {
            let Some(values) = canonical_children(values, left, right, budget, depth)? else {
                return Ok(None);
            };
            Concept::And(values)
        }
        Concept::Or(values) => {
            let Some(values) = canonical_children(values, left, right, budget, depth)? else {
                return Ok(None);
            };
            Concept::Or(values)
        }
        Concept::Exists(role, inner) => {
            let Some(inner) = canonical_concept(inner, left, right, budget, depth + 1)? else {
                return Ok(None);
            };
            Concept::Exists(*role, Box::new(inner))
        }
        Concept::Forall(role, inner) => {
            let Some(inner) = canonical_concept(inner, left, right, budget, depth + 1)? else {
                return Ok(None);
            };
            Concept::Forall(*role, Box::new(inner))
        }
        Concept::AtLeast(count, role, inner) => {
            let Some(inner) = canonical_concept(inner, left, right, budget, depth + 1)? else {
                return Ok(None);
            };
            Concept::AtLeast(*count, *role, Box::new(inner))
        }
        Concept::AtMost(count, role, inner) => {
            let Some(inner) = canonical_concept(inner, left, right, budget, depth + 1)? else {
                return Ok(None);
            };
            Concept::AtMost(*count, *role, Box::new(inner))
        }
        Concept::HasSelf(role) => Concept::HasSelf(*role),
        Concept::DataSomeValuesFrom(property, range) => {
            if !charge_data_range(budget, range, depth + 1)? {
                return Ok(None);
            }
            Concept::DataSomeValuesFrom(*property, range.clone())
        }
        Concept::DataAllValuesFrom(property, range) => {
            if !charge_data_range(budget, range, depth + 1)? {
                return Ok(None);
            }
            Concept::DataAllValuesFrom(*property, range.clone())
        }
        Concept::DataHasValue(property, value) => {
            if !charge_literal(budget, value) {
                return Ok(None);
            }
            Concept::DataHasValue(*property, value.clone())
        }
        Concept::DataMinCardinality(count, property, range) => {
            if !charge_data_range(budget, range, depth + 1)? {
                return Ok(None);
            }
            Concept::DataMinCardinality(*count, *property, range.clone())
        }
        Concept::DataMaxCardinality(count, property, range) => {
            if !charge_data_range(budget, range, depth + 1)? {
                return Ok(None);
            }
            Concept::DataMaxCardinality(*count, *property, range.clone())
        }
    };
    Ok(Some(result))
}

fn canonical_axiom(
    axiom: &Axiom,
    left: ConceptName,
    right: ConceptName,
    budget: &mut SymmetryBudget<'_>,
) -> Result<Option<Axiom>, ReasonerError> {
    if !budget.step(0)? || !charge_axiom_payload(budget, axiom)? {
        return Ok(None);
    }
    let one = |value: &Concept, budget: &mut SymmetryBudget<'_>| {
        canonical_concept(value, left, right, budget, 0)
    };
    let result = match axiom {
        Axiom::SubClassOf(sub, sup) => {
            let Some(sub) = one(sub, budget)? else {
                return Ok(None);
            };
            let Some(sup) = one(sup, budget)? else {
                return Ok(None);
            };
            Axiom::SubClassOf(sub, sup)
        }
        Axiom::EquivalentClasses(values) => {
            let Some(values) = canonical_children(values, left, right, budget, 0)? else {
                return Ok(None);
            };
            Axiom::EquivalentClasses(values)
        }
        Axiom::DisjointClasses(values) => {
            let Some(values) = canonical_children(values, left, right, budget, 0)? else {
                return Ok(None);
            };
            Axiom::DisjointClasses(values)
        }
        Axiom::ObjectPropertyDomain(role, class) => {
            let Some(class) = one(class, budget)? else {
                return Ok(None);
            };
            Axiom::ObjectPropertyDomain(*role, class)
        }
        Axiom::ObjectPropertyRange(role, class) => {
            let Some(class) = one(class, budget)? else {
                return Ok(None);
            };
            Axiom::ObjectPropertyRange(*role, class)
        }
        Axiom::ClassAssertion(class, individual) => {
            let Some(class) = one(class, budget)? else {
                return Ok(None);
            };
            Axiom::ClassAssertion(class, *individual)
        }
        Axiom::DataPropertyDomain(property, class) => {
            let Some(class) = one(class, budget)? else {
                return Ok(None);
            };
            Axiom::DataPropertyDomain(*property, class)
        }
        Axiom::HasKey(class, object, data) => {
            let Some(class) = one(class, budget)? else {
                return Ok(None);
            };
            Axiom::HasKey(class, object.clone(), data.clone())
        }
        other => other.clone(),
    };
    Ok(Some(result))
}

fn verifies_class_swap_with_budget(
    source: &Ontology,
    left: ConceptName,
    right: ConceptName,
    budget: &mut SymmetryBudget<'_>,
) -> Result<bool, ReasonerError> {
    if left == right || source.len() > MAX_SYMMETRY_AXIOMS {
        return Ok(false);
    }
    let mut original: FxMap<Axiom, usize> = FxMap::default();
    for axiom in source.axioms_slice() {
        let Some(axiom) = canonical_axiom(axiom, left, right, budget)? else {
            return Ok(false);
        };
        if !budget.charge(size_of::<(Axiom, usize)>() + 2 * size_of::<usize>()) {
            return Ok(false);
        }
        *original.entry(axiom).or_default() += 1;
    }
    // Canonicalise the unchanged source without applying the transposition.
    // A sentinel cannot be used here because every raw ID may be meaningful.
    let mut unchanged: FxMap<Axiom, usize> = FxMap::default();
    for axiom in source.axioms_slice() {
        let Some(axiom) = canonical_axiom(axiom, left, left, budget)? else {
            return Ok(false);
        };
        if !budget.charge(size_of::<(Axiom, usize)>() + 2 * size_of::<usize>()) {
            return Ok(false);
        }
        *unchanged.entry(axiom).or_default() += 1;
    }
    Ok(original == unchanged)
}

fn disjoint_union_safe_concept(
    concept: &Concept,
    depth: usize,
    budget: &mut SymmetryBudget<'_>,
) -> Result<bool, ReasonerError> {
    if !budget.step(depth)? {
        return Ok(false);
    }
    Ok(match concept {
        Concept::Nominal(_) => false,
        Concept::Not(inner) => disjoint_union_safe_concept(inner, depth + 1, budget)?,
        Concept::And(values) | Concept::Or(values) => {
            for value in values {
                if !disjoint_union_safe_concept(value, depth + 1, budget)? {
                    return Ok(false);
                }
            }
            true
        }
        Concept::Exists(role, inner)
        | Concept::Forall(role, inner)
        | Concept::AtLeast(_, role, inner)
        | Concept::AtMost(_, role, inner) => {
            !role.is_universal() && disjoint_union_safe_concept(inner, depth + 1, budget)?
        }
        Concept::HasSelf(role) => !role.is_universal(),
        Concept::Top
        | Concept::Bottom
        | Concept::Named(_)
        | Concept::DataSomeValuesFrom(..)
        | Concept::DataAllValuesFrom(..)
        | Concept::DataHasValue(..)
        | Concept::DataMinCardinality(..)
        | Concept::DataMaxCardinality(..) => true,
    })
}

fn verifies_schema_class_swap_with_budget(
    source: &Ontology,
    left: ConceptName,
    right: ConceptName,
    budget: &mut SymmetryBudget<'_>,
) -> Result<bool, ReasonerError> {
    if left == right || source.len() > MAX_SYMMETRY_AXIOMS {
        return Ok(false);
    }
    let mut renamed: FxMap<Axiom, usize> = FxMap::default();
    let mut unchanged: FxMap<Axiom, usize> = FxMap::default();
    for axiom in source.axioms_slice() {
        if let Axiom::ClassAssertion(Concept::Named(_), _) = axiom {
            continue;
        }
        let safe = match axiom {
            Axiom::SubClassOf(sub, sup) => {
                disjoint_union_safe_concept(sub, 0, budget)?
                    && disjoint_union_safe_concept(sup, 0, budget)?
            }
            Axiom::EquivalentClasses(values) | Axiom::DisjointClasses(values) => {
                let mut safe = true;
                for value in values {
                    if !disjoint_union_safe_concept(value, 0, budget)? {
                        safe = false;
                        break;
                    }
                }
                safe
            }
            // This deliberately narrow theorem excludes all RBox axioms,
            // keys, nominals and non-class ABox facts. A miss falls through.
            _ => false,
        };
        if !safe {
            return Ok(false);
        }
        let Some(swapped) = canonical_axiom(axiom, left, right, budget)? else {
            return Ok(false);
        };
        let Some(original) = canonical_axiom(axiom, left, left, budget)? else {
            return Ok(false);
        };
        if !budget.charge(2 * (size_of::<(Axiom, usize)>() + 2 * size_of::<usize>())) {
            return Ok(false);
        }
        *renamed.entry(swapped).or_default() += 1;
        *unchanged.entry(original).or_default() += 1;
    }
    Ok(renamed == unchanged)
}

fn symmetric_nonempty_with_budget<'a>(
    source: &'a Arc<Ontology>,
    authority: &'a CheckedConsistency,
    class: ConceptName,
    budget: &mut SymmetryBudget<'_>,
) -> Result<Option<SymmetricNonempty<'a>>, ReasonerError> {
    for (&root, &assertion) in &authority.assertions {
        if !budget.step(0)? {
            return Ok(None);
        }
        for (cover, axiom) in source.axioms() {
            if !budget.step(0)? {
                return Ok(None);
            }
            let Axiom::SubClassOf(Concept::Named(actual_root), Concept::Or(options)) = axiom else {
                continue;
            };
            if *actual_root != root || options.len() != 2 {
                continue;
            }
            let (Concept::Named(left), Concept::Named(right)) = (&options[0], &options[1]) else {
                continue;
            };
            let other = if *left == class {
                *right
            } else if *right == class {
                *left
            } else {
                continue;
            };
            let Some(Axiom::ClassAssertion(Concept::Named(actual), individual)) =
                source.axiom(assertion)
            else {
                continue;
            };
            if *actual != root || source.interner().resolve_individual(*individual).is_none() {
                continue;
            }
            if !authority.verifies_schema_or_full_swap_with_budget(source, class, other, budget)? {
                if budget.exhausted {
                    return Ok(None);
                }
                continue;
            }
            return Ok(Some(SymmetricNonempty {
                _consistency: authority,
                _assertion: assertion,
                _cover: cover,
                _other: other,
            }));
        }
    }
    Ok(None)
}

impl ReasonerSession {
    /// Whether a named class can be reinterpreted as empty while preserving
    /// every source axiom. This deliberately recognizes only primitive
    /// left-hand-side declarations (plus direct disjointness): all positive
    /// obligations, definitions, assertions, rules, and nested occurrences
    /// are rejected.
    #[cfg(test)]
    pub(super) fn checked_named_class_can_be_empty(&self, class: ConceptName) -> bool {
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if !source.interner().is_public_concept(class) {
            return false;
        }
        let index = compiled
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source));
        index.class_can_be_empty(source, class)
    }

    /// Sound non-subsumption witness: `sup` can be interpreted as empty in a
    /// model obtained by zeroing its closed empty set `E`, while leaving `sub`
    /// untouched (`sub ∉ E`). Whenever `sub` is satisfiable, zeroing `E` in a
    /// witness model of `sub` refutes `sub ⊑ sup`.
    pub(super) fn checked_named_class_can_be_empty_separating(
        &self,
        sub: ConceptName,
        sup: ConceptName,
    ) -> bool {
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if !source.interner().is_public_concept(sup) {
            return false;
        }
        let index = compiled
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source));
        index.class_can_be_empty_separating(source, sub, sup)
    }

    /// Exact qualified cardinalities with the same role and filler but
    /// different bounds are disjoint in every interpretation.
    pub(super) fn checked_incompatible_cardinality_classes(
        &self,
        left: ConceptName,
        right: ConceptName,
    ) -> bool {
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        let index = compiled
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source));
        let left_definitions = index.inherited_exact_cardinalities(left);
        let right_definitions = index.inherited_exact_cardinalities(right);
        if left_definitions.is_empty() || right_definitions.is_empty() {
            tracing::debug!(
                target: "sroiq::cardinality_certificate",
                left = left.as_u32(),
                right = right.as_u32(),
                stage = "incompatibility_definition_missing"
            );
            return false;
        }
        let incompatible = left_definitions.iter().any(|left| {
            right_definitions.iter().any(|right| {
                left.role == right.role && left.filler == right.filler && left.bound != right.bound
            })
        });
        tracing::debug!(
            target: "sroiq::cardinality_certificate",
            left_definitions = left_definitions.len(),
            right_definitions = right_definitions.len(),
            incompatible,
            stage = "incompatibility_audited"
        );
        incompatible
    }

    /// Prove `left ⊈ right` when both names inherit incompatible exact
    /// qualified-cardinality definitions and the finite-ABox certificate
    /// establishes that `left` is nonempty.  Keeping the nonemptiness proof
    /// inside the same checked path avoids a nested public satisfiability
    /// query (and its admission/cache machinery) from a subsumption query.
    pub(super) fn checked_incompatible_cardinality_non_subsumption(
        &self,
        left: ConceptName,
        right: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if !self.checked_incompatible_cardinality_classes(left, right) {
            return Ok(false);
        }
        Ok(self.compute_named_satisfiable(left, token)? == SatisfiabilityResult::Satisfiable)
    }

    /// Minimize a free atomic role to its asserted edges, recompute its
    /// positive definition closure, and use a source-entailed ABox instance
    /// whose retained targets are cardinality-incompatible with a required
    /// filler. This provides an exact countermodel for definitions that add a
    /// stricter existential over an otherwise fully asserted finite role
    /// family.
    pub(super) fn checked_asserted_role_minimized_non_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if sub == sup || token.is_some_and(CancellationToken::is_cancelled) {
            return if sub == sup {
                Ok(false)
            } else {
                Err(ReasonerError::Cancelled)
            };
        }
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if source.len() > MAX_CARDINALITY_WITNESS_AXIOMS {
            return Ok(false);
        }
        let fast = compiled
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source));
        if fast.exact_cardinalities.is_empty() || fast.binary_def_count(sup) != 1 {
            return Ok(false);
        }
        let Some(sup_definition) = binary_named_definition(source, sup) else {
            return Ok(false);
        };
        let mut requirements = Vec::new();
        collect_named_existentials(sup_definition, &mut requirements);
        if requirements.is_empty() {
            return Ok(false);
        }

        if self.source_consistency.get().is_none() {
            match self.check_consistency_portfolio(token)? {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
            }
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(false);
        };
        if !authority.is_for(source) {
            return Ok(false);
        }

        for (role, filler) in requirements {
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(ReasonerError::Cancelled);
            }
            let Some(affected) = asserted_role_minimization_source_safe(source, role) else {
                continue;
            };
            if !affected.contains(&sup) || affected.contains(&sub) {
                continue;
            }
            let mut denied_targets = BTreeSet::new();
            for raw in 0..source.interner().concept_count() {
                let class = ConceptName::from_raw(raw as u32);
                if !exact_cardinality_definitions_incompatible(source, class, filler) {
                    continue;
                }
                denied_targets.extend(complete_cardinality_witnesses(
                    source,
                    class,
                    token,
                    &mut BTreeSet::new(),
                )?);
            }
            if denied_targets.is_empty() {
                continue;
            }

            let sub_query = Concept::Named(sub);
            for raw in 0..source.interner().individual_count() {
                let individual = IndividualName::from_raw(raw as u32);
                if !checked_positive_instance(
                    source,
                    individual,
                    &sub_query,
                    token,
                    &mut BTreeSet::new(),
                )? {
                    continue;
                }
                let targets = source
                    .axioms()
                    .filter_map(|(_, axiom)| match axiom {
                        Axiom::ObjectPropertyAssertion(Role::Atomic(actual), subject, object)
                            if *actual == role && *subject == individual =>
                        {
                            Some(*object)
                        }
                        _ => None,
                    })
                    .collect::<BTreeSet<_>>();
                if targets.iter().all(|target| denied_targets.contains(target))
                    && authority.is_for(source)
                {
                    tracing::debug!(
                        target: "sroiq::query_progress",
                        stage = "asserted_role_minimized_witness",
                        sub = sub.as_u32(),
                        sup = sup.as_u32(),
                        role = role.as_u32(),
                        filler = filler.as_u32(),
                        witness = individual.as_u32(),
                        retained_targets = targets.len(),
                    );
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Refine two definitions over the same singleton carrier. Every required
    /// superclass conjunct must either already occur in the subclass or hold
    /// of the carrier's sole named individual by positive ABox replay. Any
    /// subclass instance is that individual, so the covered definition follows.
    pub(super) fn checked_singleton_carrier_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if sub == sup || token.is_some_and(CancellationToken::is_cancelled) {
            return if sub == sup {
                Ok(false)
            } else {
                Err(ReasonerError::Cancelled)
            };
        }
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if source.len() > MAX_CARDINALITY_WITNESS_AXIOMS {
            return Ok(false);
        }
        let fast = compiled
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source));
        if !fast.has_singleton_nominal_carrier
            || fast.binary_def_count(sub) != 1
            || fast.binary_def_count(sup) != 1
        {
            return Ok(false);
        }
        let (Some(sub_definition), Some(sup_definition)) = (
            binary_named_definition(source, sub),
            binary_named_definition(source, sup),
        ) else {
            return Ok(false);
        };
        if self.source_consistency.get().is_none() {
            match self.check_consistency_portfolio(token)? {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
            }
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(false);
        };
        if !authority.is_for(source) {
            return Ok(false);
        }
        for raw in 0..source.interner().concept_count() {
            let carrier = ConceptName::from_raw(raw as u32);
            let Some(individuals) = finite_nominal_definition(source, carrier) else {
                continue;
            };
            if individuals.len() != 1 {
                continue;
            }
            let carrier_concept = Concept::Named(carrier);
            if !definition_contains_conjunct(sub_definition, &carrier_concept)
                || !definition_contains_conjunct(sup_definition, &carrier_concept)
            {
                continue;
            }
            let Some(&individual) = individuals.first() else {
                continue;
            };
            let mut required = Vec::new();
            flatten_conjunction(sup_definition, &mut required);
            let mut covered = true;
            for conjunct in required {
                if conjunct == &carrier_concept
                    || definition_contains_conjunct(sub_definition, conjunct)
                    || checked_positive_instance(
                        source,
                        individual,
                        conjunct,
                        token,
                        &mut BTreeSet::new(),
                    )?
                {
                    continue;
                }
                covered = false;
                break;
            }
            if covered && authority.is_for(source) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Relocate an otherwise isolated nominal to a fresh, replayed domain
    /// point. This witnesses that a finite nominal class is not contained in a
    /// separate `Base ⊓ ∃R.{value}` definition without assuming the unique
    /// name assumption. Primitive classes whose RHS mentions `value` are
    /// emptied as one checked closure; every other occurrence is rejected.
    pub(super) fn checked_relocated_nominal_non_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if sub == sup || token.is_some_and(CancellationToken::is_cancelled) {
            return if sub == sup {
                Ok(false)
            } else {
                Err(ReasonerError::Cancelled)
            };
        }
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if source.len() > MAX_CARDINALITY_WITNESS_AXIOMS {
            return Ok(false);
        }
        let fast = compiled
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source));
        if !fast.has_finite_nominal_def || fast.binary_def_count(sup) != 1 {
            return Ok(false);
        }
        let Some(sub_members) = finite_nominal_definition(source, sub) else {
            return Ok(false);
        };
        let Some(definition) = nominal_existential_definition(source, sup) else {
            return Ok(false);
        };
        if !sub_members
            .iter()
            .any(|member| *member != definition.nominal)
            || source
                .axioms()
                .filter(|(_, axiom)| axiom_mentions_named(axiom, sup))
                .count()
                != 1
            || !anchored_source_safe(source, definition.role)
            || source
                .axioms()
                .any(|(_, axiom)| matches!(axiom, Axiom::HasKey(..) | Axiom::DlSafeRule(_)))
        {
            return Ok(false);
        }

        let mut asserted_types = BTreeSet::new();
        let mut emptied_owners = BTreeSet::new();
        for (_, axiom) in source.axioms() {
            if matches!(axiom, Axiom::EquivalentClasses(expressions)
                if expressions.contains(&Concept::Named(sup)))
            {
                continue;
            }
            match axiom {
                Axiom::ClassAssertion(Concept::Named(class), individual)
                    if *individual == definition.nominal =>
                {
                    asserted_types.insert(*class);
                }
                Axiom::SubClassOf(Concept::Named(owner), right)
                    if concept_mentions_individual(right, definition.nominal) =>
                {
                    emptied_owners.insert(*owner);
                }
                _ if axiom_mentions_individual(axiom, definition.nominal) => return Ok(false),
                _ => {}
            }
        }
        let Some(&carrier) = asserted_types.iter().next() else {
            return Ok(false);
        };
        if asserted_types.len() != 1 {
            return Ok(false);
        }
        let empty = if emptied_owners.is_empty() {
            BTreeSet::new()
        } else {
            let Some(empty) = named_empty_class_closure_from(source, emptied_owners) else {
                return Ok(false);
            };
            empty
        };
        if empty.contains(&carrier)
            || empty.contains(&sub)
            || empty.contains(&sup)
            || empty.contains(&definition.base)
        {
            return Ok(false);
        }

        let Some(fresh_types) =
            close_anchored_fresh_type(source, carrier, definition.role, &[], token)?
        else {
            return Ok(false);
        };
        if !fresh_types.contains(&carrier)
            || !fresh_types.is_disjoint(&empty)
            || !verify_anchored_fresh_type(source, &fresh_types, definition.role, &[], token)?
        {
            return Ok(false);
        }

        if self.source_consistency.get().is_none() {
            match self.check_consistency_portfolio(token)? {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
            }
        }
        Ok(self
            .source_consistency
            .get()
            .is_some_and(|authority| authority.is_for(source)))
    }

    /// Combine a checked positive role-family extension with relocation of a
    /// complete nominal has-value family. The relocated names denote fresh,
    /// pairwise-distinct points with their asserted types replayed. Because no
    /// source or proposed role edge touches those new points, every has-value
    /// branch in the family is empty. Only definitions and primitive classes
    /// proved empty by the audited closure may change interpretation.
    ///
    /// This supplies an exact countermodel for patterns such as
    /// `ImageWithDoor ⊈ ImageWithFireExtinguisher`: construct the former,
    /// then relocate all color names in the latter's exhaustive disjunction.
    /// No unique-name assumption is used.
    pub(super) fn checked_coordinated_nominal_relocation_non_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if sub == sup || token.is_some_and(CancellationToken::is_cancelled) {
            return if sub == sup {
                Ok(false)
            } else {
                Err(ReasonerError::Cancelled)
            };
        }
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if source.len() > MAX_CARDINALITY_WITNESS_AXIOMS
            || !source.interner().is_public_concept(sub)
            || !source.interner().is_public_concept(sup)
        {
            return Ok(false);
        }
        let fast = compiled
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source));
        if fast.binary_def_count(sub) != 1 || fast.binary_def_count(sup) != 1 {
            return Ok(false);
        }
        let Some(sub_definition) = binary_named_definition(source, sub) else {
            return Ok(false);
        };
        let (Some(sub_shape), Some(sup_shape)) = (
            named_existential_definition(source, sub),
            named_existential_definition(source, sup),
        ) else {
            return Ok(false);
        };
        if sub_shape.base != sup_shape.base
            || sub_shape.role != sup_shape.role
            || sub_shape.filler == sup_shape.filler
        {
            return Ok(false);
        }

        let mut families = BTreeSet::new();
        collect_nominal_has_value_families(
            source,
            &Concept::Named(sup_shape.filler),
            &mut BTreeSet::new(),
            &mut families,
        );
        tracing::debug!(
            target: "sroiq::nominal_relocation",
            sub = sub.as_u32(),
            sup = sup.as_u32(),
            candidates = families.len(),
            stage = "candidate_families"
        );
        if families.is_empty() {
            return Ok(false);
        }

        for (anchor, individuals) in families {
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(ReasonerError::Cancelled);
            }
            let moved: BTreeSet<_> = individuals.into_iter().collect();
            let Some(plan) = relocated_nominal_plan(source, &moved) else {
                tracing::debug!(
                    target: "sroiq::nominal_relocation",
                    sub = sub.as_u32(),
                    sup = sup.as_u32(),
                    moved = moved.len(),
                    stage = "plan_rejected"
                );
                continue;
            };
            let empties_sup = plan.empty.contains(&sup);
            let empties_sub = plan.empty.contains(&sub);
            let source_safe = anchored_source_safe(source, anchor);
            let sub_safe = definition_closure_avoids_relocation(
                source,
                sub_definition,
                &moved,
                &plan.affected,
                &mut BTreeSet::new(),
            );
            tracing::debug!(
                target: "sroiq::nominal_relocation",
                sub = sub.as_u32(),
                sup = sup.as_u32(),
                moved = moved.len(),
                affected = plan.affected.len(),
                empty = plan.empty.len(),
                empties_sup,
                empties_sub,
                source_safe,
                sub_safe,
                stage = "plan_audited"
            );
            if !empties_sup || empties_sub || !source_safe || !sub_safe {
                continue;
            }

            let mut fresh_types_valid = true;
            for &carrier in plan.asserted_types.values() {
                let Some(fresh_types) =
                    close_anchored_fresh_type(source, carrier, anchor, &[], token)?
                else {
                    fresh_types_valid = false;
                    break;
                };
                if !fresh_types.contains(&carrier)
                    || !fresh_types.is_disjoint(&plan.affected)
                    || !verify_anchored_fresh_type(source, &fresh_types, anchor, &[], token)?
                {
                    fresh_types_valid = false;
                    break;
                }
            }
            if !fresh_types_valid {
                tracing::debug!(
                    target: "sroiq::nominal_relocation",
                    sub = sub.as_u32(),
                    sup = sup.as_u32(),
                    stage = "fresh_types_rejected"
                );
                continue;
            }

            if self.source_consistency.get().is_none() {
                match self.check_consistency_portfolio(token)? {
                    Consistency::Consistent => {}
                    Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
                }
            }
            let Some(authority) = self.source_consistency.get() else {
                return Ok(false);
            };
            if !authority.is_for(source) {
                return Ok(false);
            }

            let sub_query = Concept::Named(sub);
            for raw in 0..source.interner().individual_count() {
                let individual = IndividualName::from_raw(raw as u32);
                if !moved.contains(&individual)
                    && checked_positive_instance(
                        source,
                        individual,
                        &sub_query,
                        token,
                        &mut BTreeSet::new(),
                    )?
                    && authority.is_for(source)
                {
                    tracing::debug!(
                        target: "sroiq::nominal_relocation",
                        sub = sub.as_u32(),
                        sup = sup.as_u32(),
                        witness = individual.as_u32(),
                        stage = "abox_witness"
                    );
                    return Ok(true);
                }
            }

            for raw in 0..source.interner().individual_count() {
                if token.is_some_and(CancellationToken::is_cancelled) {
                    return Err(ReasonerError::Cancelled);
                }
                let individual = IndividualName::from_raw(raw as u32);
                if moved.contains(&individual) {
                    continue;
                }
                let mut overlay = PositiveRoleOverlay::new();
                if !make_role_family_true(
                    source,
                    &mut overlay,
                    individual,
                    sub_definition,
                    token,
                    &mut BTreeSet::new(),
                    0,
                )? || overlay.is_empty()
                    || overlay.values().any(|edges| {
                        edges
                            .iter()
                            .any(|(left, right)| moved.contains(left) || moved.contains(right))
                    })
                {
                    continue;
                }
                let seeds = overlay.keys().copied().collect();
                let family = collect_role_family(source, &seeds);
                if positive_role_family_source_safe(source, &family, sub).is_none()
                    || !role_family_endpoints_safe(source, &overlay, token)?
                    || !role_family_value(
                        source,
                        &overlay,
                        individual,
                        &Concept::Named(sub),
                        token,
                        &mut BTreeSet::new(),
                        0,
                    )?
                    || !authority.is_for(source)
                {
                    continue;
                }
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Relocate every nominal in an exhaustive has-value family while
    /// replaying the source's required incoming ABox edges to the new points.
    /// A source-entailed instance of `sub` is then an exact counterexample when
    /// the reinterpreted `sup` definition is structurally false at that named
    /// individual. This handles shared nominal colors without treating absent
    /// open-world edges as negative facts: the relocated targets are fresh, so
    /// their complete incoming edge set is precisely the replayed assertions.
    pub(super) fn checked_replayed_nominal_non_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if sub == sup || token.is_some_and(CancellationToken::is_cancelled) {
            return if sub == sup {
                Ok(false)
            } else {
                Err(ReasonerError::Cancelled)
            };
        }
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if source.len() > MAX_CARDINALITY_WITNESS_AXIOMS {
            return Ok(false);
        }
        let fast = compiled
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source));
        if fast.binary_def_count(sup) != 1 || fast.binary_def_count(sub) > 1 {
            return Ok(false);
        }
        let Some(sup_definition) = binary_named_definition(source, sup) else {
            return Ok(false);
        };
        let mut families = BTreeSet::new();
        collect_nominal_has_value_families(
            source,
            sup_definition,
            &mut BTreeSet::new(),
            &mut families,
        );
        tracing::debug!(
            target: "sroiq::nominal_relocation",
            sub = sub.as_u32(),
            sup = sup.as_u32(),
            candidates = families.len(),
            stage = "replay_candidates"
        );
        for (anchor, individuals) in families {
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(ReasonerError::Cancelled);
            }
            let moved: BTreeSet<_> = individuals.into_iter().collect();
            let Some(plan) = relocated_nominal_plan(source, &moved) else {
                tracing::debug!(
                    target: "sroiq::nominal_relocation",
                    sub = sub.as_u32(),
                    sup = sup.as_u32(),
                    moved = moved.len(),
                    stage = "replay_plan_rejected"
                );
                continue;
            };
            let source_safe = anchored_source_safe(source, anchor);
            let one_role = !plan.replayed_edges.keys().any(|role| *role != anchor);
            tracing::debug!(
                target: "sroiq::nominal_relocation",
                sub = sub.as_u32(),
                sup = sup.as_u32(),
                moved = moved.len(),
                affected = plan.affected.len(),
                empty = plan.empty.len(),
                replayed = overlay_edge_count(&plan.replayed_edges),
                source_safe,
                one_role,
                endpoints_deferred = true,
                stage = "replay_plan_audited"
            );
            if !source_safe || !one_role {
                continue;
            }

            let mut fresh_types_valid = true;
            for &carrier in plan.asserted_types.values() {
                let Some(fresh_types) =
                    close_anchored_fresh_type(source, carrier, anchor, &[], token)?
                else {
                    fresh_types_valid = false;
                    break;
                };
                if !fresh_types.contains(&carrier)
                    || !fresh_types.is_disjoint(&plan.affected)
                    || !verify_anchored_fresh_type(source, &fresh_types, anchor, &[], token)?
                {
                    fresh_types_valid = false;
                    break;
                }
            }
            if !fresh_types_valid {
                continue;
            }

            if self.source_consistency.get().is_none() {
                match self.check_consistency_portfolio(token)? {
                    Consistency::Consistent => {}
                    Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
                }
            }
            let Some(authority) = self.source_consistency.get() else {
                return Ok(false);
            };
            if !authority.is_for(source) {
                return Ok(false);
            }

            let witness_class = exact_cardinality_witness_target(source, sub).unwrap_or(sub);
            let sub_query = Concept::Named(witness_class);
            for raw in 0..source.interner().individual_count() {
                let individual = IndividualName::from_raw(raw as u32);
                if moved.contains(&individual)
                    || !checked_positive_instance(
                        source,
                        individual,
                        &sub_query,
                        token,
                        &mut BTreeSet::new(),
                    )?
                {
                    continue;
                }
                let denied = relocated_concept_forced_false_at(
                    source,
                    &plan.replayed_edges,
                    individual,
                    sup_definition,
                    &moved,
                    &plan.affected,
                    &plan.empty,
                    &mut BTreeSet::new(),
                );
                if denied {
                    let endpoints_safe =
                        role_family_endpoints_safe(source, &plan.replayed_edges, token)?;
                    if !endpoints_safe || !authority.is_for(source) {
                        break;
                    }
                    tracing::debug!(
                        target: "sroiq::nominal_relocation",
                        sub = sub.as_u32(),
                        sup = sup.as_u32(),
                        witness_class = witness_class.as_u32(),
                        witness = individual.as_u32(),
                        stage = "replay_abox_witness"
                    );
                    return Ok(true);
                }
            }

            // Singleton relocation was added for finite-cardinality ABox
            // witnesses.  If that exact replay did not produce a witness,
            // do not fan the singleton out through the much broader role-
            // construction search below.  The older exhaustive nominal
            // families retain those fallbacks; limiting the new mode keeps a
            // declined certificate cheap on unrelated taxonomy pairs.
            if moved.len() == 1 {
                continue;
            }
            if !role_family_endpoints_safe(source, &plan.replayed_edges, token)? {
                continue;
            }

            let Some(sub_definition) = binary_named_definition(source, sub) else {
                continue;
            };
            let mut roles = BTreeSet::new();
            collect_definition_roles(source, sub_definition, &mut roles, &mut BTreeSet::new());
            for role in roles {
                let role_plan = free_positive_role_source_safe(source, role);
                tracing::debug!(
                    target: "sroiq::nominal_relocation",
                    sub = sub.as_u32(),
                    sup = sup.as_u32(),
                    role = role.as_u32(),
                    source_safe = role_plan.is_some(),
                    covers_sub = role_plan.as_ref().is_some_and(|set| set.contains(&sub)),
                    stage = "replay_free_role_gate"
                );
                let Some(role_affected) = role_plan else {
                    continue;
                };
                if !role_affected.contains(&sub) {
                    continue;
                }
                for raw in 0..source.interner().individual_count() {
                    let individual = IndividualName::from_raw(raw as u32);
                    if moved.contains(&individual) {
                        continue;
                    }
                    let mut edges = BTreeSet::new();
                    let made = make_free_role_true(
                        source,
                        role,
                        &mut edges,
                        individual,
                        sub_definition,
                        &moved,
                        token,
                        &mut BTreeSet::new(),
                        0,
                    )?;
                    if !made || edges.is_empty() {
                        continue;
                    }
                    let invalid_moved_endpoint = edges.iter().any(|(left, right)| {
                        moved.contains(left) || (moved.contains(right) && role != anchor)
                    });
                    let endpoints_safe = free_role_endpoints_safe(source, role, &edges, token)?;
                    let value = free_role_value(
                        source,
                        role,
                        &edges,
                        individual,
                        &Concept::Named(sub),
                        token,
                        &mut BTreeSet::new(),
                        0,
                    )?;
                    tracing::debug!(
                        target: "sroiq::nominal_relocation",
                        sub = sub.as_u32(),
                        sup = sup.as_u32(),
                        witness = individual.as_u32(),
                        role = role.as_u32(),
                        edges = edges.len(),
                        invalid_moved_endpoint,
                        endpoints_safe,
                        value,
                        stage = "replay_free_role_constructed"
                    );
                    if invalid_moved_endpoint || !endpoints_safe || !value {
                        continue;
                    }
                    let mut combined = plan.replayed_edges.clone();
                    combined.entry(role).or_default().extend(edges);
                    let denied = relocated_concept_forced_false_at(
                        source,
                        &combined,
                        individual,
                        sup_definition,
                        &moved,
                        &plan.affected,
                        &plan.empty,
                        &mut BTreeSet::new(),
                    );
                    tracing::debug!(
                        target: "sroiq::nominal_relocation",
                        sub = sub.as_u32(),
                        sup = sup.as_u32(),
                        witness = individual.as_u32(),
                        role = role.as_u32(),
                        denied,
                        stage = "replay_free_role_candidate"
                    );
                    if denied && authority.is_for(source) {
                        tracing::debug!(
                            target: "sroiq::nominal_relocation",
                            sub = sub.as_u32(),
                            sup = sup.as_u32(),
                            witness = individual.as_u32(),
                            role = role.as_u32(),
                            stage = "replay_free_role_witness"
                        );
                        return Ok(true);
                    }
                }
            }

            for raw in 0..source.interner().individual_count() {
                let individual = IndividualName::from_raw(raw as u32);
                if moved.contains(&individual) {
                    continue;
                }
                let mut overlay = PositiveRoleOverlay::new();
                let made = make_role_family_true(
                    source,
                    &mut overlay,
                    individual,
                    sub_definition,
                    token,
                    &mut BTreeSet::new(),
                    0,
                )?;
                if !made {
                    continue;
                }
                if overlay.is_empty() {
                    if relocated_concept_forced_false_at(
                        source,
                        &plan.replayed_edges,
                        individual,
                        sup_definition,
                        &moved,
                        &plan.affected,
                        &plan.empty,
                        &mut BTreeSet::new(),
                    ) && authority.is_for(source)
                    {
                        tracing::debug!(
                            target: "sroiq::nominal_relocation",
                            sub = sub.as_u32(),
                            sup = sup.as_u32(),
                            witness = individual.as_u32(),
                            stage = "replay_role_closure_witness"
                        );
                        return Ok(true);
                    }
                    continue;
                }
                let invalid_moved_endpoint = overlay.iter().any(|(role, edges)| {
                    edges.iter().any(|(left, right)| {
                        moved.contains(left) || (moved.contains(right) && *role != anchor)
                    })
                });
                let seeds = overlay.keys().copied().collect();
                let family = collect_role_family(source, &seeds);
                if invalid_moved_endpoint
                    || positive_role_family_source_safe(source, &family, sub).is_none()
                    || !role_family_endpoints_safe(source, &overlay, token)?
                    || !role_family_value(
                        source,
                        &overlay,
                        individual,
                        &Concept::Named(sub),
                        token,
                        &mut BTreeSet::new(),
                        0,
                    )?
                {
                    continue;
                }
                let mut combined = plan.replayed_edges.clone();
                for (role, edges) in overlay {
                    combined.entry(role).or_default().extend(edges);
                }
                if relocated_concept_forced_false_at(
                    source,
                    &combined,
                    individual,
                    sup_definition,
                    &moved,
                    &plan.affected,
                    &plan.empty,
                    &mut BTreeSet::new(),
                ) && authority.is_for(source)
                {
                    tracing::debug!(
                        target: "sroiq::nominal_relocation",
                        sub = sub.as_u32(),
                        sup = sup.as_u32(),
                        witness = individual.as_u32(),
                        stage = "replay_role_family_witness"
                    );
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Enable or disable the bounded result-only ground orbit frontier.
    /// Switching policy detaches every query authority and answer cache.
    #[must_use]
    pub fn with_checked_instance_frontier(mut self, enabled: bool) -> Self {
        self.checked_instance_frontier = enabled;
        self.invalidate_query_caches();
        self.incremental_realization = None;
        self.pool = Arc::new(Mutex::new(None));
        self
    }

    pub fn instance_orbit_stats(&self) -> InstanceOrbitStats {
        self.source_consistency
            .get()
            .map(CheckedConsistency::instance_stats)
            .unwrap_or(InstanceOrbitStats {
                enabled: self.checked_instance_frontier,
                ..InstanceOrbitStats::default()
            })
    }

    pub fn symmetry_query_stats(&self) -> SymmetryQueryStats {
        self.source_consistency
            .get()
            .map(CheckedConsistency::symmetry_stats)
            .unwrap_or_default()
    }

    pub(super) fn checked_asserted_nonempty(
        &self,
        class: ConceptName,
    ) -> Option<AssertedNonempty<'_>> {
        let authority = self.source_consistency.get()?;
        let source = &self.compiled().source_ontology;
        if !Arc::ptr_eq(source, &authority.source) || !source.interner().is_public_concept(class) {
            return None;
        }
        let id = *authority.assertions.get(&class)?;
        // Replay the indexed premise against the original AST on every use.
        let Axiom::ClassAssertion(Concept::Named(actual), individual) = source.axiom(id)? else {
            return None;
        };
        if *actual != class || source.interner().resolve_individual(*individual).is_none() {
            return None;
        }
        Some(AssertedNonempty {
            _consistency: authority,
            _assertion: id,
        })
    }

    pub(super) fn checked_derived_nonempty(
        &self,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<DerivedNonempty<'_>>, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        if !self.positive_implications {
            return Ok(None);
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(None);
        };
        let source = &self.compiled().source_ontology;
        if !authority.is_for(source)
            || !source.interner().is_public_concept(class)
            || authority.assertions.len() > MAX_ASSERTED_NONEMPTY_SOURCES
        {
            return Ok(None);
        }
        for (&antecedent, &assertion) in &authority.assertions {
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(ReasonerError::Cancelled);
            }
            if antecedent == class {
                continue;
            }
            let Some(implication) = self.checked_subsumption(antecedent, class, token)? else {
                continue;
            };
            // Replay both authorities on every use. The certificate also owns
            // the exact source, so byte-identical sibling snapshots cannot
            // borrow this result.
            let Some(Axiom::ClassAssertion(Concept::Named(actual), individual)) =
                source.axiom(assertion)
            else {
                continue;
            };
            if *actual != antecedent
                || source.interner().resolve_individual(*individual).is_none()
                || !implication.proves_subsumption(source, antecedent, class)
            {
                continue;
            }
            return Ok(Some(DerivedNonempty {
                _consistency: authority,
                _assertion: assertion,
                _implication: implication,
            }));
        }
        Ok(None)
    }

    /// Certify a named class as nonempty from a complete finite qualified-
    /// cardinality pattern in the asserted ABox.  The theorem is deliberately
    /// narrow: the filler must be exactly a finite nominal enumeration, its
    /// members must be pairwise different, and every possible filler successor
    /// of the witness must have either a positive or negative role assertion.
    /// Exact source consistency then makes the replayed assertions a checked
    /// witness rather than a closed-world assumption.
    ///
    /// An otherwise unused primitive subclass may reuse the same witness.  We
    /// admit that extension only when the subclass occurs in exactly one axiom,
    /// `C ⊆ D`, so adding the witness to `C` cannot affect any other axiom.
    pub(super) fn checked_cardinality_nonempty(
        &self,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let source = &self.compiled().source_ontology;
        if !source.interner().is_public_concept(class)
            || source.len() > MAX_CARDINALITY_WITNESS_AXIOMS
        {
            return Ok(false);
        }

        let Some(target) = exact_cardinality_witness_target(source, class) else {
            return Ok(false);
        };
        let Some(definition) = exact_named_cardinality_definition(source, target) else {
            tracing::debug!(
                target: "sroiq::cardinality_certificate",
                class = class.as_u32(),
                target = target.as_u32(),
                stage = "definition_missing"
            );
            return Ok(false);
        };
        let Some(carrier) = finite_filler_carrier(source, definition.filler) else {
            tracing::debug!(
                target: "sroiq::cardinality_certificate",
                class = class.as_u32(),
                target = target.as_u32(),
                filler = definition.filler.as_u32(),
                stage = "carrier_missing"
            );
            return Ok(false);
        };
        if self.source_consistency.get().is_none() {
            match self.check_consistency_portfolio(token)? {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
            }
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(false);
        };
        if !authority.is_for(source) {
            return Ok(false);
        }
        let witnesses =
            complete_cardinality_witnesses(source, target, token, &mut BTreeSet::new())?;
        tracing::debug!(
            target: "sroiq::cardinality_certificate",
            class = class.as_u32(),
            target = target.as_u32(),
            filler = definition.filler.as_u32(),
            carrier = carrier.individuals.len(),
            bound = definition.bound,
            witnesses = witnesses.len(),
            stage = "audited"
        );
        Ok(!witnesses.is_empty())
    }

    /// Certify a coordinated positive edge extension. The proposal may use
    /// several roles, but publication follows only after closing their role
    /// family and auditing every source axiom, range-guarded universal, and
    /// affected acyclic definition against that exact family.
    pub(super) fn checked_positive_role_family_nonempty(
        &self,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let source = &self.compiled().source_ontology;
        if !source.interner().is_public_concept(class)
            || source.len() > MAX_CARDINALITY_WITNESS_AXIOMS
        {
            return Ok(false);
        }
        let Some(definition) = binary_named_definition(source, class) else {
            return Ok(false);
        };
        // Single-role positive definitions use the cheaper theorem above. The
        // coordinated path is reserved for a finite-range universal whose
        // filler construction can require more than one role.
        if !matches!(definition, Concept::And(children)
            if children.iter().any(|child| matches!(child, Concept::Forall(..))))
        {
            return Ok(false);
        }

        if self.source_consistency.get().is_none() {
            match self.check_consistency_portfolio(token)? {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
            }
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(false);
        };
        if !authority.is_for(source) {
            return Ok(false);
        }

        for raw in 0..source.interner().individual_count() {
            if token.is_some_and(CancellationToken::is_cancelled) {
                return Err(ReasonerError::Cancelled);
            }
            let individual = IndividualName::from_raw(raw as u32);
            let mut overlay = PositiveRoleOverlay::new();
            if !make_role_family_true(
                source,
                &mut overlay,
                individual,
                definition,
                token,
                &mut BTreeSet::new(),
                0,
            )? || overlay.is_empty()
            {
                continue;
            }
            let seeds = overlay.keys().copied().collect();
            let family = collect_role_family(source, &seeds);
            if positive_role_family_source_safe(source, &family, class).is_none()
                || !role_family_endpoints_safe(source, &overlay, token)?
                || !role_family_value(
                    source,
                    &overlay,
                    individual,
                    &Concept::Named(class),
                    token,
                    &mut BTreeSet::new(),
                    0,
                )?
                || !authority.is_for(source)
            {
                continue;
            }
            return Ok(true);
        }
        Ok(false)
    }

    /// Certify a model extension that adds edges for one unrestricted positive
    /// role and reinterprets only its acyclic positive definition closure. The
    /// complete source audit above rejects every restrictive role axiom,
    /// negative occurrence, disjointness interaction, and unsupported GCI.
    /// Starting from the checked source model, monotonic edge addition and the
    /// ordered definition replay therefore preserve every source axiom.
    pub(super) fn checked_free_role_extension_nonempty(
        &self,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let source = &self.compiled().source_ontology;
        if !source.interner().is_public_concept(class)
            || source.len() > MAX_CARDINALITY_WITNESS_AXIOMS
        {
            return Ok(false);
        }
        let Some(definition) = binary_named_definition(source, class) else {
            return Ok(false);
        };
        let mut roles = BTreeSet::new();
        collect_definition_roles(source, definition, &mut roles, &mut BTreeSet::new());
        if roles.is_empty() {
            return Ok(false);
        }

        if self.source_consistency.get().is_none() {
            match self.check_consistency_portfolio(token)? {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
            }
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(false);
        };
        if !authority.is_for(source) {
            return Ok(false);
        }

        for role in roles {
            let Some(affected) = free_positive_role_source_safe(source, role) else {
                continue;
            };
            if !affected.contains(&class) {
                continue;
            }
            for raw in 0..source.interner().individual_count() {
                if token.is_some_and(CancellationToken::is_cancelled) {
                    return Err(ReasonerError::Cancelled);
                }
                let individual = IndividualName::from_raw(raw as u32);
                let mut overlay = BTreeSet::new();
                if !make_free_role_true(
                    source,
                    role,
                    &mut overlay,
                    individual,
                    definition,
                    &BTreeSet::new(),
                    token,
                    &mut BTreeSet::new(),
                    0,
                )? || overlay.is_empty()
                    || !free_role_endpoints_safe(source, role, &overlay, token)?
                    || !free_role_value(
                        source,
                        role,
                        &overlay,
                        individual,
                        &Concept::Named(class),
                        token,
                        &mut BTreeSet::new(),
                        0,
                    )?
                    || !authority.is_for(source)
                {
                    continue;
                }
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Certify a conservative one-subject extension whose outgoing edges land
    /// on a finite nominal class. Starting from any checked source model, add
    /// one fresh anonymous domain element, selected edges to pairwise-distinct
    /// existing nominals, and exactly the named type computed below. The
    /// independent replay verifies every class axiom at the fresh point plus
    /// every applicable domain/range axiom. Role hierarchy, characteristics,
    /// inverse uses of the selected role, the universal role, and reflexivity
    /// are rejected up front because they could change old-domain facts.
    pub(super) fn checked_anchored_extension_nonempty(
        &self,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        self.checked_anchored_extension(class, None, token)
    }

    /// Use the same exact fresh type to witness `sub ⊈ sup`. The fresh
    /// point's named memberships are defined to be precisely the independently
    /// closed and replayed type, so absence of `sup` is constructive negative
    /// evidence rather than a closed-world assumption about the source ABox.
    pub(super) fn checked_anchored_extension_non_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if sub == sup {
            return Ok(false);
        }
        self.checked_anchored_extension(sub, Some(sup), token)
    }

    fn checked_anchored_extension(
        &self,
        class: ConceptName,
        denied: Option<ConceptName>,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let compiled = self.compiled();
        let source = &compiled.source_ontology;
        if !source.interner().is_public_concept(class)
            || source.len() > MAX_CARDINALITY_WITNESS_AXIOMS
        {
            return Ok(false);
        }
        let fast = compiled
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source));
        if !fast.has_forall_subclass(class) {
            return Ok(false);
        }

        let mut candidates = Vec::new();
        for (_, axiom) in source.axioms() {
            let Axiom::SubClassOf(
                Concept::Named(target),
                Concept::Forall(Role::Atomic(role), filler),
            ) = axiom
            else {
                continue;
            };
            if *target != class {
                continue;
            }
            let Concept::Named(filler) = filler.as_ref() else {
                continue;
            };
            let Some(individuals) = finite_nominal_definition(source, *filler) else {
                continue;
            };
            if individuals.is_empty()
                || individuals.len() > MAX_ANCHORED_EXTENSION_TARGETS
                || !source.axioms().any(|(_, axiom)| {
                    matches!(axiom, Axiom::DifferentIndividuals(distinct)
                        if individuals.iter().all(|individual| distinct.contains(individual)))
                })
                || !anchored_source_safe(source, *role)
            {
                continue;
            }
            candidates.push((*role, individuals.into_iter().collect::<Vec<_>>()));
        }
        if candidates.is_empty() {
            return Ok(false);
        }

        if self.source_consistency.get().is_none() {
            match self.check_consistency_portfolio(token)? {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
            }
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(false);
        };
        if !authority.is_for(source) {
            return Ok(false);
        }

        for (role, individuals) in candidates {
            for count in 1..=individuals.len() {
                if token.is_some_and(CancellationToken::is_cancelled) {
                    return Err(ReasonerError::Cancelled);
                }
                let targets = &individuals[..count];
                let Some(classes) = close_anchored_fresh_type(source, class, role, targets, token)?
                else {
                    continue;
                };
                if classes.contains(&class)
                    && denied.is_none_or(|denied| !classes.contains(&denied))
                    && verify_anchored_fresh_type(source, &classes, role, targets, token)?
                    && authority.is_for(source)
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Replay positive ABox facts through named equivalence definitions.  This
    /// covers conjunction, disjunction, existential, nominal, self, explicitly
    /// distinct minimum-cardinality premises, and negative existentials whose
    /// finite nominal fillers are completely covered by explicit negative role
    /// assertions.  Other negative and universal premises intentionally miss:
    /// absence of an ABox edge is not evidence under OWL's open-world semantics.
    pub(super) fn checked_definition_nonempty(
        &self,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<bool, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let source = &self.compiled().source_ontology;
        if !source.interner().is_public_concept(class)
            || source.len() > MAX_CARDINALITY_WITNESS_AXIOMS
            || !source.axioms().any(|(_, axiom)| {
                matches!(axiom, Axiom::EquivalentClasses(expressions)
                    if expressions.iter().any(|expression| expression == &Concept::Named(class)))
            })
        {
            return Ok(false);
        }
        if self.source_consistency.get().is_none() {
            match self.check_consistency_portfolio(token)? {
                Consistency::Consistent => {}
                Consistency::Inconsistent | Consistency::Unknown => return Ok(false),
            }
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(false);
        };
        if !authority.is_for(source) {
            return Ok(false);
        }
        let query = Concept::Named(class);
        for raw in 0..source.interner().individual_count() {
            let individual = IndividualName::from_raw(raw as u32);
            if checked_positive_instance(source, individual, &query, token, &mut BTreeSet::new())? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    pub(super) fn checked_symmetric_nonempty(
        &self,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<SymmetricNonempty<'_>>, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(None);
        };
        let source = &self.compiled().source_ontology;
        if !authority.is_for(source)
            || !source.interner().is_public_concept(class)
            || source.len() > MAX_SYMMETRY_AXIOMS
            || authority.assertions.len() > MAX_ASSERTED_NONEMPTY_SOURCES
        {
            return Ok(None);
        }
        authority.run_symmetry_query(token, |budget| {
            symmetric_nonempty_with_budget(source, authority, class, budget)
        })
    }

    pub(super) fn checked_disjoint_instance_denial(
        &self,
        individual: IndividualName,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<CheckedInstanceDenial<'_>>, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(None);
        };
        let source = &self.compiled().source_ontology;
        if !authority.is_for(source)
            || source.len() > MAX_SYMMETRY_AXIOMS
            || !source.interner().is_public_concept(class)
            || !self
                .compiled()
                .nonempty_fast_index
                .get_or_init(|| NonemptyFastIndex::build(source))
                .has_disjoint_class(class)
        {
            return Ok(None);
        }
        authority.run_symmetry_query(token, |budget| {
            for (assertion, axiom) in source.axioms() {
                if !budget.step(0)? {
                    return Ok(None);
                }
                let Axiom::ClassAssertion(Concept::Named(actual), actual_individual) = axiom else {
                    continue;
                };
                if *actual_individual != individual || *actual == class {
                    continue;
                }
                let Some(disjoint) =
                    find_disjoint_axiom_with_budget(source, *actual, class, budget)?
                else {
                    if budget.exhausted {
                        return Ok(None);
                    }
                    continue;
                };
                return Ok(Some(CheckedInstanceDenial {
                    _consistency: authority,
                    _assertion: assertion,
                    _disjoint: disjoint,
                }));
            }
            Ok(None)
        })
    }

    pub(super) fn checked_symmetric_instance_denial(
        &self,
        individual: IndividualName,
        class: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<SymmetricInstanceDenial<'_>>, ReasonerError> {
        if token.is_some_and(CancellationToken::is_cancelled) {
            return Err(ReasonerError::Cancelled);
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(None);
        };
        let source = &self.compiled().source_ontology;
        if !authority.is_for(source)
            || source.len() > MAX_SYMMETRY_AXIOMS
            || !source.interner().is_public_concept(class)
            || source.interner().resolve_individual(individual).is_none()
        {
            return Ok(None);
        }
        if authority.checked_instance_denial(source, individual, class, token)? {
            return Ok(Some(SymmetricInstanceDenial {
                _consistency: authority,
                _class: class,
            }));
        }
        if !self
            .compiled()
            .nonempty_fast_index
            .get_or_init(|| NonemptyFastIndex::build(source))
            .has_binary_or_super(class)
        {
            return Ok(None);
        }
        authority.run_symmetry_query(token, |budget| {
            for (_, axiom) in source.axioms() {
                if !budget.step(0)? {
                    return Ok(None);
                }
                let Axiom::SubClassOf(_, Concept::Or(options)) = axiom else {
                    continue;
                };
                if options.len() != 2 {
                    continue;
                }
                let (Concept::Named(left), Concept::Named(right)) = (&options[0], &options[1])
                else {
                    continue;
                };
                let other = if *left == class {
                    *right
                } else if *right == class {
                    *left
                } else {
                    continue;
                };
                if find_disjoint_axiom_with_budget(source, class, other, budget)?.is_none() {
                    if budget.exhausted {
                        return Ok(None);
                    }
                    continue;
                }
                // Existing named individuals cannot use the schema-only
                // disjoint-union theorem. The complete ABox must be invariant.
                if !authority.verifies_swap_with_budget(source, class, other, budget)? {
                    if budget.exhausted {
                        return Ok(None);
                    }
                    continue;
                }
                return Ok(Some(SymmetricInstanceDenial {
                    _consistency: authority,
                    _class: class,
                }));
            }
            Ok(None)
        })
    }

    pub(super) fn checked_symmetric_non_subsumption(
        &self,
        sub: ConceptName,
        sup: ConceptName,
        token: Option<&CancellationToken>,
    ) -> Result<Option<SymmetricNonSubsumption<'_>>, ReasonerError> {
        if sub == sup || token.is_some_and(CancellationToken::is_cancelled) {
            return if sub == sup {
                Ok(None)
            } else {
                Err(ReasonerError::Cancelled)
            };
        }
        let Some(authority) = self.source_consistency.get() else {
            return Ok(None);
        };
        let source = &self.compiled().source_ontology;
        if !authority.is_for(source)
            || !source.interner().is_public_concept(sub)
            || !source.interner().is_public_concept(sup)
            || source.len() > MAX_SYMMETRY_AXIOMS
        {
            return Ok(None);
        }

        authority.run_symmetry_query(token, |budget| {
            for (cover, axiom) in source.axioms() {
                if !budget.step(0)? {
                    return Ok(None);
                }
                let Axiom::SubClassOf(_, Concept::Or(options)) = axiom else {
                    continue;
                };
                if options.len() != 2 {
                    continue;
                }
                let (Concept::Named(left), Concept::Named(right)) = (&options[0], &options[1])
                else {
                    continue;
                };
                let other = if *left == sup {
                    *right
                } else if *right == sup {
                    *left
                } else {
                    continue;
                };
                let Some(disjoint) = find_disjoint_axiom_with_budget(source, sup, other, budget)?
                else {
                    if budget.exhausted {
                        return Ok(None);
                    }
                    continue;
                };
                // If sub is the other arm, explicit disjointness and nonemptiness
                // suffice. Otherwise the transposition must fix sub and transport
                // a hypothetical sub⊑sup theorem to sub⊑other.
                if sub != other
                    && !authority
                        .verifies_schema_or_full_swap_with_budget(source, sup, other, budget)?
                {
                    if budget.exhausted {
                        return Ok(None);
                    }
                    continue;
                }
                let nonempty = if let Some(value) = self.checked_asserted_nonempty(sub) {
                    CheckedNonemptyBasis::Asserted { _evidence: value }
                } else if let Some(value) = self.checked_derived_nonempty(sub, token)? {
                    CheckedNonemptyBasis::Derived { _evidence: value }
                } else if let Some(value) =
                    symmetric_nonempty_with_budget(source, authority, sub, budget)?
                {
                    CheckedNonemptyBasis::Symmetric { _evidence: value }
                } else {
                    continue;
                };
                return Ok(Some(SymmetricNonSubsumption {
                    _nonempty: nonempty,
                    _cover: cover,
                    _disjoint: disjoint,
                    _other: other,
                }));
            }
            Ok(None)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::{DataRange, Datatype, Facet, Literal};

    #[test]
    fn instance_frontier_policy_defaults_on_and_accepts_explicit_disablement() {
        assert!(instance_frontier_enabled_from_value(None));
        assert!(instance_frontier_enabled_from_value(Some("1")));
        assert!(!instance_frontier_enabled_from_value(Some("0")));
        assert!(!instance_frontier_enabled_from_value(Some("false")));

        let (source, left, _) = disjoint_swap_source(false);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_checked_instance_frontier(false);
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(
            session
                .checked_symmetric_instance_denial(IndividualName::from_raw(0), left, None)
                .unwrap()
                .is_none()
        );
        assert_eq!(
            session.instance_orbit_stats(),
            InstanceOrbitStats {
                enabled: false,
                queries: 1,
                ..InstanceOrbitStats::default()
            }
        );
        let child = session.fork_for_compiled(Arc::clone(session.compiled()));
        assert!(!child.checked_instance_frontier);

        let (source, left, _) = disjoint_swap_source(false);
        let enabled = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(enabled.check_consistency(), Consistency::Consistent);
        assert!(
            enabled
                .checked_symmetric_instance_denial(IndividualName::from_raw(0), left, None)
                .unwrap()
                .is_some()
        );
        let disabled = enabled.with_checked_instance_frontier(false);
        assert!(disabled.source_consistency.get().is_none());
        assert_eq!(disabled.check_consistency(), Consistency::Consistent);
        assert!(
            disabled
                .checked_symmetric_instance_denial(IndividualName::from_raw(0), left, None)
                .unwrap()
                .is_none()
        );
    }

    fn fixture() -> (
        ReasonerSession,
        ConceptName,
        ConceptName,
        sroiq_syntax::IndividualName,
    ) {
        let mut source = Ontology::new();
        let [a, b] = ["A", "B"].map(|s| source.interner_mut().intern_concept(s));
        let x = source.interner_mut().intern_individual("x");
        source.add_axiom(Axiom::ClassAssertion(Concept::Named(a), x));
        (
            ReasonerSession::from_ontology(source)
                .unwrap()
                .with_finite_models(false)
                .with_countermodel_reuse(false),
            a,
            b,
            x,
        )
    }
    #[test]
    fn assertion_needs_exact_decided_source_and_never_creates_a_model() {
        let (session, a, b, _) = fixture();
        assert!(session.checked_asserted_nonempty(a).is_none());
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.checked_asserted_nonempty(a).is_some());
        assert!(session.checked_asserted_nonempty(b).is_none());
        assert_eq!(
            session.is_satisfiable(&Concept::Named(a)).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert!(session.cached_countermodels().is_empty());
        assert!(
            session
                .countermodel_witness(
                    ModelQuery::Satisfiable(&Concept::Named(a)),
                    &crate::finite_model::QueryLimits::default(),
                    None
                )
                .unwrap()
                .is_none()
        );
        let mut other =
            ReasonerSession::from_ontology((*session.compiled().source_ontology).clone()).unwrap();
        other.source_consistency = session.source_consistency.clone(); // deliberately stale owner
        assert!(other.checked_asserted_nonempty(a).is_none());
        let fork = session.fork_for_compiled(session.compiled().clone());
        assert!(fork.checked_asserted_nonempty(a).is_none());
    }
    #[test]
    fn inconsistent_and_unknown_assertions_supply_no_authority() {
        let (session, a, _, x) = fixture();
        let mut source = (*session.compiled().source_ontology).clone();
        source.add_axiom(Axiom::SubClassOf(Concept::Named(a), Concept::Bottom));
        let inconsistent = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false);
        assert_eq!(inconsistent.check_consistency(), Consistency::Inconsistent);
        assert!(inconsistent.checked_asserted_nonempty(a).is_none());
        assert_eq!(
            inconsistent.is_satisfiable(&Concept::Named(a)).unwrap(),
            SatisfiabilityResult::Unsatisfiable
        );
        let mut source = (*session.compiled().source_ontology).clone();
        let p = source.interner_mut().intern_data_property("p");
        source.extend_axioms([
            Axiom::DataPropertyAssertion(p, x, Literal::typed("7", Datatype::Integer)),
            Axiom::ClassAssertion(
                Concept::DataAllValuesFrom(
                    p,
                    DataRange::Datatype(Datatype::Custom("urn:unsupported".into())),
                ),
                x,
            ),
        ]);
        let unknown = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false);
        assert_eq!(unknown.check_consistency(), Consistency::Unknown);
        assert!(unknown.checked_asserted_nonempty(a).is_none());
    }
    #[test]
    fn edit_retraction_and_cancel_detach_authority_from_sibling_snapshot() {
        let (mut session, a, b, x) = fixture();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let sibling = session.clone();
        let delta = crate::precondition::AboxDelta {
            adds: vec![Axiom::ClassAssertion(Concept::Named(b), x)],
            removes: vec![],
        };
        let token = CancellationToken::new();
        token.cancel();
        assert!(
            session
                .apply_abox_delta_with_threads_and_cancel(&delta, 1, &token)
                .is_err()
        );
        assert!(session.checked_asserted_nonempty(a).is_some());
        session.apply_abox_delta_with_threads(&delta, 1).unwrap();
        assert!(session.checked_asserted_nonempty(a).is_none());
        assert!(session.checked_asserted_nonempty(b).is_none());
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.checked_asserted_nonempty(b).is_some());
        session
            .apply_abox_delta_with_threads(
                &crate::precondition::AboxDelta {
                    adds: vec![],
                    removes: delta.adds,
                },
                1,
            )
            .unwrap();
        assert!(session.checked_asserted_nonempty(b).is_none());
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.checked_asserted_nonempty(b).is_none());
        assert!(sibling.checked_asserted_nonempty(a).is_some());
        assert!(sibling.checked_asserted_nonempty(b).is_none());
        let token = CancellationToken::new();
        token.cancel();
        assert!(session.is_named_satisfiable_with_cancel(a, &token).is_err());
    }

    #[test]
    fn vocabulary_growth_refreshes_exact_source_consistency_for_every_symbol_kind() {
        for kind in 0..4 {
            let (mut session, a, _, _) = fixture();
            assert_eq!(session.check_consistency(), Consistency::Consistent);
            let sibling = session.clone();
            for _ in 0..2 {
                // new name, then an existing name with a new source owner
                let old_source = session.compiled().source_ontology.clone();
                match kind {
                    0 => {
                        session.intern_individuals(&["urn:new-individual"]);
                    }
                    1 => {
                        session.intern_concepts(&["urn:new-concept"]);
                    }
                    2 => {
                        session.intern_roles(&["urn:new-role"]);
                    }
                    _ => {
                        session.intern_data_properties(&["urn:new-data-property"]);
                    }
                }
                assert!(!Arc::ptr_eq(
                    &old_source,
                    &session.compiled().source_ontology
                ));
                assert!(session.source_consistency.get().is_none());
                assert!(session.checked_asserted_nonempty(a).is_none());
                assert!(sibling.checked_asserted_nonempty(a).is_some());
                let token = CancellationToken::new();
                token.cancel();
                assert!(session.is_named_satisfiable_with_cancel(a, &token).is_err());
                assert!(session.checked_asserted_nonempty(a).is_none());
                assert_eq!(session.check_consistency(), Consistency::Consistent);
                assert!(session.checked_asserted_nonempty(a).is_some());
                assert_eq!(session.check_consistency(), Consistency::Consistent);
                assert!(session.checked_asserted_nonempty(a).is_some());
                assert!(session.cached_countermodels().is_empty());
            }
        }
    }

    #[test]
    fn empty_vocabulary_requests_preserve_authority_when_source_owner_is_unchanged() {
        let (mut session, a, _, _) = fixture();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let authority = session.source_consistency.clone();
        let source = session.compiled().source_ontology.clone();
        assert!(session.intern_concepts(&[]).is_empty());
        assert!(session.intern_data_properties(&[]).is_empty());
        assert!(Arc::ptr_eq(&source, &session.compiled().source_ontology));
        assert!(Arc::ptr_eq(&authority, &session.source_consistency));
        assert!(session.checked_asserted_nonempty(a).is_some());
    }

    #[test]
    fn checked_implication_derives_nonempty_without_fabricating_a_model() {
        let mut source = Ontology::new();
        let request = source.interner_mut().intern_concept("Request");
        let ready = source.interner_mut().intern_concept("Ready");
        let x = source.interner_mut().intern_individual("request");
        source.extend_axioms([
            Axiom::ClassAssertion(Concept::Named(request), x),
            Axiom::SubClassOf(Concept::Named(request), Concept::Named(ready)),
        ]);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false)
            .with_positive_implications(true);
        assert!(
            session
                .checked_derived_nonempty(ready, None)
                .unwrap()
                .is_none()
        );
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(
            session
                .checked_derived_nonempty(ready, None)
                .unwrap()
                .is_some()
        );
        assert_eq!(
            session.is_satisfiable(&Concept::Named(ready)).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert!(session.cached_countermodels().is_empty());
        assert!(
            session
                .countermodel_witness(
                    ModelQuery::Satisfiable(&Concept::Named(ready)),
                    &crate::finite_model::QueryLimits::default(),
                    None,
                )
                .unwrap()
                .is_none()
        );

        let disabled = session.clone().with_positive_implications(false);
        assert!(
            disabled
                .checked_derived_nonempty(ready, None)
                .unwrap()
                .is_none()
        );
        let mut foreign =
            ReasonerSession::from_ontology((*session.compiled().source_ontology).clone()).unwrap();
        foreign.source_consistency = session.source_consistency.clone();
        assert!(
            foreign
                .checked_derived_nonempty(ready, None)
                .unwrap()
                .is_none()
        );
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.checked_derived_nonempty(ready, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
    }

    fn exact_cardinality_source(
        omit_negative: bool,
        omit_difference: bool,
        constrain_leaf: bool,
    ) -> (Ontology, ConceptName, ConceptName) {
        let mut source = Ontology::new();
        let base = source.interner_mut().intern_concept("Base");
        let filler = source.interner_mut().intern_concept("FiniteFiller");
        let exact = source.interner_mut().intern_concept("ExactTwo");
        let leaf = source.interner_mut().intern_concept("Leaf");
        let role = source.interner_mut().intern_role("hasPart");
        let witness = source.interner_mut().intern_individual("witness");
        let first = source.interner_mut().intern_individual("first");
        let second = source.interner_mut().intern_individual("second");
        let third = source.interner_mut().intern_individual("third");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(filler),
                Concept::Or(vec![
                    Concept::Nominal(first),
                    Concept::Nominal(second),
                    Concept::Nominal(third),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(exact),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::exactly(2, Role::Atomic(role), Concept::Named(filler)),
                ]),
            ]),
            Axiom::SubClassOf(Concept::Named(leaf), Concept::Named(exact)),
            Axiom::ClassAssertion(Concept::Named(base), witness),
            Axiom::ObjectPropertyAssertion(Role::Atomic(role), witness, first),
            Axiom::ObjectPropertyAssertion(Role::Atomic(role), witness, second),
        ]);
        if !omit_negative {
            source.add_axiom(Axiom::NegativeObjectPropertyAssertion(
                Role::Atomic(role),
                witness,
                third,
            ));
        }
        if !omit_difference {
            source.add_axiom(Axiom::DifferentIndividuals(vec![first, second, third]));
        }
        if constrain_leaf {
            source.add_axiom(Axiom::DisjointClasses(vec![
                Concept::Named(leaf),
                Concept::Named(exact),
            ]));
        }
        (source, exact, leaf)
    }

    #[test]
    fn complete_finite_cardinality_abox_certifies_nonempty_class_and_upper_only_leaf() {
        let (mut source, exact, leaf) = exact_cardinality_source(false, false, false);
        let base = source.interner().get_concept("Base").unwrap();
        let filler = source.interner().get_concept("FiniteFiller").unwrap();
        let role = source.interner().get_role("hasPart").unwrap();
        let incompatible = source.interner_mut().intern_concept("ExactThree");
        let nested = source.interner_mut().intern_concept("NestedExactTwo");
        let secondary_filler = source.interner_mut().intern_concept("SecondaryFiller");
        source.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(incompatible),
            Concept::And(vec![
                Concept::Named(base),
                Concept::exactly(3, Role::Atomic(role), Concept::Named(filler)),
            ]),
        ]));
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(nested),
                Concept::And(vec![
                    Concept::Named(exact),
                    Concept::exactly(2, Role::Atomic(role), Concept::Named(secondary_filler)),
                ]),
            ]),
            Axiom::SubClassOf(Concept::Named(nested), Concept::Named(exact)),
        ]);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.checked_cardinality_nonempty(exact, None).unwrap());
        assert!(session.checked_cardinality_nonempty(leaf, None).unwrap());
        assert!(session.checked_incompatible_cardinality_classes(exact, incompatible));
        assert!(session.checked_incompatible_cardinality_classes(leaf, incompatible));
        assert_eq!(
            inherited_exact_named_cardinality_definitions(
                &session.compiled().source_ontology,
                nested
            )
            .len(),
            2
        );
        assert!(session.checked_incompatible_cardinality_classes(nested, incompatible));
        assert!(!session.checked_incompatible_cardinality_classes(exact, exact));
        assert!(
            session
                .checked_incompatible_cardinality_non_subsumption(leaf, incompatible, None)
                .unwrap()
        );
        assert_eq!(
            session.is_named_subsumed_by(leaf, incompatible).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(
            session.is_named_satisfiable(leaf).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert!(session.cached_countermodels().is_empty());
    }

    #[test]
    fn replayed_singleton_nominal_denies_refined_exact_cardinality() {
        let (mut source, exact, leaf) = exact_cardinality_source(false, false, false);
        let base = source.interner().get_concept("Base").unwrap();
        let filler = source.interner().get_concept("FiniteFiller").unwrap();
        let role = source.interner().get_role("hasPart").unwrap();
        let first = source.interner().get_individual("first").unwrap();
        let quality = source.interner_mut().intern_concept("Quality");
        let qualified = source.interner_mut().intern_concept("QualifiedFiller");
        let restricted = source.interner_mut().intern_concept("RestrictedExactTwo");
        let has_quality = source.interner_mut().intern_role("hasQuality");
        let special = source.interner_mut().intern_individual("special");
        source.extend_axioms([
            Axiom::ClassAssertion(Concept::Named(quality), special),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_quality), first, special),
            Axiom::EquivalentClasses(vec![
                Concept::Named(qualified),
                Concept::And(vec![
                    Concept::Named(filler),
                    Concept::Exists(
                        Role::Atomic(has_quality),
                        Box::new(Concept::Nominal(special)),
                    ),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(restricted),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::exactly(2, Role::Atomic(role), Concept::Named(qualified)),
                ]),
            ]),
        ]);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(
            session
                .checked_replayed_nominal_non_subsumption(exact, restricted, None)
                .unwrap()
        );
        assert!(
            session
                .checked_replayed_nominal_non_subsumption(leaf, restricted, None)
                .unwrap()
        );
        assert_eq!(
            session.is_named_subsumed_by(exact, restricted).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(
            session.is_named_subsumed_by(leaf, restricted).unwrap(),
            SubsumptionResult::NotSubsumed
        );
    }

    #[test]
    fn asserted_role_minimization_denies_incompatible_existential_filler() {
        let (mut source, exact, _) = exact_cardinality_source(false, false, false);
        let base = source.interner().get_concept("Base").unwrap();
        let filler = source.interner().get_concept("FiniteFiller").unwrap();
        let role = source.interner().get_role("hasPart").unwrap();
        let witness = source.interner().get_individual("witness").unwrap();
        let incompatible = source.interner_mut().intern_concept("ExactThree");
        let object_carrier = source.interner_mut().intern_concept("ObjectCarrier");
        let possible = source.interner_mut().intern_concept("PossibleObject");
        let strict = source.interner_mut().intern_concept("StrictObject");
        let has_shape = source.interner_mut().intern_role("hasShape");
        let object = source.interner_mut().intern_individual("object");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(incompatible),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::exactly(3, Role::Atomic(role), Concept::Named(filler)),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(object_carrier),
                Concept::Nominal(object),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(possible),
                Concept::Named(object_carrier),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(strict),
                Concept::And(vec![
                    Concept::Named(object_carrier),
                    Concept::Exists(
                        Role::Atomic(has_shape),
                        Box::new(Concept::Named(incompatible)),
                    ),
                ]),
            ]),
            Axiom::SubClassOf(
                Concept::Named(object_carrier),
                Concept::Exists(Role::Atomic(has_shape), Box::new(Concept::Named(base))),
            ),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_shape), object, witness),
        ]);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(
            session
                .checked_asserted_role_minimized_non_subsumption(possible, strict, None)
                .unwrap()
        );
        assert_eq!(
            session.is_named_subsumed_by(possible, strict).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert!(
            complete_cardinality_witnesses(
                &session.compiled().source_ontology,
                exact,
                None,
                &mut BTreeSet::new(),
            )
            .unwrap()
            .contains(&witness)
        );
    }

    #[test]
    fn finite_nominal_range_and_explicit_denials_certify_qualified_upper_bounds() {
        let (mut source, exact, _) = exact_cardinality_source(false, false, false);
        let filler = source.interner().get_concept("FiniteFiller").unwrap();
        let role = source.interner().get_role("hasPart").unwrap();
        let witness = source.interner().get_individual("witness").unwrap();
        source.add_axiom(Axiom::ObjectPropertyRange(
            Role::Atomic(role),
            Concept::Named(filler),
        ));
        assert!(
            checked_positive_instance(
                &source,
                witness,
                &Concept::Named(exact),
                None,
                &mut BTreeSet::new(),
            )
            .unwrap()
        );

        let mut open = Ontology::with_interner(source.interner().clone());
        for (_, axiom) in source.axioms() {
            if !matches!(axiom, Axiom::NegativeObjectPropertyAssertion(..)) {
                open.add_axiom(axiom.clone());
            }
        }
        assert!(
            !checked_positive_instance(
                &open,
                witness,
                &Concept::Named(exact),
                None,
                &mut BTreeSet::new(),
            )
            .unwrap()
        );
    }

    #[test]
    fn cardinality_nonempty_rejects_open_or_non_distinct_fillers_and_constrained_leaves() {
        for (omit_negative, omit_difference, constrain_leaf) in [
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ] {
            let (source, exact, leaf) =
                exact_cardinality_source(omit_negative, omit_difference, constrain_leaf);
            let session = ReasonerSession::from_ontology(source).unwrap();
            assert_eq!(session.check_consistency(), Consistency::Consistent);
            let query = if constrain_leaf { leaf } else { exact };
            assert!(!session.checked_cardinality_nonempty(query, None).unwrap());
        }
    }

    #[test]
    fn cardinality_nonempty_observes_cancellation_without_publishing_state() {
        let (source, exact, _) = exact_cardinality_source(false, false, false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.checked_cardinality_nonempty(exact, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(session.checked_cardinality_nonempty(exact, None).unwrap());
    }

    #[test]
    fn cardinality_nonempty_composes_base_witnesses_and_finite_qualified_fillers() {
        let (mut source, exact, _) = exact_cardinality_source(false, false, false);
        let carrier = source.interner().get_concept("FiniteFiller").unwrap();
        let has_part = source.interner().get_role("hasPart").unwrap();
        let first = source.interner().get_individual("first").unwrap();
        let second = source.interner().get_individual("second").unwrap();
        let mark = source.interner_mut().intern_individual("mark");
        let has_mark = source.interner_mut().intern_role("hasMark");
        let qualified = source.interner_mut().intern_concept("QualifiedFiller");
        let nested = source.interner_mut().intern_concept("NestedExactTwo");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(qualified),
                Concept::And(vec![
                    Concept::Named(carrier),
                    Concept::Exists(Role::Atomic(has_mark), Box::new(Concept::Nominal(mark))),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(nested),
                Concept::And(vec![
                    Concept::Named(exact),
                    Concept::exactly(2, Role::Atomic(has_part), Concept::Named(qualified)),
                ]),
            ]),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_mark), first, mark),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_mark), second, mark),
        ]);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.checked_cardinality_nonempty(nested, None).unwrap());
        assert_eq!(
            session.is_named_satisfiable(nested).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
    }

    fn anchored_polygon_source(
        omit_difference: bool,
        inverse_use: bool,
        unrelated_reflexive: bool,
    ) -> (Ontology, ConceptName) {
        let mut source = Ontology::new();
        let point = source.interner_mut().intern_concept("Point");
        let line = source.interner_mut().intern_concept("LinePoint");
        let shape = source.interner_mut().intern_concept("Shape");
        let polygon = source.interner_mut().intern_concept("Polygon");
        let has_point = source.interner_mut().intern_role("hasPoint");
        let unrelated = source.interner_mut().intern_role("unrelated");
        let points = (0..5)
            .map(|index| {
                let name = format!("p{index}");
                source.interner_mut().intern_individual(&name)
            })
            .collect::<Vec<_>>();
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(line),
                Concept::Or(points.iter().copied().map(Concept::Nominal).collect()),
            ]),
            Axiom::SubClassOf(Concept::Named(line), Concept::Named(point)),
            Axiom::SubClassOf(
                Concept::Named(shape),
                Concept::AtLeast(3, Role::Atomic(has_point), Box::new(Concept::Named(point))),
            ),
            Axiom::SubClassOf(Concept::Named(polygon), Concept::Named(shape)),
            Axiom::SubClassOf(
                Concept::Named(polygon),
                Concept::Forall(Role::Atomic(has_point), Box::new(Concept::Named(line))),
            ),
            Axiom::ObjectPropertyRange(Role::Atomic(has_point), Concept::Named(point)),
        ]);
        if !omit_difference {
            source.add_axiom(Axiom::DifferentIndividuals(points));
        }
        if inverse_use {
            source.add_axiom(Axiom::SubClassOf(
                Concept::Named(point),
                Concept::Forall(Role::Inverse(has_point), Box::new(Concept::Named(point))),
            ));
        }
        if unrelated_reflexive {
            source.add_axiom(Axiom::ReflexiveObjectProperty(Role::Atomic(unrelated)));
        }
        (source, polygon)
    }

    #[test]
    fn finite_nominal_successors_certify_a_conservative_fresh_subject() {
        let (source, polygon) = anchored_polygon_source(false, false, false);
        let point = source.interner().get_concept("Point").unwrap();
        let shape = source.interner().get_concept("Shape").unwrap();
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        assert!(
            session
                .checked_anchored_extension_nonempty(polygon, None)
                .unwrap()
        );
        assert!(
            session
                .checked_anchored_extension_non_subsumption(polygon, point, None)
                .unwrap()
        );
        assert!(
            !session
                .checked_anchored_extension_non_subsumption(polygon, shape, None)
                .unwrap()
        );
        assert_eq!(
            session.is_named_satisfiable(polygon).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
    }

    #[test]
    fn primitive_lhs_classes_can_be_interpreted_as_empty() {
        let mut source = Ontology::new();
        let primitive = source.interner_mut().intern_concept("Primitive");
        let base = source.interner_mut().intern_concept("Base");
        source.extend_axioms([
            Axiom::SubClassOf(Concept::Named(primitive), Concept::Named(base)),
            Axiom::SubClassOf(Concept::Named(primitive), Concept::Top),
            Axiom::DisjointClasses(vec![Concept::Named(primitive), Concept::Named(base)]),
        ]);
        assert!(named_class_can_be_empty(&source, primitive));

        let owner = source.interner_mut().intern_individual("owner");
        source.add_axiom(Axiom::ClassAssertion(Concept::Named(primitive), owner));
        assert!(!named_class_can_be_empty(&source, primitive));

        let mut rhs = Ontology::new();
        let primitive = rhs.interner_mut().intern_concept("Primitive");
        let base = rhs.interner_mut().intern_concept("Base");
        rhs.add_axiom(Axiom::SubClassOf(
            Concept::Named(base),
            Concept::Named(primitive),
        ));
        assert!(named_class_can_be_empty(&rhs, primitive));
        let owner = rhs.interner_mut().intern_individual("owner");
        rhs.add_axiom(Axiom::ClassAssertion(Concept::Named(base), owner));
        assert!(!named_class_can_be_empty(&rhs, primitive));

        let mut defined = Ontology::new();
        let primitive = defined.interner_mut().intern_concept("Primitive");
        let base = defined.interner_mut().intern_concept("Base");
        defined.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(primitive),
            Concept::Named(base),
        ]));
        assert!(!named_class_can_be_empty(&defined, primitive));
    }

    fn relocated_nominal_source(assert_edge: bool) -> (Ontology, ConceptName, ConceptName) {
        let mut source = Ontology::new();
        let point = source.interner_mut().intern_concept("Point");
        let line = source.interner_mut().intern_concept("Line");
        let length = source.interner_mut().intern_concept("Length");
        let similar_point = source.interner_mut().intern_concept("SimilarPoint");
        let needs_similar = source.interner_mut().intern_concept("NeedsSimilar");
        let compared = source.interner_mut().intern_role("compared");
        let point_name = source.interner_mut().intern_individual("point");
        let similar = source.interner_mut().intern_individual("similar");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![Concept::Named(line), Concept::Nominal(point_name)]),
            Axiom::SubClassOf(Concept::Named(line), Concept::Named(point)),
            Axiom::EquivalentClasses(vec![
                Concept::Named(similar_point),
                Concept::And(vec![
                    Concept::Named(point),
                    Concept::Exists(Role::Atomic(compared), Box::new(Concept::Nominal(similar))),
                ]),
            ]),
            Axiom::SubClassOf(
                Concept::Named(needs_similar),
                Concept::Exists(Role::Atomic(compared), Box::new(Concept::Nominal(similar))),
            ),
            Axiom::ClassAssertion(Concept::Named(length), similar),
        ]);
        if assert_edge {
            source.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(compared),
                point_name,
                similar,
            ));
        }
        (source, line, similar_point)
    }

    #[test]
    fn isolated_nominal_relocation_certifies_non_subsumption() {
        let (source, line, similar_point) = relocated_nominal_source(false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(
            session
                .checked_relocated_nominal_non_subsumption(line, similar_point, None)
                .unwrap()
        );

        let (asserted, line, similar_point) = relocated_nominal_source(true);
        let asserted = ReasonerSession::from_ontology(asserted).unwrap();
        assert!(
            !asserted
                .checked_relocated_nominal_non_subsumption(line, similar_point, None)
                .unwrap()
        );
    }

    fn coordinated_nominal_relocation_source(
        asserted_red_edge: bool,
    ) -> (Ontology, ConceptName, ConceptName) {
        let mut source = Ontology::new();
        let image = source.interner_mut().intern_concept("Image");
        let object = source.interner_mut().intern_concept("Object");
        let colour = source.interner_mut().intern_concept("Colour");
        let office_door = source.interner_mut().intern_concept("OfficeDoor");
        let fire_extinguisher = source.interner_mut().intern_concept("FireExtinguisher");
        let floor = source.interner_mut().intern_concept("Floor");
        let image_with_door = source.interner_mut().intern_concept("ImageWithDoor");
        let image_with_fire = source.interner_mut().intern_concept("ImageWithFire");
        let has_colour = source.interner_mut().intern_role("hasColour");
        let contains = source.interner_mut().intern_role("contains");
        let image_name = source.interner_mut().intern_individual("image");
        let door_name = source.interner_mut().intern_individual("door");
        let blue = source.interner_mut().intern_individual("blue");
        let red = source.interner_mut().intern_individual("red");
        let dark_red = source.interner_mut().intern_individual("darkRed");
        let yellow = source.interner_mut().intern_individual("yellow");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(office_door),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(blue))),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(fire_extinguisher),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Or(vec![
                        Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(red))),
                        Concept::Exists(
                            Role::Atomic(has_colour),
                            Box::new(Concept::Nominal(dark_red)),
                        ),
                    ]),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(floor),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Or(vec![
                        Concept::Exists(
                            Role::Atomic(has_colour),
                            Box::new(Concept::Nominal(dark_red)),
                        ),
                        Concept::Exists(
                            Role::Atomic(has_colour),
                            Box::new(Concept::Nominal(yellow)),
                        ),
                    ]),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(image_with_door),
                Concept::And(vec![
                    Concept::Named(image),
                    Concept::Exists(
                        Role::Atomic(contains),
                        Box::new(Concept::Named(office_door)),
                    ),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(image_with_fire),
                Concept::And(vec![
                    Concept::Named(image),
                    Concept::Exists(
                        Role::Atomic(contains),
                        Box::new(Concept::Named(fire_extinguisher)),
                    ),
                ]),
            ]),
            Axiom::ClassAssertion(Concept::Named(image), image_name),
            Axiom::ClassAssertion(Concept::Named(object), door_name),
            Axiom::ClassAssertion(Concept::Named(colour), blue),
            Axiom::ClassAssertion(Concept::Named(colour), red),
            Axiom::ClassAssertion(Concept::Named(colour), dark_red),
            Axiom::ClassAssertion(Concept::Named(colour), yellow),
            Axiom::DifferentIndividuals(vec![blue, red, dark_red, yellow]),
            Axiom::ObjectPropertyDomain(Role::Atomic(has_colour), Concept::Named(object)),
            Axiom::ObjectPropertyRange(Role::Atomic(has_colour), Concept::Named(colour)),
            Axiom::DisjointClasses(vec![Concept::Named(object), Concept::Named(colour)]),
        ]);
        if asserted_red_edge {
            source.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(has_colour),
                door_name,
                red,
            ));
        }
        (source, image_with_door, image_with_fire)
    }

    #[test]
    fn coordinated_nominal_relocation_certifies_role_family_countermodel() {
        let (source, image_with_door, image_with_fire) =
            coordinated_nominal_relocation_source(false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(
            session
                .checked_coordinated_nominal_relocation_non_subsumption(
                    image_with_door,
                    image_with_fire,
                    None,
                )
                .unwrap()
        );

        let (asserted, image_with_door, image_with_fire) =
            coordinated_nominal_relocation_source(true);
        let asserted = ReasonerSession::from_ontology(asserted).unwrap();
        assert!(
            !asserted
                .checked_coordinated_nominal_relocation_non_subsumption(
                    image_with_door,
                    image_with_fire,
                    None,
                )
                .unwrap()
        );
    }

    #[test]
    fn coordinated_nominal_relocation_observes_cancellation() {
        let (source, image_with_door, image_with_fire) =
            coordinated_nominal_relocation_source(false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.checked_coordinated_nominal_relocation_non_subsumption(
                image_with_door,
                image_with_fire,
                Some(&token),
            ),
            Err(ReasonerError::Cancelled)
        ));
    }

    #[test]
    fn singleton_carrier_combines_subclass_and_asserted_conjuncts() {
        let mut source = Ontology::new();
        let carrier = source.interner_mut().intern_concept("Carrier");
        let left = source.interner_mut().intern_concept("Left");
        let right = source.interner_mut().intern_concept("Right");
        let sub = source.interner_mut().intern_concept("Sub");
        let sup = source.interner_mut().intern_concept("Sup");
        let owner = source.interner_mut().intern_individual("owner");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![Concept::Named(carrier), Concept::Nominal(owner)]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(sub),
                Concept::And(vec![Concept::Named(carrier), Concept::Named(left)]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(sup),
                Concept::And(vec![
                    Concept::Named(carrier),
                    Concept::Named(left),
                    Concept::Named(right),
                ]),
            ]),
            Axiom::ClassAssertion(Concept::Named(right), owner),
        ]);
        let session = ReasonerSession::from_ontology(source.clone()).unwrap();
        assert!(
            session
                .checked_singleton_carrier_subsumption(sub, sup, None)
                .unwrap()
        );

        let mut unsupported = Ontology::with_interner(source.interner().clone());
        unsupported.extend_axioms(
            source
                .axioms()
                .filter(|(_, axiom)| {
                    !matches!(axiom, Axiom::ClassAssertion(Concept::Named(class), _)
                        if *class == right)
                })
                .map(|(_, axiom)| axiom.clone()),
        );
        let unsupported = ReasonerSession::from_ontology(unsupported).unwrap();
        assert!(
            !unsupported
                .checked_singleton_carrier_subsumption(sub, sup, None)
                .unwrap()
        );
    }

    fn replayed_nominal_source(candidate_has_red: bool) -> (Ontology, ConceptName, ConceptName) {
        let mut source = Ontology::new();
        let object = source.interner_mut().intern_concept("Object");
        let colour = source.interner_mut().intern_concept("Colour");
        let possible = source.interner_mut().intern_concept("Possible");
        let has_colour = source.interner_mut().intern_role("hasColour");
        let candidate = source.interner_mut().intern_individual("candidate");
        let asserted = source.interner_mut().intern_individual("asserted");
        let blue = source.interner_mut().intern_individual("blue");
        let red = source.interner_mut().intern_individual("red");
        let dark_red = source.interner_mut().intern_individual("darkRed");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(possible),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Or(vec![
                        Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(red))),
                        Concept::Exists(
                            Role::Atomic(has_colour),
                            Box::new(Concept::Nominal(dark_red)),
                        ),
                    ]),
                ]),
            ]),
            Axiom::ClassAssertion(Concept::Named(object), candidate),
            Axiom::ClassAssertion(Concept::Named(object), asserted),
            Axiom::ClassAssertion(Concept::Named(colour), blue),
            Axiom::ClassAssertion(Concept::Named(colour), red),
            Axiom::ClassAssertion(Concept::Named(colour), dark_red),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_colour), candidate, blue),
            Axiom::ObjectPropertyAssertion(Role::Atomic(has_colour), asserted, red),
            Axiom::ObjectPropertyDomain(Role::Atomic(has_colour), Concept::Named(object)),
            Axiom::ObjectPropertyRange(Role::Atomic(has_colour), Concept::Named(colour)),
            Axiom::DisjointClasses(vec![Concept::Named(object), Concept::Named(colour)]),
            Axiom::DifferentIndividuals(vec![candidate, asserted, blue, red, dark_red]),
        ]);
        if candidate_has_red {
            source.add_axiom(Axiom::ObjectPropertyAssertion(
                Role::Atomic(has_colour),
                candidate,
                red,
            ));
        }
        (source, object, possible)
    }

    #[test]
    fn replayed_nominal_edges_certify_exact_abox_denial() {
        let (source, object, possible) = replayed_nominal_source(false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(
            session
                .checked_replayed_nominal_non_subsumption(object, possible, None)
                .unwrap()
        );

        let (source, object, possible) = replayed_nominal_source(true);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(
            !session
                .checked_replayed_nominal_non_subsumption(object, possible, None)
                .unwrap()
        );
    }

    #[test]
    fn replayed_nominal_edges_preserve_derived_abox_witnesses() {
        let (mut source, object, possible) = replayed_nominal_source(false);
        let has_colour = source.interner().get_role("hasColour").unwrap();
        let blue = source.interner().get_individual("blue").unwrap();
        let derived = source.interner_mut().intern_concept("DerivedBlueObject");
        source.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(derived),
            Concept::And(vec![
                Concept::Named(object),
                Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(blue))),
            ]),
        ]));
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(
            session
                .checked_replayed_nominal_non_subsumption(derived, possible, None)
                .unwrap()
        );
    }

    #[test]
    fn replayed_nominals_compose_with_free_positive_role_extension() {
        let (mut source, object, possible) = replayed_nominal_source(false);
        let colour = source.interner().get_concept("Colour").unwrap();
        let has_colour = source.interner().get_role("hasColour").unwrap();
        let fire = source.interner_mut().intern_concept("Fire");
        let green = source.interner_mut().intern_individual("green");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(fire),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(green))),
                ]),
            ]),
            Axiom::ClassAssertion(Concept::Named(colour), green),
        ]);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(
            session
                .checked_replayed_nominal_non_subsumption(fire, possible, None)
                .unwrap()
        );
    }

    #[test]
    fn replayed_nominals_prefer_a_separating_free_role_disjunct() {
        let (mut source, object, possible) = replayed_nominal_source(false);
        let colour = source.interner().get_concept("Colour").unwrap();
        let has_colour = source.interner().get_role("hasColour").unwrap();
        let red = source.interner().get_individual("red").unwrap();
        let green = source.interner_mut().intern_individual("green");
        let alternative = source.interner_mut().intern_concept("AlternativeColour");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(alternative),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Or(vec![
                        Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(red))),
                        Concept::Exists(
                            Role::Atomic(has_colour),
                            Box::new(Concept::Nominal(green)),
                        ),
                    ]),
                ]),
            ]),
            Axiom::ClassAssertion(Concept::Named(colour), green),
        ]);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(
            session
                .checked_replayed_nominal_non_subsumption(alternative, possible, None)
                .unwrap()
        );
    }

    #[test]
    fn replayed_nominals_compose_with_coordinated_role_family() {
        let (mut source, object, possible) = replayed_nominal_source(false);
        let colour = source.interner().get_concept("Colour").unwrap();
        let has_colour = source.interner().get_role("hasColour").unwrap();
        let inside = source.interner_mut().intern_role("inside");
        let fire = source.interner_mut().intern_concept("CoordinatedFire");
        let green = source.interner_mut().intern_individual("green");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(fire),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(green))),
                    Concept::Exists(Role::Atomic(inside), Box::new(Concept::Named(object))),
                ]),
            ]),
            Axiom::ClassAssertion(Concept::Named(colour), green),
            Axiom::ObjectPropertyDomain(Role::Atomic(inside), Concept::Named(object)),
            Axiom::ObjectPropertyRange(Role::Atomic(inside), Concept::Named(object)),
        ]);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(
            session
                .checked_replayed_nominal_non_subsumption(fire, possible, None)
                .unwrap()
        );
    }

    #[test]
    fn replayed_nominals_preserve_exact_negative_role_assertions() {
        let (mut source, object, possible) = replayed_nominal_source(false);
        let has_colour = source.interner().get_role("hasColour").unwrap();
        let candidate = source.interner().get_individual("candidate").unwrap();
        let blue = source.interner().get_individual("blue").unwrap();
        let image = source.interner_mut().intern_concept("Image");
        let floor = source.interner_mut().intern_concept("Floor");
        let front = source.interner_mut().intern_role("front");
        let back = source.interner_mut().intern_role("back");
        let inside = source.interner_mut().intern_role("inside");
        let scene = source.interner_mut().intern_individual("scene");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![Concept::Named(image), Concept::Nominal(scene)]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(floor),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(blue))),
                    Concept::Not(Box::new(Concept::Exists(
                        Role::Atomic(front),
                        Box::new(Concept::Named(image)),
                    ))),
                    Concept::Exists(Role::Atomic(back), Box::new(Concept::Named(image))),
                    Concept::Exists(Role::Atomic(inside), Box::new(Concept::Named(image))),
                ]),
            ]),
            Axiom::InverseObjectProperties(Role::Atomic(front), Role::Atomic(back)),
            Axiom::ObjectPropertyAssertion(Role::Atomic(inside), candidate, scene),
            Axiom::NegativeObjectPropertyAssertion(Role::Atomic(front), candidate, scene),
        ]);
        let session = ReasonerSession::from_ontology(source.clone()).unwrap();
        assert!(
            session
                .checked_replayed_nominal_non_subsumption(floor, possible, None)
                .unwrap()
        );

        let mut role_closure = source.clone();
        let back_left = role_closure.interner_mut().intern_role("backLeft");
        role_closure.extend_axioms([
            Axiom::SubObjectPropertyOf(
                SubRoleExpression::Role(Role::Atomic(back_left)),
                Role::Atomic(back),
            ),
            Axiom::ObjectPropertyAssertion(Role::Atomic(back_left), candidate, scene),
        ]);
        let role_closure = ReasonerSession::from_ontology(role_closure).unwrap();
        assert!(
            role_closure
                .checked_replayed_nominal_non_subsumption(floor, possible, None)
                .unwrap()
        );

        source.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(back),
            candidate,
            scene,
        ));
        let conflicting = ReasonerSession::from_ontology(source).unwrap();
        assert!(
            !conflicting
                .checked_replayed_nominal_non_subsumption(floor, possible, None)
                .unwrap()
        );
    }

    fn free_role_extension_source(restrict_role: bool) -> (Ontology, ConceptName) {
        let mut source = Ontology::new();
        let base = source.interner_mut().intern_concept("Base");
        let value_type = source.interner_mut().intern_concept("ValueType");
        let target = source.interner_mut().intern_concept("Target");
        let role = source.interner_mut().intern_role("freeRole");
        let owner = source.interner_mut().intern_individual("owner");
        let value = source.interner_mut().intern_individual("value");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![Concept::Named(base), Concept::Nominal(owner)]),
            Axiom::EquivalentClasses(vec![Concept::Named(value_type), Concept::Nominal(value)]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(target),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::Exists(Role::Atomic(role), Box::new(Concept::Nominal(value))),
                ]),
            ]),
            Axiom::SubClassOf(Concept::Named(target), Concept::Named(base)),
            Axiom::ObjectPropertyDomain(Role::Atomic(role), Concept::Named(base)),
            Axiom::ObjectPropertyRange(Role::Atomic(role), Concept::Named(value_type)),
            Axiom::DifferentIndividuals(vec![owner, value]),
        ]);
        if restrict_role {
            source.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(role)));
        }
        (source, target)
    }

    #[test]
    fn positive_free_role_edges_certify_acyclic_definition_extensions_only() {
        let (source, target) = free_role_extension_source(false);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        assert!(
            session
                .checked_free_role_extension_nonempty(target, None)
                .unwrap()
        );
        assert_eq!(
            session.is_named_satisfiable(target).unwrap(),
            SatisfiabilityResult::Satisfiable
        );

        let (restricted, target) = free_role_extension_source(true);
        let restricted = ReasonerSession::from_ontology(restricted).unwrap();
        assert!(
            !restricted
                .checked_free_role_extension_nonempty(target, None)
                .unwrap()
        );
    }

    #[test]
    fn positive_free_role_extension_observes_cancellation_before_publication() {
        let (source, target) = free_role_extension_source(false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.checked_free_role_extension_nonempty(target, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(
            session
                .checked_free_role_extension_nonempty(target, None)
                .unwrap()
        );
    }

    fn positive_role_family_source(restrict_colour: bool) -> (Ontology, ConceptName) {
        let mut source = Ontology::new();
        let object = source.interner_mut().intern_concept("Object");
        let image = source.interner_mut().intern_concept("Image");
        let colour = source.interner_mut().intern_concept("Colour");
        let wall = source.interner_mut().intern_concept("Wall");
        let fire = source.interner_mut().intern_concept("Fire");
        let target = source.interner_mut().intern_concept("OnlyFireImage");
        let has_colour = source.interner_mut().intern_role("hasColour");
        let inside = source.interner_mut().intern_role("inside");
        let contains = source.interner_mut().intern_role("contains");
        let scene = source.interner_mut().intern_individual("scene");
        let first = source.interner_mut().intern_individual("first");
        let second = source.interner_mut().intern_individual("second");
        let red = source.interner_mut().intern_individual("red");
        let pale = source.interner_mut().intern_individual("pale");
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(object),
                Concept::Or(vec![Concept::Nominal(first), Concept::Nominal(second)]),
            ]),
            Axiom::EquivalentClasses(vec![Concept::Named(image), Concept::Nominal(scene)]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(colour),
                Concept::Or(vec![Concept::Nominal(red), Concept::Nominal(pale)]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(wall),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(pale))),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(fire),
                Concept::And(vec![
                    Concept::Named(object),
                    Concept::Exists(Role::Atomic(has_colour), Box::new(Concept::Nominal(red))),
                    Concept::Exists(Role::Atomic(inside), Box::new(Concept::Named(wall))),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(target),
                Concept::And(vec![
                    Concept::Named(image),
                    Concept::Exists(Role::Atomic(contains), Box::new(Concept::Named(fire))),
                    Concept::Forall(Role::Atomic(contains), Box::new(Concept::Named(fire))),
                ]),
            ]),
            Axiom::InverseObjectProperties(Role::Atomic(contains), Role::Atomic(inside)),
            Axiom::TransitiveObjectProperty(Role::Atomic(contains)),
            Axiom::TransitiveObjectProperty(Role::Atomic(inside)),
            Axiom::ObjectPropertyDomain(Role::Atomic(has_colour), Concept::Named(object)),
            Axiom::ObjectPropertyRange(Role::Atomic(has_colour), Concept::Named(colour)),
            Axiom::ObjectPropertyRange(Role::Atomic(contains), Concept::Named(object)),
            Axiom::SubClassOf(
                Concept::Named(object),
                Concept::Forall(Role::Atomic(contains), Box::new(Concept::Named(object))),
            ),
            Axiom::ObjectPropertyAssertion(Role::Atomic(contains), scene, first),
            Axiom::ObjectPropertyAssertion(Role::Atomic(contains), scene, second),
            Axiom::DifferentIndividuals(vec![scene, first, second, red, pale]),
        ]);
        if restrict_colour {
            source.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(has_colour)));
        }
        (source, target)
    }

    #[test]
    fn coordinated_positive_role_family_certifies_range_guarded_universals() {
        let (source, target) = positive_role_family_source(false);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        assert!(
            session
                .checked_positive_role_family_nonempty(target, None)
                .unwrap()
        );
        assert_eq!(
            session.is_named_satisfiable(target).unwrap(),
            SatisfiabilityResult::Satisfiable
        );

        let (restricted, target) = positive_role_family_source(true);
        let restricted = ReasonerSession::from_ontology(restricted).unwrap();
        assert!(
            !restricted
                .checked_positive_role_family_nonempty(target, None)
                .unwrap()
        );
    }

    #[test]
    fn coordinated_positive_role_family_rejects_unsafe_source_uses() {
        let family_for = |source: &Ontology| {
            BTreeSet::from([
                source.interner().get_role("hasColour").unwrap(),
                source.interner().get_role("inside").unwrap(),
                source.interner().get_role("contains").unwrap(),
            ])
        };

        let (mut asserted, target) = positive_role_family_source(false);
        let scene = asserted.interner().get_individual("scene").unwrap();
        let family = family_for(&asserted);
        assert!(positive_role_family_source_safe(&asserted, &family, target).is_some());
        asserted.add_axiom(Axiom::ClassAssertion(Concept::Named(target), scene));
        assert!(positive_role_family_source_safe(&asserted, &family, target).is_none());

        let (mut universal, target) = positive_role_family_source(false);
        let scene = universal.interner().get_individual("scene").unwrap();
        let contains = universal.interner().get_role("contains").unwrap();
        let fire = universal.interner().get_concept("Fire").unwrap();
        let family = family_for(&universal);
        universal.add_axiom(Axiom::ClassAssertion(
            Concept::Forall(Role::Atomic(contains), Box::new(Concept::Named(fire))),
            scene,
        ));
        assert!(positive_role_family_source_safe(&universal, &family, target).is_none());

        let (mut denied, target) = positive_role_family_source(false);
        let has_colour = denied.interner().get_role("hasColour").unwrap();
        let first = denied.interner().get_individual("first").unwrap();
        let red = denied.interner().get_individual("red").unwrap();
        let pale = denied.interner().get_individual("pale").unwrap();
        let family = family_for(&denied);
        denied.add_axiom(Axiom::NegativeObjectPropertyAssertion(
            Role::Atomic(has_colour),
            first,
            red,
        ));
        assert!(positive_role_family_source_safe(&denied, &family, target).is_some());
        let harmless = BTreeMap::from([(has_colour, BTreeSet::from([(first, pale)]))]);
        assert!(role_family_endpoints_safe(&denied, &harmless, None).unwrap());
        let conflicting = BTreeMap::from([(has_colour, BTreeSet::from([(first, red)]))]);
        assert!(!role_family_endpoints_safe(&denied, &conflicting, None).unwrap());

        let (mut duplicate, target) = positive_role_family_source(false);
        let image = duplicate.interner().get_concept("Image").unwrap();
        let family = family_for(&duplicate);
        duplicate.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(target),
            Concept::Named(image),
        ]));
        assert!(positive_role_family_source_safe(&duplicate, &family, target).is_none());

        let (mut cyclic, target) = positive_role_family_source(false);
        let contains = cyclic.interner().get_role("contains").unwrap();
        let fire = cyclic.interner().get_concept("Fire").unwrap();
        let loop_class = cyclic.interner_mut().intern_concept("Loop");
        let family = family_for(&cyclic);
        cyclic.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(loop_class),
            Concept::And(vec![
                Concept::Named(loop_class),
                Concept::Exists(Role::Atomic(contains), Box::new(Concept::Named(fire))),
            ]),
        ]));
        assert!(positive_role_family_source_safe(&cyclic, &family, target).is_none());
    }

    #[test]
    fn coordinated_positive_role_family_observes_cancellation() {
        let (source, target) = positive_role_family_source(false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.checked_positive_role_family_nonempty(target, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
    }

    #[test]
    fn anchored_extension_rejects_aliasable_targets_inverse_effects_and_reflexivity() {
        for options in [
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ] {
            let (source, polygon) = anchored_polygon_source(options.0, options.1, options.2);
            let session = ReasonerSession::from_ontology(source).unwrap();
            assert!(
                !session
                    .checked_anchored_extension_nonempty(polygon, None)
                    .unwrap()
            );
        }
    }

    #[test]
    fn anchored_extension_observes_cancellation_before_publication() {
        let (source, polygon) = anchored_polygon_source(false, false, false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.checked_anchored_extension_nonempty(polygon, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(
            session
                .checked_anchored_extension_nonempty(polygon, None)
                .unwrap()
        );
    }

    #[test]
    fn positive_abox_definitions_certify_nested_existential_nonemptiness_only() {
        let mut source = Ontology::new();
        let base = source.interner_mut().intern_concept("Base");
        let marked = source.interner_mut().intern_concept("Marked");
        let target = source.interner_mut().intern_concept("Target");
        let open_universal = source.interner_mut().intern_concept("OpenUniversal");
        let role = source.interner_mut().intern_role("related");
        let owner = source.interner_mut().intern_individual("owner");
        let object = source.interner_mut().intern_individual("object");
        source.extend_axioms([
            Axiom::ClassAssertion(Concept::Named(base), owner),
            Axiom::ClassAssertion(Concept::Named(marked), object),
            Axiom::ObjectPropertyAssertion(Role::Atomic(role), owner, object),
            Axiom::EquivalentClasses(vec![
                Concept::Named(target),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::Exists(Role::Atomic(role), Box::new(Concept::Named(marked))),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(open_universal),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::Forall(Role::Atomic(role), Box::new(Concept::Named(marked))),
                ]),
            ]),
        ]);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(session.checked_definition_nonempty(target, None).unwrap());
        assert!(
            !session
                .checked_definition_nonempty(open_universal, None)
                .unwrap()
        );
    }

    #[test]
    fn finite_nominal_negative_assertions_certify_negative_existentials_only_when_complete() {
        let mut source = Ontology::new();
        let base = source.interner_mut().intern_concept("Base");
        let finite = source.interner_mut().intern_concept("Finite");
        let target = source.interner_mut().intern_concept("Target");
        let incomplete = source.interner_mut().intern_concept("Incomplete");
        let role = source.interner_mut().intern_role("related");
        let owner = source.interner_mut().intern_individual("owner");
        let first = source.interner_mut().intern_individual("first");
        let second = source.interner_mut().intern_individual("second");
        source.extend_axioms([
            Axiom::ClassAssertion(Concept::Named(base), owner),
            Axiom::EquivalentClasses(vec![
                Concept::Named(finite),
                Concept::Or(vec![Concept::Nominal(first), Concept::Nominal(second)]),
            ]),
            Axiom::NegativeObjectPropertyAssertion(Role::Atomic(role), owner, first),
            Axiom::EquivalentClasses(vec![
                Concept::Named(target),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::Not(Box::new(Concept::Exists(
                        Role::Atomic(role),
                        Box::new(Concept::Nominal(first)),
                    ))),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(incomplete),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::Not(Box::new(Concept::Exists(
                        Role::Atomic(role),
                        Box::new(Concept::Named(finite)),
                    ))),
                ]),
            ]),
        ]);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(session.checked_definition_nonempty(target, None).unwrap());
        assert!(
            !session
                .checked_definition_nonempty(incomplete, None)
                .unwrap()
        );
    }

    #[test]
    fn finite_nominal_negative_existential_requires_every_explicit_negative_edge() {
        let mut source = Ontology::new();
        let base = source.interner_mut().intern_concept("Base");
        let finite = source.interner_mut().intern_concept("Finite");
        let target = source.interner_mut().intern_concept("Target");
        let role = source.interner_mut().intern_role("related");
        let owner = source.interner_mut().intern_individual("owner");
        let first = source.interner_mut().intern_individual("first");
        let second = source.interner_mut().intern_individual("second");
        source.extend_axioms([
            Axiom::ClassAssertion(Concept::Named(base), owner),
            Axiom::EquivalentClasses(vec![
                Concept::Named(finite),
                Concept::Or(vec![Concept::Nominal(first), Concept::Nominal(second)]),
            ]),
            Axiom::NegativeObjectPropertyAssertion(Role::Atomic(role), owner, first),
            Axiom::EquivalentClasses(vec![
                Concept::Named(target),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::Not(Box::new(Concept::Exists(
                        Role::Atomic(role),
                        Box::new(Concept::Named(finite)),
                    ))),
                ]),
            ]),
        ]);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert!(!session.checked_definition_nonempty(target, None).unwrap());
    }

    #[test]
    fn datatype_bridge_and_assertion_supply_ready_nonemptiness() {
        let mut source = Ontology::new();
        let request = source.interner_mut().intern_concept("Request");
        let ready = source.interner_mut().intern_concept("Ready");
        let x = source.interner_mut().intern_individual("request");
        let sensor = source.interner_mut().intern_data_property("sensor");
        source.extend_axioms([
            Axiom::ClassAssertion(Concept::Named(request), x),
            Axiom::SubClassOf(
                Concept::Named(request),
                Concept::DataSomeValuesFrom(
                    sensor,
                    DataRange::Restriction {
                        base: Datatype::Integer,
                        facets: vec![(Facet::MinInclusive, Literal::int_literal("5"))],
                    },
                ),
            ),
            Axiom::SubClassOf(
                Concept::DataSomeValuesFrom(sensor, DataRange::Datatype(Datatype::Integer)),
                Concept::Named(ready),
            ),
        ]);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false)
            .with_positive_implications(true);
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let implication = session
            .checked_subsumption(request, ready, None)
            .unwrap()
            .unwrap();
        assert_eq!(implication.support().len(), 2);
        assert!(
            session
                .checked_derived_nonempty(ready, None)
                .unwrap()
                .is_some()
        );
        assert_eq!(
            session.is_satisfiable(&Concept::Named(ready)).unwrap(),
            SatisfiabilityResult::Satisfiable
        );
        assert!(session.is_instance_of(x, &Concept::Named(ready)).unwrap());
        assert!(session.cached_countermodels().is_empty());
    }

    fn symmetric_cover_source(
        break_symmetry: bool,
    ) -> (Ontology, ConceptName, ConceptName, ConceptName) {
        let mut source = Ontology::new();
        let [root, left, right, marker] = ["Root", "Left", "Right", "Marker"]
            .map(|name| source.interner_mut().intern_concept(name));
        let x = source.interner_mut().intern_individual("x");
        source.extend_axioms([
            Axiom::ClassAssertion(Concept::Named(root), x),
            Axiom::SubClassOf(
                Concept::Named(root),
                Concept::Or(vec![Concept::Named(left), Concept::Named(right)]),
            ),
            Axiom::DisjointClasses(vec![Concept::Named(left), Concept::Named(right)]),
            Axiom::SubClassOf(
                Concept::Named(left),
                Concept::Not(Box::new(Concept::Named(right))),
            ),
            Axiom::SubClassOf(
                Concept::Named(right),
                Concept::Not(Box::new(Concept::Named(left))),
            ),
        ]);
        if break_symmetry {
            source.add_axiom(Axiom::SubClassOf(
                Concept::Named(left),
                Concept::Named(marker),
            ));
        }
        (source, root, left, right)
    }

    #[test]
    fn whole_source_class_swap_proves_both_nonempty_cover_arms() {
        let (source, root, left, right) = symmetric_cover_source(false);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        assert!(
            session
                .checked_symmetric_nonempty(left, None)
                .unwrap()
                .is_none()
        );
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let x = sroiq_syntax::IndividualName::from_raw(0);
        for class in [left, right] {
            assert!(
                session
                    .checked_symmetric_nonempty(class, None)
                    .unwrap()
                    .is_some()
            );
            assert_eq!(
                session.is_satisfiable(&Concept::Named(class)).unwrap(),
                SatisfiabilityResult::Satisfiable
            );
            assert_eq!(
                session.is_named_subsumed_by(root, class).unwrap(),
                SubsumptionResult::NotSubsumed
            );
            assert!(
                session
                    .checked_symmetric_instance_denial(x, class, None)
                    .unwrap()
                    .is_some()
            );
            assert!(!session.is_instance_of(x, &Concept::Named(class)).unwrap());
        }
        assert_eq!(
            session.is_named_subsumed_by(left, right).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert_eq!(
            session.is_named_subsumed_by(right, left).unwrap(),
            SubsumptionResult::NotSubsumed
        );
        assert!(session.cached_countermodels().is_empty());
        assert!(
            session
                .countermodel_witness(
                    ModelQuery::Satisfiable(&Concept::Named(left)),
                    &crate::finite_model::QueryLimits::default(),
                    None,
                )
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn whole_source_class_swap_rejects_symmetry_breaking_foreign_and_cancelled_sources() {
        let (source, root, left, right) = symmetric_cover_source(true);
        let asymmetric = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(asymmetric.check_consistency(), Consistency::Consistent);
        for class in [left, right] {
            assert!(
                asymmetric
                    .checked_symmetric_nonempty(class, None)
                    .unwrap()
                    .is_none()
            );
            assert!(
                asymmetric
                    .checked_symmetric_non_subsumption(root, class, None)
                    .unwrap()
                    .is_none()
            );
        }

        let (source, _, left, _) = symmetric_cover_source(false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let mut foreign =
            ReasonerSession::from_ontology((*session.compiled().source_ontology).clone()).unwrap();
        foreign.source_consistency = session.source_consistency.clone();
        assert!(
            foreign
                .checked_symmetric_nonempty(left, None)
                .unwrap()
                .is_none()
        );
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            session.checked_symmetric_nonempty(left, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
    }

    #[test]
    fn schema_swap_survives_named_abox_asymmetry_and_disjointness_denies_instance() {
        let (mut source, root, left, right) = symmetric_cover_source(false);
        let x = sroiq_syntax::IndividualName::from_raw(0);
        source.add_axiom(Axiom::ClassAssertion(Concept::Named(left), x));
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(
            session
                .checked_symmetric_nonempty(right, None)
                .unwrap()
                .is_some()
        );
        assert!(
            session
                .checked_disjoint_instance_denial(x, right, None)
                .unwrap()
                .is_some()
        );
        assert!(!session.is_instance_of(x, &Concept::Named(right)).unwrap());
        for target in [left, right] {
            assert!(
                session
                    .checked_symmetric_non_subsumption(root, target, None)
                    .unwrap()
                    .is_some()
            );
            assert_eq!(
                session.is_named_subsumed_by(root, target).unwrap(),
                SubsumptionResult::NotSubsumed
            );
        }
        assert!(session.cached_countermodels().is_empty());
    }

    fn disjoint_swap_source(
        with_asymmetric_assertion: bool,
    ) -> (Ontology, ConceptName, ConceptName) {
        let mut source = Ontology::new();
        let [left, right] =
            ["Left", "Right"].map(|name| source.interner_mut().intern_concept(name));
        let x = source.interner_mut().intern_individual("x");
        source.interner_mut().intern_individual("y");
        source.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(left),
            Concept::Named(right),
        ]));
        if with_asymmetric_assertion {
            source.add_axiom(Axiom::ClassAssertion(Concept::Named(left), x));
        }
        (source, left, right)
    }

    #[test]
    fn checked_instance_frontier_covers_all_named_individuals_without_a_cover_axiom() {
        let (source, left, right) = disjoint_swap_source(false);
        let session = ReasonerSession::from_ontology(source)
            .unwrap()
            .with_finite_models(false)
            .with_countermodel_reuse(false);
        assert_eq!(session.check_consistency(), Consistency::Consistent);

        for individual in [IndividualName::from_raw(0), IndividualName::from_raw(1)] {
            for class in [left, right] {
                assert!(
                    session
                        .checked_symmetric_instance_denial(individual, class, None)
                        .unwrap()
                        .is_some()
                );
                assert!(
                    !session
                        .is_instance_of(individual, &Concept::Named(class))
                        .unwrap()
                );
            }
        }

        let stats = session.instance_orbit_stats();
        assert_eq!(stats.frontier_runs, 1);
        assert_eq!(stats.candidates, 1);
        assert_eq!(stats.verified_swaps, 1);
        assert_eq!(stats.derived_facts, 4);
        assert_eq!(stats.hits, stats.queries);
        assert!(stats.frontier_bytes <= MAX_INSTANCE_FRONTIER_BYTES);
        assert!(session.cached_countermodels().is_empty());
    }

    #[test]
    fn checked_instance_frontier_rejects_abox_asymmetry_and_foreign_owners() {
        let (source, left, _) = disjoint_swap_source(true);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let y = IndividualName::from_raw(1);
        assert!(
            session
                .checked_symmetric_instance_denial(y, left, None)
                .unwrap()
                .is_none()
        );
        let stats = session.instance_orbit_stats();
        assert_eq!(stats.verified_swaps, 0);
        assert_eq!(stats.derived_facts, 0);

        let foreign = Arc::new((*session.compiled().source_ontology).clone());
        let authority = session.source_consistency.get().unwrap();
        assert!(
            !authority
                .checked_instance_denial(&foreign, y, left, None)
                .unwrap()
        );
    }

    #[test]
    fn cancelled_instance_frontier_publishes_nothing_and_retries() {
        let (source, left, _) = disjoint_swap_source(false);
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        let authority = session.source_consistency.get().unwrap();
        let source = &session.compiled().source_ontology;
        let x = IndividualName::from_raw(0);
        let token = CancellationToken::new();
        token.cancel();
        assert!(matches!(
            authority.checked_instance_denial(source, x, left, Some(&token)),
            Err(ReasonerError::Cancelled)
        ));
        assert!(authority.instance_frontier.get().is_none());
        assert!(
            authority
                .checked_instance_denial(source, x, left, None)
                .unwrap()
        );
        let stats = session.instance_orbit_stats();
        assert_eq!(stats.frontier_runs, 2);
        assert_eq!(stats.cancellations, 1);
        assert_eq!(stats.derived_facts, 4);
    }

    #[test]
    fn oversized_instance_candidate_frontier_declines_without_partial_facts() {
        let mut source = Ontology::new();
        let classes: Vec<_> = (0..18)
            .map(|index| {
                let class = source.interner_mut().intern_concept(&format!("C{index}"));
                Concept::Named(class)
            })
            .collect();
        let x = source.interner_mut().intern_individual("x");
        let first = classes[0].as_named().unwrap();
        source.add_axiom(Axiom::DisjointClasses(classes));
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(
            session
                .checked_symmetric_instance_denial(x, first, None)
                .unwrap()
                .is_none()
        );
        let stats = session.instance_orbit_stats();
        assert_eq!(stats.frontier_runs, 1);
        assert_eq!(stats.skips, 1);
        assert_eq!(stats.verified_swaps, 0);
        assert_eq!(stats.derived_facts, 0);
        assert_eq!(stats.frontier_bytes, 0);
    }

    #[test]
    fn aggregate_instance_verification_budget_declines_without_partial_facts() {
        let mut source = Ontology::new();
        let classes: Vec<_> = (0..11)
            .map(|index| {
                let class = source.interner_mut().intern_concept(&format!("C{index}"));
                Concept::Named(class)
            })
            .collect();
        let x = source.interner_mut().intern_individual("x");
        let first = classes[0].as_named().unwrap();
        source.add_axiom(Axiom::DisjointClasses(classes));
        for _ in 0..3_500 {
            source.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
        }
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(
            session
                .checked_symmetric_instance_denial(x, first, None)
                .unwrap()
                .is_none()
        );
        let stats = session.instance_orbit_stats();
        assert_eq!(stats.frontier_runs, 1);
        assert_eq!(stats.candidates, 55);
        assert_eq!(stats.budget_misses, 1);
        assert!(stats.verification_work <= (MAX_SYMMETRY_WORK + 1) as u64);
        assert!(stats.verification_bytes <= MAX_SYMMETRY_BYTES);
        assert_eq!(stats.verified_swaps, 0);
        assert_eq!(stats.derived_facts, 0);
        assert_eq!(stats.frontier_bytes, 0);
        assert_eq!(stats.skips, 1);
    }

    #[test]
    fn instance_candidate_discovery_shares_the_frontier_budget() {
        let mut source = Ontology::new();
        let classes: Vec<_> = (0..4)
            .map(|index| Concept::Named(source.interner_mut().intern_concept(&format!("C{index}"))))
            .collect();
        source.add_axiom(Axiom::DisjointClasses(classes));

        let mut exhausted = SymmetryBudget::with_limits(None, 3, MAX_SYMMETRY_BYTES);
        assert!(
            instance_frontier_candidates(&source, &mut exhausted)
                .unwrap()
                .is_none()
        );
        assert!(exhausted.exhausted);
        assert_eq!(exhausted.work, 4);

        let mut complete = SymmetryBudget::new(None);
        let candidates = instance_frontier_candidates(&source, &mut complete)
            .unwrap()
            .unwrap();
        assert_eq!(candidates.len(), 6);
        assert!(complete.work > 0);
        assert!(complete.bytes >= candidates.len() * size_of::<(ConceptName, ConceptName)>());
    }

    #[test]
    fn premise_discovery_and_prepublication_are_budgeted_and_cancellable() {
        let (mut source, left, right) = disjoint_swap_source(false);
        for _ in 0..8 {
            source.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
        }
        let source = Arc::new(source);
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));

        let mut exhausted = SymmetryBudget::with_limits(None, 1, MAX_SYMMETRY_BYTES);
        assert!(
            find_disjoint_axiom_with_budget(&source, left, right, &mut exhausted)
                .unwrap()
                .is_none()
        );
        assert!(exhausted.exhausted);
        assert_eq!(exhausted.work, 2);

        let token = CancellationToken::after_checks(0);
        assert!(matches!(
            authority.run_symmetry_query(Some(&token), |_| Ok(17)),
            Err(ReasonerError::Cancelled)
        ));
        let stats = authority.symmetry_stats();
        assert_eq!(stats.queries, 1);
        assert_eq!(stats.cancellations, 1);
        assert_eq!(stats.verification_work, 0);
    }

    #[test]
    fn direct_disjoint_denial_nested_scans_respect_the_query_work_limit() {
        let mut source = Ontology::new();
        let target = source.interner_mut().intern_concept("Target");
        let unrelated = source.interner_mut().intern_concept("Unrelated");
        let no_disjoint = source.interner_mut().intern_concept("NoDisjoint");
        let individual = source.interner_mut().intern_individual("x");
        source.add_axiom(Axiom::DisjointClasses(vec![
            Concept::Named(target),
            Concept::Named(unrelated),
        ]));
        for index in 0..300 {
            let class = source
                .interner_mut()
                .intern_concept(&format!("Asserted{index}"));
            source.add_axiom(Axiom::ClassAssertion(Concept::Named(class), individual));
        }
        for _ in 0..3_500 {
            source.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
        }
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        // Concepts absent from every DisjointClasses axiom short-circuit in O(1)
        // without consuming symmetry-query budget.
        assert!(
            session
                .checked_disjoint_instance_denial(individual, no_disjoint, None)
                .unwrap()
                .is_none()
        );
        assert_eq!(session.symmetry_query_stats().queries, 0);
        assert!(
            session
                .checked_disjoint_instance_denial(individual, target, None)
                .unwrap()
                .is_none()
        );
        let stats = session.symmetry_query_stats();
        assert_eq!(stats.queries, 1);
        assert_eq!(stats.budget_misses, 1);
        assert_eq!(stats.verification_work, (MAX_SYMMETRY_WORK + 1) as u64);
    }

    #[test]
    fn consistency_authority_bounds_assertion_index_construction() {
        let mut source = Ontology::new();
        let individual = source.interner_mut().intern_individual("x");
        let mut classes = Vec::new();
        for index in 0..(MAX_ASSERTION_INDEX_AXIOMS + 4) {
            let class = source
                .interner_mut()
                .intern_concept(&format!("Asserted{index}"));
            classes.push(class);
            source.add_axiom(Axiom::ClassAssertion(Concept::Named(class), individual));
        }
        let source = Arc::new(source);
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));
        let stats = authority.symmetry_stats();

        assert_eq!(stats.assertion_index_axioms, MAX_ASSERTION_INDEX_AXIOMS);
        assert_eq!(stats.assertion_index_entries, MAX_ASSERTED_NONEMPTY_SOURCES);
        assert!(stats.assertion_index_truncated);
        assert!(authority.assertions.contains_key(&classes[0]));
        assert!(
            authority
                .assertions
                .contains_key(&classes[MAX_ASSERTION_INDEX_AXIOMS - 1])
        );
        assert!(
            !authority
                .assertions
                .contains_key(&classes[MAX_ASSERTION_INDEX_AXIOMS])
        );
        assert_eq!(
            stats.retained_index_bytes,
            MAX_ASSERTED_NONEMPTY_SOURCES * assertion_index_entry_bytes()
        );
    }

    #[test]
    fn swap_caches_decline_new_entries_at_the_lifetime_cap_without_changing_proofs() {
        let cache = Mutex::new(BTreeSet::new());
        let skips = AtomicU64::new(0);
        let first = (ConceptName::from_raw(1), ConceptName::from_raw(2));
        let second = (ConceptName::from_raw(3), ConceptName::from_raw(4));
        assert!(admit_bounded_pair(&cache, first, 1, &skips));
        assert!(admit_bounded_pair(&cache, first, 1, &skips));
        assert!(!admit_bounded_pair(&cache, second, 1, &skips));
        assert_eq!(cache.lock().unwrap().len(), 1);
        assert_eq!(skips.load(Ordering::Relaxed), 1);

        let (source, left, right) = disjoint_swap_source(false);
        let source = Arc::new(source);
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));
        {
            let mut verified = authority.verified_swaps.lock().unwrap();
            for index in 0..MAX_SYMMETRY_CACHE_PAIRS {
                let class = ConceptName::from_raw((index + 10_000) as u32);
                verified.insert((class, class));
            }
        }
        assert!(authority.verifies_swap(&source, left, right, None).unwrap());
        let stats = authority.symmetry_stats();
        assert_eq!(stats.verified_full_swaps, MAX_SYMMETRY_CACHE_PAIRS);
        assert_eq!(stats.cache_limit_per_kind, MAX_SYMMETRY_CACHE_PAIRS);
        assert_eq!(stats.cache_admission_skips, 1);
        assert!(
            !authority
                .verified_swaps
                .lock()
                .unwrap()
                .contains(&(left, right))
        );
    }

    #[test]
    fn exhausted_swap_verifier_never_caches_a_proof() {
        let (source, left, right) = disjoint_swap_source(false);
        let source = Arc::new(source);
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));
        let mut budget = SymmetryBudget::with_limits(None, 1, MAX_SYMMETRY_BYTES);
        assert!(
            !authority
                .verifies_swap_with_budget(&source, left, right, &mut budget)
                .unwrap()
        );
        assert!(budget.exhausted);
        assert!(authority.verified_swaps.lock().unwrap().is_empty());
        assert!(authority.rejected_swaps.lock().unwrap().is_empty());
        assert!(authority.verifies_swap(&source, left, right, None).unwrap());
    }

    #[test]
    fn exact_structural_swap_rejections_are_memoized_without_spending_again() {
        let (source, left, right) = disjoint_swap_source(true);
        let source = Arc::new(source);
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));
        assert!(!authority.verifies_swap(&source, left, right, None).unwrap());
        assert!(
            authority
                .rejected_swaps
                .lock()
                .unwrap()
                .contains(&(left, right))
        );
        assert_eq!(authority.instance_stats().rejected_swaps, 1);
        let mut no_budget = SymmetryBudget::with_limits(None, 0, 0);
        assert!(
            !authority
                .verifies_swap_with_budget(&source, left, right, &mut no_budget)
                .unwrap()
        );
        assert_eq!(no_budget.work, 0);
        assert_eq!(no_budget.bytes, 0);
        assert!(!no_budget.exhausted);
    }

    #[test]
    fn exhausted_schema_verifier_never_caches_a_verdict() {
        let (source, _, left, right) = symmetric_cover_source(false);
        let source = Arc::new(source);
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));
        let mut budget = SymmetryBudget::with_limits(None, MAX_SYMMETRY_WORK, 1);
        assert!(
            !authority
                .verifies_schema_swap_with_budget(&source, left, right, &mut budget)
                .unwrap()
        );
        assert!(budget.exhausted);
        assert!(authority.verified_schema_swaps.lock().unwrap().is_empty());
        assert!(authority.rejected_schema_swaps.lock().unwrap().is_empty());

        let mut retry = SymmetryBudget::new(None);
        assert!(
            authority
                .verifies_schema_swap_with_budget(&source, left, right, &mut retry)
                .unwrap()
        );
        assert!(!retry.exhausted);
    }

    #[test]
    fn exact_schema_rejections_are_memoized_without_spending_again() {
        let (source, _, left, right) = symmetric_cover_source(true);
        let source = Arc::new(source);
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));
        let mut budget = SymmetryBudget::new(None);
        assert!(
            !authority
                .verifies_schema_swap_with_budget(&source, left, right, &mut budget)
                .unwrap()
        );
        assert!(!budget.exhausted);
        let pair = if left <= right {
            (left, right)
        } else {
            (right, left)
        };
        assert!(
            authority
                .rejected_schema_swaps
                .lock()
                .unwrap()
                .contains(&pair)
        );

        let mut no_budget = SymmetryBudget::with_limits(None, 0, 0);
        assert!(
            !authority
                .verifies_schema_swap_with_budget(&source, left, right, &mut no_budget)
                .unwrap()
        );
        assert_eq!(no_budget.work, 0);
        assert_eq!(no_budget.bytes, 0);
        assert!(!no_budget.exhausted);
    }

    #[test]
    fn one_budget_bounds_all_candidates_in_a_symmetry_query() {
        let mut source = Ontology::new();
        let root = source.interner_mut().intern_concept("Root");
        let target = source.interner_mut().intern_concept("Target");
        let alternatives: Vec<_> = (0..32)
            .map(|index| {
                source
                    .interner_mut()
                    .intern_concept(&format!("Alternative{index}"))
            })
            .collect();
        let x = source.interner_mut().intern_individual("x");
        source.add_axiom(Axiom::ClassAssertion(Concept::Named(root), x));
        for alternative in alternatives {
            source.extend_axioms([
                Axiom::SubClassOf(
                    Concept::Named(root),
                    Concept::Or(vec![Concept::Named(target), Concept::Named(alternative)]),
                ),
                Axiom::DisjointClasses(vec![Concept::Named(target), Concept::Named(alternative)]),
            ]);
        }
        for _ in 0..3_500 {
            source.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
        }
        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(
            session
                .checked_symmetric_nonempty(target, None)
                .unwrap()
                .is_none()
        );

        let stats = session.symmetry_query_stats();
        assert_eq!(stats.queries, 1);
        assert_eq!(stats.budget_misses, 1);
        assert_eq!(stats.cancellations, 0);
        assert!(stats.verification_work <= (MAX_SYMMETRY_WORK + 1) as u64);
        assert!(stats.verification_bytes <= MAX_SYMMETRY_BYTES);
        assert_eq!(stats.verified_full_swaps, 0);
        assert_eq!(stats.verified_schema_swaps, 0);
        assert!(stats.rejected_full_swaps > 0);
        assert!(stats.rejected_schema_swaps > 0);
    }

    #[test]
    fn accepted_pair_orbit_has_an_independent_small_model_counterexample_for_every_ground_query() {
        let (source, left, right) = disjoint_swap_source(false);
        let source = Arc::new(source);
        let authority = CheckedConsistency::for_extension_test(Arc::clone(&source));
        assert!(authority.verifies_swap(&source, left, right, None).unwrap());

        // Independent finite truth-table oracle: enumerate all memberships of
        // two objects in the two disjoint classes. Each ground membership has
        // a source model in which it is false, so none is entailed.
        for object in 0..2 {
            for class in 0..2 {
                let has_counterexample = (0u8..16).any(|assignment| {
                    let disjoint = (0..2).all(|candidate| {
                        let in_left = assignment & (1 << (candidate * 2)) != 0;
                        let in_right = assignment & (1 << (candidate * 2 + 1)) != 0;
                        !(in_left && in_right)
                    });
                    let queried = assignment & (1 << (object * 2 + class)) != 0;
                    disjoint && !queried
                });
                assert!(has_counterexample);
            }
        }
    }

    #[test]
    fn nonempty_fast_index_tracks_exact_cardinalities_and_asserted_nonemptiness() {
        let mut source = Ontology::new();
        let base = source.interner_mut().intern_concept("Base");
        let a = source.interner_mut().intern_concept("A");
        let b = source.interner_mut().intern_concept("B");
        let c = source.interner_mut().intern_concept("C");
        let filler = source.interner_mut().intern_concept("Filler");
        let r = source.interner_mut().intern_role("r");
        let ind = source.interner_mut().intern_individual("i");

        // A ≡ Base ⊓ (= 1 r.Filler), B ⊑ C, C ≡ Base ⊓ (= 2 r.Filler).
        // `A` also has a ClassAssertion so `can_be_empty(A)` is pre-seeded to false.
        source.extend_axioms([
            Axiom::EquivalentClasses(vec![
                Concept::Named(a),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::AtLeast(1, Role::Atomic(r), Box::new(Concept::Named(filler))),
                    Concept::AtMost(1, Role::Atomic(r), Box::new(Concept::Named(filler))),
                ]),
            ]),
            Axiom::EquivalentClasses(vec![
                Concept::Named(c),
                Concept::And(vec![
                    Concept::Named(base),
                    Concept::AtLeast(2, Role::Atomic(r), Box::new(Concept::Named(filler))),
                    Concept::AtMost(2, Role::Atomic(r), Box::new(Concept::Named(filler))),
                ]),
            ]),
            Axiom::SubClassOf(Concept::Named(b), Concept::Named(c)),
            Axiom::ClassAssertion(Concept::Named(a), ind),
        ]);

        let session = ReasonerSession::from_ontology(source).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(session.checked_incompatible_cardinality_classes(a, b));
        assert!(!session.checked_incompatible_cardinality_classes(a, filler));
        assert!(!session.checked_named_class_can_be_empty(a));
        assert!(session.checked_named_class_can_be_empty(b));

        // Separating empty-closure soundness: on `X ⊑ Y ⊔ Z, Y ⊑ W, Z ⊑ W`,
        // `W` can be empty only by also emptying `{Y, Z, X}`. Therefore `W`'s
        // empty closure separates an unrelated class `U`, but MUST NOT separate
        // `X` from `W`.
        let mut disj = Ontology::new();
        let x = disj.interner_mut().intern_concept("X");
        let y = disj.interner_mut().intern_concept("Y");
        let z = disj.interner_mut().intern_concept("Z");
        let w = disj.interner_mut().intern_concept("W");
        let u = disj.interner_mut().intern_concept("U");
        disj.add_axiom(Axiom::SubClassOf(
            Concept::named(x),
            Concept::or([Concept::named(y), Concept::named(z)]),
        ));
        disj.add_axiom(Axiom::SubClassOf(Concept::named(y), Concept::named(w)));
        disj.add_axiom(Axiom::SubClassOf(Concept::named(z), Concept::named(w)));
        disj.add_axiom(Axiom::SubClassOf(Concept::named(u), Concept::Top));
        let disj_session = ReasonerSession::from_ontology(disj)
            .unwrap()
            .with_positive_implications(false);
        assert!(!disj_session.checked_named_class_can_be_empty_separating(x, w));
        assert!(disj_session.checked_named_class_can_be_empty_separating(u, w));
        assert_eq!(
            disj_session.is_named_subsumed_by(x, w).unwrap(),
            SubsumptionResult::Subsumed
        );
    }
}
