//! Exact consistency certificate for a monotone source fragment.
//!
//! Large biological ABoxes are often logically simple but mechanically hostile
//! to the retained tableau agenda: hundreds of thousands of positive facts can
//! generate millions of reversible firings before the first branch.  For the
//! fragment admitted here, that work cannot discover a class or role clash.
//!
//! The admission test is intentionally source-complete rather than a
//! projection.  It rejects every negative class/role/data constraint, every
//! cardinality or self restriction, rules, keys, and datatype constraints.
//! Positive class constructors then have a standard chase model with fresh
//! witnesses.  The only remaining way to contradict `DifferentIndividuals`
//! is equality forced by `SameIndividual`, isolated nominal enumerations, or
//! functional super-properties of named role assertions.  Those cases are
//! checked exactly below, including simple role and inverse closure.  Role
//! chains, transitivity, or reflexivity that can feed a functional property
//! are rejected rather than approximated.

use sroiq_syntax::datatype::{CheckerRegistry, DataRange};
use sroiq_syntax::{
    Axiom, Concept, ConceptName, FxMap, FxSet, IndividualName, Ontology, Role, SubRoleExpression,
};

use crate::cancel::{CancellationToken, Cancelled};

const MAX_ROLE_EXPRESSIONS: usize = 512;
const MAX_ROLE_EDGES: usize = 1_000_000;
const MAX_DERIVED_FUNCTIONAL_EDGES: usize = 4_000_000;
const MAX_EQUALITY_ROUNDS: usize = 256;
const MAX_DIFFERENCE_PAIRS: usize = 4_000_000;
// Smaller sources benefit from retaining ordinary tableau proof/search state.
// This shortcut is reserved for massive positive ABoxes where seed retention
// itself is the dominant resource cost.
const MIN_SOURCE_AXIOMS: usize = 100_000;

#[derive(Default)]
struct Partition {
    parent: Vec<usize>,
    rank: Vec<u8>,
}

impl Partition {
    fn add(&mut self) -> usize {
        let id = self.parent.len();
        self.parent.push(id);
        self.rank.push(0);
        id
    }

    fn root(&self, mut value: usize) -> usize {
        while self.parent[value] != value {
            value = self.parent[value];
        }
        value
    }

    fn merge(&mut self, a: usize, b: usize) -> bool {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a == b {
            return false;
        }
        if self.rank[a] < self.rank[b] {
            std::mem::swap(&mut a, &mut b);
        }
        self.parent[b] = a;
        if self.rank[a] == self.rank[b] {
            self.rank[a] += 1;
        }
        true
    }
}

fn checkpoint(token: Option<&CancellationToken>, index: usize) -> Result<(), Cancelled> {
    if index & 1023 == 0 && token.is_some_and(CancellationToken::is_cancelled) {
        Err(Cancelled)
    } else {
        Ok(())
    }
}

fn one_of(concept: &Concept) -> Option<Vec<IndividualName>> {
    match concept {
        Concept::Nominal(individual) => Some(vec![*individual]),
        Concept::Or(parts) if !parts.is_empty() => parts
            .iter()
            .map(|part| match part {
                Concept::Nominal(individual) => Some(*individual),
                _ => None,
            })
            .collect(),
        _ => None,
    }
}

fn isolated_enumeration(concepts: &[Concept]) -> Option<(ConceptName, Vec<IndividualName>)> {
    if concepts.len() != 2 {
        return None;
    }
    match (&concepts[0], &concepts[1]) {
        (Concept::Named(class), enumeration) | (enumeration, Concept::Named(class)) => {
            one_of(enumeration).map(|members| (*class, members))
        }
        _ => None,
    }
}

/// Positive concepts have a chase model.  Nominals and enumeration class
/// names are handled only by the isolated cases in `consistent`.
fn positive_concept(concept: &Concept, enumerations: &FxSet<ConceptName>) -> bool {
    match concept {
        Concept::Top => true,
        Concept::Named(class) => !enumerations.contains(class),
        Concept::And(parts) => parts
            .iter()
            .all(|part| positive_concept(part, enumerations)),
        Concept::Or(parts) => {
            !parts.is_empty()
                && parts
                    .iter()
                    .all(|part| positive_concept(part, enumerations))
        }
        Concept::Exists(_, filler) | Concept::Forall(_, filler) => {
            positive_concept(filler, enumerations)
        }
        Concept::Bottom
        | Concept::Nominal(_)
        | Concept::Not(_)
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

fn intern_individual(
    individual: IndividualName,
    individuals: &mut FxMap<IndividualName, usize>,
    partition: &mut Partition,
) -> usize {
    if let Some(&id) = individuals.get(&individual) {
        return id;
    }
    let id = partition.add();
    individuals.insert(individual, id);
    id
}

fn intern_role(role: Role, roles: &mut FxMap<Role, usize>, role_list: &mut Vec<Role>) -> usize {
    if let Some(&id) = roles.get(&role) {
        return id;
    }
    let id = role_list.len();
    roles.insert(role, id);
    role_list.push(role);
    id
}

fn collect_role(role: Role, roles: &mut FxMap<Role, usize>, role_list: &mut Vec<Role>) {
    intern_role(role, roles, role_list);
    intern_role(role.invert(), roles, role_list);
}

/// Return `true` only when this exact source ontology is proved consistent.
pub(crate) fn consistent(
    ontology: &Ontology,
    token: Option<&CancellationToken>,
) -> Result<bool, Cancelled> {
    if ontology.len() < MIN_SOURCE_AXIOMS {
        return Ok(false);
    }
    consistent_fragment(ontology, token)
}

/// The admitted fragment has the stronger fresh-root property: every named
/// class is satisfiable relative to the source.  Ordinary classes can be
/// seeded on a fresh element and completed by the same positive chase;
/// isolated enumeration classes are non-empty by construction.  Exposing the
/// theorem separately lets classification skip an otherwise destructive
/// per-class tableau sweep without conflating it with arbitrary concept SAT.
pub(crate) fn all_named_classes_satisfiable(
    ontology: &Ontology,
    token: Option<&CancellationToken>,
) -> Result<bool, Cancelled> {
    consistent(ontology, token)
}

fn consistent_fragment(
    ontology: &Ontology,
    token: Option<&CancellationToken>,
) -> Result<bool, Cancelled> {
    macro_rules! miss {
        ($reason:literal) => {{
            tracing::debug!(
                target: "sroiq_tableau::positive_source_certificate",
                reason = $reason,
                "positive source consistency certificate not applicable"
            );
            return Ok(false);
        }};
    }
    if !ontology.imports_are_resolved() {
        miss!("unresolved imports");
    }
    // Positivity alone does not give a chase model for properties with a
    // fixed OWL interpretation. In particular, a bottom-property assertion
    // is contradictory, and a named top property can force equalities that
    // the ordinary-role closure below does not derive. Tautological
    // `SubObjectPropertyOf(R, owl:topObjectProperty)` axioms do not constrain
    // any interpretation and are safe to skip; all other built-in property
    // uses stay on the built-in-aware tableau path, including interned IRI
    // aliases.
    let has_named_top_role = (0..ontology.interner().role_count()).any(|raw| {
        ontology
            .interner()
            .resolve_role(sroiq_syntax::RoleName::from_raw(raw as u32))
            == Some(crate::builtins::TOP)
    });
    if crate::builtins::blocks_horn_shif(ontology) || has_named_top_role {
        miss!("built-in properties require their fixed interpretation");
    }

    // First identify the only admitted nominal shape.  Duplicate definitions
    // are rejected so the later occurrence audit has one unambiguous owner.
    let mut enumeration_members = FxMap::<ConceptName, Vec<IndividualName>>::default();
    for (index, (_, axiom)) in ontology.axioms().enumerate() {
        checkpoint(token, index)?;
        if let Axiom::EquivalentClasses(concepts) = axiom
            && let Some((class, members)) = isolated_enumeration(concepts)
            && enumeration_members.insert(class, members).is_some()
        {
            miss!("duplicate nominal enumeration definition");
        }
    }
    let enumeration_classes: FxSet<_> = enumeration_members.keys().copied().collect();

    let mut individuals = FxMap::<IndividualName, usize>::default();
    let mut partition = Partition::default();
    let mut roles = FxMap::<Role, usize>::default();
    let mut role_list = Vec::new();
    collect_role(Role::Top, &mut roles, &mut role_list);
    let mut role_edges = Vec::<(Role, Role)>::new();
    let mut functional_roles = Vec::<Role>::new();
    let mut transitive_roles = Vec::<Role>::new();
    let mut reflexive_roles = Vec::<Role>::new();
    let mut chain_supers = Vec::<Role>::new();
    let registry = CheckerRegistry::new();

    // Full source-shape audit.  Any unhandled construct is a conservative
    // miss and falls through to the complete tableau.
    for (index, (_, axiom)) in ontology.axioms().enumerate() {
        checkpoint(token, index)?;
        match axiom {
            Axiom::SubClassOf(Concept::Named(class), rhs)
                if enumeration_classes.contains(class) =>
            {
                if !positive_concept(rhs, &enumeration_classes) {
                    miss!("unsupported enumeration subclass target");
                }
            }
            Axiom::SubClassOf(lhs, rhs) => {
                if !positive_concept(lhs, &enumeration_classes)
                    || !positive_concept(rhs, &enumeration_classes)
                {
                    miss!("unsupported subclass concept");
                }
            }
            Axiom::EquivalentClasses(concepts) => {
                if let Some((class, members)) = isolated_enumeration(concepts) {
                    if enumeration_members.get(&class) != Some(&members) {
                        miss!("ambiguous nominal enumeration definition");
                    }
                    for member in members {
                        intern_individual(member, &mut individuals, &mut partition);
                    }
                } else if !concepts
                    .iter()
                    .all(|concept| positive_concept(concept, &enumeration_classes))
                {
                    miss!("unsupported equivalence concept");
                }
            }
            Axiom::ClassAssertion(Concept::Named(class), individual)
                if enumeration_classes.contains(class) =>
            {
                intern_individual(*individual, &mut individuals, &mut partition);
            }
            Axiom::ClassAssertion(concept, individual) => {
                if !positive_concept(concept, &enumeration_classes) {
                    miss!("unsupported class assertion concept");
                }
                intern_individual(*individual, &mut individuals, &mut partition);
            }
            Axiom::ObjectPropertyDomain(role, concept)
            | Axiom::ObjectPropertyRange(role, concept) => {
                if !positive_concept(concept, &enumeration_classes) {
                    miss!("unsupported object property domain or range");
                }
                collect_role(*role, &mut roles, &mut role_list);
            }
            Axiom::SubObjectPropertyOf(_, Role::Top) => {
                // `SubObjectPropertyOf(R, owl:topObjectProperty)` is a
                // semantic tautology for every role expression `R`.
            }
            Axiom::SubObjectPropertyOf(sub, super_role) => {
                collect_role(*super_role, &mut roles, &mut role_list);
                match sub {
                    SubRoleExpression::Role(sub_role) => {
                        collect_role(*sub_role, &mut roles, &mut role_list);
                        role_edges.push((*sub_role, *super_role));
                        role_edges.push((sub_role.invert(), super_role.invert()));
                    }
                    SubRoleExpression::Chain(chain) => {
                        for role in chain {
                            collect_role(*role, &mut roles, &mut role_list);
                        }
                        chain_supers.push(*super_role);
                    }
                }
            }
            Axiom::EquivalentObjectProperties(equivalent) => {
                if equivalent.len() > MAX_ROLE_EXPRESSIONS {
                    miss!("object property equivalence is too wide");
                }
                for role in equivalent {
                    collect_role(*role, &mut roles, &mut role_list);
                }
                for &left in equivalent {
                    for &right in equivalent {
                        role_edges.push((left, right));
                        role_edges.push((left.invert(), right.invert()));
                    }
                }
            }
            Axiom::InverseObjectProperties(left, right) => {
                collect_role(*left, &mut roles, &mut role_list);
                collect_role(*right, &mut roles, &mut role_list);
                role_edges.extend([
                    (*left, right.invert()),
                    (right.invert(), *left),
                    (*right, left.invert()),
                    (left.invert(), *right),
                ]);
            }
            Axiom::FunctionalObjectProperty(role) => {
                collect_role(*role, &mut roles, &mut role_list);
                functional_roles.push(*role);
            }
            Axiom::InverseFunctionalObjectProperty(role) => {
                collect_role(*role, &mut roles, &mut role_list);
                functional_roles.push(role.invert());
            }
            Axiom::SymmetricObjectProperty(role) => {
                collect_role(*role, &mut roles, &mut role_list);
                role_edges.push((*role, role.invert()));
                role_edges.push((role.invert(), *role));
            }
            Axiom::TransitiveObjectProperty(role) => {
                collect_role(*role, &mut roles, &mut role_list);
                transitive_roles.push(*role);
            }
            Axiom::ReflexiveObjectProperty(role) => {
                collect_role(*role, &mut roles, &mut role_list);
                reflexive_roles.push(*role);
            }
            Axiom::ObjectPropertyAssertion(role, subject, object) => {
                collect_role(*role, &mut roles, &mut role_list);
                intern_individual(*subject, &mut individuals, &mut partition);
                intern_individual(*object, &mut individuals, &mut partition);
            }
            Axiom::SameIndividual(group) | Axiom::DifferentIndividuals(group) => {
                for individual in group {
                    intern_individual(*individual, &mut individuals, &mut partition);
                }
            }
            Axiom::DataPropertyAssertion(_, individual, literal) => {
                intern_individual(*individual, &mut individuals, &mut partition);
                let declared = DataRange::Datatype(literal.datatype.clone());
                if declared.satisfies(literal, &registry) != Ok(true) {
                    miss!("invalid or unsupported standalone data literal");
                }
            }
            Axiom::DisjointClasses(_)
            | Axiom::DisjointObjectProperties(_)
            | Axiom::IrreflexiveObjectProperty(_)
            | Axiom::AsymmetricObjectProperty(_)
            | Axiom::NegativeObjectPropertyAssertion(..)
            | Axiom::NegativeDataPropertyAssertion(..)
            | Axiom::DataPropertyDomain(..)
            | Axiom::DataPropertyRange(..)
            | Axiom::FunctionalDataProperty(_)
            | Axiom::SubDataPropertyOf(..)
            | Axiom::EquivalentDataProperties(_)
            | Axiom::DisjointDataProperties(_)
            | Axiom::DatatypeDefinition(..)
            | Axiom::HasKey(..)
            | Axiom::DlSafeRule(_) => {
                tracing::debug!(
                    target: "sroiq_tableau::positive_source_certificate",
                    axiom_kind = axiom.kind(),
                    "positive source consistency certificate not applicable"
                );
                return Ok(false);
            }
        }
    }

    // Complete simple-role and inverse closure.  Every ordinary role is a
    // sub-property of topObjectProperty under OWL semantics.
    let role_count = role_list.len();
    if role_count > MAX_ROLE_EXPRESSIONS || role_edges.len() > MAX_ROLE_EDGES {
        miss!("role closure exceeds certificate budget");
    }
    let mut closure = vec![vec![false; role_count]; role_count];
    let mut adjacency = vec![Vec::new(); role_count];
    for (from, to) in role_edges {
        adjacency[roles[&from]].push(roles[&to]);
    }
    let top = roles[&Role::Top];
    for index in 0..role_count {
        if role_list[index] != Role::Top {
            adjacency[index].push(top);
        }
        adjacency[index].sort_unstable();
        adjacency[index].dedup();
    }
    for (start, row) in closure.iter_mut().enumerate() {
        checkpoint(token, start)?;
        let mut stack = vec![start];
        row[start] = true;
        while let Some(from) = stack.pop() {
            for &to in &adjacency[from] {
                if !row[to] {
                    row[to] = true;
                    stack.push(to);
                }
            }
        }
    }
    let functional: Vec<_> = functional_roles.iter().map(|role| roles[role]).collect();
    let reaches_functional = |role: Role| functional.iter().any(|&f| closure[roles[&role]][f]);

    // These constructors can synthesize named functional edges beyond simple
    // assertion closure.  Falling through is required for an exact verdict.
    if reaches_functional(Role::Top)
        || chain_supers.into_iter().any(reaches_functional)
        || transitive_roles.into_iter().any(reaches_functional)
        || reflexive_roles.into_iter().any(reaches_functional)
    {
        miss!("complex role production can feed a functional role");
    }

    // Seed explicit equality, then collect every named assertion under each
    // functional super-property.  Merging targets can merge subjects, so
    // functional collisions are closed to a fixed point.
    for (index, (_, axiom)) in ontology.axioms().enumerate() {
        checkpoint(token, index)?;
        if let Axiom::SameIndividual(group) = axiom
            && let Some(first) = group.first()
        {
            let first = individuals[first];
            for individual in &group[1..] {
                partition.merge(first, individuals[individual]);
            }
        }
    }
    let mut functional_edges = Vec::new();
    for (index, (_, axiom)) in ontology.axioms().enumerate() {
        checkpoint(token, index)?;
        if let Axiom::ObjectPropertyAssertion(role, subject, object) = axiom {
            // `R(a,b)` is also the oriented fact `R^- (b,a)`.  Seed both
            // views before following inclusions; inverse functionality is
            // ordinary functionality on the second view.
            for (oriented_role, oriented_subject, oriented_object) in [
                (*role, *subject, *object),
                (role.invert(), *object, *subject),
            ] {
                let role_id = roles[&oriented_role];
                for &functional_id in &functional {
                    if closure[role_id][functional_id] {
                        if functional_edges.len() == MAX_DERIVED_FUNCTIONAL_EDGES {
                            miss!("functional edge closure exceeds certificate budget");
                        }
                        functional_edges.push((
                            functional_id,
                            individuals[&oriented_subject],
                            individuals[&oriented_object],
                        ));
                    }
                }
            }
        }
    }
    for equality_round in 0..=MAX_EQUALITY_ROUNDS {
        if equality_round == MAX_EQUALITY_ROUNDS {
            miss!("functional equality closure exceeds certificate budget");
        }
        let mut targets = FxMap::<(usize, usize), usize>::default();
        let mut changed = false;
        for (index, &(role, subject, object)) in functional_edges.iter().enumerate() {
            checkpoint(token, index)?;
            let key = (role, partition.root(subject));
            let object = partition.root(object);
            if let Some(&prior) = targets.get(&key) {
                changed |= partition.merge(prior, object);
            } else {
                targets.insert(key, object);
            }
        }
        if !changed {
            break;
        }
    }

    // All pairwise inequalities must survive the equality closure.
    let mut difference_pairs = 0usize;
    for (index, (_, axiom)) in ontology.axioms().enumerate() {
        checkpoint(token, index)?;
        if let Axiom::DifferentIndividuals(group) = axiom {
            let pairs = group.len().saturating_mul(group.len().saturating_sub(1)) / 2;
            difference_pairs = difference_pairs.saturating_add(pairs);
            if difference_pairs > MAX_DIFFERENCE_PAIRS {
                miss!("named inequality closure exceeds certificate budget");
            }
            for left in 0..group.len() {
                for right in left + 1..group.len() {
                    if partition.root(individuals[&group[left]])
                        == partition.root(individuals[&group[right]])
                    {
                        miss!("functional equality violates named inequality");
                    }
                }
            }
        }
    }

    // An isolated enumeration may only be asserted for a member (possibly a
    // name proved equal to one).  Because every other occurrence of the class
    // was restricted to a subclass LHS, no further membership can be inferred.
    for (index, (_, axiom)) in ontology.axioms().enumerate() {
        checkpoint(token, index)?;
        if let Axiom::ClassAssertion(Concept::Named(class), individual) = axiom
            && let Some(members) = enumeration_members.get(class)
        {
            let root = partition.root(individuals[individual]);
            if !members
                .iter()
                .any(|member| partition.root(individuals[member]) == root)
            {
                miss!("enumeration assertion is not an enumerated member");
            }
        }
    }

    if token.is_some_and(CancellationToken::is_cancelled) {
        Err(Cancelled)
    } else {
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sroiq_syntax::datatype::{Datatype, Literal};
    use sroiq_syntax::{Axiom, ConceptName, RoleName};

    fn class(id: u32) -> Concept {
        Concept::Named(ConceptName::from_raw(id))
    }

    fn individual(id: u32) -> IndividualName {
        IndividualName::from_raw(id)
    }

    fn role(id: u32) -> Role {
        Role::Atomic(RoleName::from_raw(id))
    }

    fn certified(ontology: &Ontology) -> bool {
        consistent_fragment(ontology, None).unwrap()
    }

    #[test]
    fn certifies_positive_existential_source() {
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::SubClassOf(
            class(0),
            Concept::exists(role(0), class(1)),
        ));
        ontology.add_axiom(Axiom::ClassAssertion(class(0), individual(0)));
        assert!(certified(&ontology));
    }

    #[test]
    fn rejects_negative_or_bottom_constraints() {
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::SubClassOf(class(0), Concept::Bottom));
        assert!(!certified(&ontology));

        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::DisjointClasses(vec![class(0), class(1)]));
        assert!(!certified(&ontology));

        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::SubClassOf(class(0), Concept::Or(Vec::new())));
        assert!(!certified(&ontology));
    }

    #[test]
    fn isolated_enumeration_accepts_only_members() {
        let enumeration = ConceptName::from_raw(0);
        let member = individual(1);
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(enumeration),
            Concept::one_of([member]),
        ]));
        ontology.add_axiom(Axiom::SubClassOf(Concept::Named(enumeration), class(1)));
        ontology.add_axiom(Axiom::ClassAssertion(Concept::Named(enumeration), member));
        assert!(certified(&ontology));

        ontology.add_axiom(Axiom::ClassAssertion(
            Concept::Named(enumeration),
            individual(2),
        ));
        assert!(!certified(&ontology));
    }

    #[test]
    fn rejects_other_paths_into_enumeration() {
        let enumeration = ConceptName::from_raw(0);
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::EquivalentClasses(vec![
            Concept::Named(enumeration),
            Concept::one_of([individual(1)]),
        ]));
        ontology.add_axiom(Axiom::SubClassOf(class(1), Concept::Named(enumeration)));
        assert!(!certified(&ontology));
    }

    #[test]
    fn closes_functional_subproperty_equalities() {
        let functional = role(0);
        let sub = role(1);
        let subject = individual(0);
        let left = individual(1);
        let right = individual(2);
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::FunctionalObjectProperty(functional));
        ontology.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(sub),
            functional,
        ));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(sub, subject, left));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(functional, subject, right));
        assert!(certified(&ontology));
        ontology.add_axiom(Axiom::DifferentIndividuals(vec![left, right]));
        assert!(!certified(&ontology));
    }

    #[test]
    fn closes_inverse_functional_equalities() {
        let property = role(0);
        let left = individual(0);
        let right = individual(1);
        let object = individual(2);
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::InverseFunctionalObjectProperty(property));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(property, left, object));
        ontology.add_axiom(Axiom::ObjectPropertyAssertion(property, right, object));
        ontology.add_axiom(Axiom::DifferentIndividuals(vec![left, right]));
        assert!(!certified(&ontology));
    }

    #[test]
    fn rejects_chain_or_transitivity_feeding_functionality() {
        let functional = role(0);
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::FunctionalObjectProperty(functional));
        ontology.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Chain(vec![role(1), role(2)]),
            functional,
        ));
        assert!(!certified(&ontology));

        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::FunctionalObjectProperty(functional));
        ontology.add_axiom(Axiom::TransitiveObjectProperty(functional));
        assert!(!certified(&ontology));
    }

    #[test]
    fn validates_standalone_data_literals() {
        let property = sroiq_syntax::DataPropertyName::from_raw(0);
        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::DataPropertyAssertion(
            property,
            individual(0),
            Literal::typed("7", Datatype::Integer),
        ));
        assert!(certified(&ontology));

        let mut ontology = Ontology::new();
        ontology.add_axiom(Axiom::DataPropertyAssertion(
            property,
            individual(0),
            Literal::typed("not-an-integer", Datatype::Integer),
        ));
        assert!(!certified(&ontology));
    }

    #[test]
    fn public_certificate_is_reserved_for_large_sources() {
        let mut small = Ontology::new();
        small.add_axiom(Axiom::ClassAssertion(class(0), individual(0)));
        assert!(!consistent(&small, None).unwrap());

        let mut large = Ontology::with_capacity(MIN_SOURCE_AXIOMS);
        for _ in 0..MIN_SOURCE_AXIOMS {
            large.add_axiom(Axiom::ClassAssertion(class(0), individual(0)));
        }
        assert!(consistent(&large, None).unwrap());
    }

    #[test]
    fn rejects_builtin_property_counterexamples() {
        // Built-in IRIs can be interned as ordinary names by public callers.
        // A positive source is not necessarily satisfiable when a property
        // has a fixed empty or universal interpretation.
        let mut bottom_object = Ontology::new();
        let bottom = bottom_object
            .interner_mut()
            .intern_role(crate::builtins::BOTTOM);
        bottom_object.add_axiom(Axiom::ClassAssertion(
            Concept::exists(Role::Atomic(bottom), Concept::Top),
            individual(0),
        ));
        assert!(!certified(&bottom_object));

        let mut bottom_data = Ontology::new();
        let bottom = bottom_data
            .interner_mut()
            .intern_data_property(crate::builtins::BOTTOM_DATA);
        bottom_data.add_axiom(Axiom::DataPropertyAssertion(
            bottom,
            individual(0),
            Literal::typed("7", Datatype::Integer),
        ));
        assert!(!certified(&bottom_data));

        let mut universal_functional = Ontology::new();
        let top = universal_functional
            .interner_mut()
            .intern_role(crate::builtins::TOP);
        universal_functional.add_axiom(Axiom::FunctionalObjectProperty(Role::Atomic(top)));
        universal_functional.add_axiom(Axiom::DifferentIndividuals(vec![
            individual(0),
            individual(1),
        ]));
        assert!(!certified(&universal_functional));
    }

    #[test]
    fn admits_tautological_top_object_subproperty() {
        let mut ontology = Ontology::new();
        let r = ontology.interner_mut().intern_role("r");
        ontology.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Atomic(r)),
            Role::Top,
        ));
        ontology.add_axiom(Axiom::ClassAssertion(class(0), individual(0)));
        assert!(certified(&ontology));

        // Non-tautological uses of Role::Top must still fail closed.
        ontology.add_axiom(Axiom::SubObjectPropertyOf(
            SubRoleExpression::Role(Role::Top),
            Role::Atomic(r),
        ));
        assert!(!certified(&ontology));
    }
}
