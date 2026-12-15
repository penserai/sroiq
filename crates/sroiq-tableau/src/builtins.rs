//! Built-in object properties retain their OWL interpretation across loaders.
use sroiq_syntax::{
    Axiom, AxiomId, Concept, DataPropertyName, Interner, Ontology, Role, RoleName,
    SubRoleExpression,
};

pub(crate) const TOP: &str = "http://www.w3.org/2002/07/owl#topObjectProperty";
pub(crate) const BOTTOM: &str = "http://www.w3.org/2002/07/owl#bottomObjectProperty";
pub(crate) const TOP_DATA: &str = "http://www.w3.org/2002/07/owl#topDataProperty";
pub(crate) const BOTTOM_DATA: &str = "http://www.w3.org/2002/07/owl#bottomDataProperty";

#[derive(Clone, Debug, Default)]
pub(crate) struct BuiltinRoles {
    pub universal: Vec<Role>,
    pub empty: Vec<Role>,
    /// Augmentation APIs cannot return a compilation error; preserve an
    /// invalid top-data-property use so every reasoning verdict fails closed.
    pub invalid_top_data: bool,
}

pub(crate) fn scan(o: &Ontology) -> BuiltinRoles {
    let mut out = BuiltinRoles {
        invalid_top_data: has_top_data(o.interner())
            && o.axioms()
                .any(|(_, ax)| invalid_top_data_axiom(o.interner(), ax)),
        ..BuiltinRoles::default()
    };
    let top_name = o.interner().get_role(TOP);
    // `SubObjectPropertyOf(_, owl:topObjectProperty)` is a semantic tautology
    // and imposes no constraint on the universal relation; do not materialize
    // quadratic `Role::Top` closure unless an axiom actually constrains it.
    let has_nontautological_top = o.axioms().any(|(_, ax)| {
        !is_tautological_top_subproperty(ax, top_name) && axiom_mentions_top(ax, top_name)
    });
    if has_nontautological_top {
        out.universal.push(Role::Top);
        if let Some(name) = top_name {
            out.universal
                .extend([Role::Atomic(name), Role::Inverse(name)]);
        }
    }
    if let Some(name) = o.interner().get_role(BOTTOM) {
        out.empty.extend([Role::Atomic(name), Role::Inverse(name)]);
    }
    out.universal.sort_unstable();
    out.universal.dedup();
    out
}

fn is_top_role(role: Role, top_name: Option<RoleName>) -> bool {
    role == Role::Top
        || top_name.is_some_and(|n| role == Role::Atomic(n) || role == Role::Inverse(n))
}

fn is_tautological_top_subproperty(ax: &Axiom, top_name: Option<RoleName>) -> bool {
    matches!(ax, Axiom::SubObjectPropertyOf(_, sup) if is_top_role(*sup, top_name))
}

fn concept_mentions_top(c: &Concept, top_name: Option<RoleName>) -> bool {
    match c {
        Concept::Exists(r, c)
        | Concept::Forall(r, c)
        | Concept::AtLeast(_, r, c)
        | Concept::AtMost(_, r, c) => is_top_role(*r, top_name) || concept_mentions_top(c, top_name),
        Concept::HasSelf(r) => is_top_role(*r, top_name),
        Concept::Not(c) => concept_mentions_top(c, top_name),
        Concept::And(cs) | Concept::Or(cs) => cs.iter().any(|c| concept_mentions_top(c, top_name)),
        _ => false,
    }
}

fn axiom_mentions_top(ax: &Axiom, top_name: Option<RoleName>) -> bool {
    use Axiom::*;
    match ax {
        SubClassOf(a, b) => {
            concept_mentions_top(a, top_name) || concept_mentions_top(b, top_name)
        }
        EquivalentClasses(cs) | DisjointClasses(cs) => {
            cs.iter().any(|c| concept_mentions_top(c, top_name))
        }
        ClassAssertion(c, _) | DataPropertyDomain(_, c) => concept_mentions_top(c, top_name),
        ObjectPropertyDomain(r, c) | ObjectPropertyRange(r, c) => {
            is_top_role(*r, top_name) || concept_mentions_top(c, top_name)
        }
        SubObjectPropertyOf(sub, sup) => {
            is_top_role(*sup, top_name)
                || match sub {
                    SubRoleExpression::Role(r) => is_top_role(*r, top_name),
                    SubRoleExpression::Chain(rs) => rs.iter().any(|r| is_top_role(*r, top_name)),
                }
        }
        EquivalentObjectProperties(rs) | DisjointObjectProperties(rs) => {
            rs.iter().any(|r| is_top_role(*r, top_name))
        }
        InverseObjectProperties(r, s) => is_top_role(*r, top_name) || is_top_role(*s, top_name),
        FunctionalObjectProperty(r)
        | InverseFunctionalObjectProperty(r)
        | ReflexiveObjectProperty(r)
        | IrreflexiveObjectProperty(r)
        | SymmetricObjectProperty(r)
        | AsymmetricObjectProperty(r)
        | TransitiveObjectProperty(r)
        | ObjectPropertyAssertion(r, _, _)
        | NegativeObjectPropertyAssertion(r, _, _) => is_top_role(*r, top_name),
        HasKey(c, rs, _) => {
            concept_mentions_top(c, top_name) || rs.iter().any(|r| is_top_role(*r, top_name))
        }
        _ => false,
    }
}

pub(crate) fn present(o: &Ontology) -> bool {
    let roles = scan(o);
    !roles.universal.is_empty() || !roles.empty.is_empty() || has_builtin_data(o.interner())
}

/// Whether built-in property use requires leaving the Horn-SHIF path.
/// `SubObjectPropertyOf(R, owl:topObjectProperty)` is a semantic tautology
/// for every role expression `R`; dropping it changes neither consistency nor
/// the class taxonomy. All other built-in uses remain on the full reasoner.
pub(crate) fn blocks_horn_shif(o: &Ontology) -> bool {
    if has_builtin_data(o.interner())
        || (0..o.interner().role_count())
            .any(|raw| o.interner().resolve_role(RoleName::from_raw(raw as u32)) == Some(BOTTOM))
    {
        return true;
    }
    o.axioms()
        .any(|(_, ax)| axiom_has_top(ax) && !matches!(ax, Axiom::SubObjectPropertyOf(_, Role::Top)))
}

fn concept_has_top(c: &Concept) -> bool {
    match c {
        Concept::Exists(r, c)
        | Concept::Forall(r, c)
        | Concept::AtLeast(_, r, c)
        | Concept::AtMost(_, r, c) => *r == Role::Top || concept_has_top(c),
        Concept::HasSelf(r) => *r == Role::Top,
        Concept::Not(c) => concept_has_top(c),
        Concept::And(cs) | Concept::Or(cs) => cs.iter().any(concept_has_top),
        _ => false,
    }
}

fn axiom_has_top(ax: &Axiom) -> bool {
    use Axiom::*;
    match ax {
        SubClassOf(a, b) => concept_has_top(a) || concept_has_top(b),
        EquivalentClasses(cs) | DisjointClasses(cs) => cs.iter().any(concept_has_top),
        ClassAssertion(c, _) | DataPropertyDomain(_, c) => concept_has_top(c),
        ObjectPropertyDomain(r, c) | ObjectPropertyRange(r, c) => {
            *r == Role::Top || concept_has_top(c)
        }
        SubObjectPropertyOf(sub, sup) => {
            *sup == Role::Top
                || match sub {
                    SubRoleExpression::Role(r) => *r == Role::Top,
                    SubRoleExpression::Chain(rs) => rs.contains(&Role::Top),
                }
        }
        EquivalentObjectProperties(rs) | DisjointObjectProperties(rs) => rs.contains(&Role::Top),
        InverseObjectProperties(r, s) => *r == Role::Top || *s == Role::Top,
        FunctionalObjectProperty(r)
        | InverseFunctionalObjectProperty(r)
        | ReflexiveObjectProperty(r)
        | IrreflexiveObjectProperty(r)
        | SymmetricObjectProperty(r)
        | AsymmetricObjectProperty(r)
        | TransitiveObjectProperty(r)
        | ObjectPropertyAssertion(r, _, _)
        | NegativeObjectPropertyAssertion(r, _, _) => *r == Role::Top,
        HasKey(c, rs, _) => concept_has_top(c) || rs.contains(&Role::Top),
        _ => false,
    }
}

/// Preserve invalid probe obligations when only an interner/source snapshot changes.
pub(crate) fn rescan(o: &Ontology, previous: &BuiltinRoles) -> BuiltinRoles {
    let mut result = scan(o);
    result.invalid_top_data |= previous.invalid_top_data;
    result
}

fn has_builtin_data(interner: &Interner) -> bool {
    (0..interner.data_property_count()).any(|raw| {
        matches!(
            interner.resolve_data_property(DataPropertyName::from_raw(raw as u32)),
            Some(TOP_DATA | BOTTOM_DATA)
        )
    })
}

fn has_top_data(interner: &Interner) -> bool {
    interner.get_data_property(TOP_DATA).is_some()
}

pub(crate) fn is_bottom_data(interner: &Interner, property: DataPropertyName) -> bool {
    interner.resolve_data_property(property) == Some(BOTTOM_DATA)
}

/// OWL 2 Structural Specification §11.2 permits topDataProperty only as
/// the superproperty of SubDataPropertyOf. Declarations are not logical
/// axioms in this AST and remain legal.
pub(crate) fn validate_top_data(o: &Ontology) -> Result<(), crate::reasoner::ReasonerError> {
    // No axiom can reference the built-in property unless its IRI exists in
    // this ontology's interner. This O(vocabulary) guard avoids rescanning an
    // ever-growing ABox on every incremental update in the overwhelmingly
    // common case where topDataProperty is absent.
    if !has_top_data(o.interner()) {
        return Ok(());
    }
    let invalid: Vec<AxiomId> = o
        .axioms()
        .filter_map(|(id, ax)| invalid_top_data_axiom(o.interner(), ax).then_some(id))
        .collect();
    if invalid.is_empty() {
        Ok(())
    } else {
        Err(crate::reasoner::ReasonerError::InvalidArgument(format!(
            "owl:topDataProperty is permitted only as the superproperty of SubDataPropertyOf in OWL 2 DL; invalid axioms: {invalid:?}"
        )))
    }
}

pub(crate) fn invalid_top_data_axiom(interner: &Interner, axiom: &Axiom) -> bool {
    let top = |p: &DataPropertyName| interner.resolve_data_property(*p) == Some(TOP_DATA);
    use Axiom::*;
    match axiom {
        SubClassOf(a, b) => concept_has_top_data(interner, a) || concept_has_top_data(interner, b),
        EquivalentClasses(cs) | DisjointClasses(cs) => {
            cs.iter().any(|c| concept_has_top_data(interner, c))
        }
        ClassAssertion(c, _) | ObjectPropertyDomain(_, c) | ObjectPropertyRange(_, c) => {
            concept_has_top_data(interner, c)
        }
        DataPropertyDomain(p, c) => top(p) || concept_has_top_data(interner, c),
        HasKey(c, _, ps) => concept_has_top_data(interner, c) || ps.iter().any(top),
        DataPropertyAssertion(p, _, _)
        | NegativeDataPropertyAssertion(p, _, _)
        | DataPropertyRange(p, _)
        | FunctionalDataProperty(p) => top(p),
        SubDataPropertyOf(sub, _) => top(sub),
        EquivalentDataProperties(ps) | DisjointDataProperties(ps) => ps.iter().any(top),
        _ => false,
    }
}

fn concept_has_top_data(interner: &Interner, concept: &Concept) -> bool {
    use Concept::*;
    match concept {
        DataSomeValuesFrom(p, _)
        | DataAllValuesFrom(p, _)
        | DataHasValue(p, _)
        | DataMinCardinality(_, p, _)
        | DataMaxCardinality(_, p, _) => interner.resolve_data_property(*p) == Some(TOP_DATA),
        Not(c) | Exists(_, c) | Forall(_, c) | AtLeast(_, _, c) | AtMost(_, _, c) => {
            concept_has_top_data(interner, c)
        }
        And(cs) | Or(cs) => cs.iter().any(|c| concept_has_top_data(interner, c)),
        _ => false,
    }
}
