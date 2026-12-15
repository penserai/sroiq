//! Source-IRI expression serialization and separate workload remapping.

use serde_json::{Value, json};
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::expression_discovery::ExpressionConsequence;

fn iri(value: Option<&str>) -> Result<&str, String> {
    value.ok_or_else(|| "unresolved source name".into())
}

fn role_json(source: &Ontology, role: Role) -> Result<Value, String> {
    Ok(match role {
        Role::Atomic(name) => {
            json!({"kind":"named", "iri":iri(source.interner().resolve_role(name))?})
        }
        Role::Inverse(name) => {
            json!({"kind":"inverse", "iri":iri(source.interner().resolve_role(name))?})
        }
        Role::Top => json!({"kind":"top"}),
    })
}

pub(crate) fn concept_json(source: &Ontology, expression: &Concept) -> Result<Value, String> {
    Ok(match expression {
        Concept::Top => json!({"kind":"top"}),
        Concept::Bottom => json!({"kind":"bottom"}),
        Concept::Named(name) => {
            json!({"kind":"named", "iri":iri(source.interner().resolve_concept(*name))?})
        }
        Concept::Not(inner) => json!({"kind":"not", "operand":concept_json(source, inner)?}),
        Concept::And(parts) | Concept::Or(parts) => json!({
            "kind":if matches!(expression, Concept::And(_)) {"and"} else {"or"},
            "operands":parts.iter().map(|part| concept_json(source, part)).collect::<Result<Vec<_>, _>>()?
        }),
        Concept::Exists(role, filler) | Concept::Forall(role, filler) => json!({
            "kind":if matches!(expression, Concept::Exists(..)) {"exists"} else {"forall"},
            "role":role_json(source, *role)?, "filler":concept_json(source, filler)?
        }),
        _ => return Err("expression is outside the exported object-concept language".into()),
    })
}

pub(crate) fn consequence_json(
    source: &Ontology,
    query: &ExpressionConsequence,
) -> Result<Value, String> {
    Ok(match query {
        ExpressionConsequence::Subsumption { sub, sup } => json!({
            "kind":"subclass", "sub":concept_json(source, sub)?, "sup":concept_json(source, sup)?
        }),
        ExpressionConsequence::Instance { individual, class } => {
            if !source.interner().is_named_individual(*individual) {
                return Err("cannot export an anonymous query subject".into());
            }
            json!({
                "kind":"instance",
                "individual":iri(source.interner().resolve_individual(*individual))?,
                "class":concept_json(source, class)?
            })
        }
    })
}

fn quoted_iri(value: &str) -> Result<String, String> {
    if value
        .chars()
        .any(|ch| ch.is_whitespace() || ch.is_control() || "<>\"{}|^`\\".contains(ch))
    {
        return Err("IRI cannot be represented safely in Functional Syntax".into());
    }
    Ok(format!("<{value}>"))
}

fn role_ofn(source: &Ontology, role: Role) -> Result<String, String> {
    match role {
        Role::Atomic(name) => quoted_iri(iri(source.interner().resolve_role(name))?),
        Role::Inverse(name) => Ok(format!(
            "ObjectInverseOf({})",
            quoted_iri(iri(source.interner().resolve_role(name))?)?
        )),
        Role::Top => Ok("<http://www.w3.org/2002/07/owl#topObjectProperty>".into()),
    }
}

pub(crate) fn concept_ofn(source: &Ontology, expression: &Concept) -> Result<String, String> {
    Ok(match expression {
        Concept::Top => "<http://www.w3.org/2002/07/owl#Thing>".into(),
        Concept::Bottom => "<http://www.w3.org/2002/07/owl#Nothing>".into(),
        Concept::Named(name) => quoted_iri(iri(source.interner().resolve_concept(*name))?)?,
        Concept::Not(inner) => format!("ObjectComplementOf({})", concept_ofn(source, inner)?),
        Concept::And(parts) | Concept::Or(parts) => format!(
            "{}({})",
            if matches!(expression, Concept::And(_)) {
                "ObjectIntersectionOf"
            } else {
                "ObjectUnionOf"
            },
            parts
                .iter()
                .map(|part| concept_ofn(source, part))
                .collect::<Result<Vec<_>, _>>()?
                .join(" ")
        ),
        Concept::Exists(role, filler) | Concept::Forall(role, filler) => format!(
            "{}({} {})",
            if matches!(expression, Concept::Exists(..)) {
                "ObjectSomeValuesFrom"
            } else {
                "ObjectAllValuesFrom"
            },
            role_ofn(source, *role)?,
            concept_ofn(source, filler)?
        ),
        _ => return Err("expression is outside the exported object-concept language".into()),
    })
}

pub(crate) fn definition_ofn(
    source: &Ontology,
    name: &str,
    expression: &Concept,
) -> Result<String, String> {
    Ok(format!(
        "EquivalentClasses({} {})",
        quoted_iri(name)?,
        concept_ofn(source, expression)?
    ))
}

fn remap_role(source: &Ontology, workload: &Ontology, role: Role) -> Result<Role, String> {
    let name = match role {
        Role::Top => return Ok(Role::Top),
        Role::Atomic(name) | Role::Inverse(name) => name,
    };
    let name_iri = iri(workload.interner().resolve_role(name))?;
    let mapped = source
        .interner()
        .get_role(name_iri)
        .filter(|id| source.interner().is_public_role(*id))
        .ok_or_else(|| format!("workload uses role outside source signature: {name_iri}"))?;
    Ok(if matches!(role, Role::Inverse(_)) {
        Role::Inverse(mapped)
    } else {
        Role::Atomic(mapped)
    })
}

fn remap_concept(
    source: &Ontology,
    workload: &Ontology,
    expression: &Concept,
    depth: usize,
) -> Result<Concept, String> {
    if depth > 64 {
        return Err("workload expression nesting exceeds 64".into());
    }
    Ok(match expression {
        Concept::Top | Concept::Bottom => expression.clone(),
        Concept::Named(name) => {
            let name_iri = iri(workload.interner().resolve_concept(*name))?;
            Concept::Named(
                source
                    .interner()
                    .get_concept(name_iri)
                    .filter(|id| source.interner().is_public_concept(*id))
                    .ok_or_else(|| {
                        format!("workload uses class outside source signature: {name_iri}")
                    })?,
            )
        }
        Concept::Not(inner) => Concept::not(remap_concept(source, workload, inner, depth + 1)?),
        Concept::And(parts) | Concept::Or(parts) => {
            let mapped = parts
                .iter()
                .map(|part| remap_concept(source, workload, part, depth + 1))
                .collect::<Result<Vec<_>, _>>()?;
            if matches!(expression, Concept::And(_)) {
                Concept::And(mapped)
            } else {
                Concept::Or(mapped)
            }
        }
        Concept::Exists(role, filler) | Concept::Forall(role, filler) => {
            let mapped_role = remap_role(source, workload, *role)?;
            let mapped_filler = remap_concept(source, workload, filler, depth + 1)?;
            if matches!(expression, Concept::Exists(..)) {
                Concept::exists(mapped_role, mapped_filler)
            } else {
                Concept::forall(mapped_role, mapped_filler)
            }
        }
        _ => {
            return Err(
                "workload supports only object Boolean/existential/universal expressions".into(),
            );
        }
    })
}

/// Workload axioms are queries only. Resolve each name by IRI rather than
/// accidentally interpreting independently allocated numeric IDs as source IDs.
pub(crate) fn workload_queries(
    source: &Ontology,
    workload: &Ontology,
) -> Result<Vec<ExpressionConsequence>, String> {
    if !workload.imports().is_empty() {
        return Err("workload imports must be resolved".into());
    }
    workload
        .axioms()
        .map(|(_, axiom)| match axiom {
            Axiom::SubClassOf(sub, sup) => Ok(ExpressionConsequence::Subsumption {
                sub: remap_concept(source, workload, sub, 0)?,
                sup: remap_concept(source, workload, sup, 0)?,
            }),
            Axiom::ClassAssertion(concept, individual) => {
                if !workload.interner().is_named_individual(*individual) {
                    return Err("workload subjects must be named".into());
                }
                let name_iri = iri(workload.interner().resolve_individual(*individual))?;
                let mapped = source
                    .interner()
                    .get_individual(name_iri)
                    .filter(|name| source.interner().is_named_individual(*name))
                    .ok_or_else(|| {
                        format!("workload uses individual outside source signature: {name_iri}")
                    })?;
                Ok(ExpressionConsequence::Instance {
                    individual: mapped,
                    class: remap_concept(source, workload, concept, 0)?,
                })
            }
            _ => Err("workload must contain only SubClassOf and ClassAssertion queries".into()),
        })
        .collect()
}
