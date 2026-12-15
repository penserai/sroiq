//! A cheap model proposal for large schemas with metadata ABoxes.
//!
//! All individual names denote one object; ordinary named classes are empty,
//! and data properties have no edges. Object assertions and reflexivity seed
//! singleton self-edges, closed under the source role inclusions. This is only
//! a proposal: the independent finite-model validator checks every original
//! axiom before it can establish consistency. A miss proves nothing. In
//! particular, empty classes do NOT establish named-class satisfiability.

use super::{
    Budget, CandidateLimits, CandidateMiss, Interpretation, ModelRejection, UncheckedModel,
};
use crate::cancel::{CancellationToken, Cancelled};
use sroiq_syntax::{Axiom, ConceptName, Ontology, Role, RoleName, SubRoleExpression};
use std::collections::BTreeSet;
use std::time::Duration;

const MIN_SOURCE_AXIOMS: usize = 100_000;

fn limits() -> CandidateLimits {
    CandidateLimits {
        objects: 1,
        individual_names: 500_000,
        axioms: 1_000_000,
        source_nodes: 2_000_000,
        expression_cells: 1_000_000,
        operations: 16_000_000,
        rust_bytes: 256 * 1024 * 1024,
        time: Duration::from_secs(5),
        ..CandidateLimits::default()
    }
}

pub(crate) fn consistent(
    source: &Ontology,
    token: Option<&CancellationToken>,
) -> Result<bool, Cancelled> {
    if source.len() < MIN_SOURCE_AXIOMS {
        return Ok(false);
    }
    if token.is_some_and(CancellationToken::is_cancelled) {
        return Err(Cancelled);
    }
    match attempt(source, &Budget::new(&limits(), token)) {
        Ok(()) => Ok(true),
        Err(ModelRejection::Resource(CandidateMiss::Cancelled)) => Err(Cancelled),
        Err(_) => Ok(false),
    }
}

fn active(role: Role, roles: &[bool]) -> bool {
    role.name().is_none_or(|name| roles[name.as_u32() as usize])
}

fn activate(role: Role, roles: &mut [bool]) -> bool {
    let Some(name) = role.name() else {
        return false;
    };
    let old = std::mem::replace(&mut roles[name.as_u32() as usize], true);
    !old
}

fn attempt(source: &Ontology, budget: &Budget<'_>) -> Result<(), ModelRejection> {
    // Validate grammar and signature before using raw IDs in dense storage.
    super::validate::check_source(source, budget)?;
    let i = source.interner();
    // Bound construction and the validator's expression cache before either
    // is allocated. These conservative charges are shared with all work below.
    let bytes = i
        .concept_count()
        .saturating_mul(64)
        .saturating_add(i.individual_count().saturating_mul(8))
        .saturating_add(source.len().saturating_mul(16))
        .saturating_add(i.role_count().saturating_mul(256))
        .saturating_add(i.data_property_count().saturating_mul(64))
        .saturating_add(budget.limits.expression_cells.saturating_mul(128));
    budget.allocate(bytes)?;
    let mut roles = vec![false; i.role_count()];
    for (raw, value) in roles.iter_mut().enumerate() {
        budget.tick()?;
        *value = i.resolve_role(RoleName::from_raw(raw as u32)) == Some(crate::builtins::TOP);
    }
    let mut inclusions = Vec::new();
    for (_, axiom) in source.axioms() {
        budget.tick()?;
        match axiom {
            Axiom::ObjectPropertyAssertion(role, _, _) | Axiom::ReflexiveObjectProperty(role) => {
                activate(*role, &mut roles);
            }
            Axiom::SubObjectPropertyOf(..)
            | Axiom::EquivalentObjectProperties(..)
            | Axiom::InverseObjectProperties(..) => inclusions.push(axiom),
            _ => {}
        }
    }
    loop {
        let mut changed = false;
        for axiom in &inclusions {
            budget.tick()?;
            match axiom {
                Axiom::SubObjectPropertyOf(sub, sup) => {
                    let enabled = match sub {
                        SubRoleExpression::Role(role) => active(*role, &roles),
                        SubRoleExpression::Chain(chain) => {
                            let mut enabled = true;
                            for role in chain {
                                budget.tick()?;
                                enabled &= active(*role, &roles);
                            }
                            enabled
                        }
                    };
                    if enabled {
                        changed |= activate(*sup, &mut roles);
                    }
                }
                Axiom::EquivalentObjectProperties(equivalents) => {
                    let mut enabled = false;
                    for role in equivalents {
                        budget.tick()?;
                        enabled |= active(*role, &roles);
                    }
                    if enabled {
                        for role in equivalents {
                            budget.tick()?;
                            changed |= activate(*role, &mut roles);
                        }
                    }
                }
                Axiom::InverseObjectProperties(a, b) => {
                    if active(*a, &roles) || active(*b, &roles) {
                        changed |= activate(*a, &mut roles);
                        changed |= activate(*b, &mut roles);
                    }
                }
                _ => unreachable!("only role inclusions retained"),
            }
        }
        if !changed {
            break;
        }
    }
    let mut classes = Vec::with_capacity(i.concept_count());
    for raw in 0..i.concept_count() {
        budget.tick()?;
        classes.push(vec![
            i.resolve_concept(ConceptName::from_raw(raw as u32))
                == Some("http://www.w3.org/2002/07/owl#Thing"),
        ]);
    }
    budget.charge(i.individual_count())?;
    let interpretation = Interpretation {
        objects: 1,
        individuals: vec![0; i.individual_count()],
        classes,
        roles: roles
            .into_iter()
            .map(|active| {
                if active {
                    BTreeSet::from([(0, 0)])
                } else {
                    BTreeSet::new()
                }
            })
            .collect(),
        data: vec![BTreeSet::new(); i.data_property_count()],
    };
    let model =
        super::validate::validate(source, UncheckedModel::new(source, interpretation), budget)?;
    tracing::debug!(
        target: "sroiq::finite_model",
        source_axioms = source.len(),
        objects = model.interpretation().objects,
        operations = model.stats().operations,
        "validated empty-class source model"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Consistency, ReasonerSession};
    use sroiq_syntax::Concept;
    use sroiq_syntax::datatype::{DataRange, Datatype};

    fn fixture() -> (Ontology, Concept, Role) {
        let mut o = Ontology::new();
        let a = Concept::named(o.interner_mut().intern_concept("A"));
        let r = Role::Atomic(o.interner_mut().intern_role("metadata"));
        let x = o.interner_mut().intern_individual("x");
        let y = o.interner_mut().intern_individual("y");
        let p = o.interner_mut().intern_data_property("description");
        o.extend_axioms([
            Axiom::SubClassOf(a.clone(), Concept::Bottom),
            Axiom::ObjectPropertyAssertion(r, x, y),
            Axiom::DataPropertyDomain(p, a.clone()),
            Axiom::DataPropertyRange(p, DataRange::Datatype(Datatype::String)),
        ]);
        (o, a, r)
    }

    fn admitted(o: &Ontology) -> bool {
        attempt(o, &Budget::new(&limits(), None)).is_ok()
    }

    #[test]
    fn empty_classes_and_unused_string_properties_have_a_checked_model() {
        let (o, _, _) = fixture();
        assert!(admitted(&o));
        assert!(
            !consistent(&o, None).unwrap(),
            "small sources retain ordinary search"
        );
        assert_eq!(
            ReasonerSession::from_ontology(o)
                .unwrap()
                .check_consistency(),
            Consistency::Consistent
        );
    }

    #[test]
    fn large_source_consistency_does_not_make_empty_classes_satisfiable() {
        let (mut o, a, _) = fixture();
        while o.len() < MIN_SOURCE_AXIOMS {
            o.add_axiom(Axiom::SubClassOf(a.clone(), Concept::Bottom));
        }
        assert!(consistent(&o, None).unwrap());
        assert!(
            !crate::reasoner::positive_source_certificate::all_named_classes_satisfiable(&o, None)
                .unwrap()
        );
        let session = ReasonerSession::from_ontology(o).unwrap();
        assert_eq!(session.check_consistency(), Consistency::Consistent);
        assert!(!session.is_satisfiable(&a).unwrap().is_satisfiable());
    }

    #[test]
    fn role_closure_is_checked_against_domains_and_denials() {
        let (mut o, a, r) = fixture();
        let inverse = Role::Atomic(o.interner_mut().intern_role("inverse"));
        let super_role = Role::Atomic(o.interner_mut().intern_role("super"));
        o.extend_axioms([
            Axiom::InverseObjectProperties(r, inverse),
            Axiom::SubObjectPropertyOf(SubRoleExpression::Chain(vec![inverse, r]), super_role),
        ]);
        assert!(admitted(&o));
        let mut domain = o.clone();
        domain.add_axiom(Axiom::ObjectPropertyDomain(super_role, a));
        assert!(!admitted(&domain));
        assert_eq!(
            ReasonerSession::from_ontology(domain)
                .unwrap()
                .check_consistency(),
            Consistency::Inconsistent
        );
        let x = o.interner_mut().intern_individual("x");
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(super_role, x, x));
        assert!(!admitted(&o)); // No unique-name assumption can rescue this proposal.
    }

    #[test]
    fn equality_and_cardinality_misses_are_not_refutations() {
        let (mut o, _, _) = fixture();
        let x = o.interner_mut().intern_individual("x");
        let y = o.interner_mut().intern_individual("y");
        o.add_axiom(Axiom::DifferentIndividuals(vec![x, y]));
        assert!(!admitted(&o));
        assert_eq!(
            ReasonerSession::from_ontology(o)
                .unwrap()
                .check_consistency(),
            Consistency::Consistent
        );
        let (mut o, _, r) = fixture();
        o.add_axiom(Axiom::SubClassOf(
            Concept::Top,
            Concept::at_least(2, r, Concept::Top),
        ));
        assert!(!admitted(&o));
        assert_eq!(
            ReasonerSession::from_ontology(o)
                .unwrap()
                .check_consistency(),
            Consistency::Consistent
        );
    }

    #[test]
    fn builtin_properties_keep_their_fixed_interpretation() {
        for iri in [crate::builtins::TOP, crate::builtins::BOTTOM] {
            let (mut o, _, _) = fixture();
            let role = Role::Atomic(o.interner_mut().intern_role(iri));
            let x = o.interner_mut().intern_individual("x");
            o.add_axiom(if iri == crate::builtins::TOP {
                Axiom::NegativeObjectPropertyAssertion(role, x, x)
            } else {
                Axiom::ObjectPropertyAssertion(role, x, x)
            });
            assert!(!admitted(&o));
        }
    }

    #[test]
    fn complete_source_grammar_and_imports_are_required() {
        let (mut o, _, _) = fixture();
        let p = o.interner_mut().intern_data_property("unsupported");
        o.add_axiom(Axiom::SubClassOf(
            Concept::Bottom,
            Concept::data_exists(p, DataRange::Datatype(Datatype::String)),
        ));
        assert!(
            !admitted(&o),
            "vacuity cannot hide unsupported constructors"
        );
        let (mut o, _, _) = fixture();
        o.add_import("missing");
        assert!(!admitted(&o));
    }

    #[test]
    fn construction_and_validation_share_cancellation_and_budgets() {
        let (o, _, _) = fixture();
        let mut completed = false;
        for cut in 0..128 {
            let token = CancellationToken::after_checks(cut);
            match attempt(&o, &Budget::new(&limits(), Some(&token))) {
                Ok(()) => {
                    completed = true;
                    break;
                }
                Err(ModelRejection::Resource(CandidateMiss::Cancelled)) => {}
                other => panic!("unexpected cancellation result: {other:?}"),
            }
        }
        assert!(completed);
        let small = CandidateLimits {
            operations: 1,
            ..limits()
        };
        assert_eq!(
            attempt(&o, &Budget::new(&small, None)),
            Err(ModelRejection::Resource(CandidateMiss::Budget))
        );
        let small = CandidateLimits {
            rust_bytes: 1,
            ..limits()
        };
        assert_eq!(
            attempt(&o, &Budget::new(&small, None)),
            Err(ModelRejection::Resource(CandidateMiss::Budget))
        );
    }
}
