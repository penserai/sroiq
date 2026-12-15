//! A checked, inhabited interpretation for every source named class.
//!
//! All names denote the single object and ordinary object roles contain its
//! self-edge. This proposal handles positive schemas even with functionality,
//! inverses and wide role signatures. Only evaluation of every original axiom
//! can certify it. A rejected proposal says nothing about satisfiability.

use super::{
    Budget, CandidateLimits, CandidateMiss, Interpretation, ModelRejection, UncheckedModel,
};
use crate::cancel::{CancellationToken, Cancelled};
use sroiq_syntax::{Ontology, RoleName};
use std::collections::BTreeSet;
use std::time::Duration;

const MIN_SOURCE_AXIOMS: usize = 10_000;
const MAX_ROLE_NAMES: usize = 8_192;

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

pub(crate) fn all_named_classes_satisfiable(
    source: &Ontology,
    token: Option<&CancellationToken>,
) -> Result<bool, Cancelled> {
    if source.len() < MIN_SOURCE_AXIOMS {
        return Ok(false);
    }
    let limits = limits();
    let budget = Budget::new(&limits, token).with_role_names_limit(MAX_ROLE_NAMES);
    match attempt(source, &budget) {
        Ok(()) => Ok(true),
        Err(ModelRejection::Resource(CandidateMiss::Cancelled)) => Err(Cancelled),
        Err(_) => Ok(false),
    }
}

fn attempt(source: &Ontology, budget: &Budget<'_>) -> Result<(), ModelRejection> {
    super::validate::check_source(source, budget)?;
    let i = source.interner();
    // Account for dense signature storage and the independent evaluator's
    // expression cache before allocating either. Role count does not enlarge
    // the one-object carrier or create a quadratic relation here.
    let bytes = i
        .concept_count()
        .saturating_mul(64)
        .saturating_add(i.individual_count().saturating_mul(8))
        .saturating_add(source.len().saturating_mul(16))
        .saturating_add(i.role_count().saturating_mul(256))
        .saturating_add(i.data_property_count().saturating_mul(64))
        .saturating_add(budget.limits.expression_cells.saturating_mul(128));
    budget.allocate(bytes)?;
    let mut classes = Vec::with_capacity(i.concept_count());
    for _ in 0..i.concept_count() {
        budget.tick()?;
        // Even an explicitly interned owl:Nothing is populated. The validator
        // must reject that proposal: excluding it would not prove ALL named
        // classes satisfiable.
        classes.push(vec![true]);
    }
    let mut roles = Vec::with_capacity(i.role_count());
    for raw in 0..i.role_count() {
        budget.tick()?;
        roles.push(
            if i.resolve_role(RoleName::from_raw(raw as u32)) == Some(crate::builtins::BOTTOM) {
                BTreeSet::new()
            } else {
                BTreeSet::from([(0, 0)])
            },
        );
    }
    budget.charge(i.individual_count() + i.data_property_count())?;
    let interpretation = Interpretation {
        objects: 1,
        individuals: vec![0; i.individual_count()],
        classes,
        roles,
        data: vec![BTreeSet::new(); i.data_property_count()],
    };
    let model =
        super::validate::validate(source, UncheckedModel::new(source, interpretation), budget)?;
    tracing::debug!(
        target: "sroiq::finite_model",
        source_axioms = source.len(),
        objects = model.interpretation().objects,
        operations = model.stats().operations,
        "validated inhabited model for every source named class"
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Consistency, ReasonerSession};
    use sroiq_syntax::datatype::{DataRange, Datatype};
    use sroiq_syntax::{Axiom, Concept, SubRoleExpression};

    fn fixture() -> (Ontology, Concept, sroiq_syntax::Role) {
        let mut o = Ontology::new();
        let a = Concept::named(o.interner_mut().intern_concept("A"));
        let b = Concept::named(o.interner_mut().intern_concept("B"));
        let r = sroiq_syntax::Role::Atomic(o.interner_mut().intern_role("r"));
        let s = sroiq_syntax::Role::Atomic(o.interner_mut().intern_role("s"));
        let f = sroiq_syntax::Role::Atomic(o.interner_mut().intern_role("f"));
        let transitive = sroiq_syntax::Role::Atomic(o.interner_mut().intern_role("transitive"));
        o.extend_axioms([
            Axiom::SubClassOf(a.clone(), Concept::exists(r, b)),
            Axiom::InverseObjectProperties(r, s),
            Axiom::SubObjectPropertyOf(SubRoleExpression::Role(s), f),
            Axiom::FunctionalObjectProperty(f),
            Axiom::TransitiveObjectProperty(transitive),
        ]);
        (o, a, r)
    }

    fn admitted(o: &Ontology) -> bool {
        attempt(
            o,
            &Budget::new(&limits(), None).with_role_names_limit(MAX_ROLE_NAMES),
        )
        .is_ok()
    }

    #[test]
    fn inhabited_classes_with_inverse_functionality_and_wide_roles() {
        let (mut o, a, _) = fixture();
        for raw in 0..950 {
            o.interner_mut().intern_role(&format!("wide-{raw}"));
        }
        assert!(admitted(&o));
        assert!(!all_named_classes_satisfiable(&o, None).unwrap());
        assert_eq!(
            super::super::validate::check_source(&o, &Budget::new(&limits(), None)),
            Err(ModelRejection::Resource(CandidateMiss::Budget)),
            "ordinary model search keeps its existing signature bound"
        );
        while o.len() < MIN_SOURCE_AXIOMS {
            o.add_axiom(Axiom::SubClassOf(a.clone(), Concept::Top));
        }
        assert!(all_named_classes_satisfiable(&o, None).unwrap());
        o.add_axiom(Axiom::SubClassOf(a, Concept::Bottom));
        assert!(!all_named_classes_satisfiable(&o, None).unwrap());
    }

    #[test]
    fn empty_or_disjoint_classes_cannot_be_certified_as_inhabited() {
        let (o, a, _) = fixture();
        let mut bottom = o.clone();
        bottom.add_axiom(Axiom::SubClassOf(a.clone(), Concept::Bottom));
        assert!(!admitted(&bottom));
        let mut disjoint = o;
        let b = Concept::named(disjoint.interner_mut().intern_concept("B"));
        disjoint.add_axiom(Axiom::DisjointClasses(vec![a, b]));
        assert!(!admitted(&disjoint));
    }

    #[test]
    fn builtin_classes_and_properties_keep_their_fixed_meanings() {
        let (mut o, a, _) = fixture();
        o.interner_mut()
            .intern_concept("http://www.w3.org/2002/07/owl#Thing");
        let bottom =
            sroiq_syntax::Role::Atomic(o.interner_mut().intern_role(crate::builtins::BOTTOM));
        o.interner_mut().intern_role(crate::builtins::TOP);
        assert!(admitted(&o));
        let mut needs_bottom = o.clone();
        needs_bottom.add_axiom(Axiom::SubClassOf(a, Concept::exists(bottom, Concept::Top)));
        assert!(!admitted(&needs_bottom));
        o.interner_mut()
            .intern_concept("http://www.w3.org/2002/07/owl#Nothing");
        assert!(!admitted(&o));
    }

    #[test]
    fn singleton_and_full_role_misses_are_not_refutations() {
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
        let (mut o, a, _) = fixture();
        let r = sroiq_syntax::Role::Atomic(o.interner_mut().intern_role("nonfunctional"));
        o.add_axiom(Axiom::SubClassOf(
            a.clone(),
            Concept::at_least(2, r, Concept::Top),
        ));
        assert!(!admitted(&o));
        assert!(
            ReasonerSession::from_ontology(o)
                .unwrap()
                .is_satisfiable(&a)
                .unwrap()
                .is_satisfiable()
        );
        let (mut o, _, r) = fixture();
        let x = o.interner_mut().intern_individual("x");
        o.add_axiom(Axiom::NegativeObjectPropertyAssertion(r, x, x));
        assert!(!admitted(&o));
        assert_eq!(
            ReasonerSession::from_ontology(o)
                .unwrap()
                .check_consistency(),
            Consistency::Consistent
        );
    }

    #[test]
    fn complete_grammar_imports_and_role_bounds_are_checked() {
        let (mut o, _, _) = fixture();
        let p = o.interner_mut().intern_data_property("unsupported");
        o.add_axiom(Axiom::SubClassOf(
            Concept::Bottom,
            Concept::data_exists(p, DataRange::Datatype(Datatype::String)),
        ));
        assert!(!admitted(&o));
        let (mut o, _, _) = fixture();
        o.add_import("missing");
        assert!(!admitted(&o));
        let (mut o, _, _) = fixture();
        for raw in 0..MAX_ROLE_NAMES {
            o.interner_mut().intern_role(&format!("wide-{raw}"));
        }
        assert!(!admitted(&o));
    }

    #[test]
    fn construction_and_validation_share_cancellation_and_resource_limits() {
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
        for small in [
            CandidateLimits {
                operations: 1,
                ..limits()
            },
            CandidateLimits {
                rust_bytes: 1,
                ..limits()
            },
        ] {
            assert_eq!(
                attempt(&o, &Budget::new(&small, None)),
                Err(ModelRejection::Resource(CandidateMiss::Budget))
            );
        }
    }
}
