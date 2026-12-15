use super::*;
use crate::{Axiom, DataRange, Datatype};

fn source() -> Ontology {
    let mut s = Ontology::new();
    for c in ["A", "B"] {
        s.interner_mut().intern_concept(c);
    }
    for r in ["r", "s"] {
        s.interner_mut().intern_role(r);
    }
    for i in ["a", "b"] {
        s.interner_mut().intern_individual(i);
    }
    s.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
    s.add_axiom(Axiom::SubClassOf(Concept::Top, Concept::Top));
    s
}
fn role() -> Role {
    Role::Atomic(crate::RoleName::from_raw(0))
}
fn a() -> Concept {
    Concept::Named(ConceptName::from_raw(0))
}
fn b() -> Concept {
    Concept::Named(ConceptName::from_raw(1))
}

#[test]
fn collisions_check_every_constructor_and_child() {
    let s = source();
    let mut builder = ExprBuilder::new(&s, ExprLimits::default()).unwrap();
    builder.collide = true;
    let concepts = [
        a(),
        b(),
        Concept::Top,
        Concept::Bottom,
        Concept::Nominal(IndividualName::from_raw(0)),
        Concept::HasSelf(role()),
        Concept::and([a(), b()]),
        Concept::or([a(), b()]),
        Concept::exists(role(), a()),
        Concept::forall(role(), a()),
        Concept::at_least(1, role(), a()),
        Concept::at_least(2, role(), a()),
        Concept::at_most(1, role(), a()),
        Concept::exists(role().invert(), a()),
        Concept::exists(role(), b()),
    ];
    let ids: Vec<_> = concepts
        .iter()
        .map(|c| builder.import(c).unwrap())
        .collect();
    for (i, c) in concepts.iter().enumerate() {
        assert_eq!(ids[i], builder.import(c).unwrap());
        for j in 0..i {
            assert_ne!(ids[i], ids[j]);
        }
    }
    assert_eq!(
        builder.import(&Concept::and([b(), a(), b()])).unwrap(),
        ids[6]
    );
    assert_eq!(
        builder.import(&Concept::not(a())).unwrap(),
        ids[0].complement()
    );
    assert!(builder.stats().equality_comparisons > ids.len());
}

#[test]
fn namespaces_vocabulary_and_origins_are_distinct() {
    let s = source();
    let other = source();
    let mut x = ExprBuilder::new(&s, ExprLimits::default()).unwrap();
    let mut y = ExprBuilder::new(&other, ExprLimits::default()).unwrap();
    let id = x.import(&a()).unwrap();
    let foreign = y.import(&a()).unwrap();
    assert_eq!(x.node(foreign.id), Err(ExprError::ForeignId));
    assert_eq!(
        x.intern(ExprNode::Exists(role(), foreign)),
        Err(ExprError::ForeignId)
    );
    assert_eq!(
        x.import(&Concept::Named(ConceptName::from_raw(99))),
        Err(ExprError::Vocabulary)
    );
    assert_eq!(
        x.import_with_cancel(&a(), Some(AxiomId::from_raw(0)), &mut || false),
        Ok(id)
    );
    assert_eq!(
        x.import_with_cancel(&a(), Some(AxiomId::from_raw(1)), &mut || false),
        Ok(id)
    );
    let arena = x.finish();
    assert!(std::ptr::eq(arena.source(), &s));
    assert_eq!(arena.origins().len(), 2);
    assert_ne!(arena.origins()[0].source, arena.origins()[1].source);
    assert_eq!(arena.origins()[0].expression, arena.origins()[1].expression);
}

#[test]
fn exact_duals_are_checked_with_symbolic_counts() {
    let s = source();
    let mut x = ExprBuilder::new(&s, ExprLimits::default()).unwrap();
    for n in [0, 1, 2, u32::MAX - 1, u32::MAX] {
        let original = x.import(&Concept::at_most(n, role(), a())).unwrap();
        let dual = x.normalize(original.complement(), &mut || false).unwrap();
        let ExprNode::AtLeast(bound, _, _) = x.node(dual.id).unwrap() else {
            panic!("wrong dual");
        };
        for k in [
            0,
            1,
            2,
            u64::from(u32::MAX) - 1,
            u64::from(u32::MAX),
            u64::from(u32::MAX) + 1,
        ] {
            assert_eq!(k > u64::from(n), k >= *bound);
        }
    }
    let literal = x.import(&a()).unwrap();
    let overflow = x
        .intern(ExprNode::AtMost(u64::MAX, role(), literal))
        .unwrap();
    assert_eq!(
        x.normalize(overflow.complement(), &mut || false),
        Err(ExprError::Resource)
    );
    let zero = x.import(&Concept::at_least(0, role(), a())).unwrap();
    let false_id = x.normalize(zero.complement(), &mut || false).unwrap();
    assert_eq!(x.node(false_id.id).unwrap(), &ExprNode::Bottom);
}

// Direct scalar AST semantics is the independent oracle for the rewriter.
struct Model {
    a: u8,
    b: u8,
    edges: u8,
    names: [usize; 2],
}
impl Model {
    fn named(&self, n: ConceptName, x: usize) -> bool {
        (if n.as_u32() == 0 { self.a } else { self.b }) & (1 << x) != 0
    }
    fn edge(&self, r: Role, x: usize, y: usize) -> bool {
        let (x, y) = if r.is_inverse() { (y, x) } else { (x, y) };
        r == Role::Top || self.edges & (1 << (x * 2 + y)) != 0
    }
    fn ast(&self, c: &Concept, x: usize) -> bool {
        match c {
            Concept::Top => true,
            Concept::Bottom => false,
            Concept::Named(n) => self.named(*n, x),
            Concept::Nominal(n) => self.names[n.as_u32() as usize] == x,
            Concept::Not(c) => !self.ast(c, x),
            Concept::And(cs) => cs.iter().all(|c| self.ast(c, x)),
            Concept::Or(cs) => cs.iter().any(|c| self.ast(c, x)),
            Concept::HasSelf(r) => self.edge(*r, x, x),
            Concept::Exists(r, c) => (0..2).any(|y| self.edge(*r, x, y) && self.ast(c, y)),
            Concept::Forall(r, c) => (0..2).all(|y| !self.edge(*r, x, y) || self.ast(c, y)),
            Concept::AtLeast(n, r, c) => {
                (0..2)
                    .filter(|&y| self.edge(*r, x, y) && self.ast(c, y))
                    .count() as u64
                    >= u64::from(*n)
            }
            Concept::AtMost(n, r, c) => {
                (0..2)
                    .filter(|&y| self.edge(*r, x, y) && self.ast(c, y))
                    .count() as u64
                    <= u64::from(*n)
            }
            _ => panic!("object oracle only"),
        }
    }
    fn dag(&self, arena: &ExprArena<'_>, c: SignedExpr, x: usize) -> bool {
        let value = match arena.node(c.id).unwrap() {
            ExprNode::Top => true,
            ExprNode::Bottom => false,
            ExprNode::Named(n) => self.named(*n, x),
            ExprNode::Nominal(n) => self.names[n.as_u32() as usize] == x,
            ExprNode::And(cs) => cs.iter().all(|&c| self.dag(arena, c, x)),
            ExprNode::Or(cs) => cs.iter().any(|&c| self.dag(arena, c, x)),
            ExprNode::HasSelf(r) => self.edge(*r, x, x),
            ExprNode::Exists(r, c) => (0..2).any(|y| self.edge(*r, x, y) && self.dag(arena, *c, y)),
            ExprNode::Forall(r, c) => {
                (0..2).all(|y| !self.edge(*r, x, y) || self.dag(arena, *c, y))
            }
            ExprNode::AtLeast(n, r, c) => {
                (0..2)
                    .filter(|&y| self.edge(*r, x, y) && self.dag(arena, *c, y))
                    .count() as u64
                    >= *n
            }
            ExprNode::AtMost(n, r, c) => {
                (0..2)
                    .filter(|&y| self.edge(*r, x, y) && self.dag(arena, *c, y))
                    .count() as u64
                    <= *n
            }
        };
        value == c.polarity.is_pos()
    }
}

#[test]
fn exhaustive_object_semantics_for_both_signs_and_nnf() {
    let s = source();
    let mut builder = ExprBuilder::new(&s, ExprLimits::default()).unwrap();
    let mut concepts = vec![
        a(),
        Concept::Top,
        Concept::Bottom,
        Concept::and([]),
        Concept::or([]),
        Concept::Nominal(IndividualName::from_raw(0)),
        Concept::one_of([IndividualName::from_raw(0), IndividualName::from_raw(1)]),
        Concept::and([a(), b(), a()]),
        Concept::or([a(), Concept::not(b())]),
    ];
    for r in [role(), role().invert(), Role::Top] {
        concepts.push(Concept::HasSelf(r));
        for f in [a(), Concept::not(b()), Concept::or([a(), b()])] {
            concepts.push(Concept::exists(r, f.clone()));
            concepts.push(Concept::forall(r, f.clone()));
            for n in [0, 1, 2, u32::MAX] {
                concepts.push(Concept::at_least(n, r, f.clone()));
                concepts.push(Concept::at_most(n, r, f.clone()));
            }
        }
    }
    let roots: Vec<_> = concepts
        .iter()
        .map(|c| {
            let raw = builder.import(c).unwrap();
            (
                raw,
                builder.normalize(raw, &mut || false).unwrap(),
                builder.normalize(raw.complement(), &mut || false).unwrap(),
            )
        })
        .collect();
    let arena = builder.finish();
    for a in 0..4 {
        for b in 0..4 {
            for edges in 0..16 {
                for names in [[0, 0], [0, 1], [1, 0], [1, 1]] {
                    let model = Model { a, b, edges, names };
                    for (c, &(raw, positive, negative)) in concepts.iter().zip(&roots) {
                        for x in 0..2 {
                            let expected = model.ast(c, x);
                            assert_eq!(model.dag(&arena, raw, x), expected);
                            assert_eq!(model.dag(&arena, raw.complement(), x), !expected);
                            assert_eq!(model.dag(&arena, positive, x), expected);
                            assert_eq!(model.dag(&arena, negative, x), !expected);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn shared_diamonds_normalize_in_linear_space() {
    let s = source();
    let mut x = ExprBuilder::new(&s, ExprLimits::default()).unwrap();
    let mut root = x.import(&a()).unwrap();
    let anchor = x.import(&b()).unwrap();
    for _ in 0..200 {
        let left = x.intern(ExprNode::Exists(role(), root)).unwrap();
        let right = x
            .intern(ExprNode::Or(vec![root, anchor].into_boxed_slice()))
            .unwrap();
        root = x
            .intern(ExprNode::And(vec![left, right].into_boxed_slice()))
            .unwrap();
    }
    let signed = x.normalize(root.complement(), &mut || false).unwrap();
    assert_eq!(
        x.normalize(root.complement(), &mut || false).unwrap(),
        signed
    );
    assert!(x.stats().nodes < 1_300);
    assert!(x.stats().work < 50_000);
    assert!(x.stats().charged_bytes < 1_000_000);
}

#[test]
fn immutable_arena_readers_and_replacement_namespaces_do_not_mix() {
    let s = source();
    let mut builder = ExprBuilder::new(&s, ExprLimits::default()).unwrap();
    let id = builder.import(&Concept::exists(role(), a())).unwrap();
    let arena = std::sync::Arc::new(builder.finish());
    std::thread::scope(|scope| {
        for _ in 0..4 {
            let arena = arena.clone();
            scope.spawn(move || {
                for _ in 0..100 {
                    assert!(matches!(arena.node(id.id), Ok(ExprNode::Exists(..))));
                }
            });
        }
    });
    let replacement_source = s.with_replaced_parts(s.interner().clone(), s.axioms_slice().to_vec());
    let replacement = ExprBuilder::new(&replacement_source, ExprLimits::default())
        .unwrap()
        .finish();
    assert_eq!(replacement.node(id.id), Err(ExprError::ForeignId));
    assert!(matches!(arena.node(id.id), Ok(ExprNode::Exists(..))));
}

#[test]
fn resource_cancellation_and_unported_syntax_fail_explicitly() {
    let s = source();
    for limits in [
        ExprLimits {
            nodes: 0,
            ..ExprLimits::default()
        },
        ExprLimits {
            work: 0,
            ..ExprLimits::default()
        },
        ExprLimits {
            bytes: 0,
            ..ExprLimits::default()
        },
    ] {
        assert_eq!(
            ExprBuilder::new(&s, limits).unwrap().import(&a()),
            Err(ExprError::Resource)
        );
    }
    let mut x = ExprBuilder::new(&s, ExprLimits::default()).unwrap();
    assert_eq!(
        x.import_with_cancel(&a(), None, &mut || true),
        Err(ExprError::Cancelled)
    );
    let id = x.import(&a()).unwrap();
    assert_eq!(x.normalize(id, &mut || true), Err(ExprError::Cancelled));
    assert_eq!(x.normalize(id, &mut || false).unwrap(), id);
    assert_eq!(
        x.import(&Concept::DataSomeValuesFrom(
            crate::DataPropertyName::from_raw(0),
            DataRange::Datatype(Datatype::String)
        )),
        Err(ExprError::Unsupported)
    );
    let mut deep = Concept::Top;
    for _ in 0..5_000 {
        deep = Concept::forall(role(), deep);
    }
    assert_eq!(x.import(&deep), Err(ExprError::Resource));
    while let Concept::Forall(_, inner) = deep {
        deep = *inner;
    }
    let mut x = ExprBuilder::new(
        &s,
        ExprLimits {
            edges: 0,
            ..ExprLimits::default()
        },
    )
    .unwrap();
    assert_eq!(
        x.import(&Concept::exists(role(), a())),
        Err(ExprError::Resource)
    );
    let mut x = ExprBuilder::new(
        &s,
        ExprLimits {
            origins: 0,
            ..ExprLimits::default()
        },
    )
    .unwrap();
    assert_eq!(
        x.import_with_cancel(&a(), Some(AxiomId::from_raw(0)), &mut || false),
        Err(ExprError::Resource)
    );
}
#[test]
fn owned_transfer_preserves_namespace_and_rejects_equal_replacement_source() {
    use std::sync::Arc;
    let source = Arc::new(Ontology::new());
    let mut builder = ExprBuilder::new(&source, ExprLimits::default()).unwrap();
    let top = builder.import(&Concept::Top).unwrap();
    let replacement = Arc::new((*source).clone());
    assert!(matches!(
        builder.finish().into_owned(replacement),
        Err(ExprError::ForeignId)
    ));
    let mut builder = ExprBuilder::new(&source, ExprLimits::default()).unwrap();
    let current = builder.import(&Concept::Top).unwrap();
    let arena = builder.finish().into_owned(Arc::clone(&source)).unwrap();
    assert_eq!(arena.node(current.id), Ok(&ExprNode::Top));
    assert_eq!(arena.node(top.id), Err(ExprError::ForeignId));
    assert!(Arc::ptr_eq(arena.source(), &source));
    let weak = Arc::downgrade(&source);
    drop(source);
    assert!(weak.upgrade().is_some());
    drop(arena);
    assert!(weak.upgrade().is_none());
}
