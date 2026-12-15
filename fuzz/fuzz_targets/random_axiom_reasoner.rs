#![no_main]

//! Fuzz target for the reasoner's no-panic contract on randomly
//! generated Axiom inputs (Phase 8 mandate, PLAN §8: "cargo-fuzz on
//! parser and **random-axiom generator**").
//!
//! Property: `AlchReasoner::new(o).check_consistency()` must never
//! panic, abort, stack-overflow, or exhibit undefined behaviour for
//! any well-formed sequence of `Axiom` values. The verdict is
//! allowed to be `Consistent`, `Inconsistent`, or `Unknown` — only
//! a panic counts as a fuzz hit.
//!
//! Companion to the parser fuzzer in `ofn_parser.rs`. The parser
//! target stresses the byte-level lexer/parser path; this target
//! stresses the post-parse pipeline (normalisation, RBox compile,
//! clausifier, matcher, saturation) on adversarial axiom shapes
//! the parser would never produce.
//!
//! Run with the cargo-fuzz toolchain (nightly required):
//!
//! ```bash
//! cargo install cargo-fuzz
//! cd sroiq/fuzz
//! cargo +nightly fuzz run random_axiom_reasoner -- -max_total_time=60
//! ```

use libfuzzer_sys::fuzz_target;
use sroiq_syntax::{
    Axiom, Concept, ConceptName, IndividualName, Ontology, Role, RoleName,
};
use sroiq_tableau::AlchReasoner;

/// Decode a fuzz byte stream into a small ontology. Reads
/// (op_code, args...) tuples from the byte stream, capping the
/// total axiom count at 32 to keep individual fuzz iterations fast.
fn decode(bytes: &[u8]) -> Ontology {
    let mut o = Ontology::new();
    // Pre-intern a small fixed pool so axioms reference shared
    // names. Fuzzing with infinite distinct names rarely produces
    // interesting clashes.
    let cs: Vec<ConceptName> = (0..4)
        .map(|i| o.interner_mut().intern_concept(&format!("C{i}")))
        .collect();
    let rs: Vec<RoleName> = (0..2)
        .map(|i| o.interner_mut().intern_role(&format!("R{i}")))
        .collect();
    let inds: Vec<IndividualName> = (0..3)
        .map(|i| o.interner_mut().intern_individual(&format!("a{i}")))
        .collect();

    let mut i = 0;
    let mut axiom_count = 0;
    while i < bytes.len() && axiom_count < 32 {
        let op = bytes[i];
        i += 1;
        let next = |i: &mut usize, default: u8| -> u8 {
            if *i < bytes.len() {
                let v = bytes[*i];
                *i += 1;
                v
            } else {
                default
            }
        };
        let pick_c = |idx: u8| Concept::Named(cs[(idx as usize) % cs.len()]);
        let pick_r = |idx: u8| Role::Atomic(rs[(idx as usize) % rs.len()]);
        let pick_i = |idx: u8| inds[(idx as usize) % inds.len()];
        let axiom = match op % 16 {
            0 => Axiom::SubClassOf(pick_c(next(&mut i, 0)), pick_c(next(&mut i, 1))),
            1 => Axiom::DisjointClasses(vec![
                pick_c(next(&mut i, 0)),
                pick_c(next(&mut i, 1)),
                pick_c(next(&mut i, 2)),
            ]),
            2 => Axiom::EquivalentClasses(vec![
                pick_c(next(&mut i, 0)),
                pick_c(next(&mut i, 1)),
            ]),
            3 => Axiom::ClassAssertion(pick_c(next(&mut i, 0)), pick_i(next(&mut i, 1))),
            4 => Axiom::ObjectPropertyAssertion(
                pick_r(next(&mut i, 0)),
                pick_i(next(&mut i, 1)),
                pick_i(next(&mut i, 2)),
            ),
            5 => Axiom::NegativeObjectPropertyAssertion(
                pick_r(next(&mut i, 0)),
                pick_i(next(&mut i, 1)),
                pick_i(next(&mut i, 2)),
            ),
            6 => Axiom::SubObjectPropertyOf(
                sroiq_syntax::SubRoleExpression::Role(pick_r(next(&mut i, 0))),
                pick_r(next(&mut i, 1)),
            ),
            7 => Axiom::DisjointObjectProperties(vec![
                pick_r(next(&mut i, 0)),
                pick_r(next(&mut i, 1)),
            ]),
            8 => Axiom::InverseObjectProperties(
                pick_r(next(&mut i, 0)),
                pick_r(next(&mut i, 1)),
            ),
            9 => Axiom::FunctionalObjectProperty(pick_r(next(&mut i, 0))),
            10 => Axiom::InverseFunctionalObjectProperty(pick_r(next(&mut i, 0))),
            11 => Axiom::ReflexiveObjectProperty(pick_r(next(&mut i, 0))),
            12 => Axiom::IrreflexiveObjectProperty(pick_r(next(&mut i, 0))),
            13 => Axiom::SymmetricObjectProperty(pick_r(next(&mut i, 0))),
            14 => Axiom::AsymmetricObjectProperty(pick_r(next(&mut i, 0))),
            _ => Axiom::TransitiveObjectProperty(pick_r(next(&mut i, 0))),
        };
        o.add_axiom(axiom);
        axiom_count += 1;
    }
    o
}

fuzz_target!(|data: &[u8]| {
    let ontology = decode(data);
    let Ok(mut reasoner) = AlchReasoner::new(ontology) else {
        // Construction errors (e.g. non-regular role hierarchy) are
        // expected on adversarial inputs; not a panic, not a hit.
        return;
    };
    // The verdict can be anything; only panics count as fuzz hits.
    let _ = reasoner.check_consistency();
});
