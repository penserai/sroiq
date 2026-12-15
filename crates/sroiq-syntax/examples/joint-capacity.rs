//! Reproducible kernel experiment: identical fixed budgets before/after matching.
//! Run `cargo run --release -p sroiq-syntax --example joint-capacity` from sroiq.
//! Times are kernel calls, excluding process startup and fixture construction.
use sroiq_syntax::datatype::joint::{
    JointIntegerLimits, JointIntegerOutcome, solve_integer_constraints,
};
use sroiq_syntax::datatype::{CheckerRegistry, DataRange, Datatype, Facet, Literal};
use std::time::Instant;
fn range(lo: usize, hi: usize) -> DataRange {
    DataRange::Restriction {
        base: Datatype::Integer,
        facets: vec![
            (Facet::MinInclusive, Literal::int_literal(lo.to_string())),
            (Facet::MaxInclusive, Literal::int_literal(hi.to_string())),
        ],
    }
}
fn run(label: &str, ranges: Vec<DataRange>, expected: &str) {
    let n = ranges.len();
    let unequal: Vec<_> = (0..n)
        .flat_map(|a| ((a + 1)..n).map(move |b| (a, b)))
        .collect();
    let registry = CheckerRegistry::new();
    let mut micros = Vec::new();
    let mut outcome = "";
    for _ in 0..7 {
        let start = Instant::now();
        let answer = solve_integer_constraints(
            &ranges,
            &[],
            &unequal,
            &registry,
            JointIntegerLimits::default(),
        );
        micros.push(start.elapsed().as_micros());
        let status = match answer {
            JointIntegerOutcome::Satisfiable(_) => "satisfiable",
            JointIntegerOutcome::Unsatisfiable => "unsatisfiable",
            JointIntegerOutcome::Unknown(_) => "unknown",
        };
        assert!(
            outcome.is_empty() || outcome == status,
            "nondeterministic outcome"
        );
        outcome = status;
    }
    micros.sort_unstable();
    println!(
        "{{\"workload\":\"{label}\",\"variables\":{n},\"outcome\":\"{outcome}\",\"expected\":\"{expected}\",\"search_steps\":100000,\"median_us\":{},\"samples_us\":{:?}}}",
        micros[3], micros
    );
}
fn main() {
    for n in [8, 16, 32, 48] {
        let mut domains = vec![range(0, n / 2 - 1); n / 2];
        domains.extend(vec![range(n / 2, n - 1); n / 2]);
        run(&format!("split-capacity-{n}"), domains, "satisfiable");
    }
    for n in [8, 12, 24, 48] {
        let mut domains = vec![range(0, n - 2); n];
        domains.extend(vec![range(n, n + 9); 2]);
        run(&format!("hall-deficit-{n}"), domains, "unsatisfiable");
    }
}
