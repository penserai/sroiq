//! End-to-end integration test for the SROIQ planner pipeline.
//!
//! Drives the full materialise → splice → plan loop and proves the
//! invariant that motivates Phase 16 in the master plan: a planning
//! domain whose only solution requires reasoning about *inferred* class
//! membership succeeds when the materialiser has populated `:init`, and
//! fails (no plan returned) when it has not.
//!
//! The fixture is the existentials-toy ontology from `sroiq-conformance`:
//!
//! - Concept axiom: `HasFriend ≡ Person ⊓ ∃hasFriend.Person`.
//! - ABox: `Person(alice)`, `Person(bob)`, `Person(carol)`,
//!   `hasFriend(alice, bob)`.
//! - **Inferred:** `HasFriend(alice)` (alice satisfies the equivalence).
//!
//! The planning domain has a single action `greet ?x` with precondition
//! `(HasFriend ?x)` and effect `(Greeted ?x)`. The goal is
//! `(Greeted alice)`. Without `(HasFriend alice)` in `:init`, no
//! grounded `greet` instance can fire and the planner cannot reach the
//! goal.
//!
//! We wrap the `pddl_rs` calls in [`std::panic::catch_unwind`] because
//! pddl_rs's static analyser is known to panic on certain unsolvable
//! inputs rather than returning a clean `None` from `a_star`. From the
//! test's perspective, both signals — `Ok(None)` and a panic during
//! compile/search — are valid forms of "no plan exists". What matters
//! is the contrast: with materialisation we must get `Ok(Some(plan))`;
//! without materialisation we must NOT.

use pddl_rs::search::{AstarInternals, a_star};
use pddl_rs::{Objects, Sources};
use sroiq_planning::{PddlSroiqMapping, materialise_planning_facts, splice_init_facts};
use std::io::Write;
use std::panic::AssertUnwindSafe;
use std::path::PathBuf;
use tempfile::NamedTempFile;

/// Outcome of attempting to plan a problem.
///
/// `Plan` carries the action names actually returned by pddl_rs (in
/// goal-to-start order, as pddl_rs gives them). `NoPlan` covers both
/// `a_star → None` and the case where compile/search panicked — both
/// are equivalent statements that no plan was found.
#[derive(Debug)]
enum PlanOutcome {
    Plan(Vec<String>),
    NoPlan,
}

/// Domain shape constraints (pddl_rs 0.3.1 quirks):
///
/// 1. `pddl_rs`'s static analyser walks action effects only for
///    groundings whose precondition is satisfied by the closure of
///    init + already-derived effects. So if the only action that
///    produces `(Greeted alice)` requires `(HasFriend alice)`, then
///    pddl_rs can statically prove `(Greeted alice)` is reachable
///    only when `(HasFriend alice)` is in `:init`. That is exactly
///    the contrast the materialiser is supposed to enable.
///
/// 2. `pddl_rs`'s constant-fluent simplifier rewrites preconditions
///    composed entirely of predicates that no action mutates into an
///    EMPTY instruction list — and the runtime evaluation of an empty
///    instruction list is `false` (the default `Bool` value when
///    `pop()` returns `None` on the eval stack). So a single-action
///    domain with precondition `(HasFriend ?x)` (a constant) compiles
///    to an unfireable action, even when init has the fact. We work
///    around this by mixing a variable atom (`(Free ?x)`) into the
///    precondition and adding an opposing action (`ungreet`) so the
///    action graph is non-trivial and the precondition compiles to at
///    least one `ReadState` instruction.
///
/// `(Done)` is a 0-arity variable predicate that ensures the
/// `(:predicates ...)` block exercises the
/// "no-arguments" code path the compiler runs through — useful in
/// keeping the domain shape close to the working blocksworld fixture
/// the planner is known to handle.
const DOMAIN_PDDL: &str = r#"(define (domain social)
  (:requirements :strips)
  (:predicates
    (Person ?x)
    (HasFriend ?x)
    (hasFriend ?x ?y)
    (Free ?x)
    (Greeted ?x)
    (Done)
  )
  (:action greet
    :parameters (?x)
    :precondition (and (HasFriend ?x) (Free ?x) (Done))
    :effect (and (Greeted ?x) (not (Free ?x)) (not (Done)))
  )
  (:action ungreet
    :parameters (?x)
    :precondition (Greeted ?x)
    :effect (and (Free ?x) (Done) (not (Greeted ?x)))
  )
)"#;

/// Problem with NO inferred facts in `:init`. `(HasFriend alice)` is
/// absent, so the only `greet` action has no fireable grounding for
/// alice and the goal is unreachable.
///
/// `(Free alice)` and `(Done)` are present so the runtime state
/// machine has at least one variable predicate to track per individual.
/// They are NOT what the materialiser supplies — they are part of the
/// domain's intrinsic state. The materialiser's job is to provide
/// `(HasFriend alice)`, the inferred fact that gates the goal.
const PROBLEM_PDDL_BARE: &str = r#"(define (problem greet-alice)
  (:domain social)
  (:objects alice bob carol)
  (:init
    (Person alice)
    (Person bob)
    (Person carol)
    (hasFriend alice bob)
    (Free alice)
    (Free bob)
    (Free carol)
    (Done)
  )
  (:goal (Greeted alice))
)"#;

/// Write `content` to a temp file with the given prefix and `.pddl`
/// suffix. Returns the file handle (kept alive so the path stays valid)
/// and its path.
fn write_temp_pddl(content: &str, prefix: &str) -> (NamedTempFile, PathBuf) {
    let mut file = tempfile::Builder::new()
        .prefix(prefix)
        .suffix(".pddl")
        .tempfile()
        .expect("temp file");
    file.write_all(content.trim().as_bytes())
        .expect("write pddl");
    file.flush().expect("flush");
    let path = file.path().to_path_buf();
    (file, path)
}

/// Try to plan the given (domain, problem) PDDL. Returns
/// [`PlanOutcome::Plan`] with the action names if pddl_rs found a plan,
/// or [`PlanOutcome::NoPlan`] in every other case (clean `None`,
/// compile panic, search panic).
fn try_plan(domain_pddl: &str, problem_pddl: &str) -> PlanOutcome {
    let (_dom_file, dom_path) = write_temp_pddl(domain_pddl, "domain");
    let (_prob_file, prob_path) = write_temp_pddl(problem_pddl, "problem");

    let sources = Sources::load(dom_path, prob_path);
    let (domain, problem) = sources.parse();

    // Compile and search are both run inside catch_unwind because
    // pddl_rs's static analyser sometimes panics on unsolvable inputs
    // ("not yet implemented" cases, etc.). For our test the question
    // "did we find a plan?" gets a clean No in either case.
    let plan_action_ids = std::panic::catch_unwind(AssertUnwindSafe(|| {
        let compiled = sources.compile(&domain, &problem);
        let mut searcher = AstarInternals::new(&compiled.action_graph);
        let solution = a_star(&compiled, Some(&domain), Some(&problem), &mut searcher);
        // Build (name, args) pairs for assertions.
        solution.map(|action_ids| {
            action_ids
                .iter()
                .filter_map(|&action_idx| {
                    let idx = action_idx as usize;
                    compiled.actions.get(idx).map(|action| {
                        let name = domain
                            .actions
                            .get(action.domain_action_idx as usize)
                            .map(|a| a.name().to_string())
                            .unwrap_or_default();
                        let args: Vec<String> = action
                            .args
                            .iter()
                            .map(|(row, col)| {
                                problem.objects.get_object_name(*row, *col).1.to_string()
                            })
                            .collect();
                        if args.is_empty() {
                            name
                        } else {
                            format!("{name}({})", args.join(","))
                        }
                    })
                })
                .collect::<Vec<_>>()
        })
    }));

    match plan_action_ids {
        Ok(Some(actions)) if !actions.is_empty() => PlanOutcome::Plan(actions),
        // pddl_rs sometimes reports "found a plan of length 0" on
        // already-satisfied goals — that's not a real plan for our
        // test (the goal isn't satisfied initially), so treat it as
        // NoPlan to keep the contrast meaningful.
        _ => PlanOutcome::NoPlan,
    }
}

#[test]
fn end_to_end_inferred_precondition_unlocks_plan() {
    let ontology = sroiq_conformance::ontologies::existentials_toy::build();
    let mapping = PddlSroiqMapping::new();

    // -- (1) Sanity: the materialiser sees the inferred fact we need.
    let facts = materialise_planning_facts(&ontology, &mapping).expect("materialise");
    assert!(
        facts
            .iter()
            .any(|f| f.predicate == "HasFriend" && f.args == vec!["alice".to_string()]),
        "fixture invariant: HasFriend(alice) must appear in materialised facts; got {facts:#?}"
    );

    // -- (2) Plan WITHOUT inference: must NOT produce a plan.
    let outcome_bare = try_plan(DOMAIN_PDDL, PROBLEM_PDDL_BARE);
    assert!(
        matches!(outcome_bare, PlanOutcome::NoPlan),
        "without inferred (HasFriend alice), planner should not find a plan; got {outcome_bare:?}"
    );

    // -- (3) Plan WITH inference: splice materialised facts into :init,
    //        re-plan, expect success containing a `greet alice` action.
    let problem_with_inference = splice_init_facts(PROBLEM_PDDL_BARE, &facts).expect("splice");

    // Sanity: the splice actually inserted (HasFriend alice).
    assert!(
        problem_with_inference.contains("(HasFriend alice)"),
        "splice must put (HasFriend alice) into :init; got problem:\n{problem_with_inference}"
    );

    let outcome_inferred = try_plan(DOMAIN_PDDL, &problem_with_inference);
    let plan = match outcome_inferred {
        PlanOutcome::Plan(actions) => actions,
        PlanOutcome::NoPlan => panic!(
            "with inferred (HasFriend alice), planner must find a plan; \
             produced :init was:\n{problem_with_inference}"
        ),
    };

    // The plan should mention a `greet` action on alice.
    assert!(
        plan.iter()
            .any(|a| a.starts_with("greet") && a.contains("alice")),
        "plan should include `greet(alice)`; got {plan:?}"
    );
}
