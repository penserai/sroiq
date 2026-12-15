//! Phase 16b chunk 3 — end-to-end post-effect-inference acceptance test.
//!
//! [PLAN.md §16](../../../docs/design/sroiq-reasoner/PLAN.md) sets the
//! acceptance gate: "a planning fixture whose only solution requires
//! reasoning about the *result* of an action (post-effect inferences)
//! finds a plan with Phase 16b enabled and reports `NoSolution` with
//! only Phase 16a." This test embodies that fixture.
//!
//! # Fixture
//!
//! Standard CheesyPizza inference under PDDL. The TBox says
//! `Pizza ⊓ ∃hasTopping.Cheese ⊑ CheesyPizza`. The initial ABox asserts
//! `Pizza(p)` and `Cheese(t)` but NOT `hasTopping(p, t)` — so `p` is
//! not yet a CheesyPizza. The single available action,
//! `add-cheese-topping(p, t)`, has effect `(hasTopping p t)`. The goal
//! is `(CheesyPizza p)`.
//!
//! # Expected behaviour
//!
//! - With **Phase 16a only** (asserted-only evaluation): the
//!   materialised `:init` doesn't yet include `(CheesyPizza p)`, and
//!   applying the action only adds `(hasTopping p t)` — no PDDL atom
//!   `(CheesyPizza p)` ever lands in the state. `Plan = NoSolution`.
//!
//! - With **Phase 16b** (oracle-backed evaluation): after applying the
//!   action, the oracle is queried with delta `{hasTopping(p, t)}` and
//!   the SROIQ tableau infers `(CheesyPizza p)`. The goal is reached.
//!   `Plan = [add-cheese-topping(p, t)]`.
//!
//! Both runs share the same domain, problem, ontology, and BFS planner
//! — the only difference is the precondition evaluator.

use sroiq_planning::{
    NegationMode, OracleSession, PddlSroiqMapping, PlannerDelta, PlannerFact, PlannerLiteral,
};
use sroiq_syntax::{Axiom, Concept, Ontology, Role};
use sroiq_tableau::ReasonerSession;
use std::collections::{BTreeSet, VecDeque};

// ---------------------------------------------------------------- ontology

/// CheesyPizza fixture identical to the chunk-1 SROIQ test.
fn build_ontology() -> Ontology {
    let mut o = Ontology::new();
    let pizza = o.interner_mut().intern_concept("Pizza");
    let cheese = o.interner_mut().intern_concept("Cheese");
    let cheesy = o.interner_mut().intern_concept("CheesyPizza");
    let has_topping = o.interner_mut().intern_role("hasTopping");
    let p = o.interner_mut().intern_individual("p");
    let t = o.interner_mut().intern_individual("t");

    // Pizza ⊓ ∃hasTopping.Cheese ⊑ CheesyPizza  (one direction)
    o.add_axiom(Axiom::SubClassOf(
        Concept::and([
            Concept::named(pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(cheese)),
        ]),
        Concept::named(cheesy),
    ));
    // CheesyPizza ⊑ Pizza ⊓ ∃hasTopping.Cheese  (other direction —
    // makes the equivalence explicit)
    o.add_axiom(Axiom::SubClassOf(
        Concept::named(cheesy),
        Concept::and([
            Concept::named(pizza),
            Concept::exists(Role::Atomic(has_topping), Concept::named(cheese)),
        ]),
    ));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(pizza), p));
    o.add_axiom(Axiom::ClassAssertion(Concept::named(cheese), t));
    o
}

// ---------------------------------------------------------------- domain

/// PDDL-shaped action.
#[derive(Clone, Debug)]
struct Action {
    name: String,
    preconditions: Vec<PlannerLiteral>,
    add_effects: Vec<PlannerFact>,
    delete_effects: Vec<PlannerFact>,
}

/// PDDL state as a sorted set of asserted ground atoms.
type State = BTreeSet<PlannerFact>;

fn pizza_fact() -> PlannerFact {
    PlannerFact {
        predicate: "Pizza".into(),
        args: vec!["p".into()],
    }
}
fn cheese_fact() -> PlannerFact {
    PlannerFact {
        predicate: "Cheese".into(),
        args: vec!["t".into()],
    }
}
fn has_topping_fact() -> PlannerFact {
    PlannerFact {
        predicate: "hasTopping".into(),
        args: vec!["p".into(), "t".into()],
    }
}
fn cheesy_fact() -> PlannerFact {
    PlannerFact {
        predicate: "CheesyPizza".into(),
        args: vec!["p".into()],
    }
}

fn build_initial_state() -> State {
    let mut s = State::new();
    s.insert(pizza_fact());
    s.insert(cheese_fact());
    s
}

fn build_actions() -> Vec<Action> {
    vec![Action {
        name: "add-cheese-topping(p, t)".into(),
        // Preconditions: Pizza(p), Cheese(t), AND `(not (hasTopping p t))`
        // — the last clause makes the action non-applicable once it has
        // already fired. Without it the BFS would loop forever.
        preconditions: vec![
            PlannerLiteral::Positive(pizza_fact()),
            PlannerLiteral::Positive(cheese_fact()),
            PlannerLiteral::Negative(has_topping_fact()),
        ],
        add_effects: vec![has_topping_fact()],
        delete_effects: vec![],
    }]
}

fn build_goal() -> Vec<PlannerLiteral> {
    vec![PlannerLiteral::Positive(cheesy_fact())]
}

// ---------------------------------------------------------------- evaluator

/// What a precondition / goal evaluator does. Two impls mirror the two
/// integration depths the plan compares.
trait PreconditionEvaluator {
    fn satisfies(&self, lit: &PlannerLiteral, state: &State) -> bool;
}

/// Phase-16a-only evaluator: a literal is satisfied iff the
/// corresponding PDDL fact is (or is not, for negatives) present in the
/// asserted state. No reasoner involvement during plan search.
struct AssertedOnly;

impl PreconditionEvaluator for AssertedOnly {
    fn satisfies(&self, lit: &PlannerLiteral, state: &State) -> bool {
        match lit {
            PlannerLiteral::Positive(f) => state.contains(f),
            PlannerLiteral::Negative(f) => !state.contains(f),
        }
    }
}

/// Phase 16b oracle-backed evaluator. Computes the delta from the
/// initial state to the current state, then asks the reasoner.
struct OracleBacked {
    oracle: OracleSession,
    initial: State,
}

impl PreconditionEvaluator for OracleBacked {
    fn satisfies(&self, lit: &PlannerLiteral, state: &State) -> bool {
        let adds: Vec<PlannerFact> = state.difference(&self.initial).cloned().collect();
        let removes: Vec<PlannerFact> = self.initial.difference(state).cloned().collect();
        let delta = PlannerDelta { adds, removes };
        self.oracle
            .evaluate(lit, &delta)
            .expect("oracle evaluation")
    }
}

// ---------------------------------------------------------------- planner

/// Tiny BFS planner. Returns the action sequence for the first plan
/// found, or `None` if none exists within the search bound.
fn plan(
    initial: State,
    actions: &[Action],
    goal: &[PlannerLiteral],
    evaluator: &dyn PreconditionEvaluator,
    max_depth: usize,
) -> Option<Vec<String>> {
    let goal_satisfied = |state: &State| goal.iter().all(|lit| evaluator.satisfies(lit, state));

    if goal_satisfied(&initial) {
        return Some(Vec::new());
    }

    // (state, plan-so-far). BFS guarantees shortest-plan-first.
    let mut frontier: VecDeque<(State, Vec<String>)> = VecDeque::new();
    let mut seen: BTreeSet<State> = BTreeSet::new();
    frontier.push_back((initial.clone(), Vec::new()));
    seen.insert(initial);

    while let Some((state, taken)) = frontier.pop_front() {
        if taken.len() >= max_depth {
            continue;
        }
        for action in actions {
            // Action is applicable iff every precondition holds in
            // `state` under the evaluator.
            if !action
                .preconditions
                .iter()
                .all(|lit| evaluator.satisfies(lit, &state))
            {
                continue;
            }
            let mut next = state.clone();
            for d in &action.delete_effects {
                next.remove(d);
            }
            for a in &action.add_effects {
                next.insert(a.clone());
            }
            if !seen.insert(next.clone()) {
                continue;
            }
            let mut next_taken = taken.clone();
            next_taken.push(action.name.clone());
            if goal_satisfied(&next) {
                return Some(next_taken);
            }
            frontier.push_back((next, next_taken));
        }
    }
    None
}

// ---------------------------------------------------------------- tests

#[test]
fn asserted_only_evaluator_yields_no_solution() {
    let actions = build_actions();
    let goal = build_goal();
    let plan_result = plan(
        build_initial_state(),
        &actions,
        &goal,
        &AssertedOnly,
        /*max_depth=*/ 4,
    );
    assert!(
        plan_result.is_none(),
        "Phase 16a alone must NOT solve the post-effect inference goal; got {plan_result:?}"
    );
}

#[test]
fn oracle_evaluator_finds_one_step_plan() {
    let session = ReasonerSession::from_ontology(build_ontology()).expect("compile");
    let oracle = OracleSession::new(session, PddlSroiqMapping::new()).expect("oracle");
    let evaluator = OracleBacked {
        oracle,
        initial: build_initial_state(),
    };
    let actions = build_actions();
    let goal = build_goal();

    let plan_result = plan(
        build_initial_state(),
        &actions,
        &goal,
        &evaluator,
        /*max_depth=*/ 4,
    );
    let plan_steps =
        plan_result.expect("Phase 16b oracle MUST solve the post-effect inference goal");
    assert_eq!(
        plan_steps,
        vec!["add-cheese-topping(p, t)".to_string()],
        "expected the single-step plan; got {plan_steps:?}"
    );
}

#[test]
fn oracle_plan_is_byte_identical_across_100_runs() {
    let baseline = {
        let session = ReasonerSession::from_ontology(build_ontology()).expect("compile");
        let oracle = OracleSession::new(session, PddlSroiqMapping::new()).expect("oracle");
        let evaluator = OracleBacked {
            oracle,
            initial: build_initial_state(),
        };
        plan(
            build_initial_state(),
            &build_actions(),
            &build_goal(),
            &evaluator,
            4,
        )
        .expect("baseline plan")
    };
    for run in 1..100 {
        let session = ReasonerSession::from_ontology(build_ontology()).expect("compile");
        let oracle = OracleSession::new(session, PddlSroiqMapping::new()).expect("oracle");
        let evaluator = OracleBacked {
            oracle,
            initial: build_initial_state(),
        };
        let again = plan(
            build_initial_state(),
            &build_actions(),
            &build_goal(),
            &evaluator,
            4,
        )
        .expect("plan should keep succeeding");
        assert_eq!(baseline, again, "non-deterministic plan on run {run}");
    }
}

// ---------- closed-world / open-world sanity ---------------------------

/// Closed-world (PDDL default) negation works against the oracle for
/// the same goal. With `(not (CheesyPizza p))` as a goal-modifier, the
/// initial state satisfies it (because `(CheesyPizza p)` is not yet
/// entailed), and the action's apply-once guard works as before.
#[test]
fn closed_world_negation_initial_state_satisfies_not_cheesy() {
    let session = ReasonerSession::from_ontology(build_ontology()).expect("compile");
    let oracle = OracleSession::new(session, PddlSroiqMapping::new()).expect("oracle");
    let evaluator = OracleBacked {
        oracle,
        initial: build_initial_state(),
    };
    let lit = PlannerLiteral::Negative(cheesy_fact());
    assert!(
        evaluator.satisfies(&lit, &build_initial_state()),
        "closed-world `(not CheesyPizza p)` must be true initially"
    );

    // After firing the action, CheesyPizza(p) IS entailed, so
    // (not CheesyPizza p) flips false.
    let mut after = build_initial_state();
    after.insert(has_topping_fact());
    assert!(
        !evaluator.satisfies(&lit, &after),
        "closed-world `(not CheesyPizza p)` must be false after the inference fires"
    );
}

/// Open-world negation requires a *proof* of the negation. With no
/// disjointness axiom, `¬CheesyPizza(p)` is not entailed (true
/// open-world: absence of evidence is not evidence of absence).
#[test]
fn open_world_negation_returns_false_without_disjointness() {
    let session = ReasonerSession::from_ontology(build_ontology()).expect("compile");
    let oracle = OracleSession::new(session, PddlSroiqMapping::new())
        .expect("oracle")
        .with_negation_mode(NegationMode::OpenWorld);
    let evaluator = OracleBacked {
        oracle,
        initial: build_initial_state(),
    };
    let lit = PlannerLiteral::Negative(cheesy_fact());
    assert!(
        !evaluator.satisfies(&lit, &build_initial_state()),
        "open-world `(not CheesyPizza p)` must be false (negation not provable) without a disjointness axiom"
    );
}
