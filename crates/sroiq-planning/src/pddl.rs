//! PDDL `:init` splicer.
//!
//! String-level utility that takes a PDDL problem source and a slice of
//! [`PlannerFact`]s, and returns the same problem with the planner-fact
//! list appended into the `:init` block.
//!
//! Why string-level rather than AST-level: keeping `sroiq-planning`
//! independent of any specific PDDL parsing library is a hard
//! requirement. The reasoner and the materialiser don't depend on
//! `pddl_rs` (or any other parser) — only the end-to-end integration
//! test does, behind a `[dev-dependencies]` bound. The splicer is the
//! lowest-friction way to keep that property: it locates `(:init …)` and
//! its matching close paren, then inserts the new facts immediately
//! before the close. The rest of the problem source is byte-for-byte
//! preserved.
//!
//! See `docs/design/sroiq-reasoner/PLAN.md` § Phase 16 for the broader
//! planner-integration context.

use crate::PlannerFact;

/// Errors returned by [`splice_init_facts`].
#[derive(Debug, Eq, PartialEq)]
pub enum PddlSpliceError {
    /// No `(:init` section found in the problem source.
    NoInitSection,
    /// `(:init` opens but no matching close paren before EOF.
    UnbalancedInit,
}

impl std::fmt::Display for PddlSpliceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoInitSection => f.write_str("no (:init …) section found in PDDL problem"),
            Self::UnbalancedInit => {
                f.write_str("(:init opens but never closes before EOF in PDDL problem")
            }
        }
    }
}

impl std::error::Error for PddlSpliceError {}

/// Append `facts` into the `:init` section of the given PDDL problem.
///
/// Conservative paren-aware insertion: locates `(:init …)`, finds its
/// matching close paren, and inserts each fact on its own line just
/// before the close. If `:init` is absent, returns
/// `Err(PddlSpliceError::NoInitSection)` — the caller is expected to
/// supply a valid problem; we do not fabricate sections.
///
/// # Whitespace policy
///
/// Facts are formatted as `"  (predicate arg₁ arg₂ …)"` — two spaces of
/// indent, single space between tokens, one fact per line.
///
/// # Idempotence
///
/// Idempotent up to deduplication against the existing init facts: we
/// do **not** dedupe — the caller is expected to feed
/// [`crate::materialise_planning_facts`] output, which is already
/// deduplicated. Assertions in the original `:init` may legitimately be
/// repeated by inference, but PDDL planners treat duplicate ground atoms
/// as identical, so the redundancy is harmless.
///
/// # Lexer
///
/// A tiny lexer drives the paren-balancing scan. It is aware of:
///
/// - PDDL line comments (`;` to end-of-line),
/// - quoted strings (PDDL doesn't really have these, but we treat
///   `"…"` as opaque for safety),
/// - escaped chars inside quoted strings.
///
/// Open and close parens outside of strings/comments adjust depth. The
/// scan starts at the byte just after `(:init`, with depth `1`. The
/// matching close paren is the first `)` that returns depth to `0`.
///
/// # Errors
///
/// - [`PddlSpliceError::NoInitSection`] if `(:init` is not present.
/// - [`PddlSpliceError::UnbalancedInit`] if `(:init` opens but never
///   closes before EOF.
///
/// # Examples
///
/// ```
/// use sroiq_planning::{splice_init_facts, PlannerFact};
///
/// let problem = "(define (problem p) (:domain d) (:init (P x)) (:goal (G x)))";
/// let facts = vec![PlannerFact {
///     predicate: "Q".to_string(),
///     args: vec!["y".to_string()],
/// }];
/// let out = splice_init_facts(problem, &facts).unwrap();
/// assert!(out.contains("(P x)"));
/// assert!(out.contains("(Q y)"));
/// ```
pub fn splice_init_facts(problem: &str, facts: &[PlannerFact]) -> Result<String, PddlSpliceError> {
    let init_open = find_init_section(problem).ok_or(PddlSpliceError::NoInitSection)?;
    let body_start = init_open + INIT_TOKEN.len();

    tracing::debug!(
        byte_offset = init_open,
        fact_count = facts.len(),
        "splice_init_facts: located (:init"
    );

    let close_pos =
        find_matching_close(problem, body_start).ok_or(PddlSpliceError::UnbalancedInit)?;

    // The slice problem[body_start..close_pos] is the entire body of the
    // (:init …) form, before the closing paren. We splice in:
    //
    //     <existing body>\n  (fact1)\n  (fact2)\n…\n
    //
    // which keeps the closing `)` exactly where it was relative to the
    // last newline, but preceded by all our new facts.

    let mut out = String::with_capacity(problem.len() + facts.len() * 32);
    out.push_str(&problem[..close_pos]);

    // If the existing body doesn't already end with a newline, insert
    // one so each fact lands on its own line. (Minimal disturbance:
    // we never inject extra blank lines.)
    if !facts.is_empty() && !ends_with_newline_ignoring_trailing_ws(&out) {
        out.push('\n');
    }

    for fact in facts {
        out.push_str("  (");
        out.push_str(&fact.predicate);
        for arg in &fact.args {
            out.push(' ');
            out.push_str(arg);
        }
        out.push(')');
        out.push('\n');
    }

    out.push_str(&problem[close_pos..]);

    tracing::debug!(
        spliced_count = facts.len(),
        bytes_in = problem.len(),
        bytes_out = out.len(),
        "splice_init_facts: complete"
    );

    Ok(out)
}

/// Token we look for to locate the start of the `:init` form.
///
/// We deliberately match `(:init` *with no intervening whitespace*; that
/// is the canonical PDDL spelling. A spec-pedantic parser would also
/// accept `( :init`, but in practice every emitter (and `pddl_rs`
/// itself) writes `(:init` without a space, and we don't want to
/// false-positive on macros / arbitrary IRI fragments. If the caller
/// hands us non-canonical input, they get
/// [`PddlSpliceError::NoInitSection`] and can normalise upstream.
const INIT_TOKEN: &str = "(:init";

/// Locate the byte offset of `(:init` in `problem`, ignoring occurrences
/// inside comments or strings.
fn find_init_section(problem: &str) -> Option<usize> {
    let bytes = problem.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b';' => {
                // Skip to end of line.
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'"' => {
                // Skip opaque string; honour `\` as escape.
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                if i < bytes.len() {
                    i += 1; // consume closing quote
                }
            }
            b'(' => {
                if problem[i..].starts_with(INIT_TOKEN) {
                    // Make sure this isn't `(:initially` or some other
                    // identifier with `:init` as a prefix. Canonical
                    // PDDL puts whitespace or `)` after `:init`; check.
                    let next = bytes.get(i + INIT_TOKEN.len()).copied();
                    let canonical_terminator = matches!(
                        next,
                        None | Some(b' ' | b'\t' | b'\n' | b'\r' | b'(' | b')' | b';')
                    );
                    if canonical_terminator {
                        return Some(i);
                    }
                }
                i += 1;
            }
            _ => {
                i += 1;
            }
        }
    }
    None
}

/// Starting at `body_start` (the byte just after the opening `(:init`),
/// scan forward and return the byte offset of the matching `)`. Depth
/// starts at 1 (we have already passed the `(` of `(:init`). Honours
/// PDDL line comments (`;`) and string literals.
fn find_matching_close(problem: &str, body_start: usize) -> Option<usize> {
    let bytes = problem.as_bytes();
    let mut i = body_start;
    let mut depth: i32 = 1;
    while i < bytes.len() {
        match bytes[i] {
            b';' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                if i < bytes.len() {
                    i += 1;
                }
            }
            b'(' => {
                depth += 1;
                i += 1;
            }
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
                i += 1;
            }
            _ => {
                i += 1;
            }
        }
    }
    None
}

/// Returns `true` if `s`, after dropping ASCII spaces and tabs from its
/// tail, ends in `'\n'`. Used to decide whether to insert a leading
/// newline before splicing the first new fact, so the output remains
/// well-formed regardless of whether the original `(:init …)` body was
/// written on one line or many.
fn ends_with_newline_ignoring_trailing_ws(s: &str) -> bool {
    for b in s.bytes().rev() {
        match b {
            b' ' | b'\t' => continue,
            b'\n' => return true,
            _ => return false,
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fact(predicate: &str, args: &[&str]) -> PlannerFact {
        PlannerFact {
            predicate: predicate.to_string(),
            args: args.iter().map(|s| (*s).to_string()).collect(),
        }
    }

    // ---------- happy path -----------------------------------------------

    #[test]
    fn splice_into_existing_init() {
        let problem = "\
(define (problem p)
  (:domain d)
  (:init (P x))
  (:goal (G x)))
";
        let facts = vec![fact("Q", &["y"]), fact("R", &["z", "w"])];
        let out = splice_init_facts(problem, &facts).expect("splice");

        // All three facts present, in the order: existing then spliced.
        let p_pos = out.find("(P x)").expect("(P x) preserved");
        let q_pos = out.find("(Q y)").expect("(Q y) spliced");
        let r_pos = out.find("(R z w)").expect("(R z w) spliced");
        assert!(p_pos < q_pos, "existing facts come before spliced ones");
        assert!(q_pos < r_pos, "splice order matches input order");

        // Surrounding (define …) and :goal blocks are byte-identical.
        assert!(out.starts_with("(define (problem p)\n  (:domain d)\n"));
        assert!(out.contains("(:goal (G x))"));
    }

    #[test]
    fn splice_into_empty_init() {
        let problem = "(define (problem p) (:domain d) (:init) (:goal (G)))";
        let facts = vec![fact("A", &["x"]), fact("B", &["y"])];
        let out = splice_init_facts(problem, &facts).expect("splice");

        // Both facts must appear inside the init block — i.e. before
        // the next top-level form `(:goal …)`.
        let init_open = out.find("(:init").expect("init present");
        let goal_open = out.find("(:goal").expect("goal present");
        let a_pos = out.find("(A x)").expect("(A x) spliced");
        let b_pos = out.find("(B y)").expect("(B y) spliced");
        assert!(init_open < a_pos && a_pos < goal_open);
        assert!(init_open < b_pos && b_pos < goal_open);
        assert!(a_pos < b_pos);
    }

    #[test]
    fn splice_with_comments_in_init() {
        let problem = "\
(define (problem p)
  (:domain d)
  (:init (P x) ; this is a comment with a stray ) inside
         (Q y))
  (:goal (G x)))
";
        let facts = vec![fact("R", &["z"])];
        let out = splice_init_facts(problem, &facts).expect("splice");

        // Comment is preserved verbatim.
        assert!(
            out.contains("; this is a comment with a stray ) inside"),
            "comment should be preserved: {out}"
        );
        // Existing facts preserved.
        assert!(out.contains("(P x)"));
        assert!(out.contains("(Q y)"));
        // New fact spliced.
        assert!(out.contains("(R z)"));

        // Order: P, Q, then R.
        let p_pos = out.find("(P x)").unwrap();
        let q_pos = out.find("(Q y)").unwrap();
        let r_pos = out.find("(R z)").unwrap();
        assert!(p_pos < q_pos && q_pos < r_pos);

        // :goal block intact.
        assert!(out.contains("(:goal (G x))"));
    }

    // ---------- error paths ----------------------------------------------

    #[test]
    fn splice_no_init_section_errors() {
        let problem = "(define (problem p) (:domain d) (:goal (G x)))";
        let err = splice_init_facts(problem, &[fact("A", &["x"])]).unwrap_err();
        assert_eq!(err, PddlSpliceError::NoInitSection);
    }

    #[test]
    fn splice_unbalanced_init_errors() {
        // (:init opens but never closes — EOF before depth returns to 0.
        let problem = "(define (problem p) (:domain d) (:init (P x) (Q y)";
        let err = splice_init_facts(problem, &[fact("R", &["z"])]).unwrap_err();
        assert_eq!(err, PddlSpliceError::UnbalancedInit);
    }

    // ---------- idempotence / stability ----------------------------------

    #[test]
    fn splice_is_idempotent_byte_for_byte() {
        let problem = "\
(define (problem p)
  (:domain d)
  (:init (P x))
  (:goal (G x)))
";
        let first = splice_init_facts(problem, &[fact("Q", &["y"])]).expect("first");
        let second = splice_init_facts(&first, &[]).expect("second");
        assert_eq!(
            first, second,
            "splicing an empty fact list must not perturb the document"
        );
    }

    #[test]
    fn splice_preserves_existing_init_facts() {
        let problem = "\
(define (problem p)
  (:domain d)
  (:init (Existing1 a) (Existing2 b c))
  (:goal (G)))
";
        let facts = vec![fact("New1", &["x"]), fact("New2", &["y"])];
        let out = splice_init_facts(problem, &facts).expect("splice");

        let existing1 = out.find("(Existing1 a)").expect("Existing1");
        let existing2 = out.find("(Existing2 b c)").expect("Existing2");
        let new1 = out.find("(New1 x)").expect("New1");
        let new2 = out.find("(New2 y)").expect("New2");

        // Existing facts come strictly before new ones.
        assert!(existing1 < new1, "existing must come first");
        assert!(existing2 < new1, "existing must come first");
        // Splice preserves the order of the new facts.
        assert!(new1 < new2, "splice order matches input");
    }

    // ---------- additional edge cases ------------------------------------

    #[test]
    fn splice_does_not_match_init_lookalikes() {
        // `:initially` should not be confused with `:init`.
        let problem = "(define (problem p) (:domain d) (:initially (X))) ;; fake";
        let err = splice_init_facts(problem, &[fact("R", &["z"])]).unwrap_err();
        assert_eq!(err, PddlSpliceError::NoInitSection);
    }

    #[test]
    fn splice_zero_facts_is_passthrough() {
        let problem = "(define (problem p) (:domain d) (:init (P x)) (:goal (G)))";
        let out = splice_init_facts(problem, &[]).expect("splice");
        // No facts spliced — content should be functionally unchanged.
        // We allow at most a trailing newline insertion (we don't emit
        // one if no facts), so byte-for-byte equality holds.
        assert_eq!(out, problem);
    }

    #[test]
    fn splice_skips_init_inside_comments() {
        // A comment that mentions `(:init` should not be matched.
        let problem = "\
;; This file does not have a real (:init section
(define (problem p) (:domain d)
  (:init (P x))
  (:goal (G x)))
";
        let out = splice_init_facts(problem, &[fact("Q", &["y"])]).expect("splice");
        // Comment preserved.
        assert!(out.contains(";; This file does not have a real (:init section"));
        // Real (:init was found and Q spliced into it (before :goal).
        let q_pos = out.find("(Q y)").expect("(Q y) spliced");
        let goal_pos = out.find("(:goal").expect(":goal");
        assert!(q_pos < goal_pos, "Q must land inside :init, before :goal");
    }
}
