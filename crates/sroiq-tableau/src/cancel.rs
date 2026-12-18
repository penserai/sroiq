//! Cooperative cancellation for long-running reasoning calls
//! (Phase 14 chunk 4).
//!
//! Editor / IDE consumers need a way to abort an in-progress
//! [`crate::services::ReasonerSession::classify`] when the user edits
//! the source again. The reasoner can't safely interrupt rayon worker
//! threads asynchronously, so cancellation is **cooperative**: the
//! full tableau, EL/RL/QL/SHIF fixpoints, SHIF module coupling, and
//! realization paths check a [`CancellationToken`] at well-defined
//! boundaries and return [`crate::reasoner::ReasonerError::Cancelled`]
//! when it is tripped.
//!
//! ## Why a hand-rolled token (not `tokio_util::sync::CancellationToken`)
//!
//! The reasoner is sync-only — no tokio runtime, no async fns on the
//! hot path. Pulling in `tokio` for one cancellation state would inflate
//! `sroiq-tableau`'s dep graph and force callers (planning,
//! conformance) to either reachably depend on tokio or wrap the API
//! in a feature gate. One shared atomic state plus an optional absolute
//! deadline is the minimum runtime-free abstraction.
//!
//! ## Latency bound
//!
//! Observable latency is bounded by the longest unchecked unit already in
//! flight. Tableau object/data minimum-cardinality batches poll once per
//! witness and transactionally roll back a partially applied batch; other
//! boundaries include one finite preflight-search branch, 256 charged joint
//! datatype matching or problem-preparation steps (with additional
//! recursive-branch polls), one key-witness graph scan, one pair task, one EL
//! checkpoint interval, one RL or QL rule sweep, or one SHIF module extraction.
//! Joint datatype witness enumeration publishes neither a partial candidate
//! batch nor branch-exhaustion state after cancellation. Multi-property
//! symbolic-key discovery uses the same bounded preparation cadence and
//! reclaims partial property certificates unless the complete key implication
//! is published. Merged symbolic-product discovery also uses that cadence,
//! borrows network edges, discovers actual products before cloning retained
//! states, and borrows the selected snapshots instead of cloning them again.
//! It bounds its subject index and clash staging, charges state-clone work,
//! keeps functionality/disjointness provenance scans cancellable, and rechecks
//! after exact refutation and immediately before clash publication.
//! Ordinary joint-datatype preflight follows the same terminal contract: it
//! rechecks after every exact solve and immediately before publishing a
//! certified conflict, forced value, finite choice, or retained symbolic
//! witness branch. Cancelled branch preparation reclaims provisional proofs,
//! interned literals, and the datatype-choice flag before returning.
//! Retained witness continuation also polls rejection import and certificate
//! construction, rechecks every symbolic solve, and places a final boundary
//! before publishing either the next candidate batch or exact exhaustion.
//! Conflict-directed backjumping charges clash, accumulated-failure, premise,
//! and pending-agenda scans at the same 256-item cadence. Parent propagation,
//! retry state, and branch-exhaustion proof state are staged before their final
//! token boundaries; an already-started trail rollback remains one atomic unit.
//! Universal and bottom object-role completion also charges definition, node,
//! axiom, role, edge-product, and propagated-target scans at that cadence.
//! Missing universal edges are safe streaming consequences; builtin-role
//! clashes retain a final token boundary before proof publication.
//! Reactive concept/role disjointness and negative-role-assertion scans charge
//! schema candidates at the same cadence, retain only matching clash actions,
//! and publish no partial clash batch after cancellation.
//! Reactive and ordinary data-maximum checks charge definitions, values, and
//! value-space equality comparisons, retain only bounded clash certificates,
//! and publish each complete clash batch as one request transaction. A
//! post-publication cancellation rolls back its trail and proof suffix; the
//! conservative checker-error observation remains monotone by design.
//! Reactive rejection also stops the remaining data-property dispatch.
//! Reactive and ordinary data-universal checks likewise charge definition or
//! value scans and stage every violation/checker clash. Ordinary history is
//! published in the same request transaction as the complete clash batch;
//! cancellation after publication rolls back clashes, proof nodes, and that
//! history marker so retry cannot suppress the restriction as already
//! evaluated. Reactive batches use the same all-or-nothing publication.
//! Bottom-data-property reachability uses a bounded predecessor graph rather
//! than cloning provenance paths per edge; node, edge, and certificate scans
//! share the same cancellation cadence and publish only after a final boundary.
//! Reactive data-property absorption charges schema, value, provenance, and
//! disjointness scans, preflights its compact action snapshot, and takes one
//! final cancellation boundary instead of polling between its direct action
//! publications; a nested propagation halt still stops the remaining actions.
//! Late ground values entering retained symbolic datatype branches charge
//! branch, edge, property-closure, provenance, and relation scans. The update
//! keeps bounded rollback snapshots and reclaims every branch mutation and
//! provisional proof if cancellation or retained-work rejection wins.
//! Late universal guards and qualified maxima use the same transactional
//! contract across every affected symbolic branch, including bounded target
//! discovery, rollback-snapshot admission, and final cancellation recovery.
//! Qualified number-restriction completion charges definition, trigger-node,
//! semantic-successor, NI-name, premise, and pairwise-distinctness scans at
//! the same cadence. Sorting one collected successor set remains atomic, with
//! token checks immediately before and after it. NI names and their nominal
//! assertions are safe persistent preparation; choose branches, forced
//! equalities, cardinality clashes, and built-in-role clashes retain a final
//! token boundary before publication. Cardinality and built-in-role clashes
//! additionally reserve their proof slot and roll back their trail and proof
//! suffix if cancellation wins immediately after publication.
//! Learned-nogood replay charges entry/literal validation, reserves its clash
//! proof slot, and uses the same pre/post-publication rollback boundary; a
//! cancelled replay is not counted as committed and starts no later phase.
//! Symbolic data-witness candidate rejection likewise admits its proof, proof
//! support, and two retained ledger records before mutation. Cancellation
//! after publication removes both ledger suffixes and reclaims the proof,
//! while a resource halt remains distinct from CDBJ cancellation telemetry.
//! CDBJ exhaustion preflights its proof slot, nested support, walk snapshots,
//! and parent propagation state before appending a proof. Its immediate
//! post-publication boundary reclaims that proof before any branch pop or
//! backjump, leaving cancellation retryable from the exact prior stack.
//! Existential/minimum obligation repair charges live-node, concept-label,
//! semantic-successor, premise, and existing-witness distinctness scans at
//! the same cadence. Existential rules recheck immediately after their
//! blocking query and before creating a witness. Minimum-cardinality batches
//! additionally check around successor sorting and retain transactional
//! rollback if cancellation lands after batch publication begins.
//! Concrete-data completion charges definition, trigger, property-closure,
//! active-constraint, existing-value, finite-domain comparison, and dependency
//! scans at that cadence. Finite candidates stay as ordinary literals until a
//! final branch/value boundary, so cancellation interns no speculative values.
//! Completion clashes reserve their proof slot and bracket publication with
//! token checks; immediate post-publication cancellation rolls back the clash
//! trail entry and proof suffix for a clean retry.
//! Reactive data-property absorption treats its range, functionality,
//! disjointness, domain, and super-property actions as one transaction. Its
//! bounded agenda/branch rollback snapshot joins trail, proof, NI-pool, and
//! auxiliary-state checkpoints so nested cancellation publishes no prefix.
//! Legacy data existential and minimum rules also poll existing-value and
//! value-equality deduplication scans; minimum batches retain transactional
//! rollback across literals, proofs, flags, and index entries.
//! Deterministic agenda selection polls full-queue priority scans before
//! removing work. Disjunctive branch preparation charges stale-premise and
//! named-identity checks, head cloning/grounding/deduplication, dependency
//! aggregation, and pending-agenda snapshotting. Head ordering remains one
//! atomic sort with checks on both sides, followed by a final boundary before
//! the branch point is published. If cancellation wins after a clause firing
//! was popped, that firing is restored to the live agenda so retrying the same
//! reasoner cannot lose a disjunction obligation.
//! No new phase is intentionally started after a boundary observes the token.
//! The tableau also rechecks
//! immediately before publishing any terminal verdict, including exact
//! finite-constraint shortcuts that never enter its saturation loop. Exact
//! latency remains input-dependent because cancellation does not preempt every
//! individual rule body or graph-closure scan.
//!
//! ## What this is NOT
//!
//! - **No drop-based RAII auto-cancel**: dropping a
//!   [`CancellationToken`] does NOT trip it. Cloning is cheap (pure
//!   `Arc::clone`); auto-cancel-on-drop would surprise callers who
//!   intend to hand a clone to a worker thread, drop the original,
//!   and have the worker continue.
//! - **No SIGINT handling**: the CLI binary that wires
//!   `Ctrl-C → token.cancel()` is the user's concern; the library
//!   stays runtime-free.
//! - **No timer thread**: deadline tokens compare [`Instant::now`] only when an
//!   engine reaches an existing cooperative checkpoint.
//! - **No hard preemption**: the engines poll inside their fixpoints,
//!   but an atomic rule application or module extraction already in
//!   progress finishes before the next poll. The library never kills
//!   a worker thread or exposes partially-published session state.

use std::sync::Arc;
use std::sync::atomic::{AtomicU8, Ordering};
use std::time::Instant;

const ACTIVE: u8 = 0;
const EXPLICIT_CANCEL: u8 = 1;
const DEADLINE_EXCEEDED: u8 = 2;

/// Stable reason a [`CancellationToken`] became terminal.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum CancellationReason {
    /// A caller invoked [`CancellationToken::cancel`].
    Explicit,
    /// The token's absolute deadline elapsed before completion.
    DeadlineExceeded,
}

impl CancellationReason {
    /// Stable service-facing spelling for metrics and status mapping.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Explicit => "cancelled",
            Self::DeadlineExceeded => "deadline_exceeded",
        }
    }
}

/// Cooperative cancellation flag shared between the reasoner caller
/// and any cooperative-checking method (e.g.
/// [`crate::services::ReasonerSession::classify_with_threads_and_cancel`]).
///
/// Backed by `Arc<AtomicU8>`; cloning is cheap and shares the terminal
/// state. An optional absolute [`Instant`] is copied into every clone. Once
/// explicitly cancelled or observed past its deadline, the token stays
/// cancelled — there is no `reset` because the state is monotonic by design.
///
/// # Examples
///
/// ```
/// use sroiq_tableau::cancel::CancellationToken;
///
/// let token = CancellationToken::new();
/// assert!(!token.is_cancelled());
///
/// // Pass a clone to a worker thread.
/// let worker_token = token.clone();
/// // ... worker checks `worker_token.is_cancelled()` periodically.
///
/// // Trip the token from anywhere.
/// token.cancel();
/// assert!(token.is_cancelled());
/// assert!(worker_token.is_cancelled());
/// ```
#[derive(Debug, Default)]
pub struct CancellationToken {
    state: Arc<AtomicU8>,
    deadline: Option<Instant>,
    parent: Option<Arc<CancellationToken>>,
    // Deterministic fault injection for cancellation atomicity tests. Absent
    // from production builds; ordinary tokens never consume a check budget.
    #[cfg(test)]
    checks_before_cancel: Option<Arc<std::sync::atomic::AtomicUsize>>,
}

impl CancellationToken {
    /// Construct a fresh, un-cancelled token.
    ///
    /// # Examples
    ///
    /// ```
    /// use sroiq_tableau::cancel::CancellationToken;
    ///
    /// let token = CancellationToken::new();
    /// assert!(!token.is_cancelled());
    /// ```
    #[must_use]
    pub fn new() -> Self {
        Self {
            state: Arc::new(AtomicU8::new(ACTIVE)),
            deadline: None,
            parent: None,
            #[cfg(test)]
            checks_before_cancel: None,
        }
    }

    /// Construct a linked child token that cancels automatically if `self` is
    /// cancelled (or reaches its deadline), while cancelling the child never
    /// trips `self`.
    #[must_use]
    pub fn child(&self) -> Self {
        Self {
            state: Arc::new(AtomicU8::new(ACTIVE)),
            deadline: self.deadline,
            parent: Some(Arc::new(self.clone())),
            #[cfg(test)]
            checks_before_cancel: None,
        }
    }

    /// Construct an un-cancelled token with an absolute cooperative deadline.
    ///
    /// No timer thread is created. The first engine checkpoint that observes
    /// `Instant::now() >= deadline` atomically marks the token terminal with
    /// [`CancellationReason::DeadlineExceeded`]. Every clone then observes the
    /// same reason. A deadline at or before `Instant::now()` therefore provides
    /// a deterministic pre-flight timeout.
    #[must_use]
    pub fn with_deadline(deadline: Instant) -> Self {
        Self {
            deadline: Some(deadline),
            ..Self::new()
        }
    }

    /// Return the configured absolute deadline, if any.
    #[must_use]
    pub const fn deadline(&self) -> Option<Instant> {
        self.deadline
    }

    /// Return the terminal reason, observing an elapsed deadline first.
    #[must_use]
    pub fn cancellation_reason(&self) -> Option<CancellationReason> {
        if !self.is_cancelled() {
            return None;
        }
        match self.state.load(Ordering::Acquire) {
            EXPLICIT_CANCEL => Some(CancellationReason::Explicit),
            DEADLINE_EXCEEDED => Some(CancellationReason::DeadlineExceeded),
            _ => None,
        }
    }

    #[cfg(test)]
    pub(crate) fn after_checks(checks: usize) -> Self {
        Self {
            state: Arc::new(AtomicU8::new(ACTIVE)),
            deadline: None,
            parent: None,
            checks_before_cancel: Some(Arc::new(std::sync::atomic::AtomicUsize::new(checks))),
        }
    }

    /// Trip the token. Every clone (and the original) reads `true`
    /// from [`Self::is_cancelled`] after this call returns.
    ///
    /// Idempotent — calling `cancel()` twice has the same effect as
    /// calling it once. Cancellation is **monotonic**: there is no
    /// API to un-cancel a tripped token. Callers wanting a fresh
    /// budget for a new classify call should mint a new token via
    /// [`Self::new`].
    ///
    /// # Memory ordering
    ///
    /// Uses [`Ordering::Release`] for the store so that any state
    /// the cancelling thread observed before the call (e.g. a UI
    /// edit timestamp) is visible to a worker thread that reads
    /// `true` from [`Self::is_cancelled`] under [`Ordering::Acquire`].
    /// In the current code we don't rely on that synchronisation —
    /// the terminal code is the only shared state — but the convention
    /// keeps future extensions safe.
    pub fn cancel(&self) {
        let _ = self.state.compare_exchange(
            ACTIVE,
            EXPLICIT_CANCEL,
            Ordering::Release,
            Ordering::Relaxed,
        );
    }

    /// Return `true` iff [`Self::cancel`] has been called on this token or any
    /// clone, or the configured deadline has elapsed. Without a deadline the
    /// hot path remains one atomic load.
    ///
    /// # Memory ordering
    ///
    /// Uses [`Ordering::Acquire`] to pair with the [`Ordering::Release`]
    /// store in [`Self::cancel`].
    #[must_use]
    #[allow(
        deprecated,
        reason = "AtomicUsize::try_update is newer than the workspace Rust 1.88 MSRV"
    )]
    pub fn is_cancelled(&self) -> bool {
        #[cfg(test)]
        if let Some(checks) = &self.checks_before_cancel {
            let previous =
                checks.fetch_update(Ordering::AcqRel, Ordering::Acquire, |n| n.checked_sub(1));
            if previous.is_err() {
                self.cancel();
            }
        }
        if self.state.load(Ordering::Acquire) != ACTIVE {
            return true;
        }
        if self
            .parent
            .as_ref()
            .is_some_and(|parent| parent.is_cancelled())
        {
            return true;
        }
        if self
            .deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
        {
            let _ = self.state.compare_exchange(
                ACTIVE,
                DEADLINE_EXCEEDED,
                Ordering::AcqRel,
                Ordering::Acquire,
            );
            return true;
        }
        false
    }
}

impl Clone for CancellationToken {
    /// Cheap — clones share the same underlying atomic state via `Arc::clone`.
    /// Tripping the original trips every clone; all retain the same deadline.
    fn clone(&self) -> Self {
        Self {
            state: self.state.clone(),
            deadline: self.deadline,
            parent: self.parent.clone(),
            #[cfg(test)]
            checks_before_cancel: self.checks_before_cancel.clone(),
        }
    }
}

/// Cooperative-cancellation marker. Returned (boxed inside
/// [`crate::reasoner::ReasonerError::Cancelled`]) by reasoner methods
/// that observe a tripped [`CancellationToken`] at one of their
/// cooperative-check boundaries.
///
/// The unit type is intentional — no payload, because the only
/// information the caller needs is "yes, the cancel landed".
/// Specific identifying metadata (which token, which classify call)
/// belongs in the caller's logging context.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Default)]
pub struct Cancelled;

#[cfg(test)]
mod tests {
    use super::*;

    /// A freshly-minted token reports `is_cancelled() == false`.
    #[test]
    fn cancellation_token_initially_uncancelled() {
        let token = CancellationToken::new();
        assert!(!token.is_cancelled(), "fresh token must not be cancelled");
        assert_eq!(token.deadline(), None);
        assert_eq!(token.cancellation_reason(), None);
    }

    /// `cancel()` flips the flag.
    #[test]
    fn cancel_trips_the_token() {
        let token = CancellationToken::new();
        token.cancel();
        assert!(
            token.is_cancelled(),
            "token must read cancelled after cancel()"
        );
        assert_eq!(
            token.cancellation_reason(),
            Some(CancellationReason::Explicit)
        );
    }

    /// Cancellation crosses clone boundaries because the underlying
    /// Atomic terminal state is shared via `Arc`.
    #[test]
    fn cancel_propagates_through_clones() {
        let original = CancellationToken::new();
        let clone = original.clone();
        assert!(!original.is_cancelled());
        assert!(!clone.is_cancelled());

        // Cancel via the clone; observe via the original.
        clone.cancel();
        assert!(
            original.is_cancelled(),
            "original must observe cancellation tripped on clone"
        );
        assert!(
            clone.is_cancelled(),
            "clone must observe its own cancellation"
        );
    }

    /// Cancel via the original is observable on a clone made AFTER
    /// the cancel landed (the new clone shares the same Arc and
    /// reads the already-true flag).
    #[test]
    fn cancel_observed_by_clone_made_after_cancel() {
        let original = CancellationToken::new();
        original.cancel();

        let post_clone = original.clone();
        assert!(
            post_clone.is_cancelled(),
            "clone made after cancel must observe the tripped flag"
        );
    }

    /// `cancel()` is idempotent — calling it twice doesn't panic
    /// or change the observable state.
    #[test]
    fn cancel_is_idempotent() {
        let token = CancellationToken::new();
        token.cancel();
        token.cancel();
        token.cancel();
        assert!(token.is_cancelled());
    }

    /// `Default` constructs an un-cancelled token (matches `new`).
    #[test]
    fn default_constructor_matches_new() {
        let default_token = CancellationToken::default();
        assert!(!default_token.is_cancelled());
        assert_eq!(default_token.deadline(), None);
    }

    #[test]
    fn elapsed_deadline_cancels_with_stable_reason() {
        let deadline = Instant::now();
        let token = CancellationToken::with_deadline(deadline);
        let clone = token.clone();

        assert_eq!(token.deadline(), Some(deadline));
        assert!(clone.is_cancelled());
        assert!(token.is_cancelled());
        assert_eq!(
            token.cancellation_reason(),
            Some(CancellationReason::DeadlineExceeded)
        );
        assert_eq!(
            clone.cancellation_reason(),
            Some(CancellationReason::DeadlineExceeded)
        );
        token.cancel();
        assert_eq!(
            token.cancellation_reason(),
            Some(CancellationReason::DeadlineExceeded),
            "a later explicit cancel must not overwrite the deadline cause"
        );
        assert_eq!(
            CancellationReason::DeadlineExceeded.as_str(),
            "deadline_exceeded"
        );
    }

    #[test]
    fn future_deadline_stays_active() {
        let deadline = Instant::now()
            .checked_add(std::time::Duration::from_secs(3_600))
            .expect("one-hour test deadline must be representable");
        let token = CancellationToken::with_deadline(deadline);
        assert!(!token.is_cancelled());
        assert_eq!(token.cancellation_reason(), None);
        assert_eq!(token.deadline(), Some(deadline));
    }

    #[test]
    fn explicit_cancel_wins_before_elapsed_deadline_is_observed() {
        let token = CancellationToken::with_deadline(Instant::now());
        token.cancel();
        assert_eq!(
            token.cancellation_reason(),
            Some(CancellationReason::Explicit),
            "deadline observation must not overwrite an explicit cancel"
        );
        assert_eq!(CancellationReason::Explicit.as_str(), "cancelled");
    }

    /// `Cancelled` is `Copy + Eq` and behaves like a unit marker.
    #[test]
    fn cancelled_marker_value_semantics() {
        let a = Cancelled;
        let b = a;
        assert_eq!(a, b);
        // `Cancelled` derives `Default`; the explicit construction
        // here is just a presence check, not a clippy-flag-worthy
        // pattern. Use `<Cancelled as Default>::default()` so clippy
        // doesn't flag the call as "default to create a unit struct".
        let from_default = <Cancelled as Default>::default();
        assert_eq!(Cancelled, from_default);
    }
}
