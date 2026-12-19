//! Hypertableau core for the SROIQ reasoner.
//!
//! Phase 3 (PLAN §3) — the deterministic skeleton: ABox state, hyper-
//! resolution, ∃ / ∀ / ≥ / ≤₀ rules, clash detection. Endpoint is an ALCH
//! reasoner exercising the end-to-end pipeline (loader → normalize → rbox
//! → tableau).
//!
//! ## Crate layout (planned, materialised over Phase 3 chunks)
//!
//! | Module        | Purpose                                                 |
//! |---------------|---------------------------------------------------------|
//! | [`abox`]      | `WorkingAbox`: node store, forwarding, edge index.      |
//! | `ground`      | `GroundAtom` and `GroundIndex` (PLAN §4.4).             |
//! | `proof`       | `ProofGraph`, `ProofNode`, `Justification` (PLAN §5).   |
//! | `matcher`     | DL-clause matching engine (PLAN §4.5).                  |
//! | `symbolic_data` | Reversible symbolic data-edge ownership index.       |
//! | `rules`       | ∃ / ∀ / ≥ / ≤₀ expansion rules.                         |
//! | `clash`       | Clash detection.                                        |
//! | `engine`      | Top-level loop: pop work, fire rule, assert facts.      |
//!
//! Chunk 1 lands [`abox`]; later chunks extend the structure incrementally.
//!
//! ## Determinism contract
//!
//! Inherited from PLAN §1.3:
//! - All node and edge collections use `FxMap` / `IndexSet` (insertion-
//!   ordered) so iteration over the ABox is reproducible.
//! - Slotmap keys are allocated sequentially from 0; iteration order is
//!   insertion order.

pub mod abox;
pub mod admission;
mod agenda;
pub mod blocking;
mod builtins;
pub mod cancel;
pub mod certificates;
pub mod closure_discovery;
pub mod concurrency_audit;
pub mod datalog;
pub mod el;
pub mod engine;
pub mod explanation;
pub mod expression_discovery;
pub mod expression_invalidation;
pub mod expression_naming;
mod extension;
pub mod finite_model;
pub mod ground;
pub mod hybrid;
pub mod implication;
mod input_validation;
pub mod justification;
pub mod kernel_cert;
pub mod locality;
pub mod matcher;
pub mod nogood;
pub mod population;
pub mod precondition;
pub mod profile;
pub mod proof;
pub mod pseudo_model;
pub mod ql;
pub mod reasoner;
pub mod rl;
pub mod rl_store;
pub mod rules;
pub mod services;
pub mod shacl;
pub mod shif;
mod snapshot_codec;
pub mod symbolic_data;
pub mod told;
pub mod trail;

pub use abox::{EdgeIndex, Node, NodeKind, WorkingAbox};
pub use admission::{
    AdmissionReject, AllocationDomain, CpuPermit, MemoryReservation, ProcessAdmission,
    ProcessAdmissionPolicy, ProcessAdmissionStats,
};
pub use blocking::{StableTypeCache, TypeSignature, blocked_by, blocked_by_cached, is_blocked};
pub use cancel::{CancellationReason, CancellationToken, Cancelled};
pub use closure_discovery::{
    DiscoveryOptions, DiscoveryReport, NamedConsequence, SupportVerification, VerifiedClosure,
    discover_closures,
};
pub use datalog::{
    AggregateAtom, BodyLiteral, BuiltinOp, DataPropertyStore, DatalogAggregate, DatalogDeltaInput,
    DatalogDeltaOutcome, DatalogHead, DatalogRule, DatalogTerm, DatalogValue, OrderedF64,
    PredicateId, SourceAtom, StratificationPlan, StratifiedError, StratifiedProgram, StratumPlan,
    Tuple,
};
pub use el::{
    ClassHierarchyDelta, ElError, ElProgram, ElSaturation, el_classify_count,
    el_incremental_update_count, el_realize_count, reset_el_classify_count,
    reset_el_incremental_update_count, reset_el_realize_count,
};
pub use engine::{AssertOutcome, DistinctGroup, Tableau};
pub use explanation::Proof;
pub use expression_discovery::{
    ExpressionBudget, ExpressionCandidate, ExpressionCheck, ExpressionConsequence,
    ExpressionDiscoveryOptions, ExpressionDiscoveryReport, ExpressionOrigin,
    VerifiedExpressionClosure, canonical_expression, discover_expressions,
    discover_expressions_with_cancel, expression_cost, expression_key, modal_depth,
};
pub use expression_invalidation::{
    ClosureSupportIndex, ExpressionRetentionReport, ExpressionSupportIndex, NamedRetentionReport,
};
pub use expression_naming::{
    ConservativeDefinition, NamingOptions, NamingReport, name_expressions,
    name_expressions_with_cancel, name_expressions_with_reserved_iris,
};
pub use ground::{GroundAtom, GroundIndex};
pub use hybrid::{HybridDeltaOutcome, HybridReasoner, HybridStats};
pub use justification::{
    EntailmentQuery, canonical_justification_set, find_all_minimal_justifications,
    find_all_minimal_justifications_with_cancel, find_one_minimal_justification,
    find_one_minimal_justification_with_cancel, render_canonical_justification,
    render_justification,
};
pub use locality::{Module, Signature, extract_module, ontology_for_module};
pub use matcher::{
    ClausePlan, Firing, InterestIndex, MAX_VARS_PER_CLAUSE, Matcher, Substitution, Trigger,
    build_plan,
};
pub use nogood::{LearnedNogood, NogoodStats, NogoodStore};
pub use precondition::{AboxDelta, PreconditionAtom, evaluate_precondition};
pub use profile::{Profiles, detect_profiles, is_in_el, is_in_ql, is_in_rl};
pub use proof::{ClashKind, Justification, ProofConclusion, ProofGraph, ProofNode};
pub use pseudo_model::{MergeVerdict, PseudoModel};
pub use ql::{
    QlProgram, ql_classify_count, ql_realize_count, reset_ql_classify_count, reset_ql_realize_count,
};
pub use reasoner::{
    AgendaPolicy, AlchReasoner, CompiledOntology, Consistency, ConsistencyReport,
    DefinitionPreparation, ForallMode, IncompletenessReason, ReasonerError, ReasonerErrorCode,
    ReasoningLimits, ResourceLimitKind, SearchProfile, absorb_clause, compile_count,
    disjunct_duplicate_stats, reset_compile_count, reset_disjunct_duplicate_stats,
};
pub use rl::{
    RlDeltaOutcome, RlProgram, SnapshotError, is_rl_delta_axiom, reset_rl_classify_count,
    reset_rl_fbf_delta_count, reset_rl_realize_count, rl_classify_count, rl_fbf_delta_count,
    rl_realize_count,
};
pub use shacl::{
    IncrementalShaclValidator, NodeShape, PropertyShape, ShaclConstraint, ShaclError,
    ShaclNodeKind, ShaclPath, ShaclPredicate, ShaclSeverity, ShaclTarget, ShapesGraph,
    ValidationDelta, ValidationReport, ValidationResult, parse_shacl_turtle,
};
pub use rules::{fire_at_least, fire_at_most_zero, fire_existential, fire_universal};
pub use services::{
    ClassHierarchy, ClassifyAlgo, ConjunctiveQuery, DataTerm, EntailmentResult, FilterExpr,
    GraphPattern, IndividualTerm, InstanceOrbitStats, InstanceReport, OntologyDelta,
    OntologyDeltaReport, OrderBy, ProfileHint, ProfilePath, ProfileRejection,
    PseudoModelCacheStats, QueryAtom, QueryFilter, QueryReport, QueryValue, QueryVar, Realization,
    RealizationDelta, RealizeCallCounts, ReasonerSession, ReasoningSummary,
    SatisfiabilityCacheStats, SatisfiabilityReport, SatisfiabilityResult, SparqlPropertyPath,
    DatasetSparqlResult, GraphTerm, NamedGraphDataset, SparqlQuery, SparqlQueryKind, SparqlResult,
    SparqlUpdateOutcome, SubsumptionCacheStats, SubsumptionReport, SubsumptionResult,
    SymmetryQueryStats, TypeExtensionStats, classify, classify_with_algo,
    classify_with_algo_and_forall, classify_with_algo_and_threads, classify_with_algo_forall_merge,
    classify_with_cancel, classify_with_options, classify_with_profile_hint,
    compute_reasoning_summary, explain_inconsistency, explain_instance, explain_named_subsumption,
    explain_subsumption, explain_unsatisfiability, is_instance_of, is_named_subsumed_by,
    is_satisfiable, is_subsumed_by, parallel_realize_queries_fired, parallel_sat_queries_fired,
    parse_sparql_construct, parse_sparql_describe, parse_sparql_owl, parse_sparql_syntax,
    parse_sparql_syntax_with_base, parse_sparql_update, parse_sparql_update_with_base,
    pseudo_merge_stats, realize, realize_call_counts, realize_with_cancel,
    reset_parallel_realize_queries_fired, reset_parallel_sat_queries_fired,
    reset_pseudo_merge_stats, reset_realize_call_counts,
};
pub use symbolic_data::{
    SymbolicDataEdge, SymbolicDataEdgeIndex, SymbolicDataMigration, SymbolicNetworkId,
};
pub use trail::{BranchId, Trail, TrailEntry};
