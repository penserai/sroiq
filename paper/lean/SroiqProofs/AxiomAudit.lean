import SroiqProofs

/-!
# Axiom Audit for Every Theorem & Proposition in the Paper

Verifies via Lean 4's `#print axioms` kernel command that every theorem in the
paper depends ONLY on Lean 4's standard logical foundation (`propext`,
`Classical.choice`, `Quot.sound` — and zero axioms at all for `by decide`
kernel certificates) with ZERO `sorryAx` and ZERO custom `axiom` declarations.
-/

-- Proposition 1: Source-Certified Countermodel Soundness & Fin k Bridge
#print axioms SroiqProofs.countermodel_certifies_consistency
#print axioms SroiqProofs.countermodel_refutes_subsumption
#print axioms SroiqProofs.countermodel_refutes_class_assertion
#print axioms SroiqProofs.countermodel_refutes_role_assertion
#print axioms SroiqProofs.evalConceptBool_iff
#print axioms SroiqProofs.checkAxiomBool_sound
#print axioms SroiqProofs.finite_countermodel_refutes_subsumption

-- Proposition 2: Finite-Population Cancellation & Fibre Divisibility
#print axioms SroiqProofs.fin_pigeonhole
#print axioms SroiqProofs.finite_inj_surj
#print axioms SroiqProofs.population_cancellation_empty
#print axioms SroiqProofs.injection_of_inv_functional
#print axioms SroiqProofs.finite_embed_of_nominals
#print axioms SroiqProofs.fibre_divisibility_inconsistent

-- Theorem 1: Disjoint-Union Component Isolation
#print axioms SroiqProofs.evalConcept_disjointUnion
#print axioms SroiqProofs.models_disjointUnion
#print axioms SroiqProofs.disjoint_union_isolation

-- Theorem 2: Intra-Component Directed Influence-Cone Isolation
#print axioms SroiqProofs.evalConcept_topExt
#print axioms SroiqProofs.models_topExt_tbox
#print axioms SroiqProofs.directed_cone_rest_invariant
#print axioms SroiqProofs.directed_cone_leaf_exact
#print axioms SroiqProofs.directed_cone_isolation

-- Theorem 3: Backward-Pruned FBF/DRed Exactness, Rollback Atomicity, & Clash Soundness
#print axioms SroiqProofs.protected_subset_lfp
#print axioms SroiqProofs.bounded_protected_subset_lfp
#print axioms SroiqProofs.surviving_subset_lfp
#print axioms SroiqProofs.bstep_subset_lfp
#print axioms SroiqProofs.fbf_exact
#print axioms SroiqProofs.fbf_rollback_exact
#print axioms SroiqProofs.rollbackCounts_exact
#print axioms SroiqProofs.fbf_clash_delta_exact

-- Theorem 4: RoleQueryIndex Sandwich & Leapfrog Triejoin Exactness
#print axioms SroiqProofs.base_model_role_upper_bound
#print axioms SroiqProofs.role_sandwich_exact
#print axioms SroiqProofs.seek_mem_iff
#print axioms SroiqProofs.leapfrog2_mem_iff
#print axioms SroiqProofs.leapfrog2_strictlySorted
#print axioms SroiqProofs.leapfrogIntersect_mem_iff
#print axioms SroiqProofs.leapfrogIntersect_strictlySorted
#print axioms SroiqProofs.wcoj_triangle_exact

-- Theorem 5: Stratified Datalog FBF, Key-Local SHACL, `owl:sameAs` Quotient, Local Split,
-- `O(1)` DifferentIndividuals Clash Tracking, & Component-Local Hybrid Escalation
#print axioms SroiqProofs.stratified_model_unique
#print axioms SroiqProofs.stratified_skip_invariant
#print axioms SroiqProofs.stratified_fbf_exact
#print axioms SroiqProofs.key_local_stratum_exact
#print axioms SroiqProofs.canonFact_idempotent
#print axioms SroiqProofs.equiv_quotient_sound
#print axioms SroiqProofs.equiv_quotient_complete
#print axioms SroiqProofs.equiv_quotient_iff
#print axioms SroiqProofs.hybrid_rl_pure_sound
#print axioms SroiqProofs.redundant_same_retraction_exact
#print axioms SroiqProofs.local_equality_split_exact
#print axioms SroiqProofs.diff_clash_merge_exact
#print axioms SroiqProofs.diff_clash_local_split_count_exact
#print axioms SroiqProofs.diff_clash_count_pos_iff
#print axioms SroiqProofs.hybrid_local_delta_coupling_exact

-- Theorem 6: Incremental TBox/RBox Rule Deltas, CSR `owl:sameAs` & Hash `MINUS` Exactness,
-- & Parallel Non-Deterministic Tableau Three-Valued Soundness
#print axioms SroiqProofs.tbox_rule_add_incremental_exact
#print axioms SroiqProofs.tbox_rule_retract_dred_exact
#print axioms SroiqProofs.sparql_hash_minus_exact
#print axioms SroiqProofs.csr_same_as_canonical_join_exact
#print axioms SroiqProofs.parallel_branch_verdict_sound

-- Theorem 7: Lazy RBox DFA Equivalence, Branch-Free Deterministic Seed Reuse,
-- Equality-Rule-Aware Component-Local `owl:sameAs` Splits, & SPARQL 1.1 Update Exactness
#print axioms SroiqProofs.lazy_rbox_dfa_equiv
#print axioms SroiqProofs.det_seed_prefix_sound
#print axioms SroiqProofs.rule_aware_local_eq_split_exact
#print axioms SroiqProofs.sparql_update_delta_exact

-- Verbatim Exported Certificates (Zero-axiom `by decide`, constructive modus ponens,
-- & Track 5A kernel-replayed full hypertableau + concrete `xsd:integer` `omega` proofs!)
#print axioms SroiqModel_b_not_sub_a.ax_0_holds
#print axioms SroiqModel_b_not_sub_a.ax_1_holds
#print axioms SroiqModel_b_not_sub_a.ax_2_holds
#print axioms SroiqModel_b_not_sub_a.ax_3_holds
#print axioms SroiqModel_b_not_sub_a.b_not_sub_a_refuted
#print axioms SroiqConstructive_a_sub_c.a_sub_c
#print axioms SroiqProofs.sample_b_not_sub_a_semantically_refuted
#print axioms SroiqKernel_modal_disj_sub.modal_disj_sub
#print axioms SroiqKernel_chain_func_eq_clash.chain_func_eq_clash
#print axioms SroiqKernel_at_most_one_entails_z.at_most_one_entails_z
#print axioms SroiqKernel_adult_minor_facet_clash.adult_minor_facet_clash
#print axioms SroiqKernel_func_data_int_clash.func_data_int_clash
