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

-- Theorem 8: Generalized `AtMost(k)` Pigeonhole, Dense `Rat` Bound Refutation,
-- `O(1)` Nonempty Fast-Index Filtering, & SHIF Coupling Decline Latching
#print axioms SroiqProofs.atmost_k_pigeonhole_unsat
#print axioms SroiqProofs.dense_rat_bound_refutation_sound
#print axioms SroiqProofs.rat_open_interval_nonempty_witness
#print axioms SroiqProofs.nonempty_fast_index_sound
#print axioms SroiqProofs.shif_coupling_decline_latch_sound

-- Theorem 9: Individual-Model Non-Subsumption Pruning, Incident-Only Component
-- Automorphism, Arbitrary-`k` `List.Nodup` Cardinality, Discrete IEEE-754 Order
-- Rank, & Product-DFA Regex Disjointness
#print axioms SroiqProofs.individual_witness_refutes_subsumption
#print axioms SroiqProofs.component_local_automorphism_sound
#print axioms SroiqProofs.list_nodup_atmost_atleast_unsat
#print axioms SroiqProofs.ieee_rank_order_iso_unsat
#print axioms SroiqProofs.dfa_product_invariant_disjoint

-- Theorem 10: Separating Empty-Closure Soundness (+ Counterexample),
-- Monotonic Compiled-Snapshot ID ABA Freedom, Inert-Type Pre-Filtering
-- Exactness, & CR2-Closed Canonical Seed Exactness
#print axioms SroiqProofs.empty_closure_separating_refutes_subsumption
#print axioms SroiqProofs.empty_closure_without_separation_unsound
#print axioms SroiqProofs.monotonic_snapshot_id_prevents_aba_aliasing
#print axioms SroiqProofs.inert_type_filter_preserves_consequences
#print axioms SroiqProofs.cr2_closed_seed_skips_internal_pairs

-- Theorem 11: Canonical-Model Harvesting & Realization Denial, Vacuous Data-
-- Property Removal, ABox-Free TBox Taxonomy Reduction, Necessary Locality
-- Activators, Disjunctive Equivalence Splitting, Horn-Strengthening Sandwich
-- Completeness, & Redundant Edge-Local Filler Skip Exactness
#print axioms SroiqProofs.canonical_model_non_subsumption_harvest_sound
#print axioms SroiqProofs.canonical_model_realization_denial_sound
#print axioms SroiqProofs.vacuous_property_domain_range_conservative
#print axioms SroiqProofs.abox_free_tbox_taxonomy_reduction
#print axioms SroiqProofs.necessary_locality_activator_sound
#print axioms SroiqProofs.disjunctive_equivalence_splitting_equiv
#print axioms SroiqProofs.branch_strengthening_models_disjunction
#print axioms SroiqProofs.horn_strengthening_sandwich_exact
#print axioms SroiqProofs.redundant_local_filler_skip_exact

-- Theorem 12: Compact DifferentIndividuals Clique Group, Inconsistent Taxonomy
-- Short-Circuit, Finite DataOneOf Conservative Extension, Capacity-Inert
-- HasValue Upper-Bound Non-Merge, Zero-Alloc Subset+Card Label Equality,
-- Session-Shared Saturated Base Harvesting, & Isolated Fresh TBox Probe
#print axioms SroiqProofs.different_individuals_clique_group_equiv
#print axioms SroiqProofs.inconsistent_ontology_all_concepts_unsatisfiable
#print axioms SroiqProofs.nonempty_data_oneof_range_conservative
#print axioms SroiqProofs.capacity_inert_has_value_upper_bound_no_merge
#print axioms SroiqProofs.nodup_subset_length_eq_iff
#print axioms SroiqProofs.shared_saturated_abox_harvest_sound
#print axioms SroiqProofs.isolated_fresh_probe_equisatisfiable

-- Theorem 13: Track 11 Inert RHS Existential Elimination, Positive 1-Element Consistency,
-- Step-1 Satisfiability Caching & Frontier Pre-Filter Partition, Retained Prefix-Cell
-- Assumption Witnessing, Signed Equivalence Clause Quotienting, & Streaming XML / Chunked OFN
#print axioms SroiqProofs.inert_rhs_exists_role_taxonomy_invariant
#print axioms SroiqProofs.positive_total_one_element_consistent
#print axioms SroiqProofs.step2_known_satisfiable_shortcut_exact
#print axioms SroiqProofs.frontier_partition_exact
#print axioms SroiqProofs.prefix_cell_assumption_refutes_subsumption
#print axioms SroiqProofs.equiv_clause_reduction_preserves_sat
#print axioms SroiqProofs.streaming_annotation_filter_models_equiv
#print axioms SroiqProofs.parallel_chunk_models_equiv

-- Theorem 14: Track 12 Mixed Zoned/Unzoned DateTime (±14h), Binary Datatypes,
-- Cyclic Multi-Pattern + Bounded-Length DP, Rolling BufRead Streaming,
-- Linear-Bitset Hasse Reduction, & Equality-Free Functional Data Assertions
#print axioms SroiqProofs.datetime_partial_tz_split_unsat
#print axioms SroiqProofs.datetime_partial_mixed_sat_witness
#print axioms SroiqProofs.binary_length_interval_unsat
#print axioms SroiqProofs.binary_canonical_decode_equiv
#print axioms SroiqProofs.cyclic_product_len_dp_unsat
#print axioms SroiqProofs.wave_parallel_ofn_models_equiv
#print axioms SroiqProofs.rolling_xml_skip_annotations_models_equiv
#print axioms SroiqProofs.hasse_bitset_marking_iff_intermediate
#print axioms SroiqProofs.functional_data_assertions_conflict_free_models

-- Theorem 15: Track 13 Full-DL SPARQL Semi-Join Pushdown, Batch Negative Data Refutation,
-- `owl:Thing` LHS Horn-SHIF Admission, Datatype-Choice Model Harvesting, & Node-Epoch Cache
#print axioms SroiqProofs.semi_join_left_join_exact
#print axioms SroiqProofs.semi_join_inner_join_exact
#print axioms SroiqProofs.batch_negative_data_denial_sound
#print axioms SroiqProofs.top_lhs_gci_horn_exact
#print axioms SroiqProofs.top_equiv_horn_exact
#print axioms SroiqProofs.datatype_choice_model_harvest_sound
#print axioms SroiqProofs.node_epoch_cache_sound

-- Verbatim Exported Certificates (Zero-axiom `by decide`, constructive modus ponens,
-- Track 5A kernel-replayed full hypertableau + `xsd:integer` `omega`, &
-- Track 6B `AtMost(k)` pigeonhole + native dense `Rat`/`Bool`/`String` proofs!)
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
#print axioms SroiqKernel_at_most_2_pigeonhole.at_most_2_pigeonhole
#print axioms SroiqKernel_at_most_2_forced_merge_z.at_most_2_forced_merge_z
#print axioms SroiqKernel_decimal_facet_rat_clash.decimal_facet_rat_clash
#print axioms SroiqKernel_decimal_strict_boundary_clash.decimal_strict_boundary_clash
#print axioms SroiqKernel_func_data_decimal_clash.func_data_decimal_clash
#print axioms SroiqKernel_boolean_complement_clash.boolean_complement_clash
#print axioms SroiqKernel_string_length_omega_clash.string_length_omega_clash
#print axioms SroiqKernel_string_oneof_length_clash.string_oneof_length_clash
#print axioms SroiqKernel_func_data_string_clash.func_data_string_clash
#print axioms SroiqKernel_at_most_10_list_nodup.at_most_10_list_nodup
#print axioms SroiqKernel_at_most_8_lifted_nodup.at_most_8_lifted_nodup
#print axioms SroiqKernel_at_most_7_explicit_clique.at_most_7_explicit_clique
#print axioms SroiqKernel_datetime_tz_omega_clash.datetime_tz_omega_clash
#print axioms SroiqKernel_double_discrete_gap_clash.double_discrete_gap_clash
#print axioms SroiqKernel_string_pattern_oneof_clash.string_pattern_oneof_clash
#print axioms SroiqKernel_string_pattern_disjoint_clash.string_pattern_disjoint_clash
#print axioms SroiqKernel_string_pattern_minlen_clash.string_pattern_minlen_clash
#print axioms SroiqKernel_datetime_unzoned_partial_clash.datetime_unzoned_partial_clash
#print axioms SroiqKernel_hex_binary_oneof_len_clash.hex_binary_oneof_len_clash
#print axioms SroiqKernel_base64_binary_func_clash.base64_binary_func_clash
#print axioms SroiqKernel_cyclic_multi_pattern_len_clash.cyclic_multi_pattern_len_clash
#print axioms SroiqKernel_population_cancellation_empty_e.population_cancellation_empty_e
#print axioms SroiqKernel_fibre_divisibility_5_mod_2.fibre_divisibility_5_mod_2
