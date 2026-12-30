module

public import ChiGnd

/-!
# Axiom and Signature Audit for `ChiGnd`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Verifies exact type signatures and axiom dependencies for all flagship theorems across the
four modules of `ChiGnd`. Every audited declaration must depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `Lean.ofReduceBool`,
and zero warnings.
-/

-- Module 1: ChiGnd.MasterCoupling
#check @ChiGnd.FinProb.expect_sub_sq_eq_variance_add
#print axioms ChiGnd.FinProb.expect_sub_sq_eq_variance_add
#check @ChiGnd.FinProb.expect_mul_sq_le
#print axioms ChiGnd.FinProb.expect_mul_sq_le
#check @ChiGnd.FinProb.l2Norm_add_le
#print axioms ChiGnd.FinProb.l2Norm_add_le
#check @ChiGnd.FinProb.abs_sd_sub_sd_le_l2Dist
#print axioms ChiGnd.FinProb.abs_sd_sub_sd_le_l2Dist
#check @ChiGnd.FinProb.expect_condExpect
#print axioms ChiGnd.FinProb.expect_condExpect
#check @ChiGnd.FinProb.expect_condExpect_sq_le
#print axioms ChiGnd.FinProb.expect_condExpect_sq_le
#check @ChiGnd.FinProb.cond_expect_var_le_l2
#print axioms ChiGnd.FinProb.cond_expect_var_le_l2
#check @ChiGnd.FinProb.kr_expect_diff_le_coupling
#print axioms ChiGnd.FinProb.kr_expect_diff_le_coupling
#check @ChiGnd.FinProb.abs_probEvent_sub_le_dTV
#print axioms ChiGnd.FinProb.abs_probEvent_sub_le_dTV
#check @ChiGnd.FinProb.dTV_pushforward_le_coupling_ne
#print axioms ChiGnd.FinProb.dTV_pushforward_le_coupling_ne
#check @ChiGnd.FinProb.dTV_le_w1_of_int
#print axioms ChiGnd.FinProb.dTV_le_w1_of_int
#check @ChiGnd.FinProb.abel_summation_finProb
#print axioms ChiGnd.FinProb.abel_summation_finProb
#check @ChiGnd.FinProb.kr_duality_fin_le
#print axioms ChiGnd.FinProb.kr_duality_fin_le
#check @ChiGnd.FinProb.kr_duality_fin_attained
#print axioms ChiGnd.FinProb.kr_duality_fin_attained
#check @ChiGnd.FinProb.w1_sd_reference_shift
#print axioms ChiGnd.FinProb.w1_sd_reference_shift
#check @ChiGnd.A1_bound_of_cert
#print axioms ChiGnd.A1_bound_of_cert
#check @ChiGnd.mixedDiff_support_of_cert
#print axioms ChiGnd.mixedDiff_support_of_cert
#check @ChiGnd.A2_bound_of_cert
#print axioms ChiGnd.A2_bound_of_cert
#check @ChiGnd.initial_interval_cert_bound
#print axioms ChiGnd.initial_interval_cert_bound
#check @ChiGnd.sq_test_first_diff_bound
#print axioms ChiGnd.sq_test_first_diff_bound
#check @ChiGnd.sq_test_mixed_diff_bound
#print axioms ChiGnd.sq_test_mixed_diff_bound
#check @ChiGnd.pushforward_step_bound
#print axioms ChiGnd.pushforward_step_bound
#check @ChiGnd.pushforward_iter_bound
#print axioms ChiGnd.pushforward_iter_bound
#check @ChiGnd.unmasking_identity
#print axioms ChiGnd.unmasking_identity
#check @ChiGnd.unmasking_prod_identity
#print axioms ChiGnd.unmasking_prod_identity
#check @ChiGnd.six_pair_deletion_first_gap
#print axioms ChiGnd.six_pair_deletion_first_gap

-- Module 2: ChiGnd.FractionalLP
#check @ChiGnd.alpha_mul_chiF_ge_card
#print axioms ChiGnd.alpha_mul_chiF_ge_card
#check @ChiGnd.clique_le_chiF
#print axioms ChiGnd.clique_le_chiF
#check @ChiGnd.chiF_mono
#print axioms ChiGnd.chiF_mono
#check @ChiGnd.chiFCapped_mono
#print axioms ChiGnd.chiFCapped_mono
#check @ChiGnd.exact_cover_of_capped_cover
#print axioms ChiGnd.exact_cover_of_capped_cover
#check @ChiGnd.lp_cert_card_le
#print axioms ChiGnd.lp_cert_card_le
#check @ChiGnd.lp_vertex_load_eq
#print axioms ChiGnd.lp_vertex_load_eq
#check @ChiGnd.lp_vertex_load_le
#print axioms ChiGnd.lp_vertex_load_le
#check @ChiGnd.lp_total_load_le
#print axioms ChiGnd.lp_total_load_le
#check @ChiGnd.exists_exact_cover_insert_le
#print axioms ChiGnd.exists_exact_cover_insert_le
#check @ChiGnd.chiFCapped_insert_bounds
#print axioms ChiGnd.chiFCapped_insert_bounds
#check @ChiGnd.frac_A1_bound
#print axioms ChiGnd.frac_A1_bound
#check @ChiGnd.frac_mixedDiff_zero_outside
#print axioms ChiGnd.frac_mixedDiff_zero_outside
#check @ChiGnd.frac_mixedDiff_le_loads
#print axioms ChiGnd.frac_mixedDiff_le_loads
#check @ChiGnd.frac_A2_bound
#print axioms ChiGnd.frac_A2_bound
#check @ChiGnd.chiF_C5_eq
#print axioms ChiGnd.chiF_C5_eq
#check @ChiGnd.chiF_K4_eq
#print axioms ChiGnd.chiF_K4_eq
#check @ChiGnd.chiF_C4_eq
#print axioms ChiGnd.chiF_C4_eq

-- Module 3: ChiGnd.ProtectedSwitching
#check @ChiGnd.toggleEdges_involutive
#print axioms ChiGnd.toggleEdges_involutive
#check @ChiGnd.protected_two_switch_preserves_deg
#print axioms ChiGnd.protected_two_switch_preserves_deg
#check @ChiGnd.alternating_six_cycle_preserves_deg
#print axioms ChiGnd.alternating_six_cycle_preserves_deg
#check @ChiGnd.unit_degree_transfer_shift
#print axioms ChiGnd.unit_degree_transfer_shift
#check @ChiGnd.protected_switch_ratio_identity
#print axioms ChiGnd.protected_switch_ratio_identity
#check @ChiGnd.protected_mass_upper_bound
#print axioms ChiGnd.protected_mass_upper_bound
#check @ChiGnd.protected_mass_lower_bound
#print axioms ChiGnd.protected_mass_lower_bound
#check @ChiGnd.alternating_odds_exact_rel_err
#print axioms ChiGnd.alternating_odds_exact_rel_err
#check @ChiGnd.alternating_odds_rel_err_bound
#print axioms ChiGnd.alternating_odds_rel_err_bound
#check @ChiGnd.binomial_sandwich_two_sided
#print axioms ChiGnd.binomial_sandwich_two_sided
#check @ChiGnd.fixedRatioDeg_even
#print axioms ChiGnd.fixedRatioDeg_even
#check @ChiGnd.fixedRatioDeg_eq_floor
#print axioms ChiGnd.fixedRatioDeg_eq_floor
#check @ChiGnd.fixed_ratio_step_diff
#print axioms ChiGnd.fixed_ratio_step_diff
#check @ChiGnd.exact_mask_edge_variance_algebra
#print axioms ChiGnd.exact_mask_edge_variance_algebra
#check @ChiGnd.colouring_count_ge_ceil_packing
#print axioms ChiGnd.colouring_count_ge_ceil_packing

-- Module 4: ChiGnd.Transfers
#check @ChiGnd.hasW1Bound_of_coupling
#print axioms ChiGnd.hasW1Bound_of_coupling
#check @ChiGnd.hasW1Bound_affine
#print axioms ChiGnd.hasW1Bound_affine
#check @ChiGnd.cdf_upper_transfer_of_w1
#print axioms ChiGnd.cdf_upper_transfer_of_w1
#check @ChiGnd.cdf_lower_transfer_of_w1
#print axioms ChiGnd.cdf_lower_transfer_of_w1
#check @ChiGnd.kolmogorov_le_of_w1_eta
#print axioms ChiGnd.kolmogorov_le_of_w1_eta
#check @ChiGnd.kolmogorov_le_sqrt_w1
#print axioms ChiGnd.kolmogorov_le_sqrt_w1
#check @ChiGnd.standardized_clt_transfer_of_w1
#print axioms ChiGnd.standardized_clt_transfer_of_w1
#check @ChiGnd.anticoncentration_transfer_of_w1
#print axioms ChiGnd.anticoncentration_transfer_of_w1
#check @ChiGnd.concentration_transfer_of_w1
#print axioms ChiGnd.concentration_transfer_of_w1
#check @ChiGnd.interior_beta_ge_quarter
#print axioms ChiGnd.interior_beta_ge_quarter
#check @ChiGnd.sublinear_varpi_ge
#print axioms ChiGnd.sublinear_varpi_ge
#check @ChiGnd.sublinear_C140_cutoff
#print axioms ChiGnd.sublinear_C140_cutoff
#check @ChiGnd.jammed_exponent_margins
#print axioms ChiGnd.jammed_exponent_margins
#check @ChiGnd.int_event_transfer_of_coupling
#print axioms ChiGnd.int_event_transfer_of_coupling
#check @ChiGnd.int_whp_transfer_of_coupling
#print axioms ChiGnd.int_whp_transfer_of_coupling
#check @ChiGnd.list_gap_sandwich_transfer
#print axioms ChiGnd.list_gap_sandwich_transfer
#check @ChiGnd.dp_ratio_sandwich_transfer
#print axioms ChiGnd.dp_ratio_sandwich_transfer
#check @ChiGnd.dp_200_ratio_const
#print axioms ChiGnd.dp_200_ratio_const
#check @ChiGnd.window_sandwich_transfer
#print axioms ChiGnd.window_sandwich_transfer
