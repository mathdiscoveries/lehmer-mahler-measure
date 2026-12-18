/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LehmerMahler

/-!
# LehmerMahler.Verify

Pure-kernel declaration & axiom audit covering the 299 explicitly queried
declarations across the seven core modules of `LehmerMahler` (`Defs`, `Basic`,
`SparsityAndPrefilter`, `Mod8SalemAndTwoBlock`, `LPCollapseAndSOS`, `SmythKernel`,
`Smyth`), including all 65 compared theorems in `Challenge.lean` / `Solution.lean`
(`comparator.json`).

Generated and checked by AI systems.
-/

-- === Thematic group 1: Foundations & Basic (114 declarations: 98 Basic.lean + 16 Defs.lean) ===
#check @LehmerMahler.recipPoly
#print axioms LehmerMahler.recipPoly
#check @LehmerMahler.recipPolyQ
#print axioms LehmerMahler.recipPolyQ
#check @LehmerMahler.recipPolyC
#print axioms LehmerMahler.recipPolyC
#check @LehmerMahler.IsSelfRecip
#print axioms LehmerMahler.IsSelfRecip
#check @LehmerMahler.IsAntiRecip
#print axioms LehmerMahler.IsAntiRecip
#check @LehmerMahler.IsSignedSelfRecip
#print axioms LehmerMahler.IsSignedSelfRecip
#check @LehmerMahler.recipPoly_zero
#print axioms LehmerMahler.recipPoly_zero
#check @LehmerMahler.recipPoly_one
#print axioms LehmerMahler.recipPoly_one
#check @LehmerMahler.recipPoly_C
#print axioms LehmerMahler.recipPoly_C
#check @LehmerMahler.recipPoly_mul
#print axioms LehmerMahler.recipPoly_mul
#check @LehmerMahler.recipPoly_neg
#print axioms LehmerMahler.recipPoly_neg
#check @LehmerMahler.recipPoly_C_mul
#print axioms LehmerMahler.recipPoly_C_mul
#check @LehmerMahler.recipPoly_coeff_zero
#print axioms LehmerMahler.recipPoly_coeff_zero
#check @LehmerMahler.recipPoly_natDegree
#print axioms LehmerMahler.recipPoly_natDegree
#check @LehmerMahler.recipPoly_leadingCoeff
#print axioms LehmerMahler.recipPoly_leadingCoeff
#check @LehmerMahler.recipPoly_recipPoly
#print axioms LehmerMahler.recipPoly_recipPoly
#check @LehmerMahler.recipPoly_map_eq
#print axioms LehmerMahler.recipPoly_map_eq
#check @LehmerMahler.recipPoly_aeval_inv
#print axioms LehmerMahler.recipPoly_aeval_inv
#check @LehmerMahler.recipPoly_eval_one
#print axioms LehmerMahler.recipPoly_eval_one
#check @LehmerMahler.recipPoly_eval_neg_one
#print axioms LehmerMahler.recipPoly_eval_neg_one
#check @LehmerMahler.recipPoly_cyclotomic_one
#print axioms LehmerMahler.recipPoly_cyclotomic_one
#check @LehmerMahler.recipPoly_cyclotomic_of_two_le
#print axioms LehmerMahler.recipPoly_cyclotomic_of_two_le
#check @LehmerMahler.recipPoly_cyclotomic
#print axioms LehmerMahler.recipPoly_cyclotomic
#check @LehmerMahler.recipFromTrace
#print axioms LehmerMahler.recipFromTrace
#check @LehmerMahler.recipFromTrace_zero
#print axioms LehmerMahler.recipFromTrace_zero
#check @LehmerMahler.recipFromTrace_succ
#print axioms LehmerMahler.recipFromTrace_succ
#check @LehmerMahler.recipFromTrace_aeval
#print axioms LehmerMahler.recipFromTrace_aeval
#check @LehmerMahler.recipFromTrace_natDegree_le
#print axioms LehmerMahler.recipFromTrace_natDegree_le
#check @LehmerMahler.recipFromTrace_reflect
#print axioms LehmerMahler.recipFromTrace_reflect
#check @LehmerMahler.recipFromTrace_coeff_top
#print axioms LehmerMahler.recipFromTrace_coeff_top
#check @LehmerMahler.recipFromTrace_natDegree
#print axioms LehmerMahler.recipFromTrace_natDegree
#check @LehmerMahler.recipFromTrace_leadingCoeff
#print axioms LehmerMahler.recipFromTrace_leadingCoeff
#check @LehmerMahler.recipFromTrace_isSelfRecip
#print axioms LehmerMahler.recipFromTrace_isSelfRecip
#check @LehmerMahler.recipFromTrace_eval_one
#print axioms LehmerMahler.recipFromTrace_eval_one
#check @LehmerMahler.recipFromTrace_eval_neg_one
#print axioms LehmerMahler.recipFromTrace_eval_neg_one
#check @LehmerMahler.recipFromTrace_eval_I
#print axioms LehmerMahler.recipFromTrace_eval_I
#check @LehmerMahler.tracePolyAux
#print axioms LehmerMahler.tracePolyAux
#check @LehmerMahler.tracePoly
#print axioms LehmerMahler.tracePoly
#check @LehmerMahler.tracePolyAux_natDegree_le
#print axioms LehmerMahler.tracePolyAux_natDegree_le
#check @LehmerMahler.recipFromTrace_tracePolyAux
#print axioms LehmerMahler.recipFromTrace_tracePolyAux
#check @LehmerMahler.tracePolyAux_recipFromTrace
#print axioms LehmerMahler.tracePolyAux_recipFromTrace
#check @LehmerMahler.recipFromTrace_tracePoly
#print axioms LehmerMahler.recipFromTrace_tracePoly
#check @LehmerMahler.tracePoly_eq_of_recipFromTrace
#print axioms LehmerMahler.tracePoly_eq_of_recipFromTrace
#check @LehmerMahler.tracePoly_natDegree
#print axioms LehmerMahler.tracePoly_natDegree
#check @LehmerMahler.tracePoly_leadingCoeff
#print axioms LehmerMahler.tracePoly_leadingCoeff
#check @LehmerMahler.tracePoly_monic
#print axioms LehmerMahler.tracePoly_monic
#check @LehmerMahler.tracePoly_spec
#print axioms LehmerMahler.tracePoly_spec
#check @LehmerMahler.tracePoly_eval_two
#print axioms LehmerMahler.tracePoly_eval_two
#check @LehmerMahler.tracePoly_eval_neg_two
#print axioms LehmerMahler.tracePoly_eval_neg_two
#check @LehmerMahler.mahlerMeasureC
#print axioms LehmerMahler.mahlerMeasureC
#check @LehmerMahler.mahlerMeasure
#print axioms LehmerMahler.mahlerMeasure
#check @LehmerMahler.mahlerMeasure_eq_mahlerMeasureC
#print axioms LehmerMahler.mahlerMeasure_eq_mahlerMeasureC
#check @LehmerMahler.mahlerMeasureC_zero
#print axioms LehmerMahler.mahlerMeasureC_zero
#check @LehmerMahler.mahlerMeasure_zero
#print axioms LehmerMahler.mahlerMeasure_zero
#check @LehmerMahler.mahlerMeasureC_C
#print axioms LehmerMahler.mahlerMeasureC_C
#check @LehmerMahler.mahlerMeasureC_one
#print axioms LehmerMahler.mahlerMeasureC_one
#check @LehmerMahler.mahlerMeasure_C
#print axioms LehmerMahler.mahlerMeasure_C
#check @LehmerMahler.mahlerMeasure_one
#print axioms LehmerMahler.mahlerMeasure_one
#check @LehmerMahler.mahlerMeasureC_X_sub_C
#print axioms LehmerMahler.mahlerMeasureC_X_sub_C
#check @LehmerMahler.mahlerMeasure_X
#print axioms LehmerMahler.mahlerMeasure_X
#check @LehmerMahler.mahlerMeasureC_mul
#print axioms LehmerMahler.mahlerMeasureC_mul
#check @LehmerMahler.mahlerMeasure_mul
#print axioms LehmerMahler.mahlerMeasure_mul
#check @LehmerMahler.mahlerMeasure_neg
#print axioms LehmerMahler.mahlerMeasure_neg
#check @LehmerMahler.mahlerMeasureC_ge_leadingCoeff
#print axioms LehmerMahler.mahlerMeasureC_ge_leadingCoeff
#check @LehmerMahler.mahlerMeasureC_pos
#print axioms LehmerMahler.mahlerMeasureC_pos
#check @LehmerMahler.mahlerMeasure_ge_leadingCoeff
#print axioms LehmerMahler.mahlerMeasure_ge_leadingCoeff
#check @LehmerMahler.mahlerMeasure_ge_one
#print axioms LehmerMahler.mahlerMeasure_ge_one
#check @LehmerMahler.mahlerMeasure_pos
#print axioms LehmerMahler.mahlerMeasure_pos
#check @LehmerMahler.mahlerMeasure_dvd_le
#print axioms LehmerMahler.mahlerMeasure_dvd_le
#check @LehmerMahler.mahlerMeasureC_root_le
#print axioms LehmerMahler.mahlerMeasureC_root_le
#check @LehmerMahler.mahlerMeasure_root_le
#print axioms LehmerMahler.mahlerMeasure_root_le
#check @LehmerMahler.mahlerMeasureC_prod_linear
#print axioms LehmerMahler.mahlerMeasureC_prod_linear
#check @LehmerMahler.mahlerMeasureC_reverse
#print axioms LehmerMahler.mahlerMeasureC_reverse
#check @LehmerMahler.mahlerMeasure_recip
#print axioms LehmerMahler.mahlerMeasure_recip
#check @LehmerMahler.mahlerMeasure_ge_constCoeff
#print axioms LehmerMahler.mahlerMeasure_ge_constCoeff
#check @LehmerMahler.mahlerMeasure_comp_neg_X
#print axioms LehmerMahler.mahlerMeasure_comp_neg_X
#check @LehmerMahler.mahlerMeasure_cyclotomic
#print axioms LehmerMahler.mahlerMeasure_cyclotomic
#check @LehmerMahler.log_mahlerMeasureC_eq_circleAverage
#print axioms LehmerMahler.log_mahlerMeasureC_eq_circleAverage
#check @LehmerMahler.log_mahlerMeasure_eq_circleAverage
#print axioms LehmerMahler.log_mahlerMeasure_eq_circleAverage
#check @LehmerMahler.mahlerMeasureC_expand
#print axioms LehmerMahler.mahlerMeasureC_expand
#check @LehmerMahler.mahlerMeasure_expand
#print axioms LehmerMahler.mahlerMeasure_expand
#check @LehmerMahler.plasticPoly
#print axioms LehmerMahler.plasticPoly
#check @LehmerMahler.theta0
#print axioms LehmerMahler.theta0
#check @LehmerMahler.plasticPoly_mahlerMeasure_bracket
#print axioms LehmerMahler.plasticPoly_mahlerMeasure_bracket
#check @LehmerMahler.theta0_gt_lo
#print axioms LehmerMahler.theta0_gt_lo
#check @LehmerMahler.theta0_lt_hi
#print axioms LehmerMahler.theta0_lt_hi
#check @LehmerMahler.lehmerPoly
#print axioms LehmerMahler.lehmerPoly
#check @LehmerMahler.lehmerTracePoly
#print axioms LehmerMahler.lehmerTracePoly
#check @LehmerMahler.omega0
#print axioms LehmerMahler.omega0
#check @LehmerMahler.gammaSub
#print axioms LehmerMahler.gammaSub
#check @LehmerMahler.gammaSup
#print axioms LehmerMahler.gammaSup
#check @LehmerMahler.lehmerTracePoly_natDegree
#print axioms LehmerMahler.lehmerTracePoly_natDegree
#check @LehmerMahler.lehmerTracePoly_ne_zero
#print axioms LehmerMahler.lehmerTracePoly_ne_zero
#check @LehmerMahler.lehmerPoly_eq_recipFromTrace
#print axioms LehmerMahler.lehmerPoly_eq_recipFromTrace
#check @LehmerMahler.lehmerPoly_isSelfRecip
#print axioms LehmerMahler.lehmerPoly_isSelfRecip
#check @LehmerMahler.lehmerPoly_natDegree
#print axioms LehmerMahler.lehmerPoly_natDegree
#check @LehmerMahler.lehmerPoly_tracePoly
#print axioms LehmerMahler.lehmerPoly_tracePoly
#check @LehmerMahler.lehmerTracePoly_eval_gammaSub
#print axioms LehmerMahler.lehmerTracePoly_eval_gammaSub
#check @LehmerMahler.lehmerTracePoly_eval_gammaSub_neg
#print axioms LehmerMahler.lehmerTracePoly_eval_gammaSub_neg
#check @LehmerMahler.lehmerTracePoly_eval_gammaSup_pos
#print axioms LehmerMahler.lehmerTracePoly_eval_gammaSup_pos
#check @LehmerMahler.mahlerMeasureC_quad_of_abs_lt_two
#print axioms LehmerMahler.mahlerMeasureC_quad_of_abs_lt_two
#check @LehmerMahler.mahlerMeasureC_quad_of_two_lt
#print axioms LehmerMahler.mahlerMeasureC_quad_of_two_lt
#check @LehmerMahler.recipFromTrace_eq_prod_quad
#print axioms LehmerMahler.recipFromTrace_eq_prod_quad
#check @LehmerMahler.lehmerTracePoly_roots_structure
#print axioms LehmerMahler.lehmerTracePoly_roots_structure
#check @LehmerMahler.omega0_gt_one
#print axioms LehmerMahler.omega0_gt_one
#check @LehmerMahler.omega0_trace_gt_gammaSub
#print axioms LehmerMahler.omega0_trace_gt_gammaSub
#check @LehmerMahler.omega0_trace_lt_gammaSup
#print axioms LehmerMahler.omega0_trace_lt_gammaSup
#check @LehmerMahler.omega0_gt_lo
#print axioms LehmerMahler.omega0_gt_lo
#check @LehmerMahler.omega0_lt_hi
#print axioms LehmerMahler.omega0_lt_hi
#check @LehmerMahler.omega0_lt_six_fifths
#print axioms LehmerMahler.omega0_lt_six_fifths
#check @LehmerMahler.six_fifths_lt_theta0
#print axioms LehmerMahler.six_fifths_lt_theta0
#check @LehmerMahler.SmythHypothesis
#print axioms LehmerMahler.SmythHypothesis
#check @LehmerMahler.recipPoly_eq_constCoeff_mul_of_mahler_eq_one
#print axioms LehmerMahler.recipPoly_eq_constCoeff_mul_of_mahler_eq_one
#check @LehmerMahler.exists_irreducible_factor_mahler_gt_one
#print axioms LehmerMahler.exists_irreducible_factor_mahler_gt_one

-- === Thematic group 2: Sparsity & Prefilter (43 declarations: 39 SparsityAndPrefilter.lean + 4 Defs.lean) ===
#check @LehmerMahler.cyclotomic_four_int
#print axioms LehmerMahler.cyclotomic_four_int
#check @LehmerMahler.mahlerMeasure_monomial_barrier
#print axioms LehmerMahler.mahlerMeasure_monomial_barrier
#check @LehmerMahler.mahlerMeasure_binomial
#print axioms LehmerMahler.mahlerMeasure_binomial
#check @LehmerMahler.mahlerMeasure_binomial_barrier
#print axioms LehmerMahler.mahlerMeasure_binomial_barrier
#check @LehmerMahler.mahlerMeasure_unit_quad_pos
#print axioms LehmerMahler.mahlerMeasure_unit_quad_pos
#check @LehmerMahler.mahlerMeasure_unit_quad_neg
#print axioms LehmerMahler.mahlerMeasure_unit_quad_neg
#check @LehmerMahler.unit_root_divisor_mahler_eq_one
#print axioms LehmerMahler.unit_root_divisor_mahler_eq_one
#check @LehmerMahler.binomial_unit_diff_roots_norm_one
#print axioms LehmerMahler.binomial_unit_diff_roots_norm_one
#check @LehmerMahler.recipPoly_trinomial
#print axioms LehmerMahler.recipPoly_trinomial
#check @LehmerMahler.trinomial_unit_dichotomy
#print axioms LehmerMahler.trinomial_unit_dichotomy
#check @LehmerMahler.trinomial_mahlerMeasure_barrier
#print axioms LehmerMahler.trinomial_mahlerMeasure_barrier
#check @LehmerMahler.newmanTrinomial_deg5_mahlerMeasure
#print axioms LehmerMahler.newmanTrinomial_deg5_mahlerMeasure
#check @LehmerMahler.recipPoly_quadrinomial
#print axioms LehmerMahler.recipPoly_quadrinomial
#check @LehmerMahler.quadrinomial_diff_factorization
#print axioms LehmerMahler.quadrinomial_diff_factorization
#check @LehmerMahler.quadrinomial_diff_eq_zero_iff
#print axioms LehmerMahler.quadrinomial_diff_eq_zero_iff
#check @LehmerMahler.quadrinomial_height1_selfRecip_factor
#print axioms LehmerMahler.quadrinomial_height1_selfRecip_factor
#check @LehmerMahler.quadrinomial_equal_inner_barrier
#print axioms LehmerMahler.quadrinomial_equal_inner_barrier
#check @LehmerMahler.quadrinomial_height1_barrier
#print axioms LehmerMahler.quadrinomial_height1_barrier
#check @LehmerMahler.quadrinomial_theta0_witnesses
#print axioms LehmerMahler.quadrinomial_theta0_witnesses
#check @LehmerMahler.self_inversive_below_theta0
#print axioms LehmerMahler.self_inversive_below_theta0
#check @LehmerMahler.height1_pentanomial_selfRecip_canonical
#print axioms LehmerMahler.height1_pentanomial_selfRecip_canonical
#check @LehmerMahler.trace_root_bound_of_mahler_lt_plastic
#print axioms LehmerMahler.trace_root_bound_of_mahler_lt_plastic
#check @LehmerMahler.prefilter_eval_four_lower_bound
#print axioms LehmerMahler.prefilter_eval_four_lower_bound
#check @LehmerMahler.prefilter_gcd_sound
#print axioms LehmerMahler.prefilter_gcd_sound
#check @LehmerMahler.pentaDeg12A
#print axioms LehmerMahler.pentaDeg12A
#check @LehmerMahler.pentaDeg12B
#print axioms LehmerMahler.pentaDeg12B
#check @LehmerMahler.pentaDeg14Neg
#print axioms LehmerMahler.pentaDeg14Neg
#check @LehmerMahler.pentaNewmanDeg14
#print axioms LehmerMahler.pentaNewmanDeg14
#check @LehmerMahler.cyclotomic_five_int
#print axioms LehmerMahler.cyclotomic_five_int
#check @LehmerMahler.cyclotomic_ten_int
#print axioms LehmerMahler.cyclotomic_ten_int
#check @LehmerMahler.pentaDeg12A_eq
#print axioms LehmerMahler.pentaDeg12A_eq
#check @LehmerMahler.pentaDeg12B_eq
#print axioms LehmerMahler.pentaDeg12B_eq
#check @LehmerMahler.pentaDeg14Neg_eq
#print axioms LehmerMahler.pentaDeg14Neg_eq
#check @LehmerMahler.pentaNewmanDeg14_eq
#print axioms LehmerMahler.pentaNewmanDeg14_eq
#check @LehmerMahler.pentaDeg12A_mahlerMeasure
#print axioms LehmerMahler.pentaDeg12A_mahlerMeasure
#check @LehmerMahler.pentaDeg12B_mahlerMeasure
#print axioms LehmerMahler.pentaDeg12B_mahlerMeasure
#check @LehmerMahler.pentaDeg14Neg_mahlerMeasure
#print axioms LehmerMahler.pentaDeg14Neg_mahlerMeasure
#check @LehmerMahler.pentaNewmanDeg14_mahlerMeasure
#print axioms LehmerMahler.pentaNewmanDeg14_mahlerMeasure
#check @LehmerMahler.pentaNewmanDeg14_sparsity_and_newman
#print axioms LehmerMahler.pentaNewmanDeg14_sparsity_and_newman
#check @LehmerMahler.pentaDeg12A_sparsity_and_height1
#print axioms LehmerMahler.pentaDeg12A_sparsity_and_height1
#check @LehmerMahler.pentaDeg12B_sparsity_and_height1
#print axioms LehmerMahler.pentaDeg12B_sparsity_and_height1
#check @LehmerMahler.pentaDeg14Neg_sparsity_and_height1
#print axioms LehmerMahler.pentaDeg14Neg_sparsity_and_height1
#check @LehmerMahler.prop1C_pentanomial_omega0_witnesses
#print axioms LehmerMahler.prop1C_pentanomial_omega0_witnesses

-- === Thematic group 3: Mod-8 Salem & Two-Block (20 declarations: 13 Mod8SalemAndTwoBlock.lean + 7 Defs.lean) ===
#check @LehmerMahler.trace_eval_two_sub_neg_two_mod_four
#print axioms LehmerMahler.trace_eval_two_sub_neg_two_mod_four
#check @LehmerMahler.trace_eval_two_add_neg_two_sub_two_zero_mod_eight
#print axioms LehmerMahler.trace_eval_two_add_neg_two_sub_two_zero_mod_eight
#check @LehmerMahler.recipFromTrace_even_evals
#print axioms LehmerMahler.recipFromTrace_even_evals
#check @LehmerMahler.IsNormalizedSalemTrace
#print axioms LehmerMahler.IsNormalizedSalemTrace
#check @LehmerMahler.IsNormalizedSalemPoly
#print axioms LehmerMahler.IsNormalizedSalemPoly
#check @LehmerMahler.salemPoly_mahlerMeasure_trace
#print axioms LehmerMahler.salemPoly_mahlerMeasure_trace
#check @LehmerMahler.salem_even_Q_signs
#print axioms LehmerMahler.salem_even_Q_signs
#check @LehmerMahler.salem_even_gross_mcmullen
#print axioms LehmerMahler.salem_even_gross_mcmullen
#check @LehmerMahler.salem_even_mod8_second_branch
#print axioms LehmerMahler.salem_even_mod8_second_branch
#check @LehmerMahler.salemPoly_mod8_dichotomy
#print axioms LehmerMahler.salemPoly_mod8_dichotomy
#check @LehmerMahler.salemDeg8Branch1Poly
#print axioms LehmerMahler.salemDeg8Branch1Poly
#check @LehmerMahler.salemDeg8Branch1Trace
#print axioms LehmerMahler.salemDeg8Branch1Trace
#check @LehmerMahler.salemDeg8Branch2Poly
#print axioms LehmerMahler.salemDeg8Branch2Poly
#check @LehmerMahler.salemDeg8Branch2Trace
#print axioms LehmerMahler.salemDeg8Branch2Trace
#check @LehmerMahler.salemDeg8Branch1_sharp
#print axioms LehmerMahler.salemDeg8Branch1_sharp
#check @LehmerMahler.salemDeg8Branch2_sharp
#print axioms LehmerMahler.salemDeg8Branch2_sharp
#check @LehmerMahler.twoBlockPoly
#print axioms LehmerMahler.twoBlockPoly
#check @LehmerMahler.twoBlockPoly_mahlerMeasure_lower_bound
#print axioms LehmerMahler.twoBlockPoly_mahlerMeasure_lower_bound
#check @LehmerMahler.twoBlockPoly_mahlerMeasure_ge_two
#print axioms LehmerMahler.twoBlockPoly_mahlerMeasure_ge_two
#check @LehmerMahler.twoBlockPoly_c2_deg4_cyclotomic
#print axioms LehmerMahler.twoBlockPoly_c2_deg4_cyclotomic

-- === Thematic group 4: LP Collapse & SOS (66 declarations: 56 LPCollapseAndSOS.lean + 10 Defs.lean) ===
#check @LehmerMahler.arcsine_jensen_eq_log_mahlerMeasure
#print axioms LehmerMahler.arcsine_jensen_eq_log_mahlerMeasure
#check @LehmerMahler.arcsine_jensen_nonneg
#print axioms LehmerMahler.arcsine_jensen_nonneg
#check @LehmerMahler.theta_excision_duality
#print axioms LehmerMahler.theta_excision_duality
#check @LehmerMahler.finite_resultant_cone_pos_sup
#print axioms LehmerMahler.finite_resultant_cone_pos_sup
#check @LehmerMahler.finite_resultant_cone_impossibility
#print axioms LehmerMahler.finite_resultant_cone_impossibility
#check @LehmerMahler.cyclotomicTracePoly
#print axioms LehmerMahler.cyclotomicTracePoly
#check @LehmerMahler.cyclotomicTracePoly_natDegree
#print axioms LehmerMahler.cyclotomicTracePoly_natDegree
#check @LehmerMahler.cyclotomicTracePoly_eval_ne_zero_of_two_lt
#print axioms LehmerMahler.cyclotomicTracePoly_eval_ne_zero_of_two_lt
#check @LehmerMahler.lehmerTracePoly_irreducible_zmod2
#print axioms LehmerMahler.lehmerTracePoly_irreducible_zmod2
#check @LehmerMahler.lehmerTracePoly_irreducible_rat
#print axioms LehmerMahler.lehmerTracePoly_irreducible_rat
#check @LehmerMahler.lehmerCompanionMatrix
#print axioms LehmerMahler.lehmerCompanionMatrix
#check @LehmerMahler.lehmerTracePoly_resultant_ge_one
#print axioms LehmerMahler.lehmerTracePoly_resultant_ge_one
#check @LehmerMahler.cyclotomicTracePoly_lehmer_resultant_ge_one
#print axioms LehmerMahler.cyclotomicTracePoly_lehmer_resultant_ge_one
#check @LehmerMahler.universal_d12_continuous_lp_collapse_all_B
#print axioms LehmerMahler.universal_d12_continuous_lp_collapse_all_B
#check @LehmerMahler.universal_d12_lp_bound_all_B
#print axioms LehmerMahler.universal_d12_lp_bound_all_B
#check @LehmerMahler.cyclotomicOrdersB8
#print axioms LehmerMahler.cyclotomicOrdersB8
#check @LehmerMahler.mem_cyclotomicOrdersB8_iff
#print axioms LehmerMahler.mem_cyclotomicOrdersB8_iff
#check @LehmerMahler.polyOfList
#print axioms LehmerMahler.polyOfList
#check @LehmerMahler.psiCoeffsB8
#print axioms LehmerMahler.psiCoeffsB8
#check @LehmerMahler.psiPolyB8_eq_cyclotomicTracePoly
#print axioms LehmerMahler.psiPolyB8_eq_cyclotomicTracePoly
#check @LehmerMahler.evalCleared
#print axioms LehmerMahler.evalCleared
#check @LehmerMahler.prodCleared
#print axioms LehmerMahler.prodCleared
#check @LehmerMahler.universalD12CertNodes
#print axioms LehmerMahler.universalD12CertNodes
#check @LehmerMahler.universalD12CertFullNodes
#print axioms LehmerMahler.universalD12CertFullNodes
#check @LehmerMahler.certCheckPolyB8
#print axioms LehmerMahler.certCheckPolyB8
#check @LehmerMahler.certCheckAllB8
#print axioms LehmerMahler.certCheckAllB8
#check @LehmerMahler.universalD12Cert_weights_and_domain
#print axioms LehmerMahler.universalD12Cert_weights_and_domain
#check @LehmerMahler.universalD12Cert_check_decide
#print axioms LehmerMahler.universalD12Cert_check_decide
#check @LehmerMahler.universalD12Cert_sound_B8
#print axioms LehmerMahler.universalD12Cert_sound_B8
#check @LehmerMahler.universalD12Cert_lp_collapse_B8
#print axioms LehmerMahler.universalD12Cert_lp_collapse_B8
#check @LehmerMahler.singleCopyB1Deg8_cert
#print axioms LehmerMahler.singleCopyB1Deg8_cert
#check @LehmerMahler.singleCopyB1Deg8_lp_collapse
#print axioms LehmerMahler.singleCopyB1Deg8_lp_collapse
#check @LehmerMahler.cyclotomicOrdersB2
#print axioms LehmerMahler.cyclotomicOrdersB2
#check @LehmerMahler.cyclotomicOrdersB4
#print axioms LehmerMahler.cyclotomicOrdersB4
#check @LehmerMahler.cyclotomicOrdersB6
#print axioms LehmerMahler.cyclotomicOrdersB6
#check @LehmerMahler.singleCopyB2Deg16CertNodes
#print axioms LehmerMahler.singleCopyB2Deg16CertNodes
#check @LehmerMahler.singleCopyB4Deg20CertNodes
#print axioms LehmerMahler.singleCopyB4Deg20CertNodes
#check @LehmerMahler.singleCopyB6Deg26CertNodes
#print axioms LehmerMahler.singleCopyB6Deg26CertNodes
#check @LehmerMahler.singleCopyB8Deg50CertNodes
#print axioms LehmerMahler.singleCopyB8Deg50CertNodes
#check @LehmerMahler.mem_cyclotomicOrdersB2_iff
#print axioms LehmerMahler.mem_cyclotomicOrdersB2_iff
#check @LehmerMahler.mem_cyclotomicOrdersB4_iff
#print axioms LehmerMahler.mem_cyclotomicOrdersB4_iff
#check @LehmerMahler.mem_cyclotomicOrdersB6_iff
#print axioms LehmerMahler.mem_cyclotomicOrdersB6_iff
#check @LehmerMahler.singleCopyCertFullNodes
#print axioms LehmerMahler.singleCopyCertFullNodes
#check @LehmerMahler.singleCopyCertCheckPoly
#print axioms LehmerMahler.singleCopyCertCheckPoly
#check @LehmerMahler.singleCopyCertCheckAll
#print axioms LehmerMahler.singleCopyCertCheckAll
#check @LehmerMahler.singleCopyB2Deg16Cert_weights_and_domain
#print axioms LehmerMahler.singleCopyB2Deg16Cert_weights_and_domain
#check @LehmerMahler.singleCopyB2Deg16Cert_check_decide
#print axioms LehmerMahler.singleCopyB2Deg16Cert_check_decide
#check @LehmerMahler.singleCopyB2Deg16Cert_sound
#print axioms LehmerMahler.singleCopyB2Deg16Cert_sound
#check @LehmerMahler.singleCopyB2Deg16_lp_collapse
#print axioms LehmerMahler.singleCopyB2Deg16_lp_collapse
#check @LehmerMahler.singleCopyB4Deg20Cert_weights_and_domain
#print axioms LehmerMahler.singleCopyB4Deg20Cert_weights_and_domain
#check @LehmerMahler.singleCopyB4Deg20Cert_check_decide
#print axioms LehmerMahler.singleCopyB4Deg20Cert_check_decide
#check @LehmerMahler.singleCopyB4Deg20Cert_sound
#print axioms LehmerMahler.singleCopyB4Deg20Cert_sound
#check @LehmerMahler.singleCopyB4Deg20_lp_collapse
#print axioms LehmerMahler.singleCopyB4Deg20_lp_collapse
#check @LehmerMahler.singleCopyB6Deg26Cert_weights_and_domain
#print axioms LehmerMahler.singleCopyB6Deg26Cert_weights_and_domain
#check @LehmerMahler.singleCopyB6Deg26Cert_check_decide
#print axioms LehmerMahler.singleCopyB6Deg26Cert_check_decide
#check @LehmerMahler.singleCopyB6Deg26Cert_sound
#print axioms LehmerMahler.singleCopyB6Deg26Cert_sound
#check @LehmerMahler.singleCopyB6Deg26_lp_collapse
#print axioms LehmerMahler.singleCopyB6Deg26_lp_collapse
#check @LehmerMahler.singleCopyB8Deg50Cert_weights_and_domain
#print axioms LehmerMahler.singleCopyB8Deg50Cert_weights_and_domain
#check @LehmerMahler.singleCopyB8Deg50Cert_check_decide
#print axioms LehmerMahler.singleCopyB8Deg50Cert_check_decide
#check @LehmerMahler.singleCopyB8Deg50Cert_sound
#print axioms LehmerMahler.singleCopyB8Deg50Cert_sound
#check @LehmerMahler.singleCopyB8Deg50_lp_collapse
#print axioms LehmerMahler.singleCopyB8Deg50_lp_collapse
#check @LehmerMahler.sos_deg8_poly_identity
#print axioms LehmerMahler.sos_deg8_poly_identity
#check @LehmerMahler.sos_deg8_real_bound
#print axioms LehmerMahler.sos_deg8_real_bound
#check @LehmerMahler.sos_deg8_rational_clearance
#print axioms LehmerMahler.sos_deg8_rational_clearance
#check @LehmerMahler.deg8_salem_mahlerMeasure_gt_six_fifths
#print axioms LehmerMahler.deg8_salem_mahlerMeasure_gt_six_fifths
#check @LehmerMahler.deg8_barrier_crossing
#print axioms LehmerMahler.deg8_barrier_crossing

-- === Thematic group 5: Smyth's theorem (56 declarations: 21 SmythKernel.lean + 35 Smyth.lean) ===
#check @LehmerMahler.Smyth.k1
#print axioms LehmerMahler.Smyth.k1
#check @LehmerMahler.Smyth.schur3
#print axioms LehmerMahler.Smyth.schur3
#check @LehmerMahler.Smyth.caseA_fin
#print axioms LehmerMahler.Smyth.caseA_fin
#check @LehmerMahler.Smyth.caseA_arith
#print axioms LehmerMahler.Smyth.caseA_arith
#check @LehmerMahler.Smyth.a_step
#print axioms LehmerMahler.Smyth.a_step
#check @LehmerMahler.Smyth.fin_a2
#print axioms LehmerMahler.Smyth.fin_a2
#check @LehmerMahler.Smyth.b_step
#print axioms LehmerMahler.Smyth.b_step
#check @LehmerMahler.Smyth.fin_b2
#print axioms LehmerMahler.Smyth.fin_b2
#check @LehmerMahler.Smyth.caseB_arith
#print axioms LehmerMahler.Smyth.caseB_arith
#check @LehmerMahler.Smyth.int_cast_ge_one_or_le
#print axioms LehmerMahler.Smyth.int_cast_ge_one_or_le
#check @LehmerMahler.Smyth.int_cast_pm_one
#print axioms LehmerMahler.Smyth.int_cast_pm_one
#check @LehmerMahler.Smyth.int_cast_ge_one_or_nonpos
#print axioms LehmerMahler.Smyth.int_cast_ge_one_or_nonpos
#check @LehmerMahler.Smyth.Compress
#print axioms LehmerMahler.Smyth.Compress
#check @LehmerMahler.Smyth.Compress.two
#print axioms LehmerMahler.Smyth.Compress.two
#check @LehmerMahler.Smyth.Compress.three
#print axioms LehmerMahler.Smyth.Compress.three
#check @LehmerMahler.Smyth.Compress.four
#print axioms LehmerMahler.Smyth.Compress.four
#check @LehmerMahler.Smyth.sum_range_support
#print axioms LehmerMahler.Smyth.sum_range_support
#check @LehmerMahler.Smyth.core_seq
#print axioms LehmerMahler.Smyth.core_seq
#check @LehmerMahler.Smyth.IsContrR
#print axioms LehmerMahler.Smyth.IsContrR
#check @LehmerMahler.Smyth.IsContrR.compress
#print axioms LehmerMahler.Smyth.IsContrR.compress
#check @LehmerMahler.Smyth.core
#print axioms LehmerMahler.Smyth.core
#check @LehmerMahler.Smyth.IsContr
#print axioms LehmerMahler.Smyth.IsContr
#check @LehmerMahler.Smyth.isContr_one
#print axioms LehmerMahler.Smyth.isContr_one
#check @LehmerMahler.Smyth.IsContr.mul
#print axioms LehmerMahler.Smyth.IsContr.mul
#check @LehmerMahler.Smyth.isContr_C
#print axioms LehmerMahler.Smyth.isContr_C
#check @LehmerMahler.Smyth.coeff_zero_num
#print axioms LehmerMahler.Smyth.coeff_zero_num
#check @LehmerMahler.Smyth.coeff_succ_num
#print axioms LehmerMahler.Smyth.coeff_succ_num
#check @LehmerMahler.Smyth.coeff_zero_den
#print axioms LehmerMahler.Smyth.coeff_zero_den
#check @LehmerMahler.Smyth.coeff_succ_den
#print axioms LehmerMahler.Smyth.coeff_succ_den
#check @LehmerMahler.Smyth.constantCoeff_den
#print axioms LehmerMahler.Smyth.constantCoeff_den
#check @LehmerMahler.Smyth.constantCoeff_num
#print axioms LehmerMahler.Smyth.constantCoeff_num
#check @LehmerMahler.Smyth.normSq_tele
#print axioms LehmerMahler.Smyth.normSq_tele
#check @LehmerMahler.Smyth.telescope
#print axioms LehmerMahler.Smyth.telescope
#check @LehmerMahler.Smyth.isContr_blaschke
#print axioms LehmerMahler.Smyth.isContr_blaschke
#check @LehmerMahler.Smyth.isContr_blaschke_inv
#print axioms LehmerMahler.Smyth.isContr_blaschke_inv
#check @LehmerMahler.Smyth.factor_step_le
#print axioms LehmerMahler.Smyth.factor_step_le
#check @LehmerMahler.Smyth.factor_step_gt
#print axioms LehmerMahler.Smyth.factor_step_gt
#check @LehmerMahler.Smyth.exists_factor
#print axioms LehmerMahler.Smyth.exists_factor
#check @LehmerMahler.Smyth.reSeries
#print axioms LehmerMahler.Smyth.reSeries
#check @LehmerMahler.Smyth.coeff_reSeries
#print axioms LehmerMahler.Smyth.coeff_reSeries
#check @LehmerMahler.Smyth.constantCoeff_reSeries
#print axioms LehmerMahler.Smyth.constantCoeff_reSeries
#check @LehmerMahler.Smyth.IsContr.re
#print axioms LehmerMahler.Smyth.IsContr.re
#check @LehmerMahler.Smyth.reSeries_intMap_mul
#print axioms LehmerMahler.Smyth.reSeries_intMap_mul
#check @LehmerMahler.Smyth.reverse_X_sub_C
#print axioms LehmerMahler.Smyth.reverse_X_sub_C
#check @LehmerMahler.Smyth.reverse_prod_X_sub_C
#print axioms LehmerMahler.Smyth.reverse_prod_X_sub_C
#check @LehmerMahler.Smyth.coe_prod_num
#print axioms LehmerMahler.Smyth.coe_prod_num
#check @LehmerMahler.Smyth.coe_prod_den
#print axioms LehmerMahler.Smyth.coe_prod_den
#check @LehmerMahler.Smyth.two_le_abs_cast
#print axioms LehmerMahler.Smyth.two_le_abs_cast
#check @LehmerMahler.Smyth.exists_real_factor
#print axioms LehmerMahler.Smyth.exists_real_factor
#check @LehmerMahler.Smyth.bound_of_unit_ends
#print axioms LehmerMahler.Smyth.bound_of_unit_ends
#check @LehmerMahler.smyth_theorem
#print axioms LehmerMahler.smyth_theorem
#check @LehmerMahler.trinomial_mahlerMeasure_barrier_unconditional
#print axioms LehmerMahler.trinomial_mahlerMeasure_barrier_unconditional
#check @LehmerMahler.quadrinomial_equal_inner_barrier_unconditional
#print axioms LehmerMahler.quadrinomial_equal_inner_barrier_unconditional
#check @LehmerMahler.quadrinomial_height1_barrier_unconditional
#print axioms LehmerMahler.quadrinomial_height1_barrier_unconditional
#check @LehmerMahler.self_inversive_below_theta0_unconditional
#print axioms LehmerMahler.self_inversive_below_theta0_unconditional
#check @LehmerMahler.prefilter_gcd_sound_unconditional
#print axioms LehmerMahler.prefilter_gcd_sound_unconditional
