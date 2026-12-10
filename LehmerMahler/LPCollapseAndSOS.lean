/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LehmerMahler.Mod8SalemAndTwoBlock
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.Compact

import Mathlib.Tactic

/-!
# LehmerMahler.LPCollapseAndSOS

Pure-kernel formalization of equilibrium duality, universal `d = 12` continuous
cyclotomic resultant-LP collapse, and exact `d = 8` SOS barrier crossing:
- **Theorem 3A (`arcsine_jensen_eq_log_mahlerMeasure`, `theta_excision_duality`,
  `finite_resultant_cone_pos_sup`, `finite_resultant_cone_impossibility`):**
  Constructive Arcsine-Jensen equilibrium duality and explicit `θ`-excision on `[0, π]`,
  establishing an obstruction to the continuous relaxation using nonnegative weighted
  log-resultants for `M(P) ≥ 1 + η` (`η > 0`): for each large `m` and weight vector `c`,
  it gives a real trace configuration `(γ, u)` with no integrality or algebraic-conjugacy requirement.
- **Theorem 3B (`lehmerTracePoly_irreducible_rat`, `lehmerTracePoly_resultant_ge_one`,
  `universal_d12_continuous_lp_collapse_all_B`, `universal_d12_lp_bound_all_B`,
  `mem_cyclotomicOrdersB8_iff`, `psiPolyB8_eq_cyclotomicTracePoly`,
  `universalD12Cert_check_decide`, `universalD12Cert_sound_B8`,
  `universalD12Cert_lp_collapse_B8`, `singleCopyB1Deg8_cert`,
  `singleCopyB1Deg8_lp_collapse`, `singleCopyB2Deg16_lp_collapse`,
  `singleCopyB4Deg20_lp_collapse`, `singleCopyB6Deg26_lp_collapse`,
  `singleCopyB8Deg50_lp_collapse`):**
  Universal `d = 12` (`m - 1 = 5`) collapse of the continuous blind cyclotomic
  resultant LP strictly below `Ω₀` across **every** nonempty finite positive order set
  (including every `B_B` with `B ≥ 1`), together with pure-kernel `decide` certification (zero
  `native_decide`, zero `set_option`) of the 16-node `N = 12` (`∑ p_k = 60`) rational Farkas
  certificate at `γ_sub = 2026417/1000000` across all 18 verified cyclotomic basis
  polynomials up to `B = 8` (`φ(n) ≤ 8`), plus the single-copy (`N = 1`) pure-kernel
  degree bounds for `B = 1` (`d = 8`, node `u₁ = -41/30`), `B = 2` (`d = 16`),
  `B = 4` (`d = 20`), `B = 6` (`d = 26`), and `B = 8` (`d = 50`).
- **Theorem 3C (`sos_deg8_poly_identity`, `sos_deg8_real_bound`,
  `sos_deg8_rational_clearance`, `deg8_salem_mahlerMeasure_gt_six_fifths`,
  `deg8_barrier_crossing`):**
  Exact polynomial SOS identity `27 - (2 - u)^3 (2 + u) = (u + 1)^2 ((u - 3)^2 + 2)`
  combined with Theorem 2A's mod-4 congruence, proving unconditionally that every
  integer polynomial `P` satisfying `2 ≤ |P.leadingCoeff|` (any degree) or one of
  the four signed/reflected normalized degree-8 Salem alternatives
  (`IsNormalizedSalemPoly P 4`, `IsNormalizedSalemPoly (-P) 4`,
  `IsNormalizedSalemPoly (P.comp (-X)) 4`, or `IsNormalizedSalemPoly ((-P).comp (-X)) 4`)
  satisfies `M(P) > 6 / 5 > Ω₀`, strictly crossing the `d = 8` (`B = 1`) blind-LP
  barrier.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators Real
open Polynomial Complex MeasureTheory Real

namespace LehmerMahler

/-! ## Theorem 3A: Constructive Arcsine-Jensen Equilibrium Duality & `θ`-Excision -/

private lemma map_ne_zero_of_int {R : Type*} [Ring R] [CharZero R] {P : Polynomial ℤ} (hP : P ≠ 0) :
    P.map (Int.castRingHom R) ≠ 0 :=
  fun h => hP (Polynomial.map_injective (Int.castRingHom R) Int.cast_injective (by simpa using h))

private lemma recipFromTrace_ne_zero_of_ne {m : ℕ} {Ψ : Polynomial ℤ}
    (hdeg : Ψ.natDegree = m) (hΨ : Ψ ≠ 0) :
    recipFromTrace m Ψ ≠ 0 := by
  intro h0
  have hlc := recipFromTrace_leadingCoeff hdeg hΨ
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  exact Polynomial.leadingCoeff_ne_zero.mpr hΨ hlc.symm

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hab : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsb : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hab hsb hs0 (le_trans ha0 hab)

private lemma recipFromTrace_norm_circle (Ψ : Polynomial ℤ) (θ : ℝ) :
    ‖aeval (circleMap 0 1 θ) (recipFromTrace Ψ.natDegree Ψ)‖ =
      |aeval (2 * Real.cos θ) Ψ| := by
  set z : ℂ := circleMap 0 1 θ
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
  rw [recipFromTrace_aeval Ψ.natDegree Ψ le_rfl hz0, norm_mul, norm_pow, hz_norm, one_pow, one_mul]
  have hsum : z + z⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
    have hz_eq : z = Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [z, circleMap]
    rw [hz_eq, ← Complex.exp_neg]
    have hneg : -((θ : ℂ) * Complex.I) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [hneg]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.ofReal_re]
      ring
    · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.ofReal_im]
      ring
  rw [hsum]
  have hcast : aeval (((2 * Real.cos θ : ℝ) : ℂ)) Ψ = ((aeval (2 * Real.cos θ) Ψ : ℝ) : ℂ) := by
    have h1 : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
      RingHom.ext_int _ _
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [← h1, ← Polynomial.map_map, Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ (Ψ.map (algebraMap ℤ ℝ)) (RingHom.id ℝ) Complex.ofRealHom
      (2 * Real.cos θ)).symm
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

private lemma arcsine_integrableOn_Icc (Ψ : Polynomial ℤ) :
    IntegrableOn (fun θ : ℝ => Real.log |aeval (2 * Real.cos θ) Ψ|) (Set.Icc (0 : ℝ) π) volume := by
  set R : Polynomial ℤ := recipFromTrace Ψ.natDegree Ψ
  have hfun : (fun θ : ℝ => Real.log |aeval (2 * Real.cos θ) Ψ|) =
      (fun θ : ℝ => Real.log ‖(R.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖) := by
    ext θ
    rw [← recipFromTrace_norm_circle Ψ θ]
    simp [R, Polynomial.aeval_def, Polynomial.eval_map]
  rw [hfun]
  have hint2pi : IntervalIntegrable
      (fun θ : ℝ => Real.log ‖(R.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖) volume 0 (2 * π) :=
    ((AnalyticOnNhd.eval_polynomial (R.map (Int.castRingHom ℂ))).mono
      (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  have hintpi : IntervalIntegrable
      (fun θ : ℝ => Real.log ‖(R.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖) volume 0 π :=
    hint2pi.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
      (Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩)))
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt Real.pi_pos)] at hintpi
  exact hintpi

/-- **Theorem 3A (Part 1 — Arcsine-Jensen Equilibrium Identity):**
For every nonzero integer trace polynomial `Ψ`, the arcsine equilibrium integral of
`log |Ψ(u)|` on `[-2, 2]` (parameterized by `u = 2 cos θ`, `θ ∈ [0, π]`) equals
`log M(R)` for `R(z) = z^(deg Ψ) Ψ(z + z⁻¹)`, and is therefore nonnegative. -/
theorem arcsine_jensen_eq_log_mahlerMeasure {Ψ : Polynomial ℤ} (hΨ : Ψ ≠ 0) :
    (1 / π) * ∫ θ in (0 : ℝ)..π, Real.log |aeval (2 * Real.cos θ) Ψ| =
      Real.log (mahlerMeasure (recipFromTrace Ψ.natDegree Ψ)) := by
  set R : Polynomial ℤ := recipFromTrace Ψ.natDegree Ψ
  have hRne : R ≠ 0 := recipFromTrace_ne_zero_of_ne rfl hΨ
  rw [log_mahlerMeasure_eq_circleAverage hRne, Real.circleAverage_def, smul_eq_mul]
  have hfun : (fun θ : ℝ => Real.log ‖aeval (circleMap 0 1 θ) R‖) =
      (fun θ : ℝ => Real.log |aeval (2 * Real.cos θ) Ψ|) := by
    ext θ; rw [recipFromTrace_norm_circle Ψ θ]
  rw [hfun]
  set g : ℝ → ℝ := fun θ => Real.log |aeval (2 * Real.cos θ) Ψ|
  have hint2pi : IntervalIntegrable g volume 0 (2 * π) := by
    have hmap : g = fun θ => Real.log ‖(R.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖ := by
      ext θ
      simp only [g]
      rw [← recipFromTrace_norm_circle Ψ θ]
      simp [R, Polynomial.aeval_def, Polynomial.eval_map]
    rw [hmap]
    exact ((AnalyticOnNhd.eval_polynomial (R.map (Int.castRingHom ℂ))).mono
      (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  have h0pi : IntervalIntegrable g volume 0 π :=
    hint2pi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩)))
  have hpi2pi : IntervalIntegrable g volume π (2 * π) :=
    hint2pi.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩))
      Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals h0pi hpi2pi]
  have hsym : ∫ θ in π..(2 * π), g θ = ∫ θ in (0 : ℝ)..π, g θ := by
    have hsub := intervalIntegral.integral_comp_sub_left g (2 * π) (a := (0 : ℝ)) (b := π)
    have h2sub : 2 * π - π = π := by ring
    have h2sub0 : 2 * π - 0 = 2 * π := by ring
    rw [h2sub, h2sub0] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [g, Real.cos_two_pi_sub]
  rw [hsym]
  have hpi0 : π ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi0]
  ring

/-- Corollary of Theorem 3A (Part 1): the arcsine equilibrium integral is nonnegative. -/
theorem arcsine_jensen_nonneg {Ψ : Polynomial ℤ} (hΨ : Ψ ≠ 0) :
    0 ≤ (1 / π) * ∫ θ in (0 : ℝ)..π, Real.log |aeval (2 * Real.cos θ) Ψ| := by
  rw [arcsine_jensen_eq_log_mahlerMeasure hΨ]
  exact Real.log_nonneg (mahlerMeasure_ge_one (recipFromTrace_ne_zero_of_ne rfl hΨ))

/-- Unconditional helper: if a nonconstant integer trace polynomial `Ψ` has no root in
`[-2, 2]`, then `M(recipFromTrace (deg Ψ) Ψ) > 1` (hence `log M > 0`). -/
private lemma log_mahlerMeasure_recipFromTrace_pos_of_no_roots_Icc {Ψ : Polynomial ℤ}
    (hdeg : 1 ≤ Ψ.natDegree) (hno : ∀ θ ∈ Set.Icc (0 : ℝ) π, aeval (2 * Real.cos θ) Ψ ≠ 0) :
    0 < Real.log (mahlerMeasure (recipFromTrace Ψ.natDegree Ψ)) := by
  set R : Polynomial ℤ := recipFromTrace Ψ.natDegree Ψ
  have hΨne : Ψ ≠ 0 := fun h => by simp [h] at hdeg
  have hRne : R ≠ 0 := recipFromTrace_ne_zero_of_ne rfl hΨne
  have hRdeg : R.natDegree = 2 * Ψ.natDegree := recipFromTrace_natDegree rfl hΨne
  have hRrec : IsSelfRecip R := recipFromTrace_isSelfRecip rfl hΨne
  have hRC_ne : R.map (Int.castRingHom ℂ) ≠ 0 := map_ne_zero_of_int hRne
  have hRC_deg : (R.map (Int.castRingHom ℂ)).natDegree = 2 * Ψ.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hRdeg]
  have hRC_pos : 0 < (R.map (Int.castRingHom ℂ)).degree := by
    rw [Polynomial.degree_eq_natDegree hRC_ne, hRC_deg]
    exact_mod_cast (by omega : 0 < 2 * Ψ.natDegree)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (R.map (Int.castRingHom ℂ)) (ne_of_gt hRC_pos)
  have hr_aeval : aeval r R = 0 := by
    simpa [Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hr
  have hR0 : R.coeff 0 ≠ 0 := by
    have htop : (recipPoly R).coeff R.natDegree = R.coeff 0 := by
      simp [recipPoly, Polynomial.coeff_reverse]
    rw [hRrec] at htop
    rw [← htop]
    exact Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hr0 : r ≠ 0 := by
    intro h0
    rw [Polynomial.IsRoot.def, h0, ← Polynomial.coeff_zero_eq_eval_zero] at hr
    have : ((R.coeff 0 : ℤ) : ℂ) = 0 := by
      simpa [Polynomial.coeff_map] using hr
    exact hR0 (Int.cast_eq_zero.mp this)
  have hnorm_ne1 : ‖r‖ ≠ 1 := by
    intro h1
    have hr_polar : ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π), r = circleMap 0 1 θ := by
      set α : ℝ := Complex.arg r
      have harg_eq : r = Complex.exp ((α : ℂ) * Complex.I) := by
        have := Complex.norm_mul_exp_arg_mul_I r
        rw [h1, Complex.ofReal_one, one_mul] at this
        exact this.symm
      by_cases hnonneg : 0 ≤ α
      · refine ⟨α, ⟨hnonneg, by linarith [Complex.arg_le_pi r, Real.pi_pos]⟩, ?_⟩
        simpa [circleMap] using harg_eq
      · push Not at hnonneg
        refine ⟨α + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg r], by linarith [Real.pi_pos]⟩, ?_⟩
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add,
          Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (2 * (π : ℂ) * Complex.I) = 1 := by
          simpa [mul_assoc] using Complex.exp_two_pi_mul_I
        rw [h2pi, mul_one]
        exact harg_eq
    obtain ⟨θ, hθ, rfl⟩ := hr_polar
    have hzero : |aeval (2 * Real.cos θ) Ψ| = 0 := by
      rw [← recipFromTrace_norm_circle Ψ θ, hr_aeval, norm_zero]
    have hval0 : aeval (2 * Real.cos θ) Ψ = 0 := abs_eq_zero.mp hzero
    by_cases hle : θ ≤ π
    · exact hno θ ⟨hθ.1, hle⟩ hval0
    · push Not at hle
      have hmem : 2 * π - θ ∈ Set.Icc (0 : ℝ) π := ⟨by linarith [hθ.2], by linarith⟩
      rw [← Real.cos_two_pi_sub θ] at hval0
      exact hno (2 * π - θ) hmem hval0
  have hgt1 : 1 < mahlerMeasure R := by
    rcases lt_or_gt_of_ne hnorm_ne1 with hlt | hgt
    · have hinv_root : aeval r⁻¹ R = 0 := by
        have hrec_ev := recipPoly_aeval_inv R hr0
        rw [hRrec] at hrec_ev
        have : aeval r⁻¹ R = (r ^ R.natDegree)⁻¹ * aeval r R := by
          rw [hrec_ev, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr0), one_mul]
        rw [this, hr_aeval, mul_zero]
      have hle := mahlerMeasure_root_le hRne hinv_root
      have hinv_gt : 1 < ‖r⁻¹‖ := by
        rw [norm_inv]
        exact one_lt_inv₀ (norm_pos_iff.mpr hr0) |>.mpr hlt
      exact lt_of_lt_of_le hinv_gt (le_trans (le_max_right 1 ‖r⁻¹‖) hle)
    · exact lt_of_lt_of_le hgt (le_trans (le_max_right 1 ‖r‖) (mahlerMeasure_root_le hRne hr_aeval))
  exact Real.log_pos hgt1

/-- Unconditional helper: Lipschitz bound for `θ ↦ aeval (2 * cos θ) Ψ` on `ℝ`. -/
private lemma exists_lipschitz_cos_eval (Ψ : Polynomial ℤ) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ θ₁ θ₂ : ℝ, |aeval (2 * Real.cos θ₁) Ψ - aeval (2 * Real.cos θ₂) Ψ| ≤ L * |θ₁ - θ₂| := by
  set Pℝ : Polynomial ℝ := Ψ.map (Int.castRingHom ℝ)
  have hpoly_lip : ∃ C : ℝ, 1 ≤ C ∧
      ∀ u v : ℝ, u ∈ Set.Icc (-2 : ℝ) 2 → v ∈ Set.Icc (-2 : ℝ) 2 →
        |Pℝ.eval u - Pℝ.eval v| ≤ C * |u - v| := by
    have hcont : ContinuousOn (fun t : ℝ => |Pℝ.derivative.eval t|) (Set.Icc (-2 : ℝ) 2) :=
      (Pℝ.derivative.continuous.abs).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max 1 M, le_max_left 1 M, ?_⟩
    intro u v hu hv
    have hderiv : ∀ x ∈ Set.Icc (-2 : ℝ) 2,
        HasDerivAt (fun t : ℝ => Pℝ.eval t) (Pℝ.derivative.eval x) x :=
      fun x _ => Pℝ.hasDerivAt x
    have hbd : ∀ x ∈ Set.Icc (-2 : ℝ) 2, ‖Pℝ.derivative.eval x‖ ≤ max 1 M := by
      intro x hx
      have hxM := hM x hx
      rw [Real.norm_eq_abs, abs_abs] at hxM
      exact le_trans (by simpa [Real.norm_eq_abs] using hxM) (le_max_right 1 M)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hderiv x hx).hasDerivWithinAt) hbd (convex_Icc (-2 : ℝ) 2) hv hu
    simpa [Real.norm_eq_abs] using hmvt
  obtain ⟨C, hC1, hClip⟩ := hpoly_lip
  refine ⟨2 * C, by linarith, fun θ₁ θ₂ => ?_⟩
  have h1 : 2 * Real.cos θ₁ ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨by linarith [Real.neg_one_le_cos θ₁], by linarith [Real.cos_le_one θ₁]⟩
  have h2 : 2 * Real.cos θ₂ ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨by linarith [Real.neg_one_le_cos θ₂], by linarith [Real.cos_le_one θ₂]⟩
  have hev : ∀ θ : ℝ, aeval (2 * Real.cos θ) Ψ = Pℝ.eval (2 * Real.cos θ) := by
    intro θ; simp [Pℝ, Polynomial.aeval_def, Polynomial.eval_map]
  rw [hev θ₁, hev θ₂]
  have hcos : |Real.cos θ₁ - Real.cos θ₂| ≤ |θ₁ - θ₂| := by
    have := Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
    simpa [Real.dist_eq] using this
  have hsub : |2 * Real.cos θ₁ - 2 * Real.cos θ₂| = 2 * |Real.cos θ₁ - Real.cos θ₂| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |Pℝ.eval (2 * Real.cos θ₁) - Pℝ.eval (2 * Real.cos θ₂)|
      ≤ C * |2 * Real.cos θ₁ - 2 * Real.cos θ₂| := hClip _ _ h1 h2
    _ = 2 * C * |Real.cos θ₁ - Real.cos θ₂| := by rw [hsub]; ring
    _ ≤ 2 * C * |θ₁ - θ₂| := mul_le_mul_of_nonneg_left hcos (by linarith)

/-- Unconditional helper: uniform upper bound `M ≥ 1` for `|aeval (2 * cos θ) Ψ|`. -/
private lemma exists_upper_bound_cos_eval (Ψ : Polynomial ℤ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ θ : ℝ, |aeval (2 * Real.cos θ) Ψ| ≤ M := by
  set Pℝ : Polynomial ℝ := Ψ.map (Int.castRingHom ℝ)
  have hcont : ContinuousOn (fun u : ℝ => |Pℝ.eval u|) (Set.Icc (-2 : ℝ) 2) :=
    (Pℝ.continuous.abs).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 1 B, le_max_left 1 B, fun θ => ?_⟩
  have hu : 2 * Real.cos θ ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
  have h1 := hB (2 * Real.cos θ) hu
  rw [Real.norm_eq_abs, abs_abs] at h1
  have hev : aeval (2 * Real.cos θ) Ψ = Pℝ.eval (2 * Real.cos θ) := by
    simp [Pℝ, Polynomial.aeval_def, Polynomial.eval_map]
  rw [hev]
  exact le_trans h1 (le_max_right 1 B)

/-- **Theorem 3A (Part 2 — Constructive `θ`-Excision Equilibrium Duality):**
For any finite nonempty family `Ψs : Fin J → Polynomial ℤ` of nonconstant integer
trace polynomials, there exist explicit `δ > 0`, `κ > 0`, and a compact measurable
excised set `E ⊆ Set.Icc δ (π - δ) ⊂ (0, π)` of positive Lebesgue measure such that:
1. every `Ψs j` is strictly nonzero at `2 cos θ` for all `θ ∈ E`, and
2. `(1 / (volume E).toReal) * ∫ θ in E, Real.log |aeval (2 * cos θ) (Ψs j)| ≥ κ`
   simultaneously for all `j : Fin J`. -/
theorem theta_excision_duality {J : ℕ} (hJ : 1 ≤ J) (Ψs : Fin J → Polynomial ℤ)
    (hdeg : ∀ j : Fin J, 1 ≤ (Ψs j).natDegree) :
    ∃ (δ κ : ℝ) (E : Set ℝ),
      0 < δ ∧ 0 < κ ∧ IsCompact E ∧ MeasurableSet E ∧
      E ⊆ Set.Icc δ (π - δ) ∧
      0 < (volume E).toReal ∧
      (∀ θ ∈ E, ∀ j : Fin J, aeval (2 * Real.cos θ) (Ψs j) ≠ 0) ∧
      (∀ j : Fin J, κ ≤ (1 / (volume E).toReal) * ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) := by
  have hΨne : ∀ j : Fin J, Ψs j ≠ 0 := fun j h => by have := hdeg j; simp [h] at this
  -- Collect all zeros of all Ψs j on [0, π], plus the endpoints {0, π}
  have hfin_j : ∀ j : Fin J, ({θ ∈ Set.Icc (0 : ℝ) π | aeval (2 * Real.cos θ) (Ψs j) = 0}).Finite := by
    intro j
    have hPne : (Ψs j).map (Int.castRingHom ℝ) ≠ 0 := map_ne_zero_of_int (hΨne j)
    have hroots : ({u : ℝ | ((Ψs j).map (Int.castRingHom ℝ)).IsRoot u}).Finite :=
      Polynomial.finite_setOfPred_isRoot hPne
    have hinj : Set.InjOn (fun θ : ℝ => 2 * Real.cos θ) (Set.Icc (0 : ℝ) π) := by
      intro x hx y hy hxy
      exact Real.injOn_cos hx hy (by linarith)
    refine Set.Finite.of_finite_image (f := fun θ : ℝ => 2 * Real.cos θ) ?_
      (hinj.mono fun θ hθ => hθ.1)
    refine hroots.subset ?_
    rintro u ⟨θ, hθ, rfl⟩
    simpa [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hθ.2
  have hS_fin : (({0, π} : Set ℝ) ∪ ⋃ j : Fin J,
      {θ ∈ Set.Icc (0 : ℝ) π | aeval (2 * Real.cos θ) (Ψs j) = 0}).Finite :=
    ((Set.finite_singleton (0 : ℝ)).union (Set.finite_singleton π)).union
      (Set.finite_iUnion hfin_j)
  set ΘZ : Finset ℝ := hS_fin.toFinset
  have h0_mem : (0 : ℝ) ∈ ΘZ := hS_fin.mem_toFinset.mpr (Or.inl (Or.inl rfl))
  have hpi_mem : π ∈ ΘZ := hS_fin.mem_toFinset.mpr (Or.inl (Or.inr rfl))
  have hroot_mem : ∀ j : Fin J, ∀ θ ∈ Set.Icc (0 : ℝ) π, aeval (2 * Real.cos θ) (Ψs j) = 0 → θ ∈ ΘZ :=
    fun j θ hI hz => hS_fin.mem_toFinset.mpr (Or.inr (Set.mem_iUnion.mpr ⟨j, hI, hz⟩))
  -- Per-j positive excision threshold δ_j
  have hper_j : ∀ j : Fin J, ∃ δj > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δj →
      let Bδ : Set ℝ := ⋃ r ∈ ΘZ, Set.Ioo (r - δ) (r + δ)
      let Eδ : Set ℝ := Set.Icc (0 : ℝ) π \ Bδ
      0 < ∫ θ in Eδ, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
    intro j
    obtain ⟨Mj, hMj1, hMj⟩ := exists_upper_bound_cos_eval (Ψs j)
    have hlogMj_nn : 0 ≤ Real.log Mj := Real.log_nonneg hMj1
    have hIntIcc : IntegrableOn (fun θ : ℝ => Real.log |aeval (2 * Real.cos θ) (Ψs j)|)
        (Set.Icc (0 : ℝ) π) volume := arcsine_integrableOn_Icc (Ψs j)
    have htotal : ∫ θ in Set.Icc (0 : ℝ) π, Real.log |aeval (2 * Real.cos θ) (Ψs j)| =
        π * Real.log (mahlerMeasure (recipFromTrace (Ψs j).natDegree (Ψs j))) := by
      have h1 := arcsine_jensen_eq_log_mahlerMeasure (hΨne j)
      have h2 : ∫ θ in (0 : ℝ)..π, Real.log |aeval (2 * Real.cos θ) (Ψs j)| =
          ∫ θ in Set.Icc (0 : ℝ) π, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
        rw [intervalIntegral.integral_of_le (le_of_lt Real.pi_pos),
          MeasureTheory.integral_Icc_eq_integral_Ioc]
      rw [h2] at h1
      have hpi0 : π ≠ 0 := ne_of_gt Real.pi_pos
      calc ∫ θ in Set.Icc (0 : ℝ) π, Real.log |aeval (2 * Real.cos θ) (Ψs j)|
          = π * ((1 / π) * ∫ θ in Set.Icc (0 : ℝ) π, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) := by
              field_simp [hpi0]
        _ = π * Real.log (mahlerMeasure (recipFromTrace (Ψs j).natDegree (Ψs j))) := by rw [h1]
    -- Helper: measure of Bδ is ≤ 2 * ΘZ.card * δ
    have hvolB : ∀ δ : ℝ, 0 < δ →
        (volume (Set.Icc (0 : ℝ) π ∩ ⋃ r ∈ ΘZ, Set.Ioo (r - δ) (r + δ))).toReal ≤
          2 * (ΘZ.card : ℝ) * δ := by
      intro δ hδ
      have hsub : Set.Icc (0 : ℝ) π ∩ (⋃ r ∈ ΘZ, Set.Ioo (r - δ) (r + δ)) ⊆
          ⋃ r ∈ ΘZ, Set.Ioo (r - δ) (r + δ) := Set.inter_subset_right
      have hle1 : volume (Set.Icc (0 : ℝ) π ∩ ⋃ r ∈ ΘZ, Set.Ioo (r - δ) (r + δ)) ≤
          ∑ r ∈ ΘZ, volume (Set.Ioo (r - δ) (r + δ)) :=
        le_trans (measure_mono hsub) (MeasureTheory.measure_biUnion_finset_le _ _)
      have hsum : ∑ r ∈ ΘZ, volume (Set.Ioo (r - δ) (r + δ)) =
          ENNReal.ofReal (2 * (ΘZ.card : ℝ) * δ) := by
        have hterm : ∀ r ∈ ΘZ, volume (Set.Ioo (r - δ) (r + δ)) = ENNReal.ofReal (2 * δ) := by
          intro r _
          rw [Real.volume_Ioo]
          congr 1; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [hsum] at hle1
      have hfin : ENNReal.ofReal (2 * (ΘZ.card : ℝ) * δ) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hle2 := ENNReal.toReal_mono hfin hle1
      rwa [ENNReal.toReal_ofReal (by positivity)] at hle2
    -- Split by whether Ψs j has a root on [0, π]
    by_cases hhas : ∃ θ₀ ∈ Set.Icc (0 : ℝ) π, aeval (2 * Real.cos θ₀) (Ψs j) = 0
    · -- Case 2: Ψs j has a root θ₀ ∈ [0, π]
      obtain ⟨θ₀, hθ₀I, hθ₀z⟩ := hhas
      obtain ⟨Lj, hLj1, hLj⟩ := exists_lipschitz_cos_eval (Ψs j)
      have hLj_pos : 0 < Lj := by linarith
      set C0 : ℝ := 2 * (ΘZ.card : ℝ) * Real.log Mj + 1
      set δj : ℝ := min (π / 2) (Real.exp (-C0) / (2 * Lj))
      have hδj_pos : 0 < δj := lt_min (by positivity) (by positivity)
      refine ⟨δj, hδj_pos, fun δ hδ hδle => ?_⟩
      intro Bδ Eδ
      have hδ_half : δ ≤ π / 2 := le_trans hδle (min_le_left _ _)
      have hδ_exp : Lj * δ ≤ Real.exp (-C0) / 2 := by
        have h1 : δ ≤ Real.exp (-C0) / (2 * Lj) := le_trans hδle (min_le_right _ _)
        calc Lj * δ ≤ Lj * (Real.exp (-C0) / (2 * Lj)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hLj_pos)
          _ = Real.exp (-C0) / 2 := by field_simp [ne_of_gt hLj_pos]
      have hLjδ_lt_exp : Lj * δ < Real.exp (-C0) := by
        have : 0 < Real.exp (-C0) := Real.exp_pos _
        linarith
      have hlog_neg : Real.log (Lj * δ) < -C0 := by
        rw [Real.log_lt_iff_lt_exp (by positivity)]
        exact hLjδ_lt_exp
      set U₀ : Set ℝ := Set.Icc (0 : ℝ) π ∩ Set.Ioo (θ₀ - δ) (θ₀ + δ)
      have hB_meas : MeasurableSet Bδ :=
        MeasurableSet.biUnion (Finset.countable_toSet ΘZ) (fun _ _ => measurableSet_Ioo)
      have hIB_meas : MeasurableSet (Set.Icc (0 : ℝ) π ∩ Bδ) := measurableSet_Icc.inter hB_meas
      have hE_meas : MeasurableSet Eδ := measurableSet_Icc.diff hB_meas
      have hU₀_meas : MeasurableSet U₀ := measurableSet_Icc.inter measurableSet_Ioo
      have hU₀_sub : U₀ ⊆ Set.Icc (0 : ℝ) π ∩ Bδ := by
        intro θ hθ
        exact ⟨hθ.1, Set.mem_biUnion (hroot_mem j θ₀ hθ₀I hθ₀z) hθ.2⟩
      -- Volume of U₀ is at least δ
      have hvolU₀_ge : δ ≤ (volume U₀).toReal := by
        have hfinU : volume U₀ ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp))
        by_cases hθδ : δ ≤ θ₀
        · have hsubI : Set.Ioo (θ₀ - δ) θ₀ ⊆ U₀ := by
            intro x hx
            exact ⟨⟨by linarith [hx.1], by linarith [hx.2, hθ₀I.2]⟩, ⟨hx.1, by linarith [hx.2]⟩⟩
          have hle := ENNReal.toReal_mono hfinU (measure_mono hsubI)
          rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hle
          linarith
        · push Not at hθδ
          have hsubI : Set.Ioo θ₀ (θ₀ + δ) ⊆ U₀ := by
            intro x hx
            exact ⟨⟨by linarith [hx.1, hθ₀I.1], by linarith [hx.2, hδ_half]⟩, ⟨by linarith [hx.1], hx.2⟩⟩
          have hle := ENNReal.toReal_mono hfinU (measure_mono hsubI)
          rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hle
          linarith
      -- Split integral on [0, π] into Eδ + U₀ + ((Icc ∩ Bδ) \ U₀)
      have hsplit1 : ∫ θ in Set.Icc (0 : ℝ) π, Real.log |aeval (2 * Real.cos θ) (Ψs j)| =
          (∫ θ in Eδ, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) +
          (∫ θ in Set.Icc (0 : ℝ) π ∩ Bδ, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) := by
        have hunion : Eδ ∪ (Set.Icc (0 : ℝ) π ∩ Bδ) = Set.Icc (0 : ℝ) π := Set.sdiff_union_inter _ _
        have hdisj : Disjoint Eδ (Set.Icc (0 : ℝ) π ∩ Bδ) :=
          Set.disjoint_left.mpr fun x hx1 hx2 => hx1.2 hx2.2
        conv_lhs => rw [← hunion]
        exact MeasureTheory.setIntegral_union hdisj hIB_meas
          (hIntIcc.mono_set Set.sdiff_subset)
          (hIntIcc.mono_set Set.inter_subset_left)
      have hsplit2 : ∫ θ in Set.Icc (0 : ℝ) π ∩ Bδ, Real.log |aeval (2 * Real.cos θ) (Ψs j)| =
          (∫ θ in U₀, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) +
          (∫ θ in (Set.Icc (0 : ℝ) π ∩ Bδ) \ U₀, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) := by
        have hunion : U₀ ∪ ((Set.Icc (0 : ℝ) π ∩ Bδ) \ U₀) = Set.Icc (0 : ℝ) π ∩ Bδ :=
          Set.union_sdiff_cancel hU₀_sub
        have hdisj : Disjoint U₀ ((Set.Icc (0 : ℝ) π ∩ Bδ) \ U₀) := disjoint_sdiff_self_right
        conv_lhs => rw [← hunion]
        exact MeasureTheory.setIntegral_union hdisj (hIB_meas.diff hU₀_meas)
          (hIntIcc.mono_set (le_trans hU₀_sub Set.inter_subset_left))
          (hIntIcc.mono_set (le_trans Set.sdiff_subset Set.inter_subset_left))
      -- Bound integral on U₀ using Lipschitz + a.e. nonvanishing
      have hintU₀ : ∫ θ in U₀, Real.log |aeval (2 * Real.cos θ) (Ψs j)| ≤
          (volume U₀).toReal * Real.log (Lj * δ) := by
        have hfinU₀ : volume U₀ ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp))
        have hconst : IntegrableOn (fun _ : ℝ => Real.log (Lj * δ)) U₀ volume :=
          integrableOn_const hfinU₀
        have hae : ∀ᵐ θ ∂(volume.restrict U₀),
            Real.log |aeval (2 * Real.cos θ) (Ψs j)| ≤ Real.log (Lj * δ) := by
          have hnull : volume (ΘZ : Set ℝ) = 0 := (Finset.finite_toSet ΘZ).measure_zero volume
          have hnullR : (volume.restrict U₀) (ΘZ : Set ℝ) = 0 :=
            le_antisymm (le_trans (Measure.restrict_apply_le _ _) hnull.le) bot_le
          filter_upwards [ae_restrict_mem hU₀_meas, measure_eq_zero_iff_ae_notMem.mp hnullR] with θ hθU hθnotZ
          have hnz : aeval (2 * Real.cos θ) (Ψs j) ≠ 0 :=
            fun hz => hθnotZ (hroot_mem j θ hθU.1 hz)
          have hpos : 0 < |aeval (2 * Real.cos θ) (Ψs j)| := abs_pos.mpr hnz
          have hlip := hLj θ θ₀
          rw [hθ₀z, sub_zero] at hlip
          have hdist : |θ - θ₀| ≤ δ := abs_le.mpr ⟨by linarith [hθU.2.1], by linarith [hθU.2.2]⟩
          have hle : |aeval (2 * Real.cos θ) (Ψs j)| ≤ Lj * δ :=
            le_trans hlip (mul_le_mul_of_nonneg_left hdist (le_of_lt hLj_pos))
          exact Real.log_le_log hpos hle
        have hmono := MeasureTheory.integral_mono_ae
          (hIntIcc.mono_set (le_trans hU₀_sub Set.inter_subset_left)) hconst hae
        simpa [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def] using hmono
      -- Bound integral on (Icc ∩ Bδ) \ U₀ by log Mj * measure
      have hintRest : ∫ θ in (Set.Icc (0 : ℝ) π ∩ Bδ) \ U₀, Real.log |aeval (2 * Real.cos θ) (Ψs j)| ≤
          2 * (ΘZ.card : ℝ) * δ * Real.log Mj := by
        set W : Set ℝ := (Set.Icc (0 : ℝ) π ∩ Bδ) \ U₀
        have hfinW : volume W ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono (le_trans Set.sdiff_subset Set.inter_subset_left)) (by simp))
        have hconst : IntegrableOn (fun _ : ℝ => Real.log Mj) W volume :=
          integrableOn_const hfinW
        have hle_pt : ∀ θ : ℝ, Real.log |aeval (2 * Real.cos θ) (Ψs j)| ≤ Real.log Mj := by
          intro θ
          by_cases hz : aeval (2 * Real.cos θ) (Ψs j) = 0
          · rw [hz, abs_zero, Real.log_zero]; exact hlogMj_nn
          · exact Real.log_le_log (abs_pos.mpr hz) (hMj θ)
        have hmono := MeasureTheory.integral_mono
          (hIntIcc.mono_set (le_trans Set.sdiff_subset Set.inter_subset_left)) hconst hle_pt
        simp only [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
        have hvolW : (volume W).toReal ≤ 2 * (ΘZ.card : ℝ) * δ := by
          have hfinB : volume (Set.Icc (0 : ℝ) π ∩ Bδ) ≠ ⊤ :=
            ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp))
          exact le_trans (ENNReal.toReal_mono hfinB (measure_mono Set.sdiff_subset)) (hvolB δ hδ)
        exact le_trans hmono (mul_le_mul_of_nonneg_right hvolW hlogMj_nn)
      have htotal_nn : 0 ≤ ∫ θ in Set.Icc (0 : ℝ) π, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
        rw [htotal]
        exact mul_nonneg (le_of_lt Real.pi_pos)
          (Real.log_nonneg (mahlerMeasure_ge_one (recipFromTrace_ne_zero_of_ne rfl (hΨne j))))
      have hU₀_neg : (volume U₀).toReal * Real.log (Lj * δ) ≤ δ * Real.log (Lj * δ) := by
        have hneg : Real.log (Lj * δ) ≤ 0 := by linarith [hlog_neg, show (0 : ℝ) ≤ C0 by positivity]
        nlinarith
      have hB_neg : ∫ θ in Set.Icc (0 : ℝ) π ∩ Bδ, Real.log |aeval (2 * Real.cos θ) (Ψs j)| < 0 := by
        have : δ * Real.log (Lj * δ) + 2 * (ΘZ.card : ℝ) * δ * Real.log Mj < -δ := by
          have : Real.log (Lj * δ) + 2 * (ΘZ.card : ℝ) * Real.log Mj < -1 := by
            simp only [C0] at hlog_neg; linarith
          nlinarith
        linarith
      linarith
    · -- Case 1: Ψs j has NO roots on [0, π]
      push Not at hhas
      have hlogM_pos : 0 < Real.log (mahlerMeasure (recipFromTrace (Ψs j).natDegree (Ψs j))) :=
        log_mahlerMeasure_recipFromTrace_pos_of_no_roots_Icc (hdeg j) hhas
      have htot_pos : 0 < π * Real.log (mahlerMeasure (recipFromTrace (Ψs j).natDegree (Ψs j))) :=
        mul_pos Real.pi_pos hlogM_pos
      set denom : ℝ := 4 * ((ΘZ.card : ℝ) + 1) * (Real.log Mj + 1)
      set δj : ℝ := (π * Real.log (mahlerMeasure (recipFromTrace (Ψs j).natDegree (Ψs j)))) / denom
      have hδj_pos : 0 < δj := div_pos htot_pos (by positivity)
      refine ⟨δj, hδj_pos, fun δ hδ hδle => ?_⟩
      intro Bδ Eδ
      have hB_meas : MeasurableSet Bδ :=
        MeasurableSet.biUnion (Finset.countable_toSet ΘZ) (fun _ _ => measurableSet_Ioo)
      have hIB_meas : MeasurableSet (Set.Icc (0 : ℝ) π ∩ Bδ) := measurableSet_Icc.inter hB_meas
      have hsplit1 : ∫ θ in Set.Icc (0 : ℝ) π, Real.log |aeval (2 * Real.cos θ) (Ψs j)| =
          (∫ θ in Eδ, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) +
          (∫ θ in Set.Icc (0 : ℝ) π ∩ Bδ, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) := by
        have hunion : Eδ ∪ (Set.Icc (0 : ℝ) π ∩ Bδ) = Set.Icc (0 : ℝ) π := Set.sdiff_union_inter _ _
        have hdisj : Disjoint Eδ (Set.Icc (0 : ℝ) π ∩ Bδ) :=
          Set.disjoint_left.mpr fun x hx1 hx2 => hx1.2 hx2.2
        conv_lhs => rw [← hunion]
        exact MeasureTheory.setIntegral_union hdisj hIB_meas
          (hIntIcc.mono_set Set.sdiff_subset)
          (hIntIcc.mono_set Set.inter_subset_left)
      have hintB : ∫ θ in Set.Icc (0 : ℝ) π ∩ Bδ, Real.log |aeval (2 * Real.cos θ) (Ψs j)| ≤
          2 * (ΘZ.card : ℝ) * δ * Real.log Mj := by
        have hfinB : volume (Set.Icc (0 : ℝ) π ∩ Bδ) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (by simp))
        have hconst : IntegrableOn (fun _ : ℝ => Real.log Mj) (Set.Icc (0 : ℝ) π ∩ Bδ) volume :=
          integrableOn_const hfinB
        have hle_pt : ∀ θ : ℝ, Real.log |aeval (2 * Real.cos θ) (Ψs j)| ≤ Real.log Mj := by
          intro θ
          by_cases hz : aeval (2 * Real.cos θ) (Ψs j) = 0
          · rw [hz, abs_zero, Real.log_zero]; exact hlogMj_nn
          · exact Real.log_le_log (abs_pos.mpr hz) (hMj θ)
        have hmono := MeasureTheory.integral_mono
          (hIntIcc.mono_set Set.inter_subset_left) hconst hle_pt
        simp only [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
        exact le_trans hmono (mul_le_mul_of_nonneg_right (hvolB δ hδ) hlogMj_nn)
      have hsmall : 2 * (ΘZ.card : ℝ) * δ * Real.log Mj <
          π * Real.log (mahlerMeasure (recipFromTrace (Ψs j).natDegree (Ψs j))) := by
        have h1 : 2 * (ΘZ.card : ℝ) * Real.log Mj < denom := by
          simp only [denom]
          nlinarith [show (0 : ℝ) ≤ (ΘZ.card : ℝ) by positivity]
        have h2 : δ * denom ≤ π * Real.log (mahlerMeasure (recipFromTrace (Ψs j).natDegree (Ψs j))) := by
          have := mul_le_mul_of_nonneg_right hδle (by positivity : (0 : ℝ) ≤ denom)
          rwa [div_mul_cancel₀ _ (by positivity : denom ≠ 0)] at this
        nlinarith
      linarith
  -- Choose one common δ > 0 across all j : Fin J AND small enough that volume Eδ ≥ π / 2
  choose δf hδf_pos hδf_spec using hper_j
  have hneJ : (Finset.univ : Finset (Fin J)).Nonempty := by
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set δmin : ℝ := (Finset.univ : Finset (Fin J)).inf' hneJ δf
  have hδmin_pos : 0 < δmin := by
    rw [Finset.lt_inf'_iff]
    intro j _; exact hδf_pos j
  set δvol : ℝ := π / (4 * ((ΘZ.card : ℝ) + 1))
  have hδvol_pos : 0 < δvol := div_pos Real.pi_pos (by positivity)
  set δ : ℝ := min δmin δvol
  have hδ_pos : 0 < δ := lt_min hδmin_pos hδvol_pos
  set Bδ : Set ℝ := ⋃ r ∈ ΘZ, Set.Ioo (r - δ) (r + δ)
  set E : Set ℝ := Set.Icc (0 : ℝ) π \ Bδ
  have hB_open : IsOpen Bδ := isOpen_biUnion fun _ _ => isOpen_Ioo
  have hE_compact : IsCompact E := isCompact_Icc.diff hB_open
  have hE_meas : MeasurableSet E := measurableSet_Icc.diff hB_open.measurableSet
  have hE_sub : E ⊆ Set.Icc δ (π - δ) := by
    intro θ hθ
    have hnot0 : θ ∉ Set.Ioo (0 - δ) (0 + δ) := fun h => hθ.2 (Set.mem_biUnion h0_mem h)
    have hnotpi : θ ∉ Set.Ioo (π - δ) (π + δ) := fun h => hθ.2 (Set.mem_biUnion hpi_mem h)
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      exact hnot0 ⟨by linarith [hθ.1.1], by linarith⟩
    · by_contra hgt
      push Not at hgt
      exact hnotpi ⟨by linarith, by linarith [hθ.1.2]⟩
  -- Volume of E is at least π / 2 > 0
  have hvolE_pos : 0 < (volume E).toReal := by
    have hB_le : volume Bδ ≤ ENNReal.ofReal (2 * (ΘZ.card : ℝ) * δ) := by
      have hle := MeasureTheory.measure_biUnion_finset_le (μ := volume) ΘZ
        (fun r => Set.Ioo (r - δ) (r + δ))
      have hsum : ∑ r ∈ ΘZ, volume (Set.Ioo (r - δ) (r + δ)) =
          ENNReal.ofReal (2 * (ΘZ.card : ℝ) * δ) := by
        have hterm : ∀ r ∈ ΘZ, volume (Set.Ioo (r - δ) (r + δ)) = ENNReal.ofReal (2 * δ) := by
          intro r _; rw [Real.volume_Ioo]; congr 1; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rwa [hsum] at hle
    have hunion : Set.Icc (0 : ℝ) π ⊆ E ∪ Bδ := by
      intro x hx
      by_cases h : x ∈ Bδ
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    have hle_sum : volume (Set.Icc (0 : ℝ) π) ≤ volume E + volume Bδ :=
      le_trans (measure_mono hunion) (measure_union_le E Bδ)
    have hfinE : volume E ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (by simp))
    have hfinB : volume Bδ ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hB_le ENNReal.ofReal_lt_top)
    have hleR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinE, hfinB⟩) hle_sum
    rw [ENNReal.toReal_add hfinE hfinB, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal (le_of_lt Real.pi_pos)] at hleR
    have hB_R : (volume Bδ).toReal ≤ 2 * (ΘZ.card : ℝ) * δ := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hδ_le_vol : δ ≤ δvol := min_le_right _ _
    have h2card : 2 * (ΘZ.card : ℝ) * δ ≤ π / 2 := by
      have h1 : (ΘZ.card : ℝ) ≤ (ΘZ.card : ℝ) + 1 := by linarith
      have h2 : 4 * ((ΘZ.card : ℝ) + 1) * δ ≤ π := by
        have := mul_le_mul_of_nonneg_left hδ_le_vol (by positivity : (0 : ℝ) ≤ 4 * ((ΘZ.card : ℝ) + 1))
        rwa [mul_div_cancel₀ _ (by positivity)] at this
      nlinarith
    linarith [Real.pi_pos]
  -- Nonvanishing on E
  have hnzE : ∀ θ ∈ E, ∀ j : Fin J, aeval (2 * Real.cos θ) (Ψs j) ≠ 0 := by
    intro θ hθ j hz
    have hmem : θ ∈ ΘZ := hroot_mem j θ hθ.1 hz
    exact hθ.2 (Set.mem_biUnion hmem ⟨by linarith, by linarith⟩)
  -- Uniform positive lower bound κ > 0
  have hpos_j : ∀ j : Fin J,
      0 < (1 / (volume E).toReal) * ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
    intro j
    have hδj : δ ≤ δf j := le_trans (min_le_left _ _) (Finset.inf'_le δf (Finset.mem_univ j))
    have hpos_int := hδf_spec j δ hδ_pos hδj
    exact mul_pos (div_pos one_pos hvolE_pos) hpos_int
  set κ : ℝ := (Finset.univ : Finset (Fin J)).inf' hneJ
    (fun j => (1 / (volume E).toReal) * ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)|)
  have hκ_pos : 0 < κ := by
    rw [Finset.lt_inf'_iff]
    intro j _; exact hpos_j j
  refine ⟨δ, κ, E, hδ_pos, hκ_pos, hE_compact, hE_meas, hE_sub, hvolE_pos, hnzE, fun j => ?_⟩
  exact Finset.inf'_le _ (Finset.mem_univ j)

/-- **Theorem 3A (Part 2, Supremum Consequence):**
For every nonempty finite family (`J ≥ 1`) of nonconstant integer trace polynomials `Ψs : Fin J → Polynomial ℤ`,
there exists `κ > 0` such that for every nonzero nonnegative weight vector `c : Fin J → ℝ`,
there is an interior point `u ∈ (-2, 2)` with `∑ j, c j * log |Ψ_j(u)| ≥ κ * ∑ j, c j > 0`. -/
theorem finite_resultant_cone_pos_sup {J : ℕ} (hJ : 1 ≤ J) (Ψs : Fin J → Polynomial ℤ)
    (hdeg : ∀ j : Fin J, 1 ≤ (Ψs j).natDegree) :
    ∃ κ > 0, ∀ c : Fin J → ℝ, (∀ j, 0 ≤ c j) → 0 < ∑ j : Fin J, c j →
      ∃ u ∈ Set.Ioo (-2 : ℝ) 2,
        (∀ j, aeval u (Ψs j) ≠ 0) ∧
        κ * (∑ j : Fin J, c j) ≤ ∑ j : Fin J, c j * Real.log |aeval u (Ψs j)| := by
  obtain ⟨δ, κ, E, hδ, hκ, _, hE_meas, hE_sub, hvolE_pos, hnzE, havg⟩ :=
    theta_excision_duality hJ Ψs hdeg
  refine ⟨κ, hκ, fun c hc hc_pos => ?_⟩
  have hIntE : ∀ j : Fin J,
      IntegrableOn (fun θ : ℝ => c j * Real.log |aeval (2 * Real.cos θ) (Ψs j)|) E volume := by
    intro j
    exact ((arcsine_integrableOn_Icc (Ψs j)).mono_set
      (le_trans hE_sub (Set.Icc_subset_Icc (le_of_lt hδ) (by linarith)))).const_mul (c j)
  have hsum_int : κ * (∑ j : Fin J, c j) * (volume E).toReal ≤
      ∫ θ in E, ∑ j : Fin J, c j * Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
    rw [MeasureTheory.integral_finsetSum _ (fun j _ => hIntE j)]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [MeasureTheory.integral_const_mul]
    have h1 := havg j
    have h2 : κ * (volume E).toReal ≤ ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
      have hne : (volume E).toReal ≠ 0 := ne_of_gt hvolE_pos
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hvolE_pos)
      have hcancel : (1 / (volume E).toReal) * (∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) *
          (volume E).toReal = ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
        field_simp [hne]
      rwa [hcancel] at this
    nlinarith [hc j]
  -- There must exist θ ∈ E where the sum is ≥ κ * ∑ c j
  have hex : ∃ θ ∈ E, κ * (∑ j : Fin J, c j) ≤
      ∑ j : Fin J, c j * Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
    by_contra hall
    push Not at hall
    have hE_Icc : E ⊆ Set.Icc (0 : ℝ) π :=
      le_trans hE_sub (Set.Icc_subset_Icc (le_of_lt hδ) (by linarith))
    have hfinE : volume E ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono hE_Icc) (by simp))
    have hconst : IntegrableOn (fun _ : ℝ => κ * ∑ j : Fin J, c j) E volume :=
      integrableOn_const hfinE
    have hsum_integrable : IntegrableOn
        (fun θ : ℝ => ∑ j : Fin J, c j * Real.log |aeval (2 * Real.cos θ) (Ψs j)|) E volume :=
      MeasureTheory.integrable_finsetSum _ (fun j _ => hIntE j)
    -- Contradict via measure of positive set {θ ∈ E | f θ < C} = E
    have hstrict : ∫ θ in E, (κ * ∑ j : Fin J, c j -
        ∑ j : Fin J, c j * Real.log |aeval (2 * Real.cos θ) (Ψs j)|) > 0 := by
      have hpos_on : ∀ θ ∈ E, 0 < κ * ∑ j : Fin J, c j -
          ∑ j : Fin J, c j * Real.log |aeval (2 * Real.cos θ) (Ψs j)| :=
        fun θ hθ => sub_pos.mpr (hall θ hθ)
      have hne_zero : volume E ≠ 0 := by
        intro h0; rw [h0, ENNReal.toReal_zero] at hvolE_pos; linarith
      have hres_ne : volume.restrict E ≠ 0 := by
        intro h0
        have := congrArg (fun μ : Measure ℝ => μ E) h0
        simp [Measure.restrict_apply_self] at this
        exact hne_zero this
      exact MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem hE_meas] with θ hθ; exact le_of_lt (hpos_on θ hθ))
        (hconst.sub hsum_integrable) |>.mpr (by
          have hsub : E ⊆ Function.support (fun θ : ℝ => κ * ∑ j : Fin J, c j -
              ∑ j : Fin J, c j * Real.log |aeval (2 * Real.cos θ) (Ψs j)|) :=
            fun θ hθ => ne_of_gt (hpos_on θ hθ)
          have hlt := measure_mono (μ := volume.restrict E) hsub
          rw [Measure.restrict_apply_self] at hlt
          exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne_zero) hlt)
    rw [MeasureTheory.integral_sub hconst hsum_integrable, MeasureTheory.setIntegral_const,
      smul_eq_mul, Measure.real_def] at hstrict
    linarith
  obtain ⟨θ, hθE, hθbd⟩ := hex
  have hθI := hE_sub hθE
  have hθ0 : 0 < θ := lt_of_lt_of_le hδ hθI.1
  have hθpi : θ < π := lt_of_le_of_lt hθI.2 (by linarith)
  have hcos_gt : -1 < Real.cos θ := by
    have := Real.strictAntiOn_cos ⟨le_of_lt hθ0, le_of_lt hθpi⟩ ⟨le_of_lt Real.pi_pos, le_rfl⟩ hθpi
    simpa [Real.cos_pi] using this
  have hcos_lt : Real.cos θ < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hθ0, le_of_lt hθpi⟩ hθ0
    simpa [Real.cos_zero] using this
  exact ⟨2 * Real.cos θ, ⟨by linarith, by linarith⟩, fun j => hnzE θ hθE j, hθbd⟩

/-- **Theorem 3A (Part 2, Finite Resultant Cone Impossibility):**
For every nonempty finite family (`J ≥ 1`) `Ψs : Fin J → Polynomial ℤ` of nonconstant integer trace
polynomials and every `η > 0`, there exist `γ ∈ (2, (1 + η) + (1 + η)⁻¹)` and a
degree threshold `M₀ : ℕ` such that for all `m ≥ M₀` and every nonzero nonnegative
weight vector `c : Fin J → ℝ`, there exists `u ∈ (-2, 2)` avoiding every root
(`∀ j : Fin J, aeval u (Ψs j) ≠ 0`) with
`0 ≤ ∑ j, c j * log |Ψ_j(γ)| + (m - 1) * ∑ j, c j * log |Ψ_j(u)|`.
The nonvanishing conjuncts at both `γ` and `u` are part of the theorem statement, so
every logarithm is evaluated strictly on `(0, ∞)` without relying on Lean's
`Real.log 0 = 0` totalization. -/
theorem finite_resultant_cone_impossibility {J : ℕ} (hJ : 1 ≤ J) (Ψs : Fin J → Polynomial ℤ)
    (hdeg : ∀ j : Fin J, 1 ≤ (Ψs j).natDegree) {η : ℝ} (hη : 0 < η) :
    ∃ (γ : ℝ) (M₀ : ℕ),
      2 < γ ∧ γ < (1 + η) + (1 + η)⁻¹ ∧
      (∀ j : Fin J, aeval γ (Ψs j) ≠ 0) ∧
      ∀ m : ℕ, M₀ ≤ m → ∀ c : Fin J → ℝ, (∀ j, 0 ≤ c j) → 0 < ∑ j : Fin J, c j →
        ∃ u ∈ Set.Ioo (-2 : ℝ) 2,
          (∀ j : Fin J, aeval u (Ψs j) ≠ 0) ∧
          0 ≤ (∑ j : Fin J, c j * Real.log |aeval γ (Ψs j)|) +
              ((m - 1 : ℕ) : ℝ) * (∑ j : Fin J, c j * Real.log |aeval u (Ψs j)|) := by
  obtain ⟨κ, hκ, hsup⟩ := finite_resultant_cone_pos_sup hJ Ψs hdeg
  have hΨne : ∀ j : Fin J, Ψs j ≠ 0 := fun j h => by have := hdeg j; simp [h] at this
  have hhi_gt2 : (2 : ℝ) < (1 + η) + (1 + η)⁻¹ := by
    have hpos : 0 < 1 + η := by linarith
    have : 0 < η ^ 2 / (1 + η) := div_pos (sq_pos_of_pos hη) hpos
    have heq : (1 + η) + (1 + η)⁻¹ - 2 = η ^ 2 / (1 + η) := by
      field_simp [ne_of_gt hpos]; ring
    linarith
  have hfin : (⋃ j : Fin J, {u : ℝ | ((Ψs j).map (Int.castRingHom ℝ)).IsRoot u}).Finite :=
    Set.finite_iUnion fun j => Polynomial.finite_setOfPred_isRoot (map_ne_zero_of_int (hΨne j))
  have hinf : (Set.Ioo (2 : ℝ) ((1 + η) + (1 + η)⁻¹) \
      ⋃ j : Fin J, {u : ℝ | ((Ψs j).map (Int.castRingHom ℝ)).IsRoot u}).Infinite :=
    (Set.Ioo_infinite hhi_gt2).sdiff hfin
  obtain ⟨γ, hγ⟩ := hinf.nonempty
  have hγ_nz : ∀ j : Fin J, aeval γ (Ψs j) ≠ 0 := by
    intro j hz
    apply hγ.2
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simpa [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hz
  have hneJ : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set Lmin : ℝ := (Finset.univ : Finset (Fin J)).inf' hneJ (fun j => Real.log |aeval γ (Ψs j)|)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max 0 (-Lmin / κ) + 1)
  refine ⟨γ, M₀, hγ.1.1, hγ.1.2, hγ_nz, fun m hm c hc hc_pos => ?_⟩
  obtain ⟨u, hu, hu_nz, hubd⟩ := hsup c hc hc_pos
  refine ⟨u, hu, hu_nz, ?_⟩
  have h1 : Lmin * (∑ j : Fin J, c j) ≤ ∑ j : Fin J, c j * Real.log |aeval γ (Ψs j)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj : Lmin ≤ Real.log |aeval γ (Ψs j)| := Finset.inf'_le _ (Finset.mem_univ j)
    nlinarith [hc j]
  have hm_ge : -Lmin / κ ≤ ((m - 1 : ℕ) : ℝ) := by
    have hM0_ge1 : 1 ≤ M₀ := by
      have : (1 : ℝ) < (M₀ : ℝ) := lt_of_le_of_lt (by linarith [le_max_left (0 : ℝ) (-Lmin / κ)]) hM₀
      exact_mod_cast le_of_lt this
    have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hMm : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [hm1]
    linarith [le_max_right (0 : ℝ) (-Lmin / κ)]
  have hcomb : 0 ≤ Lmin + ((m - 1 : ℕ) : ℝ) * κ := by
    have := mul_le_mul_of_nonneg_right hm_ge (le_of_lt hκ)
    rw [div_mul_cancel₀ _ (ne_of_gt hκ)] at this
    linarith
  have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-! ## Theorem 3B: Universal `d = 12` Continuous-LP Collapse & Pure-Kernel Certificates -/

theorem cyclotomicTracePoly_natDegree {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (cyclotomicTracePoly n).natDegree := by
  unfold cyclotomicTracePoly
  split_ifs with h1 h2
  · rw [show (X - 2 : Polynomial ℤ).natDegree = 1 by compute_degree!]
  · rw [show (X + 2 : Polynomial ℤ).natDegree = 1 by compute_degree!]
  · have h3 : 2 < n := by omega
    have heven := Nat.totient_even h3
    obtain ⟨m, hm⟩ := heven
    have h2m : (cyclotomic n ℤ).natDegree = 2 * m := by
      rw [Polynomial.natDegree_cyclotomic]; omega
    have hrec : IsSelfRecip (cyclotomic n ℤ) := recipPoly_cyclotomic_of_two_le (by omega)
    have hne : cyclotomic n ℤ ≠ 0 := Polynomial.cyclotomic_ne_zero n ℤ
    rw [tracePoly_natDegree hrec hne h2m]
    have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
    omega

/-- Every cyclotomic trace polynomial `Ψ_n` (`n ≥ 1`) is nonzero at every real `γ > 2`. -/
theorem cyclotomicTracePoly_eval_ne_zero_of_two_lt {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 2 < γ) :
    aeval γ (cyclotomicTracePoly n) ≠ 0 := by
  unfold cyclotomicTracePoly
  split_ifs with h1 h2
  · simp only [map_sub, aeval_X, map_ofNat]
    linarith
  · simp only [map_add, aeval_X, map_ofNat]
    linarith
  · have h3 : 2 < n := by omega
    obtain ⟨m, hm⟩ := Nat.totient_even h3
    have h2m : (cyclotomic n ℤ).natDegree = 2 * m := by
      rw [Polynomial.natDegree_cyclotomic]; omega
    have hrec : IsSelfRecip (cyclotomic n ℤ) := recipPoly_cyclotomic_of_two_le (by omega)
    obtain ⟨τ, hτ_gt, hτ_sum, _⟩ := mahlerMeasureC_quad_of_two_lt hγ
    have hτC_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    intro hzero
    have hzeroC : aeval (γ : ℂ) (tracePoly (cyclotomic n ℤ)) = 0 := by
      have h1 : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
        RingHom.ext_int _ _
      simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hzero ⊢
      rw [← h1, ← Polynomial.map_map, Polynomial.eval_map]
      have hev := (Polynomial.hom_eval₂ ((tracePoly (cyclotomic n ℤ)).map (algebraMap ℤ ℝ))
        (RingHom.id ℝ) Complex.ofRealHom γ).symm
      rw [RingHom.comp_id] at hev
      change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom γ) _ = 0
      rw [hev]
      change Complex.ofRealHom (((tracePoly (cyclotomic n ℤ)).map (algebraMap ℤ ℝ)).eval γ) = 0
      rw [hzero, map_zero]
    have hspec := tracePoly_spec (K := ℂ) hrec h2m hτC_ne
    have hsumC : (τ : ℂ) + (τ : ℂ)⁻¹ = (γ : ℂ) := by exact_mod_cast hτ_sum
    rw [hsumC, hzeroC, mul_zero] at hspec
    have hroot : (cyclotomic n ℂ).IsRoot (τ : ℂ) := by
      rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic n (Int.castRingHom ℂ)]
      have hhom : algebraMap ℤ ℂ = Int.castRingHom ℂ := RingHom.ext_int _ _
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hhom] using hspec
    let _ : NeZero n := ⟨by omega⟩
    have hprim : IsPrimitiveRoot (τ : ℂ) n := (Polynomial.isRoot_cyclotomic_iff (n := n)).mp hroot
    have hnorm : ‖(τ : ℂ)‖ = 1 := hprim.norm'_eq_one (by omega)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hnorm
    linarith

/-- Reduction of `Q_{L₁₀}(t) = t^5 + t^4 - 5 t^3 - 5 t^2 + 4 t + 3` modulo `2` is irreducible
in `(ZMod 2)[X]`. -/
theorem lehmerTracePoly_irreducible_zmod2 :
    Irreducible (lehmerTracePoly.map (Int.castRingHom (ZMod 2))) := by
  set f : Polynomial (ZMod 2) := lehmerTracePoly.map (Int.castRingHom (ZMod 2))
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hf_eq : f = X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1 := by
    simp only [f, lehmerTracePoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat]
    have h5 : (5 : Polynomial (ZMod 2)) = 1 := by
      rw [show (5 : Polynomial (ZMod 2)) = C (5 : ZMod 2) from rfl, show (5 : ZMod 2) = 1 by decide,
        map_one]
    have h4 : (4 : Polynomial (ZMod 2)) = 0 := by
      rw [show (4 : Polynomial (ZMod 2)) = C (4 : ZMod 2) from rfl, show (4 : ZMod 2) = 0 by decide,
        map_zero]
    have h3 : (3 : Polynomial (ZMod 2)) = 1 := by
      rw [show (3 : Polynomial (ZMod 2)) = C (3 : ZMod 2) from rfl, show (3 : ZMod 2) = 1 by decide,
        map_one]
    have hneg1 : (-1 : Polynomial (ZMod 2)) = 1 := by
      rw [← map_one C, ← map_neg C, show (-1 : ZMod 2) = 1 by decide]
    rw [h5, h4, h3]
    calc X ^ 5 + X ^ 4 - 1 * X ^ 3 - 1 * X ^ 2 + 0 * X + 1
        = X ^ 5 + X ^ 4 + (-1) * X ^ 3 + (-1) * X ^ 2 + 1 := by ring
      _ = X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1 := by rw [hneg1]; ring
  have hf_deg : f.natDegree = 5 := by rw [hf_eq]; compute_degree!
  have hf_ne : f ≠ 0 := by intro h; rw [h] at hf_deg; simp at hf_deg
  have hno_root : ∀ a : ZMod 2, f.eval a ≠ 0 := by
    intro a
    rcases hz2 a with rfl | rfl
    · simp only [hf_eq, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]; decide
    · simp only [hf_eq, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]; decide
  have hno_deg1 : ∀ g : Polynomial (ZMod 2), g.natDegree = 1 → ¬ g ∣ f := by
    intro g hg hdvd
    have hlc : g.coeff 1 = 1 := by
      have hnz : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hg)
      rw [Polynomial.leadingCoeff, hg] at hnz
      rcases hz2 (g.coeff 1) with h0 | h1
      · exact absurd h0 hnz
      · exact h1
    have hlin : g = X ∨ g = X + 1 := by
      rcases hz2 (g.coeff 0) with h0 | h1
      · left
        ext i
        rcases i with _ | _ | i
        · simp [h0]
        · simp [hlc]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_X]
          simp
      · right
        ext i
        rcases i with _ | _ | i
        · simp [h1]
        · simp [hlc, Polynomial.coeff_X, Polynomial.coeff_one]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add,
            Polynomial.coeff_X, Polynomial.coeff_one]
          simp
    obtain ⟨q, hq⟩ := hdvd
    rcases hlin with rfl | rfl
    · have := congrArg (Polynomial.eval (0 : ZMod 2)) hq
      simp at this
      exact hno_root 0 this
    · have := congrArg (Polynomial.eval (1 : ZMod 2)) hq
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one] at this
      rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_mul] at this
      exact hno_root 1 this
  have hno_deg2 : ∀ g : Polynomial (ZMod 2), g.natDegree = 2 → ¬ g ∣ f := by
    intro g hg hdvd
    have hlc : g.coeff 2 = 1 := by
      have hnz : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hg)
      rw [Polynomial.leadingCoeff, hg] at hnz
      rcases hz2 (g.coeff 2) with h0 | h1
      · exact absurd h0 hnz
      · exact h1
    have h_or : g = X ^ 2 ∨ g = X ^ 2 + 1 ∨ g = X ^ 2 + X ∨ g = X ^ 2 + X + 1 := by
      rcases hz2 (g.coeff 0) with h0 | h0 <;> rcases hz2 (g.coeff 1) with h1 | h1
      · left; ext i; rcases i with _ | _ | _ | i
        · simp [h0]
        · simp [h1]
        · simp [hlc]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_X_pow]
          simp
      · right; right; left; ext i; rcases i with _ | _ | _ | i
        · simp [h0]
        · simp [h1, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        · simp [hlc, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add,
            Polynomial.coeff_X_pow, Polynomial.coeff_X]
          simp
      · right; left; ext i; rcases i with _ | _ | _ | i
        · simp [h0]
        · simp [h1, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        · simp [hlc, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add,
            Polynomial.coeff_X_pow, Polynomial.coeff_one]
          simp
      · right; right; right; ext i; rcases i with _ | _ | _ | i
        · simp [h0]
        · simp [h1, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
        · simp [hlc, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_add,
            Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
          simp
    obtain ⟨q, hq⟩ := hdvd
    rcases h_or with rfl | rfl | rfl | rfl
    · have := congrArg (Polynomial.eval (0 : ZMod 2)) hq
      simp at this; exact hno_root 0 this
    · have := congrArg (Polynomial.eval (1 : ZMod 2)) hq
      simp at this
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, zero_mul] at this
      exact hno_root 1 this
    · have := congrArg (Polynomial.eval (0 : ZMod 2)) hq
      simp at this; exact hno_root 0 this
    · have hrem : f = (X ^ 2 + X + 1) * (X ^ 3 + 1) + X := by
        rw [hf_eq]
        have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
          rw [show (2 : Polynomial (ZMod 2)) = C (2 : ZMod 2) from rfl,
            show (2 : ZMod 2) = 0 by decide, map_zero]
        calc X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1
            = (X ^ 2 + X + 1) * (X ^ 3 + 1) + X - 2 * X := by ring
          _ = (X ^ 2 + X + 1) * (X ^ 3 + 1) + X := by rw [h2, zero_mul, sub_zero]
      have hdvd_rem : (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∣ X := by
        refine ⟨q - (X ^ 3 + 1), ?_⟩
        calc X = f - (X ^ 2 + X + 1) * (X ^ 3 + 1) := by rw [hrem]; ring
          _ = (X ^ 2 + X + 1) * q - (X ^ 2 + X + 1) * (X ^ 3 + 1) := by rw [hq]
          _ = (X ^ 2 + X + 1) * (q - (X ^ 3 + 1)) := by ring
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_rem Polynomial.X_ne_zero
      have hdeg2 : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by compute_degree!
      have hdeg1 : (X : Polynomial (ZMod 2)).natDegree = 1 := Polynomial.natDegree_X
      omega
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hf_ne (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hf_ne (by rw [hab, h, mul_zero])
    have hdeg_sum : a.natDegree + b.natDegree = 5 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hf_deg]
    by_cases ha : a.natDegree = 0
    · left
      have hC := Polynomial.eq_C_of_natDegree_eq_zero ha
      have hca : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [hC, h, map_zero])
      rw [hC]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hca)
    · by_cases hb : b.natDegree = 0
      · right
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hb
        have hcb : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [hC, h, map_zero])
        rw [hC]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcb)
      · exfalso
        have : a.natDegree = 1 ∨ a.natDegree = 2 ∨ b.natDegree = 1 ∨ b.natDegree = 2 := by omega
        rcases this with h1 | h2 | h3 | h4
        · exact hno_deg1 a h1 ⟨b, hab⟩
        · exact hno_deg2 a h2 ⟨b, hab⟩
        · exact hno_deg1 b h3 ⟨a, by rw [mul_comm]; exact hab⟩
        · exact hno_deg2 b h4 ⟨a, by rw [mul_comm]; exact hab⟩

/-- `Q_{L₁₀}(t) = t^5 + t^4 - 5 t^3 - 5 t^2 + 4 t + 3` is irreducible over `ℚ`. -/
theorem lehmerTracePoly_irreducible_rat :
    Irreducible (lehmerTracePoly.map (Int.castRingHom ℚ)) := by
  have hmon : lehmerTracePoly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, lehmerTracePoly_natDegree]
    simp [lehmerTracePoly, Polynomial.coeff_X]
  have hirrZ : Irreducible lehmerTracePoly := by
    have hmod := lehmerTracePoly_irreducible_zmod2
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [lehmerTracePoly_natDegree] at this; omega
    · intro a b hab
      have hmap : lehmerTracePoly.map (Int.castRingHom (ZMod 2)) =
          a.map (Int.castRingHom (ZMod 2)) * b.map (Int.castRingHom (ZMod 2)) := by
        rw [hab, Polynomial.map_mul]
      have hunit := hmod.isUnit_or_isUnit hmap
      have ha_lc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hab, hmon.leadingCoeff]
      have ha_lc_unit : IsUnit a.leadingCoeff := isUnit_of_dvd_one ⟨b.leadingCoeff, ha_lc.symm⟩
      have hb_lc_unit : IsUnit b.leadingCoeff :=
        isUnit_of_dvd_one ⟨a.leadingCoeff, by rw [mul_comm]; exact ha_lc.symm⟩
      have hdeg_map_a : (a.map (Int.castRingHom (ZMod 2))).natDegree = a.natDegree := by
        apply le_antisymm Polynomial.natDegree_map_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map]
        change (a.leadingCoeff : ZMod 2) ≠ 0
        rcases Int.isUnit_iff.mp ha_lc_unit with h1 | h1 <;> rw [h1] <;> decide
      have hdeg_map_b : (b.map (Int.castRingHom (ZMod 2))).natDegree = b.natDegree := by
        apply le_antisymm Polynomial.natDegree_map_le
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map]
        change (b.leadingCoeff : ZMod 2) ≠ 0
        rcases Int.isUnit_iff.mp hb_lc_unit with h1 | h1 <;> rw [h1] <;> decide
      rcases hunit with hua | hub
      · left
        have hd0 : a.natDegree = 0 := by
          rw [← hdeg_map_a]; exact Polynomial.natDegree_eq_zero_of_isUnit hua
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        rw [Polynomial.leadingCoeff, hd0] at ha_lc_unit
        exact Polynomial.isUnit_C.mpr ha_lc_unit
      · right
        have hd0 : b.natDegree = 0 := by
          rw [← hdeg_map_b]; exact Polynomial.natDegree_eq_zero_of_isUnit hub
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        rw [Polynomial.leadingCoeff, hd0] at hb_lc_unit
        exact Polynomial.isUnit_C.mpr hb_lc_unit
  have hfrac := (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hmon).mp hirrZ
  have hhom : algebraMap ℤ ℚ = Int.castRingHom ℚ := RingHom.ext_int _ _
  rwa [hhom] at hfrac

/-- The `5 × 5` integer companion matrix of `Q_{L₁₀}(t) = t^5 + t^4 - 5 t^3 - 5 t^2 + 4 t + 3`. -/
def lehmerCompanionMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![
    ![0, 0, 0, 0, -3],
    ![1, 0, 0, 0, -4],
    ![0, 1, 0, 0,  5],
    ![0, 0, 1, 0,  5],
    ![0, 0, 0, 1, -1]
  ]

/-- **Resultant integrality & lower bound along the 5 roots of `Q_{L₁₀}`:**
For every integer polynomial `Ψ ∈ ℤ[X]` with `aeval γ₁ Ψ ≠ 0` (at Lehmer's trace root
`γ₁ = Ω₀ + Ω₀⁻¹`), `Ψ` is nonzero at all 4 interior roots `γs i` of `Q_{L₁₀}` as well,
and `1 ≤ |Ψ(γ₁)| * ∏ i : Fin 4, |Ψ(γs i)|`. -/
theorem lehmerTracePoly_resultant_ge_one {γ₁ : ℝ} {γs : Fin 4 → ℝ}
    (hfac : lehmerTracePoly.map (Int.castRingHom ℝ) =
      (X - C γ₁) * ∏ i : Fin 4, (X - C (γs i)))
    {Ψ : Polynomial ℤ} (hγ₁_nz : aeval γ₁ Ψ ≠ 0) :
    (∀ i : Fin 4, aeval (γs i) Ψ ≠ 0) ∧
    (1 : ℝ) ≤ |aeval γ₁ Ψ| * ∏ i : Fin 4, |aeval (γs i) Ψ| := by
  let allγ : Fin 5 → ℝ := Fin.cons (α := fun _ => ℝ) γ₁ γs
  -- Show all 5 roots are roots of lehmerTracePoly
  have hroot_all : ∀ i : Fin 5, (lehmerTracePoly.map (Int.castRingHom ℝ)).eval (allγ i) = 0 := by
    intro i
    rw [hfac]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [allγ]
    · simp only [allγ, Fin.cons_succ, Polynomial.eval_mul, Polynomial.eval_prod]
      have h0 : ∏ k : Fin 4, (X - C (γs k)).eval (γs j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [h0, mul_zero]
  -- Show all 5 roots are pairwise distinct (via derivative / irreducibility over ℚ: Q_{L₁₀} is separable)
  have hinj : Function.Injective allγ := by
    intro i j hij
    by_contra hne
    have hQfac : lehmerTracePoly.map (Int.castRingHom ℝ) = ∏ k : Fin 5, (X - C (allγ k)) := by
      conv_rhs => rw [Fin.prod_univ_succ]
      simpa [allγ] using hfac
    have hderiv_root : (lehmerTracePoly.derivative.map (Int.castRingHom ℝ)).eval (allγ i) = 0 := by
      rw [← Polynomial.derivative_map, hQfac]
      have hpair : (X - C (allγ i)) * (X - C (allγ i)) ∣ ∏ k : Fin 5, (X - C (allγ k)) := by
        have hmem_j : j ∈ (Finset.univ.erase i : Finset (Fin 5)) :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ hmem_j, ← hij]
        exact ⟨∏ k ∈ (Finset.univ.erase i).erase j, (X - C (allγ k)), by ring⟩
      obtain ⟨S, hS⟩ := hpair
      rw [hS, Polynomial.derivative_mul, Polynomial.derivative_mul]
      simp
    have hirrQ := lehmerTracePoly_irreducible_rat
    set Qℚ : Polynomial ℚ := lehmerTracePoly.map (Int.castRingHom ℚ)
    set Q'ℚ : Polynomial ℚ := lehmerTracePoly.derivative.map (Int.castRingHom ℚ)
    have hgcd_dvd : EuclideanDomain.gcd Qℚ Q'ℚ ∣ Qℚ := EuclideanDomain.gcd_dvd_left Qℚ Q'ℚ
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext_int _ _
    have hnot_unit : ¬ IsUnit (EuclideanDomain.gcd Qℚ Q'ℚ) := by
      intro hu
      have hbez := EuclideanDomain.gcd_eq_gcd_ab Qℚ Q'ℚ
      have hQ_ev : aeval (allγ i) Qℚ = 0 := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Qℚ, Polynomial.map_map, hcomp]
        exact hroot_all i
      have hQ'_ev : aeval (allγ i) Q'ℚ = 0 := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Q'ℚ, Polynomial.map_map, hcomp]
        exact hderiv_root
      have hgcd_ev : aeval (allγ i) (EuclideanDomain.gcd Qℚ Q'ℚ) = 0 := by
        rw [hbez, map_add, map_mul, map_mul, hQ_ev, hQ'_ev, zero_mul, zero_mul, add_zero]
      obtain ⟨c, hc, hceq⟩ := Polynomial.isUnit_iff.mp hu
      rw [← hceq, Polynomial.aeval_C] at hgcd_ev
      exact (isUnit_iff_ne_zero.mp hc) (Rat.cast_eq_zero.mp hgcd_ev)
    have hQdvdQ' : Qℚ ∣ Q'ℚ := by
      obtain ⟨T, hT⟩ := hgcd_dvd
      have hTu : IsUnit T := (hirrQ.isUnit_or_isUnit hT).resolve_left hnot_unit
      have hQdvdg : Qℚ ∣ EuclideanDomain.gcd Qℚ Q'ℚ := by
        obtain ⟨u, hu⟩ := hTu
        refine ⟨(u⁻¹ : (Polynomial ℚ)ˣ), ?_⟩
        conv_rhs => rw [hT, ← hu]
        rw [mul_assoc, Units.mul_inv, mul_one]
      exact dvd_trans hQdvdg (EuclideanDomain.gcd_dvd_right Qℚ Q'ℚ)
    have hQ'ne : Q'ℚ ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 4) h0
      have hderiv_eq : lehmerTracePoly.derivative =
          5 * X ^ 4 + 4 * X ^ 3 - 15 * X ^ 2 - 10 * X + 4 := by
        simp [lehmerTracePoly]; ring
      rw [Polynomial.coeff_zero] at hcoeff
      simp only [Q'ℚ, hderiv_eq, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.coeff_add,
        Polynomial.coeff_sub] at hcoeff
      have hc5 : ((5 : Polynomial ℚ) * X ^ 4).coeff 4 = 5 := by
        rw [show (5 : Polynomial ℚ) = C 5 from rfl, Polynomial.coeff_C_mul_X_pow]; simp
      have hc4 : ((4 : Polynomial ℚ) * X ^ 3).coeff 4 = 0 := by
        rw [show (4 : Polynomial ℚ) = C 4 from rfl, Polynomial.coeff_C_mul_X_pow]; simp
      have hc15 : ((15 : Polynomial ℚ) * X ^ 2).coeff 4 = 0 := by
        rw [show (15 : Polynomial ℚ) = C 15 from rfl, Polynomial.coeff_C_mul_X_pow]; simp
      have hc10 : ((10 : Polynomial ℚ) * X).coeff 4 = 0 := by
        rw [show (10 : Polynomial ℚ) = C 10 from rfl, Polynomial.coeff_C_mul_X]; simp
      have hc4c : (4 : Polynomial ℚ).coeff 4 = 0 := by
        rw [show (4 : Polynomial ℚ) = C 4 from rfl, Polynomial.coeff_C]; simp
      rw [hc5, hc4, hc15, hc10, hc4c] at hcoeff
      norm_num at hcoeff
    have hdeg_le := Polynomial.natDegree_le_of_dvd hQdvdQ' hQ'ne
    have hQdeg : Qℚ.natDegree = 5 := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, lehmerTracePoly_natDegree]
    have hQ'deg : Q'ℚ.natDegree ≤ 4 := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
      have hdl := Polynomial.natDegree_derivative_le (p := lehmerTracePoly)
      rw [lehmerTracePoly_natDegree] at hdl
      exact hdl
    omega
  -- Show Ψ(allγ i) ≠ 0 for all i : Fin 5 using irreducibility of Q_{L₁₀} over ℚ
  have hall_nz : ∀ i : Fin 5, aeval (allγ i) Ψ ≠ 0 := by
    intro i hzero
    have hirrQ := lehmerTracePoly_irreducible_rat
    set Qℚ : Polynomial ℚ := lehmerTracePoly.map (Int.castRingHom ℚ)
    set Ψℚ : Polynomial ℚ := Ψ.map (Int.castRingHom ℚ)
    have hgcd_dvd : EuclideanDomain.gcd Qℚ Ψℚ ∣ Qℚ := EuclideanDomain.gcd_dvd_left Qℚ Ψℚ
    have hcomp : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ :=
      RingHom.ext_int _ _
    have hZhom : algebraMap ℤ ℝ = Int.castRingHom ℝ := RingHom.ext_int _ _
    have hnot_unit : ¬ IsUnit (EuclideanDomain.gcd Qℚ Ψℚ) := by
      intro hu
      have hbez := EuclideanDomain.gcd_eq_gcd_ab Qℚ Ψℚ
      have hQ_ev : aeval (allγ i) Qℚ = 0 := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Qℚ, Polynomial.map_map, hcomp]
        exact hroot_all i
      have hΨ_ev : aeval (allγ i) Ψℚ = 0 := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Ψℚ, Polynomial.map_map, hcomp]
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hZhom] using hzero
      have hgcd_ev : aeval (allγ i) (EuclideanDomain.gcd Qℚ Ψℚ) = 0 := by
        rw [hbez, map_add, map_mul, map_mul, hQ_ev, hΨ_ev, zero_mul, zero_mul, add_zero]
      obtain ⟨c, hc, hceq⟩ := Polynomial.isUnit_iff.mp hu
      rw [← hceq, Polynomial.aeval_C] at hgcd_ev
      exact (isUnit_iff_ne_zero.mp hc) (Rat.cast_eq_zero.mp hgcd_ev)
    obtain ⟨T, hT⟩ := hgcd_dvd
    have hTu : IsUnit T := (hirrQ.isUnit_or_isUnit hT).resolve_left hnot_unit
    have hQdvdΨ : Qℚ ∣ Ψℚ := by
      obtain ⟨u, hu⟩ := hTu
      have hQdvdg : Qℚ ∣ EuclideanDomain.gcd Qℚ Ψℚ := by
        refine ⟨(u⁻¹ : (Polynomial ℚ)ˣ), ?_⟩
        conv_rhs => rw [hT, ← hu]
        rw [mul_assoc, Units.mul_inv, mul_one]
      exact dvd_trans hQdvdg (EuclideanDomain.gcd_dvd_right Qℚ Ψℚ)
    obtain ⟨S, hS⟩ := hQdvdΨ
    have hQ1 : aeval γ₁ Qℚ = 0 := by
      simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Qℚ, Polynomial.map_map, hcomp]
      exact hroot_all 0
    have hΨ1 : aeval γ₁ Ψ = 0 := by
      have h1 : aeval γ₁ Ψℚ = 0 := by rw [hS, map_mul, hQ1, zero_mul]
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Ψℚ, Polynomial.map_map, hcomp,
        hZhom] using h1
    exact hγ₁_nz hΨ1
  -- Companion matrix Vandermonde conjugation: V * M_ℝ = diag(allγ) * V
  set φM : Matrix (Fin 5) (Fin 5) ℤ →+* Matrix (Fin 5) (Fin 5) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  set V : Matrix (Fin 5) (Fin 5) ℝ := Matrix.vandermonde allγ
  set Mℝ : Matrix (Fin 5) (Fin 5) ℝ := φM lehmerCompanionMatrix
  have hVM : V * Mℝ = Matrix.diagonal allγ * V := by
    ext i j
    have hr := hroot_all i
    simp only [lehmerTracePoly, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat] at hr
    rw [Matrix.diagonal_mul]
    fin_cases j
    · simp only [V, Mℝ, φM, lehmerCompanionMatrix, Matrix.mul_apply, Matrix.vandermonde_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_five,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · simp only [V, Mℝ, φM, lehmerCompanionMatrix, Matrix.mul_apply, Matrix.vandermonde_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_five,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    · simp only [V, Mℝ, φM, lehmerCompanionMatrix, Matrix.mul_apply, Matrix.vandermonde_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_five,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    · simp only [V, Mℝ, φM, lehmerCompanionMatrix, Matrix.mul_apply, Matrix.vandermonde_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_five,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    · simp only [V, Mℝ, φM, lehmerCompanionMatrix, Matrix.mul_apply, Matrix.vandermonde_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_five,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; linarith
  have hVpow : ∀ k : ℕ, V * Mℝ ^ k = Matrix.diagonal (fun i => allγ i ^ k) * V := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.mul_one, Matrix.diagonal_one, Matrix.one_mul]
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hVM, ← Matrix.mul_assoc,
        Matrix.diagonal_mul_diagonal]
      congr 1
  have hVpoly_all : ∀ P : Polynomial ℤ, V * φM (aeval lehmerCompanionMatrix P) =
      Matrix.diagonal (fun i => aeval (allγ i) P) * V := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, Matrix.mul_add, hp, hq, ← Matrix.add_mul]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp [map_add]
      · simp [hij]
    | monomial k a =>
      have hleft : φM (aeval lehmerCompanionMatrix (monomial k a)) = (a : ℝ) • Mℝ ^ k := by
        rw [Polynomial.aeval_monomial, map_mul, map_pow]
        have halg : φM (algebraMap ℤ (Matrix (Fin 5) (Fin 5) ℤ) a) = (a : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
          rw [eq_intCast, map_intCast]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.intCast_apply]
          · simp [Matrix.intCast_apply, hij]
        rw [halg, Matrix.smul_mul, Matrix.one_mul]
      rw [hleft, Matrix.mul_smul, hVpow k, ← Matrix.smul_mul]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Polynomial.aeval_monomial]
      · simp [hij]
  have hVpoly := hVpoly_all Ψ
  -- Take determinants and cancel V.det ≠ 0
  have hVdet_ne : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hdet_eq := congrArg Matrix.det hVpoly
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    ← RingHom.map_det (Int.castRingHom ℝ)] at hdet_eq
  have hprod_eq : ((aeval lehmerCompanionMatrix Ψ).det : ℝ) = ∏ i : Fin 5, aeval (allγ i) Ψ := by
    rw [mul_comm V.det] at hdet_eq
    exact mul_right_cancel₀ hVdet_ne hdet_eq
  have hdet_ne : (aeval lehmerCompanionMatrix Ψ).det ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hprod_eq
    have hprod_nz : ∏ i : Fin 5, aeval (allγ i) Ψ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hall_nz i
    exact hprod_nz hprod_eq.symm
  have hge1 : (1 : ℝ) ≤ |((aeval lehmerCompanionMatrix Ψ).det : ℝ)| := by
    exact_mod_cast Int.one_le_abs hdet_ne
  rw [hprod_eq, Finset.abs_prod, Fin.prod_univ_succ] at hge1
  exact ⟨fun i => hall_nz i.succ, by simpa [allγ] using hge1⟩

/-- Corollary: for every `n ≥ 1` and real factorization `(X - γ₁) ∏ (X - γs i)` of `lehmerTracePoly` (`γ₁ > 2`), `1 ≤ |Ψ_n(γ₁)| * ∏ i : Fin 4, |Ψ_n(γs i)|`. -/
theorem cyclotomicTracePoly_lehmer_resultant_ge_one {γ₁ : ℝ} {γs : Fin 4 → ℝ}
    (hγ₁ : 2 < γ₁)
    (hfac : lehmerTracePoly.map (Int.castRingHom ℝ) =
      (X - C γ₁) * ∏ i : Fin 4, (X - C (γs i)))
    {n : ℕ} (hn : 1 ≤ n) :
    (∀ i : Fin 4, aeval (γs i) (cyclotomicTracePoly n) ≠ 0) ∧
    (1 : ℝ) ≤ |aeval γ₁ (cyclotomicTracePoly n)| *
      ∏ i : Fin 4, |aeval (γs i) (cyclotomicTracePoly n)| :=
  lehmerTracePoly_resultant_ge_one hfac (cyclotomicTracePoly_eval_ne_zero_of_two_lt hn hγ₁)

/-- Helper: transfers a common positive lower bound `κ` on normalized log-averages of `Ψs`
over root-free compact `E ⊆ [δ, π - δ]` to rational nodes in `(-2, 2) ∩ ℚ` with mean `≥ κ / 4`. -/
private lemma rational_atomic_approx_on_excised {J : ℕ} (hJ : 1 ≤ J) (Ψs : Fin J → Polynomial ℤ)
    {δ κ : ℝ} {E : Set ℝ} (hδ : 0 < δ) (hκ : 0 < κ)
    (hE_comp : IsCompact E) (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Icc δ (π - δ)) (hvolE_pos : 0 < (volume E).toReal)
    (hnzE : ∀ θ ∈ E, ∀ j : Fin J, aeval (2 * Real.cos θ) (Ψs j) ≠ 0)
    (havg : ∀ j : Fin J, κ ≤ (1 / (volume E).toReal) *
      ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) :
    ∃ (N K : ℕ) (u : Fin K → ℚ) (p : Fin K → ℕ),
      1 ≤ N ∧ (∀ k, -2 < u k ∧ u k < 2) ∧ (∀ k, 1 ≤ p k) ∧
      (∑ k : Fin K, p k = N) ∧
      ∀ j : Fin J,
        (∀ k, aeval (u k : ℝ) (Ψs j) ≠ 0) ∧
        (κ / 4) * (N : ℝ) ≤ ∑ k : Fin K, (p k : ℝ) * Real.log |aeval (u k : ℝ) (Ψs j)| := by
  -- Step 1: Uniform continuity of g_j(θ) = log |Ψ_j(2 cos θ)| on compact E
  have hcont_j : ∀ j : Fin J,
      ContinuousOn (fun θ : ℝ => Real.log |aeval (2 * Real.cos θ) (Ψs j)|) E := by
    intro j θ hθ
    have hpoly : Continuous (fun t : ℝ => aeval (2 * Real.cos t) (Ψs j)) := by
      have : (fun t : ℝ => aeval (2 * Real.cos t) (Ψs j)) =
          fun t => ((Ψs j).map (Int.castRingHom ℝ)).eval (2 * Real.cos t) := by
        ext t; simp [Polynomial.aeval_def, Polynomial.eval_map]
      rw [this]
      exact ((Ψs j).map (Int.castRingHom ℝ)).continuous.comp (continuous_const.mul Real.continuous_cos)
    exact ((hpoly.continuousAt.abs).log (abs_ne_zero.mpr (hnzE θ hθ j))).continuousWithinAt
  have huc : ∀ j : Fin J, ∃ ηj > 0, ∀ x ∈ E, ∀ y ∈ E, |x - y| < ηj →
      |(Real.log |aeval (2 * Real.cos x) (Ψs j)| - Real.log |aeval (2 * Real.cos y) (Ψs j)|)| < κ / 4 := by
    intro j
    have h1 := hE_comp.uniformContinuousOn_of_continuous (hcont_j j)
    rw [Metric.uniformContinuousOn_iff] at h1
    obtain ⟨ηj, hηj, hspec⟩ := h1 (κ / 4) (by linarith)
    exact ⟨ηj, hηj, fun x hx y hy hxy => by simpa [Real.dist_eq] using hspec x hx y hy (by simpa [Real.dist_eq] using hxy)⟩
  choose ηf hηf_pos hηf_spec using huc
  have hneJ : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set η : ℝ := (Finset.univ : Finset (Fin J)).inf' hneJ ηf
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hneJ).mpr fun j _ => hηf_pos j
  -- Step 2: Partition [0, π) into M equal intervals of length π / M < η
  obtain ⟨M, hM⟩ := exists_nat_gt (π / η)
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos Real.pi_pos hη_pos) hM
    exact_mod_cast this
  have hstep_lt : π / (M : ℝ) < η := (div_lt_iff₀ (by positivity)).mpr
    (by have := (div_lt_iff₀ hη_pos).mp hM; linarith)
  let piece : Fin M → Set ℝ := fun m =>
    E ∩ Set.Ico ((m : ℝ) * π / (M : ℝ)) (((m : ℕ) + 1 : ℝ) * π / (M : ℝ))
  have hpiece_meas : ∀ m : Fin M, MeasurableSet (piece m) :=
    fun m => hE_meas.inter measurableSet_Ico
  have hpiece_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) piece := by
    intro m₁ _ m₂ _ hne
    refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
    have hlt_or : (m₁ : ℕ) < (m₂ : ℕ) ∨ (m₂ : ℕ) < (m₁ : ℕ) := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    rcases hlt_or with hlt | hlt
    · have hle : ((m₁ : ℕ) + 1 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      have hdiv : ((m₁ : ℕ) + 1 : ℝ) * π / (M : ℝ) ≤ (m₂ : ℝ) * π / (M : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (le_of_lt Real.pi_pos)) (by positivity)
      linarith [hx1.2.2, hx2.2.1]
    · have hle : ((m₂ : ℕ) + 1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hlt
      have hdiv : ((m₂ : ℕ) + 1 : ℝ) * π / (M : ℝ) ≤ (m₁ : ℝ) * π / (M : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (le_of_lt Real.pi_pos)) (by positivity)
      linarith [hx2.2.2, hx1.2.1]
  have hpiece_union : (⋃ m ∈ (Finset.univ : Finset (Fin M)), piece m) = E := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, piece, Set.mem_inter_iff,
      Set.mem_Ico]
    constructor
    · rintro ⟨_, hxE, _⟩; exact hxE
    · intro hxE
      have hxI := hE_sub hxE
      have hx0 : 0 ≤ x := by linarith [hxI.1]
      have hxpi : x < π := by linarith [hxI.2]
      have hscaled_nn : 0 ≤ x * (M : ℝ) / π := by positivity
      have hscaled_lt : x * (M : ℝ) / π < (M : ℝ) := by
        have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
        rw [div_lt_iff₀ Real.pi_pos]; nlinarith
      set idx : ℕ := Nat.floor (x * (M : ℝ) / π)
      have hidx_lt : idx < M := (Nat.floor_lt hscaled_nn).mpr hscaled_lt
      refine ⟨⟨idx, hidx_lt⟩, hxE, ?_, ?_⟩
      · have hle : (idx : ℝ) ≤ x * (M : ℝ) / π := Nat.floor_le hscaled_nn
        rw [div_le_iff₀ (by positivity)]
        have := (le_div_iff₀ Real.pi_pos).mp hle
        linarith
      · have hlt : x * (M : ℝ) / π < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [lt_div_iff₀ (by positivity)]
        have := (div_lt_iff₀ Real.pi_pos).mp hlt
        linarith
  -- Keep only positive-measure pieces S_pos
  set Spos : Finset (Fin M) := Finset.univ.filter fun m => 0 < (volume (piece m)).toReal
  have hE_Icc : E ⊆ Set.Icc (0 : ℝ) π :=
    le_trans hE_sub (Set.Icc_subset_Icc (le_of_lt hδ) (by linarith))
  have hfin_piece : ∀ m : Fin M, volume (piece m) ≠ ⊤ := fun m =>
    ne_of_lt (lt_of_le_of_lt (measure_mono (le_trans Set.inter_subset_left hE_Icc)) (by simp))
  have hzero_not_mem : ∀ m : Fin M, m ∉ Spos → volume (piece m) = 0 := by
    intro m hm
    simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
    have h0 : (volume (piece m)).toReal = 0 := le_antisymm hm ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff (volume (piece m))).mp h0 |>.resolve_right (hfin_piece m)
  have hvol_sum : ∑ m ∈ Spos, (volume (piece m)).toReal = (volume E).toReal := by
    have h1 : volume E = ∑ m ∈ Finset.univ, volume (piece m) := by
      rw [← hpiece_union, MeasureTheory.measure_biUnion_finset hpiece_disj (fun m _ => hpiece_meas m)]
    have h2 : (volume E).toReal = ∑ m ∈ Finset.univ, (volume (piece m)).toReal := by
      rw [h1, ENNReal.toReal_sum (fun m _ => hfin_piece m)]
    have hsub : Spos ⊆ Finset.univ := Finset.filter_subset _ _
    rw [h2, ← Finset.sum_subset hsub]
    intro m _ hm
    rw [hzero_not_mem m hm, ENNReal.toReal_zero]
  have hSpos_ne : Spos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hvol_sum
    linarith
  -- Pick one point θ_m ∈ piece m for each m ∈ Spos
  have hpick : ∀ m : Spos, ∃ θ : ℝ, θ ∈ piece m.1 := by
    intro m
    have hpos : 0 < (volume (piece m.1)).toReal := (Finset.mem_filter.mp m.2).2
    have hne : (piece m.1).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty, ENNReal.toReal_zero] at hpos
      linarith
    exact hne
  choose θf hθf using hpick
  -- Step 3: Riemann-sum bound with real weights w_m = volume(piece m) / volume E
  set K : ℕ := Spos.card
  have hK_pos : 0 < K := Finset.card_pos.mpr hSpos_ne
  let e : Fin K ≃ Spos := (Fintype.equivFinOfCardEq (by simp [K])).symm
  let w : Fin K → ℝ := fun k => (volume (piece (e k).1)).toReal / (volume E).toReal
  have hw_pos : ∀ k : Fin K, 0 < w k := fun k =>
    div_pos (Finset.mem_filter.mp (e k).2).2 hvolE_pos
  have hw_sum : ∑ k : Fin K, w k = 1 := by
    simp only [w, ← Finset.sum_div]
    have hre : ∑ k : Fin K, (volume (piece (e k).1)).toReal =
        ∑ m ∈ Spos, (volume (piece m)).toReal := by
      rw [Fintype.sum_equiv e _ (fun m : Spos => (volume (piece m.1)).toReal) (fun _ => rfl)]
      exact Finset.sum_coe_sort Spos (fun m => (volume (piece m)).toReal)
    rw [hre, hvol_sum, div_self (ne_of_gt hvolE_pos)]
  have hriemann : ∀ j : Fin J,
      (3 / 4) * κ ≤ ∑ k : Fin K, w k * Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| := by
    intro j
    have hIntE : IntegrableOn (fun θ : ℝ => Real.log |aeval (2 * Real.cos θ) (Ψs j)|) E volume :=
      (arcsine_integrableOn_Icc (Ψs j)).mono_set
        (le_trans hE_sub (Set.Icc_subset_Icc (le_of_lt hδ) (by linarith)))
    have hint_sum : ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)| =
        ∑ m ∈ Spos, ∫ θ in piece m, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
      have h1 : ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)| =
          ∑ m ∈ Finset.univ, ∫ θ in piece m, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
        rw [← hpiece_union, MeasureTheory.integral_biUnion_finset Finset.univ
          (fun m _ => hpiece_meas m) hpiece_disj
          (fun m _ => hIntE.mono_set Set.inter_subset_left)]
      have hsub : Spos ⊆ Finset.univ := Finset.filter_subset _ _
      rw [h1, ← Finset.sum_subset hsub]
      intro m _ hm
      rw [Measure.restrict_eq_zero.mpr (hzero_not_mem m hm), MeasureTheory.integral_zero_measure]
    have hpiece_ub : ∀ k : Fin K,
        ∫ θ in piece (e k).1, Real.log |aeval (2 * Real.cos θ) (Ψs j)| ≤
          (volume (piece (e k).1)).toReal *
            (Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| + κ / 4) := by
      intro k
      have hconst : IntegrableOn (fun _ : ℝ =>
          Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| + κ / 4) (piece (e k).1) volume :=
        integrableOn_const (hfin_piece (e k).1)
      have hae : ∀ᵐ θ ∂(volume.restrict (piece (e k).1)),
          Real.log |aeval (2 * Real.cos θ) (Ψs j)| ≤
            Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| + κ / 4 := by
        filter_upwards [ae_restrict_mem (hpiece_meas (e k).1)] with θ hθ
        have hθ_dist : |θ - θf (e k)| < ηf j := by
          have h1 : |θ - θf (e k)| < π / (M : ℝ) := by
            have hθk := (hθf (e k)).2
            have hlen : (((e k).1 : ℕ) + 1 : ℝ) * π / (M : ℝ) - ((e k).1 : ℝ) * π / (M : ℝ) =
                π / (M : ℝ) := by ring
            rw [abs_lt]
            constructor <;> linarith [hθ.2.1, hθ.2.2, hθk.1, hθk.2]
          exact lt_of_lt_of_le (lt_trans h1 hstep_lt) (Finset.inf'_le ηf (Finset.mem_univ j))
        have hdiff := hηf_spec j θ hθ.1 (θf (e k)) (hθf (e k)).1 hθ_dist
        linarith [(abs_lt.mp hdiff).2]
      have hmono := MeasureTheory.integral_mono_ae
        (hIntE.mono_set Set.inter_subset_left) hconst hae
      simpa [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def] using hmono
    have hsum_le : ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)| ≤
        ∑ k : Fin K, (volume (piece (e k).1)).toReal *
          (Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| + κ / 4) := by
      rw [hint_sum]
      have hre : ∑ m ∈ Spos, ∫ θ in piece m, Real.log |aeval (2 * Real.cos θ) (Ψs j)| =
          ∑ k : Fin K, ∫ θ in piece (e k).1, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
        rw [← Finset.sum_coe_sort Spos]
        exact (Fintype.sum_equiv e _ (fun m : Spos => ∫ θ in piece m.1, Real.log |aeval (2 * Real.cos θ) (Ψs j)|)
          (fun _ => rfl)).symm
      rw [hre]
      exact Finset.sum_le_sum fun k _ => hpiece_ub k
    have h1 := havg j
    have h2 : κ * (volume E).toReal ≤ ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
      have hne : (volume E).toReal ≠ 0 := ne_of_gt hvolE_pos
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hvolE_pos)
      have hcancel : (1 / (volume E).toReal) * (∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) *
          (volume E).toReal = ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)| := by
        field_simp [hne]
      rwa [hcancel] at this
    have hdiv := div_le_div_of_nonneg_right (le_trans h2 hsum_le) (le_of_lt hvolE_pos)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hvolE_pos), Finset.sum_div] at hdiv
    have hrhs : ∑ k : Fin K, (volume (piece (e k).1)).toReal *
          (Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| + κ / 4) / (volume E).toReal =
        (∑ k : Fin K, w k * Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)|) + κ / 4 := by
      have hexp : ∀ k : Fin K,
          (volume (piece (e k).1)).toReal *
            (Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| + κ / 4) / (volume E).toReal =
          w k * Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| + w k * (κ / 4) := by
        intro k; simp only [w]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    rw [hrhs] at hdiv
    linarith
  -- Step 4: Approximate each real point 2 cos(θf (e k)) ∈ (-2, 2) by a rational u k ∈ (-2, 2)
  have hu_approx : ∀ k : Fin K, ∃ q : ℚ, -2 < q ∧ q < 2 ∧
      ∀ j : Fin J, aeval (q : ℝ) (Ψs j) ≠ 0 ∧
        |(Real.log |aeval (q : ℝ) (Ψs j)| - Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)|)| < κ / 4 := by
    intro k
    set x₀ : ℝ := 2 * Real.cos (θf (e k))
    have hθI := hE_sub (hθf (e k)).1
    have hθ0 : 0 < θf (e k) := lt_of_lt_of_le hδ hθI.1
    have hθpi : θf (e k) < π := lt_of_le_of_lt hθI.2 (by linarith)
    have hx₀_gt : -2 < x₀ := by
      have := Real.strictAntiOn_cos ⟨le_of_lt hθ0, le_of_lt hθpi⟩ ⟨le_of_lt Real.pi_pos, le_rfl⟩ hθpi
      simp only [Real.cos_pi] at this; linarith
    have hx₀_lt : x₀ < 2 := by
      have := Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hθ0, le_of_lt hθpi⟩ hθ0
      simp only [Real.cos_zero] at this; linarith
    have hball_j : ∀ j : Fin J, ∃ ρ > 0, ∀ x : ℝ, |x - x₀| < ρ →
        aeval x (Ψs j) ≠ 0 ∧
        |(Real.log |aeval x (Ψs j)| - Real.log |aeval x₀ (Ψs j)|)| < κ / 4 := by
      intro j
      have hnz0 : aeval x₀ (Ψs j) ≠ 0 := hnzE (θf (e k)) (hθf (e k)).1 j
      have hpoly : Continuous (fun t : ℝ => aeval t (Ψs j)) := by
        have : (fun t : ℝ => aeval t (Ψs j)) = fun t => ((Ψs j).map (Int.castRingHom ℝ)).eval t := by
          ext t; simp [Polynomial.aeval_def, Polynomial.eval_map]
        rw [this]; exact ((Ψs j).map (Int.castRingHom ℝ)).continuous
      have hnz_ev : ∀ᶠ x in nhds x₀, aeval x (Ψs j) ≠ 0 :=
        hpoly.continuousAt.eventually_ne hnz0
      have hlog_cont : ContinuousAt (fun t : ℝ => Real.log |aeval t (Ψs j)|) x₀ :=
        (hpoly.continuousAt.abs).log (abs_ne_zero.mpr hnz0)
      have hlog_ev : ∀ᶠ x in nhds x₀,
          |(Real.log |aeval x (Ψs j)| - Real.log |aeval x₀ (Ψs j)|)| < κ / 4 := by
        have := Metric.tendsto_nhds.mp hlog_cont (κ / 4) (by linarith)
        filter_upwards [this] with x hx
        simpa [Real.dist_eq] using hx
      have hboth := hnz_ev.and hlog_ev
      rw [Metric.eventually_nhds_iff] at hboth
      obtain ⟨ρ, hρ, hspec⟩ := hboth
      exact ⟨ρ, hρ, fun x hx => hspec (by simpa [Real.dist_eq] using hx)⟩
    choose ρf hρf_pos hρf_spec using hball_j
    set ρ : ℝ := min (min (x₀ + 2) (2 - x₀)) ((Finset.univ : Finset (Fin J)).inf' hneJ ρf)
    have hρ_pos : 0 < ρ :=
      lt_min (lt_min (by linarith) (by linarith)) ((Finset.lt_inf'_iff hneJ).mpr fun j _ => hρf_pos j)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show x₀ - ρ < x₀ + ρ by linarith)
    refine ⟨q, ?_, ?_, fun j => ?_⟩
    · have : (-2 : ℝ) < (q : ℝ) := by
        have : ρ ≤ x₀ + 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      exact_mod_cast this
    · have : (q : ℝ) < (2 : ℝ) := by
        have : ρ ≤ 2 - x₀ := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      exact_mod_cast this
    · have hdist : |(q : ℝ) - x₀| < ρf j := by
        have hdistρ : |(q : ℝ) - x₀| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact lt_of_lt_of_le hdistρ (le_trans (min_le_right _ _) (Finset.inf'_le ρf (Finset.mem_univ j)))
      exact hρf_spec j (q : ℝ) hdist
  choose u hu_lo hu_hi hu_spec using hu_approx
  -- Notice ∑ k, w k * log |Ψ_j(u k)| ≥ κ / 2
  have hrat_pts : ∀ j : Fin J,
      κ / 2 ≤ ∑ k : Fin K, w k * Real.log |aeval (u k : ℝ) (Ψs j)| := by
    intro j
    have hdiff : ∑ k : Fin K, w k * Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| -
        ∑ k : Fin K, w k * Real.log |aeval (u k : ℝ) (Ψs j)| ≤ κ / 4 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ k : Fin K, (w k * Real.log |aeval (2 * Real.cos (θf (e k))) (Ψs j)| -
              w k * Real.log |aeval (u k : ℝ) (Ψs j)|)
          ≤ ∑ k : Fin K, w k * (κ / 4) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 := (abs_lt.mp (hu_spec k j).2).1
            nlinarith [hw_pos k]
        _ = κ / 4 := by rw [← Finset.sum_mul, hw_sum, one_mul]
    linarith [hriemann j]
  -- Step 5: Approximate positive real weights w k (summing to 1) by positive integer p k / N (∑ p k = N)
  have hneK : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
  set wmin : ℝ := (Finset.univ : Finset (Fin K)).inf' hneK w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff hneK).mpr fun k _ => hw_pos k
  set Gmax : ℝ := Finset.univ.sup' hneJ fun j =>
    Finset.univ.sup' hneK fun k => |(Real.log |aeval (u k : ℝ) (Ψs j)|)|
  have hGmax_nn : 0 ≤ Gmax := le_trans (abs_nonneg _)
    (le_trans (Finset.le_sup' (fun k => |(Real.log |aeval (u k : ℝ) (Ψs ⟨0, by omega⟩)|)|)
      (Finset.mem_univ ⟨0, hK_pos⟩))
      (Finset.le_sup' (fun j => Finset.univ.sup' hneK fun k => |(Real.log |aeval (u k : ℝ) (Ψs j)|)|)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin J))))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (2 / wmin) (8 * (K : ℝ) * (Gmax + 1) / κ) + 1)
  have hN_ge1 : 1 ≤ N := by
    have hpos2 : (0 : ℝ) < 2 / wmin := div_pos (by norm_num) hwmin_pos
    have hmax : 2 / wmin ≤ max (2 / wmin) (8 * (K : ℝ) * (Gmax + 1) / κ) := le_max_left _ _
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast le_of_lt this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let lastK : Fin K := ⟨K - 1, by omega⟩
  let pRest : Fin K → ℕ := fun k => Nat.floor ((N : ℝ) * w k)
  have hpRest_ge1 : ∀ k : Fin K, 1 ≤ pRest k := by
    intro k
    have hNw : (1 : ℝ) ≤ (N : ℝ) * w k := by
      have h1 : 2 / wmin < (N : ℝ) := lt_of_le_of_lt
        (by linarith [le_max_left (2 / wmin) (8 * (K : ℝ) * (Gmax + 1) / κ)]) hN_gt
      have h2 : wmin ≤ w k := Finset.inf'_le w (Finset.mem_univ k)
      have h3 : (2 : ℝ) < (N : ℝ) * wmin := by
        have := (div_lt_iff₀ hwmin_pos).mp h1; linarith
      nlinarith
    exact Nat.le_floor (by simpa using hNw)
  have hsum_erase_le : ∑ k ∈ Finset.univ.erase lastK, pRest k + 1 ≤ N := by
    have hR : ((∑ k ∈ Finset.univ.erase lastK, pRest k : ℕ) : ℝ) ≤
        (N : ℝ) * (1 - w lastK) := by
      rw [Nat.cast_sum]
      calc ∑ k ∈ Finset.univ.erase lastK, (pRest k : ℝ)
          ≤ ∑ k ∈ Finset.univ.erase lastK, (N : ℝ) * w k := by
            refine Finset.sum_le_sum fun k _ => Nat.floor_le (by positivity)
        _ = (N : ℝ) * ∑ k ∈ Finset.univ.erase lastK, w k := (Finset.mul_sum _ _ _).symm
        _ = (N : ℝ) * (1 - w lastK) := by
            have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ lastK)
            rw [hw_sum] at this
            congr 1; linarith
    have hNw_last : (1 : ℝ) ≤ (N : ℝ) * w lastK := by
      have h1 : 2 / wmin < (N : ℝ) := lt_of_le_of_lt
        (by linarith [le_max_left (2 / wmin) (8 * (K : ℝ) * (Gmax + 1) / κ)]) hN_gt
      have h2 : wmin ≤ w lastK := Finset.inf'_le w (Finset.mem_univ lastK)
      have h3 : (2 : ℝ) < (N : ℝ) * wmin := by
        have := (div_lt_iff₀ hwmin_pos).mp h1; linarith
      nlinarith
    have hR2 : ((∑ k ∈ Finset.univ.erase lastK, pRest k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith
    exact_mod_cast hR2
  let p : Fin K → ℕ := fun k => if k = lastK then N - ∑ m ∈ Finset.univ.erase lastK, pRest m else pRest k
  have hp_ge1 : ∀ k : Fin K, 1 ≤ p k := by
    intro k
    dsimp only [p]
    split_ifs with hk
    · omega
    · exact hpRest_ge1 k
  have hp_sum : ∑ k : Fin K, p k = N := by
    rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ lastK)]
    have hrest : ∑ k ∈ Finset.univ.erase lastK, p k = ∑ k ∈ Finset.univ.erase lastK, pRest k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [p, (Finset.mem_erase.mp hk).1]
    rw [hrest]
    simp only [p, ↓reduceIte]
    omega
  have hp_err : ∀ k : Fin K, |(p k : ℝ) - (N : ℝ) * w k| ≤ (K : ℝ) := by
    intro k
    dsimp only [p]
    split_ifs with hk
    · subst hk
      have hdiff_eq : ((N - ∑ m ∈ Finset.univ.erase lastK, pRest m : ℕ) : ℝ) - (N : ℝ) * w lastK =
          ∑ m ∈ Finset.univ.erase lastK, ((N : ℝ) * w m - (pRest m : ℝ)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sum]
        have hsum_w := Finset.add_sum_erase Finset.univ w (Finset.mem_univ lastK)
        rw [hw_sum] at hsum_w
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have : ∑ m ∈ Finset.univ.erase lastK, w m = 1 - w lastK := by linarith
        rw [this]; ring
      rw [hdiff_eq]
      have hnn : 0 ≤ ∑ m ∈ Finset.univ.erase lastK, ((N : ℝ) * w m - (pRest m : ℝ)) :=
        Finset.sum_nonneg fun m _ => sub_nonneg.mpr (Nat.floor_le (by positivity))
      rw [abs_of_nonneg hnn]
      calc ∑ m ∈ Finset.univ.erase lastK, ((N : ℝ) * w m - (pRest m : ℝ))
          ≤ ∑ _m ∈ Finset.univ.erase lastK, (1 : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            linarith [Nat.lt_floor_add_one ((N : ℝ) * w m)]
        _ = ((Finset.univ.erase lastK : Finset (Fin K)).card : ℝ) := by simp
        _ ≤ (K : ℝ) := by
            have hle := Finset.card_le_univ (Finset.univ.erase lastK)
            rw [Fintype.card_fin] at hle
            exact_mod_cast hle
    · have h1 : (pRest k : ℝ) ≤ (N : ℝ) * w k := Nat.floor_le (by positivity)
      have h2 : (N : ℝ) * w k < (pRest k : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [abs_le]
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      constructor <;> linarith
  refine ⟨N, K, u, p, hN_ge1, fun k => ⟨hu_lo k, hu_hi k⟩, hp_ge1, hp_sum, fun j => ?_⟩
  refine ⟨fun k => (hu_spec k j).1, ?_⟩
  have hsum_abs : ∑ k : Fin K, |(p k : ℝ) - (N : ℝ) * w k| ≤ 2 * (K : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastK)]
    have hlast : |(p lastK : ℝ) - (N : ℝ) * w lastK| ≤ (K : ℝ) := hp_err lastK
    have hrest : ∑ k ∈ Finset.univ.erase lastK, |(p k : ℝ) - (N : ℝ) * w k| ≤ (K : ℝ) := by
      calc ∑ k ∈ Finset.univ.erase lastK, |(p k : ℝ) - (N : ℝ) * w k|
          ≤ ∑ _k ∈ Finset.univ.erase lastK, (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hne : k ≠ lastK := (Finset.mem_erase.mp hk).1
            simp only [p, hne, ↓reduceIte]
            have h1 : (pRest k : ℝ) ≤ (N : ℝ) * w k := Nat.floor_le (by positivity)
            have h2 : (N : ℝ) * w k < (pRest k : ℝ) + 1 := Nat.lt_floor_add_one _
            rw [abs_le]; constructor <;> linarith
        _ ≤ (K : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            have hle := Finset.card_le_univ (Finset.univ.erase lastK)
            rw [Fintype.card_fin] at hle
            exact_mod_cast hle
    linarith
  have hbound2 : (N : ℝ) * (∑ k : Fin K, w k * Real.log |aeval (u k : ℝ) (Ψs j)|) -
      ∑ k : Fin K, (p k : ℝ) * Real.log |aeval (u k : ℝ) (Ψs j)| ≤ 2 * (K : ℝ) * Gmax := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ k : Fin K, ((N : ℝ) * (w k * Real.log |aeval (u k : ℝ) (Ψs j)|) -
            (p k : ℝ) * Real.log |aeval (u k : ℝ) (Ψs j)|)
        ≤ ∑ k : Fin K, |(p k : ℝ) - (N : ℝ) * w k| * Gmax := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hG : |(Real.log |aeval (u k : ℝ) (Ψs j)|)| ≤ Gmax :=
            le_trans (Finset.le_sup' (fun m => |(Real.log |aeval (u m : ℝ) (Ψs j)|)|) (Finset.mem_univ k))
              (Finset.le_sup' (fun j' => Finset.univ.sup' hneK fun m => |(Real.log |aeval (u m : ℝ) (Ψs j')|)|)
                (Finset.mem_univ j))
          have heq : (N : ℝ) * (w k * Real.log |aeval (u k : ℝ) (Ψs j)|) -
              (p k : ℝ) * Real.log |aeval (u k : ℝ) (Ψs j)| =
              -((p k : ℝ) - (N : ℝ) * w k) * Real.log |aeval (u k : ℝ) (Ψs j)| := by ring
          rw [heq]
          calc -((p k : ℝ) - (N : ℝ) * w k) * Real.log |aeval (u k : ℝ) (Ψs j)|
              ≤ |(-((p k : ℝ) - (N : ℝ) * w k) * Real.log |aeval (u k : ℝ) (Ψs j)|)| := le_abs_self _
            _ = |(p k : ℝ) - (N : ℝ) * w k| * |(Real.log |aeval (u k : ℝ) (Ψs j)|)| := by
                rw [abs_mul, abs_neg]
            _ ≤ |(p k : ℝ) - (N : ℝ) * w k| * Gmax := mul_le_mul_of_nonneg_left hG (abs_nonneg _)
      _ = (∑ k : Fin K, |(p k : ℝ) - (N : ℝ) * w k|) * Gmax := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * (K : ℝ) * Gmax := mul_le_mul_of_nonneg_right hsum_abs hGmax_nn
  have hsmall : 2 * (K : ℝ) * Gmax ≤ (κ / 4) * (N : ℝ) := by
    have h1 : 8 * (K : ℝ) * (Gmax + 1) / κ < (N : ℝ) := lt_of_le_of_lt
      (by linarith [le_max_right (2 / wmin) (8 * (K : ℝ) * (Gmax + 1) / κ)]) hN_gt
    have h2 : 8 * (K : ℝ) * (Gmax + 1) < (N : ℝ) * κ := by
      have := (div_lt_iff₀ hκ).mp h1; linarith
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
    nlinarith
  have hmain := mul_le_mul_of_nonneg_left (hrat_pts j) (le_of_lt hN_pos)
  linarith

/-- **Theorem 3B (Part 2 — Universal `d = 12` Continuous-LP Collapse Across Every
Nonempty Finite Positive Order Set):**
For **every** finite nonempty set `S : Finset ℕ` of positive integers `n ≥ 1` (in particular
every cyclotomic totient dictionary `B_B = {n ≥ 1 : φ(n) ≤ B}` for any `B ≥ 1`), already at
**degree `d = 12` (`m - 1 = 5`)** there exist a strict sub-Lehmer rational trace
`γ ∈ (2, Ω₀ + Ω₀⁻¹) ∩ ℚ`, integer denominator `N ≥ 1`, rational nodes `u_1, ..., u_K ∈ (-2, 2)`,
and positive integer weights `p_1, ..., p_K` with `∑ p_k = 5 * N` certifying
`1 ≤ |Ψ_n(γ)| ^ N * ∏ k, |Ψ_n(u_k)| ^ (p k)` for ALL `n ∈ S`. -/
theorem universal_d12_continuous_lp_collapse_all_B (S : Finset ℕ) (hSne : S.Nonempty)
    (hSpos : ∀ n ∈ S, 1 ≤ n) :
    ∃ (γ : ℚ) (N K : ℕ) (u : Fin K → ℚ) (p : Fin K → ℕ),
      (2 : ℝ) < (γ : ℝ) ∧ (γ : ℝ) < omega0 + omega0⁻¹ ∧
      1 ≤ N ∧ (∀ k : Fin K, -2 < u k ∧ u k < 2) ∧ (∀ k : Fin K, 1 ≤ p k) ∧
      (∑ k : Fin K, p k = 5 * N) ∧
      ∀ n ∈ S,
        (1 : ℝ) ≤ |aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ N *
          ∏ k : Fin K, |aeval (u k : ℝ) (cyclotomicTracePoly n)| ^ (p k) := by
  obtain ⟨γ₁, γs, hγ₁_lo, _, hγs_bd, hQfac, _, hωsum⟩ := lehmerTracePoly_roots_structure
  have hγ₁_gt2 : 2 < γ₁ := by
    have : (2 : ℝ) < (gammaSub : ℝ) := by norm_num [gammaSub]
    linarith
  set J : ℕ := S.card
  have hJ : 1 ≤ J := Finset.card_pos.mpr hSne
  let eS : Fin J ≃ S := (Fintype.equivFinOfCardEq (by simp [J])).symm
  let Ψs : Fin J → Polynomial ℤ := fun j => cyclotomicTracePoly (eS j).1
  have hdeg : ∀ j : Fin J, 1 ≤ (Ψs j).natDegree :=
    fun j => cyclotomicTracePoly_natDegree (hSpos (eS j).1 (eS j).2)
  obtain ⟨δ, κ, E, hδ, hκ, hE_comp, hE_meas, hE_sub, hvolE_pos, hnzE, havg⟩ :=
    theta_excision_duality hJ Ψs hdeg
  obtain ⟨N, K₀, u₀, p₀, hN_ge1, hu₀_bd, hp₀_ge1, hp₀_sum, hu₀_spec⟩ :=
    rational_atomic_approx_on_excised hJ Ψs hδ hκ hE_comp hE_meas hE_sub hvolE_pos hnzE havg
  -- Approximate γ₁ from the left by γ ∈ (2, γ₁) ∩ ℚ, losing at most κ / 20
  have hneJ : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hγ_approx : ∃ γ : ℚ, (2 : ℝ) < (γ : ℝ) ∧ (γ : ℝ) < γ₁ ∧
      ∀ j : Fin J, aeval (γ : ℝ) (Ψs j) ≠ 0 ∧
        Real.log |aeval γ₁ (Ψs j)| - κ / 20 ≤ Real.log |aeval (γ : ℝ) (Ψs j)| := by
    have hball : ∀ j : Fin J, ∃ ρ > 0, ∀ x : ℝ, |x - γ₁| < ρ →
        aeval x (Ψs j) ≠ 0 ∧ Real.log |aeval γ₁ (Ψs j)| - κ / 20 ≤ Real.log |aeval x (Ψs j)| := by
      intro j
      have hnz : aeval γ₁ (Ψs j) ≠ 0 :=
        cyclotomicTracePoly_eval_ne_zero_of_two_lt (hSpos (eS j).1 (eS j).2) hγ₁_gt2
      have hpoly : Continuous (fun t : ℝ => aeval t (Ψs j)) := by
        have : (fun t : ℝ => aeval t (Ψs j)) = fun t => ((Ψs j).map (Int.castRingHom ℝ)).eval t := by
          ext t; simp [Polynomial.aeval_def, Polynomial.eval_map]
        rw [this]; exact ((Ψs j).map (Int.castRingHom ℝ)).continuous
      have hlog_c : ContinuousAt (fun t : ℝ => Real.log |aeval t (Ψs j)|) γ₁ :=
        (hpoly.continuousAt.abs).log (abs_ne_zero.mpr hnz)
      have hev := (hpoly.continuousAt.eventually_ne hnz).and
        (Metric.tendsto_nhds.mp hlog_c (κ / 20) (by linarith))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ρ, hρ, hspec⟩ := hev
      refine ⟨ρ, hρ, fun x hx => ?_⟩
      have hs := hspec (by simpa [Real.dist_eq] using hx)
      refine ⟨hs.1, ?_⟩
      rw [Real.dist_eq] at hs
      linarith [(abs_lt.mp hs.2).1]
    choose ρf hρf_pos hρf_spec using hball
    set ρ : ℝ := min (γ₁ - 2) ((Finset.univ : Finset (Fin J)).inf' hneJ ρf)
    have hρ_pos : 0 < ρ := lt_min (by linarith) ((Finset.lt_inf'_iff hneJ).mpr fun j _ => hρf_pos j)
    obtain ⟨γ, hγ_lo, hγ_hi⟩ := exists_rat_btwn (show γ₁ - ρ < γ₁ by linarith)
    refine ⟨γ, ?_, hγ_hi, fun j => ?_⟩
    · have : ρ ≤ γ₁ - 2 := min_le_left _ _
      linarith
    · have hdist : |(γ : ℝ) - γ₁| < ρf j := by
        have : |(γ : ℝ) - γ₁| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact lt_of_lt_of_le this (le_trans (min_le_right _ _) (Finset.inf'_le ρf (Finset.mem_univ j)))
      exact hρf_spec j (γ : ℝ) hdist
  obtain ⟨γ, hγ_gt2, hγ_lt1, hγ_spec⟩ := hγ_approx
  -- Approximate each of the 4 interior roots γs i ∈ (-2, 2) by a rational v i ∈ (-2, 2) ∩ ℚ, losing ≤ κ / 20 each
  have hv_approx : ∀ i : Fin 4, ∃ v : ℚ, -2 < v ∧ v < 2 ∧
      ∀ j : Fin J, aeval (v : ℝ) (Ψs j) ≠ 0 ∧
        Real.log |aeval (γs i) (Ψs j)| - κ / 20 ≤ Real.log |aeval (v : ℝ) (Ψs j)| := by
    intro i
    have hball : ∀ j : Fin J, ∃ ρ > 0, ∀ x : ℝ, |x - γs i| < ρ →
        aeval x (Ψs j) ≠ 0 ∧ Real.log |aeval (γs i) (Ψs j)| - κ / 20 ≤ Real.log |aeval x (Ψs j)| := by
      intro j
      have hnz : aeval (γs i) (Ψs j) ≠ 0 :=
        (cyclotomicTracePoly_lehmer_resultant_ge_one hγ₁_gt2 hQfac (hSpos (eS j).1 (eS j).2)).1 i
      have hpoly : Continuous (fun t : ℝ => aeval t (Ψs j)) := by
        have : (fun t : ℝ => aeval t (Ψs j)) = fun t => ((Ψs j).map (Int.castRingHom ℝ)).eval t := by
          ext t; simp [Polynomial.aeval_def, Polynomial.eval_map]
        rw [this]; exact ((Ψs j).map (Int.castRingHom ℝ)).continuous
      have hlog_c : ContinuousAt (fun t : ℝ => Real.log |aeval t (Ψs j)|) (γs i) :=
        (hpoly.continuousAt.abs).log (abs_ne_zero.mpr hnz)
      have hev := (hpoly.continuousAt.eventually_ne hnz).and
        (Metric.tendsto_nhds.mp hlog_c (κ / 20) (by linarith))
      rw [Metric.eventually_nhds_iff] at hev
      obtain ⟨ρ, hρ, hspec⟩ := hev
      refine ⟨ρ, hρ, fun x hx => ?_⟩
      have hs := hspec (by simpa [Real.dist_eq] using hx)
      refine ⟨hs.1, ?_⟩
      rw [Real.dist_eq] at hs
      linarith [(abs_lt.mp hs.2).1]
    choose ρf hρf_pos hρf_spec using hball
    set ρ : ℝ := min (min (γs i + 2) (2 - γs i)) ((Finset.univ : Finset (Fin J)).inf' hneJ ρf)
    have hρ_pos : 0 < ρ := lt_min (lt_min (by linarith [(hγs_bd i).1]) (by linarith [(hγs_bd i).2]))
      ((Finset.lt_inf'_iff hneJ).mpr fun j _ => hρf_pos j)
    obtain ⟨v, hv_lo, hv_hi⟩ := exists_rat_btwn (show γs i - ρ < γs i + ρ by linarith)
    refine ⟨v, ?_, ?_, fun j => ?_⟩
    · have : (-2 : ℝ) < (v : ℝ) := by
        have : ρ ≤ γs i + 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      exact_mod_cast this
    · have : (v : ℝ) < (2 : ℝ) := by
        have : ρ ≤ 2 - γs i := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      exact_mod_cast this
    · have hdist : |(v : ℝ) - γs i| < ρf j := by
        have : |(v : ℝ) - γs i| < ρ := abs_lt.mpr ⟨by linarith, by linarith⟩
        exact lt_of_lt_of_le this (le_trans (min_le_right _ _) (Finset.inf'_le ρf (Finset.mem_univ j)))
      exact hρf_spec j (v : ℝ) hdist
  choose v hv_lo hv_hi hv_spec using hv_approx
  -- Combine the 4 Lehmer interior rational nodes (weight N each) + K₀ excision nodes (weights p₀, sum N)
  let uAll : Fin (4 + K₀) → ℚ := Fin.append v u₀
  let pAll : Fin (4 + K₀) → ℕ := Fin.append (fun _ : Fin 4 => N) p₀
  have huAll_bd : ∀ k : Fin (4 + K₀), -2 < uAll k ∧ uAll k < 2 := by
    intro k
    refine Fin.addCases (motive := fun k => -2 < uAll k ∧ uAll k < 2)
      (fun i => by simp only [uAll, Fin.append_left]; exact ⟨hv_lo i, hv_hi i⟩)
      (fun j => by simp only [uAll, Fin.append_right]; exact hu₀_bd j) k
  have hpAll_ge1 : ∀ k : Fin (4 + K₀), 1 ≤ pAll k := by
    intro k
    refine Fin.addCases (motive := fun k => 1 ≤ pAll k)
      (fun i => by simp only [pAll, Fin.append_left]; exact hN_ge1)
      (fun j => by simp only [pAll, Fin.append_right]; exact hp₀_ge1 j) k
  have hpAll_sum : ∑ k : Fin (4 + K₀), pAll k = 5 * N := by
    rw [Fin.sum_univ_add]
    simp only [pAll, Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hp₀_sum]
    ring
  refine ⟨γ, N, 4 + K₀, uAll, pAll, hγ_gt2, by rwa [hωsum], hN_ge1, huAll_bd, hpAll_ge1, hpAll_sum, ?_⟩
  intro n hn
  let j : Fin J := eS.symm ⟨n, hn⟩
  have hΨeq : Ψs j = cyclotomicTracePoly n := by simp [Ψs, j]
  rw [← hΨeq]
  have hres := (cyclotomicTracePoly_lehmer_resultant_ge_one hγ₁_gt2 hQfac (hSpos n hn)).2
  rw [← hΨeq] at hres
  have hγ₁_nz : aeval γ₁ (Ψs j) ≠ 0 := by
    rw [hΨeq]; exact cyclotomicTracePoly_eval_ne_zero_of_two_lt (hSpos n hn) hγ₁_gt2
  have hγs_nz : ∀ i : Fin 4, aeval (γs i) (Ψs j) ≠ 0 := by
    intro i; rw [hΨeq]
    exact (cyclotomicTracePoly_lehmer_resultant_ge_one hγ₁_gt2 hQfac (hSpos n hn)).1 i
  -- Log of resultant ≥ 0
  have hlog_res : 0 ≤ Real.log |aeval γ₁ (Ψs j)| + ∑ i : Fin 4, Real.log |aeval (γs i) (Ψs j)| := by
    have hlog1 := Real.log_nonneg hres
    have hprod_pos : 0 < ∏ i : Fin 4, |aeval (γs i) (Ψs j)| :=
      Finset.prod_pos fun i _ => abs_pos.mpr (hγs_nz i)
    rw [Real.log_mul (abs_ne_zero.mpr hγ₁_nz) (ne_of_gt hprod_pos),
      Real.log_prod (fun i _ => abs_ne_zero.mpr (hγs_nz i))] at hlog1
    exact hlog1
  -- Total weighted log is ≥ 0
  have hlog_tot : 0 ≤ (N : ℝ) * Real.log |aeval (γ : ℝ) (Ψs j)| +
      ∑ k : Fin (4 + K₀), (pAll k : ℝ) * Real.log |aeval (uAll k : ℝ) (Ψs j)| := by
    rw [Fin.sum_univ_add]
    simp only [uAll, pAll, Fin.append_left, Fin.append_right]
    have h1 := (hγ_spec j).2
    have h2 : ∑ i : Fin 4, Real.log |aeval (γs i) (Ψs j)| - 4 * (κ / 20) ≤
        ∑ i : Fin 4, Real.log |aeval (v i : ℝ) (Ψs j)| := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => (hv_spec i j).2
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      push_cast at hsum
      exact hsum
    have h3 := (hu₀_spec j).2
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [← Finset.mul_sum]
    nlinarith
  -- Exponentiate back to product ≥ 1
  have hγ_pos : 0 < |aeval (γ : ℝ) (Ψs j)| := abs_pos.mpr (hγ_spec j).1
  have huAll_pos : ∀ k : Fin (4 + K₀), 0 < |aeval (uAll k : ℝ) (Ψs j)| := by
    intro k
    refine Fin.addCases (motive := fun k => 0 < |aeval (uAll k : ℝ) (Ψs j)|)
      (fun i => by simp only [uAll, Fin.append_left]; exact abs_pos.mpr (hv_spec i j).1)
      (fun m => by simp only [uAll, Fin.append_right]; exact abs_pos.mpr ((hu₀_spec j).1 m)) k
  have hlog_eq : Real.log (|aeval (γ : ℝ) (Ψs j)| ^ N *
        ∏ k : Fin (4 + K₀), |aeval (uAll k : ℝ) (Ψs j)| ^ (pAll k)) =
      (N : ℝ) * Real.log |aeval (γ : ℝ) (Ψs j)| +
        ∑ k : Fin (4 + K₀), (pAll k : ℝ) * Real.log |aeval (uAll k : ℝ) (Ψs j)| := by
    have hprod_pos : 0 < ∏ k : Fin (4 + K₀), |aeval (uAll k : ℝ) (Ψs j)| ^ (pAll k) :=
      Finset.prod_pos fun k _ => pow_pos (huAll_pos k) _
    rw [Real.log_mul (ne_of_gt (pow_pos hγ_pos N)) (ne_of_gt hprod_pos),
      Real.log_pow, Real.log_prod (fun k _ => ne_of_gt (pow_pos (huAll_pos k) _))]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Real.log_pow _ _
  have hprod_pos : 0 < |aeval (γ : ℝ) (Ψs j)| ^ N *
      ∏ k : Fin (4 + K₀), |aeval (uAll k : ℝ) (Ψs j)| ^ (pAll k) :=
    mul_pos (pow_pos hγ_pos N) (Finset.prod_pos fun k _ => pow_pos (huAll_pos k) _)
  rw [← Real.log_nonneg_iff hprod_pos, hlog_eq]
  exact hlog_tot

/-- **LP Collapse Consequence of Theorem 3B (Part 2):**
For any finite nonempty set `S` of cyclotomic orders `n ≥ 1`, there exists a strict
sub-Lehmer rational trace `γ ∈ (2, Ω₀ + Ω₀⁻¹) ∩ ℚ` such that for every nonnegative
weight function `w : ℕ → ℝ` and upper bound `M ≥ 0` on `[-2, 2]`,
`1 ≤ A_w(γ) * M ^ 5` — i.e., the continuous blind cyclotomic resultant LP drops strictly
below `Ω₀` already at degree `d = 12`. -/
theorem universal_d12_lp_bound_all_B (S : Finset ℕ) (hSne : S.Nonempty)
    (hSpos : ∀ n ∈ S, 1 ≤ n) :
    ∃ γ : ℚ, (2 : ℝ) < (γ : ℝ) ∧ (γ : ℝ) < omega0 + omega0⁻¹ ∧
      ∀ (w : ℕ → ℝ) (M : ℝ), (∀ n ∈ S, 0 ≤ w n) → 0 ≤ M →
        (∀ u ∈ Set.Icc (-2 : ℝ) 2, ∏ n ∈ S, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M) →
        (1 : ℝ) ≤ (∏ n ∈ S, |aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 5 := by
  obtain ⟨γ, N, K, u, p, hγ_lo, hγ_hi, hN, hu_bd, _, hp_sum, hcert⟩ :=
    universal_d12_continuous_lp_collapse_all_B S hSne hSpos
  refine ⟨γ, hγ_lo, hγ_hi, fun w M hw hM hbound => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Raise each basis inequality to w n / N ≥ 0 and multiply over n ∈ S
  have h1 : (1 : ℝ) ≤ ∏ n ∈ S,
      (|aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ N *
        ∏ k : Fin K, |aeval (u k : ℝ) (cyclotomicTracePoly n)| ^ (p k)) ^ (w n / (N : ℝ)) := by
    refine finset_one_le_prod S fun n hn => ?_
    exact Real.one_le_rpow (hcert n hn) (div_nonneg (hw n hn) (le_of_lt hNpos))
  have hsplit : ∀ n ∈ S,
      (|aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ N *
        ∏ k : Fin K, |aeval (u k : ℝ) (cyclotomicTracePoly n)| ^ (p k)) ^ (w n / (N : ℝ)) =
      |aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ w n *
        ∏ k : Fin K, (|aeval (u k : ℝ) (cyclotomicTracePoly n)| ^ w n) ^ ((p k : ℝ) / (N : ℝ)) := by
    intro n _
    rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun k _ => by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ (ne_of_gt hNpos),
      ← Real.finsetProd_rpow _ _ (fun k _ => by positivity)]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_comm] at h1
  have hnodes : ∏ k : Fin K, ∏ n ∈ S,
        (|aeval (u k : ℝ) (cyclotomicTracePoly n)| ^ w n) ^ ((p k : ℝ) / (N : ℝ)) ≤ M ^ 5 := by
    have hinner : ∀ k : Fin K,
        ∏ n ∈ S, (|aeval (u k : ℝ) (cyclotomicTracePoly n)| ^ w n) ^ ((p k : ℝ) / (N : ℝ)) ≤
          M ^ ((p k : ℝ) / (N : ℝ)) := by
      intro k
      rw [Real.finsetProd_rpow _ _ (fun n _ => Real.rpow_nonneg (abs_nonneg _) _)]
      have hu_mem : (u k : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := by
        have hlo : (-2 : ℝ) < (u k : ℝ) := by exact_mod_cast (hu_bd k).1
        have hhi : (u k : ℝ) < (2 : ℝ) := by exact_mod_cast (hu_bd k).2
        exact ⟨le_of_lt hlo, le_of_lt hhi⟩
      exact Real.rpow_le_rpow (Finset.prod_nonneg fun n _ => Real.rpow_nonneg (abs_nonneg _) _)
        (hbound (u k : ℝ) hu_mem) (by positivity)
    have hle1 : ∏ k : Fin K, ∏ n ∈ S,
          (|aeval (u k : ℝ) (cyclotomicTracePoly n)| ^ w n) ^ ((p k : ℝ) / (N : ℝ)) ≤
        ∏ k : Fin K, M ^ ((p k : ℝ) / (N : ℝ)) :=
      finset_prod_le_prod_real Finset.univ (fun k _ => Finset.prod_nonneg fun n _ =>
        Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _) (fun k _ => hinner k)
    by_cases hM0 : M = 0
    · subst hM0
      have hexk : ∃ k : Fin K, 0 < p k := by
        by_contra hall; push Not at hall
        have h0 : ∑ k : Fin K, p k = 0 := Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hall k)
        omega
      obtain ⟨k0, hk0⟩ := hexk
      have h0prod : ∏ k : Fin K, (0 : ℝ) ^ ((p k : ℝ) / (N : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k0) (Real.zero_rpow (ne_of_gt (by positivity)))
      rw [h0prod] at hle1
      simpa using hle1
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      rw [← Real.rpow_sum_of_pos hMpos, ← Finset.sum_div] at hle1
      have hsumR : ∑ k : Fin K, (p k : ℝ) = 5 * (N : ℝ) := by
        have := congrArg (fun t : ℕ => (t : ℝ)) hp_sum
        simpa [Nat.cast_sum] using this
      rw [hsumR, mul_div_cancel_right₀ _ (ne_of_gt hNpos),
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle1
      exact hle1
  have hA_nn : 0 ≤ ∏ n ∈ S, |aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ w n :=
    Finset.prod_nonneg fun n _ => Real.rpow_nonneg (abs_nonneg _) _
  exact le_trans h1 (mul_le_mul_of_nonneg_left hnodes hA_nn)

/-! ### Theorem 3B (Part 3): Exact `B = 8` (`φ(n) ≤ 8`) Basis Completeness & Pure-Kernel `decide` Certificate -/

private lemma totient_le_eight_prime_pow {n p : ℕ} (hn : 1 ≤ n) (htot : Nat.totient n ≤ 8)
    (hp : p ∈ n.primeFactors) :
    (p - 1) * p ^ (n.factorization p - 1) ≤ 8 := by
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ^ (n.factorization p) ∣ n := Nat.ordProj_dvd n p
  have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hcop : Nat.Coprime (p ^ (n.factorization p)) (n / p ^ (n.factorization p)) :=
    (Nat.coprime_ordCompl hp_prime (by omega : n ≠ 0)).pow_left _
  have hmul : p ^ (n.factorization p) * (n / p ^ (n.factorization p)) = n :=
    Nat.mul_div_cancel' hdvd
  have htot_eq : Nat.totient n =
      Nat.totient (p ^ (n.factorization p)) * Nat.totient (n / p ^ (n.factorization p)) := by
    conv_lhs => rw [← hmul]
    exact Nat.totient_mul hcop
  have hq_pos : 0 < n / p ^ (n.factorization p) :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hp_prime.pos _)
  have htot_q_ge1 : 1 ≤ Nat.totient (n / p ^ (n.factorization p)) := Nat.totient_pos.mpr hq_pos
  have hle_tot : Nat.totient (p ^ (n.factorization p)) ≤ Nat.totient n := by
    rw [htot_eq]; exact Nat.le_mul_of_pos_right _ htot_q_ge1
  rw [Nat.totient_prime_pow hp_prime hpos] at hle_tot
  have : (p - 1) * p ^ (n.factorization p - 1) = p ^ (n.factorization p - 1) * (p - 1) := mul_comm _ _
  omega

private def checkB8Grid : Bool :=
  (List.range 5).all fun a =>
    (List.range 3).all fun b =>
      (List.range 2).all fun c =>
        (List.range 2).all fun d =>
          let n := 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d
          let phi2 := if a = 0 then 1 else 2 ^ (a - 1)
          let phi3 := if b = 0 then 1 else 2 * 3 ^ (b - 1)
          let phi5 := if c = 0 then 1 else 4
          let phi7 := if d = 0 then 1 else 6
          !(phi2 * phi3 * phi5 * phi7 ≤ 8) || (n ∈ cyclotomicOrdersB8)

private lemma checkB8Grid_true : checkB8Grid = true := by decide

/-- Exact completeness of `cyclotomicOrdersB8`: `1 ≤ n ∧ φ(n) ≤ 8 ↔ n ∈ cyclotomicOrdersB8`. -/
theorem mem_cyclotomicOrdersB8_iff (n : ℕ) :
    (1 ≤ n ∧ Nat.totient n ≤ 8) ↔ n ∈ cyclotomicOrdersB8 := by
  constructor
  · rintro ⟨hn, htot⟩
    have hsub : n.primeFactors ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hbd := totient_le_eight_prime_pow hn htot hp
      have hpow1 : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hp_prime.pos
      have hp_sub : p - 1 ≤ (p - 1) * p ^ (n.factorization p - 1) :=
        Nat.le_mul_of_pos_right _ hpow1
      have hp9 : p ≤ 9 := by omega
      have hp2 : 2 ≤ p := hp_prime.two_le
      interval_cases p
      · decide
      · decide
      · exact absurd hp_prime (by decide)
      · decide
      · exact absurd hp_prime (by decide)
      · decide
      · exact absurd hp_prime (by decide)
      · exact absurd hp_prime (by decide)
    have ha : n.factorization 2 < 5 := by
      by_cases h2 : 2 ∈ n.primeFactors
      · have hbd := totient_le_eight_prime_pow hn htot h2
        by_contra hge; push Not at hge
        have : 16 ≤ 2 ^ (n.factorization 2 - 1) := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (n.factorization 2 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h2
        omega
    have hb : n.factorization 3 < 3 := by
      by_cases h3 : 3 ∈ n.primeFactors
      · have hbd := totient_le_eight_prime_pow hn htot h3
        by_contra hge; push Not at hge
        have : 9 ≤ 3 ^ (n.factorization 3 - 1) := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ (n.factorization 3 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : n.factorization 3 = 0 := Finsupp.notMem_support_iff.mp h3
        omega
    have hc : n.factorization 5 < 2 := by
      by_cases h5 : 5 ∈ n.primeFactors
      · have hbd := totient_le_eight_prime_pow hn htot h5
        by_contra hge; push Not at hge
        have : 5 ≤ 5 ^ (n.factorization 5 - 1) := by
          calc 5 = 5 ^ 1 := by norm_num
            _ ≤ 5 ^ (n.factorization 5 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : n.factorization 5 = 0 := Finsupp.notMem_support_iff.mp h5
        omega
    have hd : n.factorization 7 < 2 := by
      by_cases h7 : 7 ∈ n.primeFactors
      · have hbd := totient_le_eight_prime_pow hn htot h7
        by_contra hge; push Not at hge
        have : 7 ≤ 7 ^ (n.factorization 7 - 1) := by
          calc 7 = 7 ^ 1 := by norm_num
            _ ≤ 7 ^ (n.factorization 7 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : n.factorization 7 = 0 := Finsupp.notMem_support_iff.mp h7
        omega
    have hn_eq : n = 2 ^ (n.factorization 2) * 3 ^ (n.factorization 3) *
        5 ^ (n.factorization 5) * 7 ^ (n.factorization 7) := by
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      rw [Finsupp.prod] at hprod
      have hsup : n.factorization.support ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
        simpa [Nat.support_factorization] using hsub
      have heq := Finset.prod_subset (f := fun p => p ^ n.factorization p) hsup (fun p _ hp => by
        have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        rw [this, pow_zero])
      rw [hprod] at heq
      conv_lhs => rw [heq]
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    set a := n.factorization 2
    set b := n.factorization 3
    set c := n.factorization 5
    set d := n.factorization 7
    have hphi_eq : Nat.totient n =
        (if a = 0 then 1 else 2 ^ (a - 1)) * (if b = 0 then 1 else 2 * 3 ^ (b - 1)) *
        (if c = 0 then 1 else 4) * (if d = 0 then 1 else 6) := by
      rw [hn_eq]
      have hcop1 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d) :=
        ((Nat.Coprime.pow a d (by decide)).mul_left (Nat.Coprime.pow b d (by decide))).mul_left
          (Nat.Coprime.pow c d (by decide))
      have hcop2 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
        (Nat.Coprime.pow a c (by decide)).mul_left (Nat.Coprime.pow b c (by decide))
      have hcop3 : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by decide)
      rw [Nat.totient_mul hcop1, Nat.totient_mul hcop2, Nat.totient_mul hcop3]
      have h2 : Nat.totient (2 ^ a) = if a = 0 then 1 else 2 ^ (a - 1) := by
        rcases a with _ | a
        · simp
        · rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a)]; simp
      have h3 : Nat.totient (3 ^ b) = if b = 0 then 1 else 2 * 3 ^ (b - 1) := by
        rcases b with _ | b
        · simp
        · rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos b)]; simp; ring
      have h5 : Nat.totient (5 ^ c) = if c = 0 then 1 else 4 := by
        interval_cases c <;> decide
      have h7 : Nat.totient (7 ^ d) = if d = 0 then 1 else 6 := by
        interval_cases d <;> decide
      rw [h2, h3, h5, h7]
    rw [hphi_eq] at htot
    have hgrid := checkB8Grid_true
    simp only [checkB8Grid, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq] at hgrid
    have hres := hgrid a ha b hb c hc d hd
    rcases hres with hnot | hmem
    · exact absurd htot hnot
    · rwa [hn_eq]
  · intro hmem
    simp only [cyclotomicOrdersB8, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Polynomial constructed from ascending integer coefficient list `[c_0, c_1, ..., c_d]`. -/
noncomputable def polyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: rest => C c + X * polyOfList rest

/-- Exact ascending integer coefficients of `Ψ_n(u)` for `n ∈ cyclotomicOrdersB8` (returns `[1]` for unlisted `n`). -/
def psiCoeffsB8 : ℕ → List ℤ
  | 1  => [-2, 1]
  | 2  => [2, 1]
  | 3  => [1, 1]
  | 4  => [0, 1]
  | 5  => [-1, 1, 1]
  | 6  => [-1, 1]
  | 7  => [-1, -2, 1, 1]
  | 8  => [-2, 0, 1]
  | 9  => [1, -3, 0, 1]
  | 10 => [-1, -1, 1]
  | 12 => [-3, 0, 1]
  | 14 => [1, -2, -1, 1]
  | 15 => [1, 4, -4, -1, 1]
  | 16 => [2, 0, -4, 0, 1]
  | 18 => [-1, -3, 0, 1]
  | 20 => [5, 0, -5, 0, 1]
  | 24 => [1, 0, -4, 0, 1]
  | 30 => [1, -4, -4, 1, 1]
  | _  => [1]

private lemma cyclotomic_eq_of_mul_properDivisors {n : ℕ} (hn : 0 < n) (P : Polynomial ℤ)
    (h : P * ∏ d ∈ n.properDivisors, cyclotomic d ℤ = X ^ n - 1) :
    cyclotomic n ℤ = P := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  rw [← Nat.cons_self_properDivisors (ne_of_gt hn), Finset.prod_cons] at hprod
  have hne : ∏ d ∈ n.properDivisors, cyclotomic d ℤ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun d _ => Polynomial.cyclotomic_ne_zero d ℤ
  exact mul_right_cancel₀ hne (hprod.trans h.symm)

private lemma cyclotomic_seven_int :
    cyclotomic 7 ℤ = X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 7 = {1} := by decide
  rw [hd, Finset.prod_singleton, Polynomial.cyclotomic_one]; ring

private lemma cyclotomic_eight_int : cyclotomic 8 ℤ = X ^ 4 + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 8 = {1, 2, 4} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, cyclotomic_four_int]; ring

private lemma cyclotomic_nine_int : cyclotomic 9 ℤ = X ^ 6 + X ^ 3 + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 9 = {1, 3} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_three]; ring

private lemma cyclotomic_twelve_int : cyclotomic 12 ℤ = X ^ 4 - X ^ 2 + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 12 = {1, 2, 3, 4, 6} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, Polynomial.cyclotomic_three,
    cyclotomic_four_int, Polynomial.cyclotomic_six]; ring

private lemma cyclotomic_fourteen_int :
    cyclotomic 14 ℤ = X ^ 6 - X ^ 5 + X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 14 = {1, 2, 7} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, cyclotomic_seven_int]; ring

private lemma cyclotomic_fifteen_int :
    cyclotomic 15 ℤ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 15 = {1, 3, 5} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_three, cyclotomic_five_int]; ring

private lemma cyclotomic_sixteen_int : cyclotomic 16 ℤ = X ^ 8 + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 16 = {1, 2, 4, 8} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, cyclotomic_four_int,
    cyclotomic_eight_int]; ring

private lemma cyclotomic_eighteen_int : cyclotomic 18 ℤ = X ^ 6 - X ^ 3 + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 18 = {1, 2, 3, 6, 9} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, Polynomial.cyclotomic_three,
    Polynomial.cyclotomic_six, cyclotomic_nine_int]; ring

private lemma cyclotomic_twenty_int :
    cyclotomic 20 ℤ = X ^ 8 - X ^ 6 + X ^ 4 - X ^ 2 + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 20 = {1, 2, 4, 5, 10} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, cyclotomic_four_int,
    cyclotomic_five_int, cyclotomic_ten_int]; ring

private lemma cyclotomic_twentyfour_int : cyclotomic 24 ℤ = X ^ 8 - X ^ 4 + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 24 = {1, 2, 3, 4, 6, 8, 12} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, Polynomial.cyclotomic_three,
    cyclotomic_four_int, Polynomial.cyclotomic_six, cyclotomic_eight_int,
    cyclotomic_twelve_int]; ring

private lemma cyclotomic_thirty_int :
    cyclotomic 30 ℤ = X ^ 8 + X ^ 7 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by
  apply cyclotomic_eq_of_mul_properDivisors (by norm_num)
  have hd : Nat.properDivisors 30 = {1, 2, 3, 5, 6, 10, 15} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, Polynomial.cyclotomic_three,
    cyclotomic_five_int, Polynomial.cyclotomic_six, cyclotomic_ten_int,
    cyclotomic_fifteen_int]; ring

private lemma polyOfList_monic_deg_ne {cs : List ℤ} (hlast : cs.getLast? = some 1) :
    (polyOfList cs).natDegree = cs.length - 1 ∧ polyOfList cs ≠ 0 := by
  induction cs with
  | nil => simp at hlast
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [polyOfList, mul_zero, add_zero, map_one, List.length_singleton, Nat.sub_self,
        Polynomial.natDegree_one, ne_eq, one_ne_zero, not_false_eq_true, and_self]
    | cons c' rest' =>
      have hlast' : (c' :: rest').getLast? = some 1 := by simpa using hlast
      obtain ⟨hdeg, hne⟩ := ih hlast'
      have hXne : X * polyOfList (c' :: rest') ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hne
      have hXdeg : (X * polyOfList (c' :: rest')).natDegree = (c' :: rest').length := by
        rw [Polynomial.natDegree_X_mul hne, hdeg]
        simp
      have hCdeg : (C c).natDegree < (X * polyOfList (c' :: rest')).natDegree := by
        rw [Polynomial.natDegree_C, hXdeg]
        simp
      have htot_deg : (C c + X * polyOfList (c' :: rest')).natDegree = (c' :: rest').length := by
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hCdeg, hXdeg]
      have htot_ne : C c + X * polyOfList (c' :: rest') ≠ 0 := by
        intro h0
        have := congrArg Polynomial.natDegree h0
        rw [htot_deg, Polynomial.natDegree_zero] at this
        simp at this
      exact ⟨by simpa [polyOfList] using htot_deg, by simpa [polyOfList] using htot_ne⟩

private lemma recipFromTrace_eq_poly_of_deg1 (c0 c1 : ℤ) :
    recipFromTrace 1 (C c0 + X * (C c1 + X * 0)) = C c0 * X + C c1 * (X ^ 2 + 1) := by
  have h1 : C c0 + X * (C c1 + X * 0) = C c0 + C c1 * X := by ring
  rw [h1]
  simp only [recipFromTrace, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : (C c0 + C c1 * X).coeff 0 = c0 := by simp
  have hc1 : (C c0 + C c1 * X).coeff 1 = c1 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]; simp
  rw [hc0, hc1]; ring

private lemma recipFromTrace_eq_poly_of_deg2 (c0 c1 c2 : ℤ) :
    recipFromTrace 2 (C c0 + X * (C c1 + X * (C c2 + X * 0))) =
      C c0 * X ^ 2 + C c1 * X * (X ^ 2 + 1) + C c2 * (X ^ 2 + 1) ^ 2 := by
  have h2 : C c0 + X * (C c1 + X * (C c2 + X * 0)) = C c0 + C c1 * X + C c2 * X ^ 2 := by ring
  rw [h2]
  simp only [recipFromTrace, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : (C c0 + C c1 * X + C c2 * X ^ 2).coeff 0 = c0 := by simp
  have hc1 : (C c0 + C c1 * X + C c2 * X ^ 2).coeff 1 = c1 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]; simp
  have hc2 : (C c0 + C c1 * X + C c2 * X ^ 2).coeff 2 = c2 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]; simp
  rw [hc0, hc1, hc2]; ring

private lemma recipFromTrace_eq_poly_of_deg3 (c0 c1 c2 c3 : ℤ) :
    recipFromTrace 3 (C c0 + X * (C c1 + X * (C c2 + X * (C c3 + X * 0)))) =
      C c0 * X ^ 3 + C c1 * X ^ 2 * (X ^ 2 + 1) + C c2 * X * (X ^ 2 + 1) ^ 2 +
        C c3 * (X ^ 2 + 1) ^ 3 := by
  have h3 : C c0 + X * (C c1 + X * (C c2 + X * (C c3 + X * 0))) =
      C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 := by ring
  rw [h3]
  simp only [recipFromTrace, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3).coeff 0 = c0 := by simp
  have hc1 : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3).coeff 1 = c1 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]; simp
  have hc2 : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3).coeff 2 = c2 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]; simp
  have hc3 : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3).coeff 3 = c3 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]; simp
  rw [hc0, hc1, hc2, hc3]; ring

private lemma recipFromTrace_eq_poly_of_deg4 (c0 c1 c2 c3 c4 : ℤ) :
    recipFromTrace 4 (C c0 + X * (C c1 + X * (C c2 + X * (C c3 + X * (C c4 + X * 0))))) =
      C c0 * X ^ 4 + C c1 * X ^ 3 * (X ^ 2 + 1) + C c2 * X ^ 2 * (X ^ 2 + 1) ^ 2 +
        C c3 * X * (X ^ 2 + 1) ^ 3 + C c4 * (X ^ 2 + 1) ^ 4 := by
  have h4 : C c0 + X * (C c1 + X * (C c2 + X * (C c3 + X * (C c4 + X * 0)))) =
      C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4 := by ring
  rw [h4]
  simp only [recipFromTrace, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 0 = c0 := by simp
  have hc1 : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 1 = c1 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]; simp
  have hc2 : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 2 = c2 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]; simp
  have hc3 : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 3 = c3 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]; simp
  have hc4 : (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3 + C c4 * X ^ 4).coeff 4 = c4 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]; simp
  rw [hc0, hc1, hc2, hc3, hc4]; ring

/-- Non-vacuity bridge: `polyOfList (psiCoeffsB8 n)` equals the canonical `cyclotomicTracePoly n`
for all 18 cyclotomic orders `n ∈ cyclotomicOrdersB8` (`1 ≤ n`, `φ(n) ≤ 8`). -/
theorem psiPolyB8_eq_cyclotomicTracePoly {n : ℕ} (hn : n ∈ cyclotomicOrdersB8) :
    polyOfList (psiCoeffsB8 n) = cyclotomicTracePoly n := by
  simp only [cyclotomicOrdersB8, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [psiCoeffsB8, polyOfList, cyclotomicTracePoly]; ring
  · simp [psiCoeffsB8, polyOfList, cyclotomicTracePoly]; ring
  · symm; simp only [cyclotomicTracePoly, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 3) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 1) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, recipFromTrace_eq_poly_of_deg1,
      Polynomial.cyclotomic_three]; simp only [map_one]; ring
  · symm; simp only [cyclotomicTracePoly, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 4) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 1) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, recipFromTrace_eq_poly_of_deg1,
      cyclotomic_four_int]; simp only [map_zero, map_one]; ring
  · symm; simp only [cyclotomicTracePoly, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 5) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 2) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, recipFromTrace_eq_poly_of_deg2,
      cyclotomic_five_int]; simp only [map_neg, map_one]; ring
  · symm; simp only [cyclotomicTracePoly, show (6 : ℕ) ≠ 1 by decide, show (6 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 6) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 1) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, recipFromTrace_eq_poly_of_deg1,
      Polynomial.cyclotomic_six]; simp only [map_neg, map_one]; ring
  · symm; simp only [cyclotomicTracePoly, show (7 : ℕ) ≠ 1 by decide, show (7 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 7) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 3) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList,
      recipFromTrace_eq_poly_of_deg3, cyclotomic_seven_int]; simp only [map_neg, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (8 : ℕ) ≠ 1 by decide, show (8 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 8) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 2) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, recipFromTrace_eq_poly_of_deg2,
      cyclotomic_eight_int]; simp only [map_neg, map_zero, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (9 : ℕ) ≠ 1 by decide, show (9 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 9) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 3) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList,
      recipFromTrace_eq_poly_of_deg3, cyclotomic_nine_int]; simp only [map_neg, map_zero, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (10 : ℕ) ≠ 1 by decide, show (10 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 10) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 2) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, recipFromTrace_eq_poly_of_deg2,
      cyclotomic_ten_int]; simp only [map_neg, map_one]; ring
  · symm; simp only [cyclotomicTracePoly, show (12 : ℕ) ≠ 1 by decide, show (12 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 12) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 2) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, recipFromTrace_eq_poly_of_deg2,
      cyclotomic_twelve_int]; simp only [map_neg, map_zero, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (14 : ℕ) ≠ 1 by decide, show (14 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 14) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 3) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList,
      recipFromTrace_eq_poly_of_deg3, cyclotomic_fourteen_int]; simp only [map_neg, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (15 : ℕ) ≠ 1 by decide, show (15 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 15) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 4) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList,
      recipFromTrace_eq_poly_of_deg4, cyclotomic_fifteen_int]; simp only [map_neg, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (16 : ℕ) ≠ 1 by decide, show (16 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 16) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 4) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList,
      recipFromTrace_eq_poly_of_deg4, cyclotomic_sixteen_int]; simp only [map_neg, map_zero, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (18 : ℕ) ≠ 1 by decide, show (18 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 18) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 3) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList,
      recipFromTrace_eq_poly_of_deg3, cyclotomic_eighteen_int]; simp only [map_neg, map_zero, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (20 : ℕ) ≠ 1 by decide, show (20 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 20) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 4) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList,
      recipFromTrace_eq_poly_of_deg4, cyclotomic_twenty_int]; simp only [map_neg, map_zero, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (24 : ℕ) ≠ 1 by decide, show (24 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 24) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 4) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList,
      recipFromTrace_eq_poly_of_deg4, cyclotomic_twentyfour_int]; simp only [map_neg, map_zero, map_one, map_ofNat]; ring
  · symm; simp only [cyclotomicTracePoly, show (30 : ℕ) ≠ 1 by decide, show (30 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hmn := polyOfList_monic_deg_ne (cs := psiCoeffsB8 30) (by decide)
    refine tracePoly_eq_of_recipFromTrace (m := 4) hmn.1 hmn.2 ?_
    rw [psiCoeffsB8, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList, polyOfList,
      recipFromTrace_eq_poly_of_deg4, cyclotomic_thirty_int]; simp only [map_neg, map_one, map_ofNat]; ring

/-- Zero-GCD cleared-denominator Horner evaluation of `polyOfList cs` at `a / b` (`b > 0`). -/
def evalCleared (cs : List ℤ) (a : ℤ) (b : ℕ) : ℤ × ℕ :=
  match cs with
  | [] => (0, 1)
  | [c] => (c, 1)
  | c :: rest =>
    let r := evalCleared rest a b
    (c * (b : ℤ) * (r.2 : ℤ) + a * r.1, b * r.2)

private lemma evalCleared_sound (cs : List ℤ) (a : ℤ) {b : ℕ} (hb : 0 < b) :
    0 < (evalCleared cs a b).2 ∧
    ((evalCleared cs a b).1 : ℝ) / ((evalCleared cs a b).2 : ℝ) =
      aeval ((a : ℝ) / (b : ℝ)) (polyOfList cs) := by
  induction cs with
  | nil => simp [evalCleared, polyOfList]
  | cons c rest ih =>
    cases rest with
    | nil => simp [evalCleared, polyOfList]
    | cons c' rest' =>
      obtain ⟨hden_pos, hval⟩ := ih
      change 0 < b * (evalCleared (c' :: rest') a b).2 ∧
        ((c * (b : ℤ) * ((evalCleared (c' :: rest') a b).2 : ℤ) +
          a * (evalCleared (c' :: rest') a b).1 : ℤ) : ℝ) /
          ((b * (evalCleared (c' :: rest') a b).2 : ℕ) : ℝ) =
        aeval ((a : ℝ) / (b : ℝ)) (C c + X * polyOfList (c' :: rest'))
      simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast]
      refine ⟨Nat.mul_pos hb hden_pos, ?_⟩
      rw [← hval]
      have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
      have hdR : ((evalCleared (c' :: rest') a b).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hden_pos)
      push_cast
      field_simp [hbR, hdR]

/-- Zero-GCD cleared-denominator product `∏ (a, b, p) ∈ nodes, |Ψ(a / b)| ^ p` as `(Num, Den)`. -/
def prodCleared (cs : List ℤ) (nodes : List (ℤ × ℕ × ℕ)) : ℕ × ℕ :=
  nodes.foldl (fun acc t =>
    let r := evalCleared cs t.1 t.2.1
    (acc.1 * r.1.natAbs ^ t.2.2, acc.2 * r.2 ^ t.2.2)) (1, 1)

private lemma prodCleared_sound_aux (cs : List ℤ) (nodes : List (ℤ × ℕ × ℕ)) (acc : ℕ × ℕ)
    (hacc : 0 < acc.2) (hb : ∀ t ∈ nodes, 0 < t.2.1) :
    let res := nodes.foldl (fun st t =>
      let r := evalCleared cs t.1 t.2.1
      (st.1 * r.1.natAbs ^ t.2.2, st.2 * r.2 ^ t.2.2)) acc
    0 < res.2 ∧
    (res.1 : ℝ) / (res.2 : ℝ) =
      ((acc.1 : ℝ) / (acc.2 : ℝ)) *
        (nodes.map fun t => |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (polyOfList cs)| ^ t.2.2).prod := by
  induction nodes generalizing acc with
  | nil => simp [hacc]
  | cons t rest ih =>
    have ht : 0 < t.2.1 := hb t List.mem_cons_self
    have hrest : ∀ x ∈ rest, 0 < x.2.1 := fun x hx => hb x (List.mem_cons_of_mem t hx)
    obtain ⟨hden_pos, hval⟩ := evalCleared_sound cs t.1 ht
    have hacc' : 0 < acc.2 * (evalCleared cs t.1 t.2.1).2 ^ t.2.2 :=
      Nat.mul_pos hacc (pow_pos hden_pos _)
    obtain ⟨hres_pos, hres_eq⟩ := ih
      (acc.1 * (evalCleared cs t.1 t.2.1).1.natAbs ^ t.2.2,
       acc.2 * (evalCleared cs t.1 t.2.1).2 ^ t.2.2) hacc' hrest
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    refine ⟨hres_pos, ?_⟩
    rw [hres_eq]
    have habs : |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (polyOfList cs)| =
        ((evalCleared cs t.1 t.2.1).1.natAbs : ℝ) / ((evalCleared cs t.1 t.2.1).2 : ℝ) := by
      rw [← hval, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((evalCleared cs t.1 t.2.1).2 : ℝ))]
      congr 1
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs, div_pow]
    push_cast
    ring

private lemma prodCleared_ge_one {cs : List ℤ} {nodes : List (ℤ × ℕ × ℕ)}
    (hb : ∀ t ∈ nodes, 0 < t.2.1)
    (hle : (prodCleared cs nodes).2 ≤ (prodCleared cs nodes).1) :
    (1 : ℝ) ≤ (nodes.map fun t => |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (polyOfList cs)| ^ t.2.2).prod := by
  obtain ⟨hpos, heq⟩ := prodCleared_sound_aux cs nodes (1, 1) (by decide) hb
  simp only [Nat.cast_one, div_one, one_mul] at heq
  rw [← prodCleared] at hpos heq
  rw [← heq, one_le_div (by positivity)]
  exact_mod_cast hle

/-- Full node list prepending `(gammaSub = 2026417/1000000, N = 12)` to `universalD12CertNodes`. -/
def universalD12CertFullNodes : List (ℤ × ℕ × ℕ) :=
  (2026417, 1000000, 12) :: universalD12CertNodes

/-- Pure-kernel Boolean verifier checking `|Ψ_n(γ_sub)|^12 * ∏_k |Ψ_n(u_k)|^{p_k} ≥ 1`
in cleared-denominator exact arithmetic for supported `n ∈ cyclotomicOrdersB8` (via `psiCoeffsB8 n`). -/
def certCheckPolyB8 (n : ℕ) : Bool :=
  let r := prodCleared (psiCoeffsB8 n) universalD12CertFullNodes
  decide (r.2 ≤ r.1)

/-- Pure-kernel Boolean verifier checking all 18 cyclotomic basis polynomials up to `B = 8`. -/
def certCheckAllB8 : Bool :=
  cyclotomicOrdersB8.all certCheckPolyB8

/-- Structural verification of `universalD12CertNodes`:
16 nodes, strictly positive integer weights summing to `5 * 12 = 60`, positive denominators,
and every support node strictly inside `(-2, 2)`. -/
theorem universalD12Cert_weights_and_domain :
    universalD12CertNodes.length = 16 ∧
    (universalD12CertNodes.map fun t => t.2.2).sum = 60 ∧
    ∀ t ∈ universalD12CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ) := by
  decide

/-- Pure-kernel `decide` certification (`universalD12Cert_check_decide`, zero `native_decide`,
zero `set_option`) of all 18 cyclotomic-trace inequalities for `universalD12CertNodes` at `γ_sub = 2026417/1000000`. -/
theorem universalD12Cert_check_decide : certCheckAllB8 = true := by
  decide

/-- **Theorem 3B (Part 3 — Pure-Kernel Certified `d = 12, N = 12, B = 8` Certificate):**
At `γ_sub = 2026417/1000000 < Ω₀ + Ω₀⁻¹`, every cyclotomic trace polynomial `Ψ_n` with
`1 ≤ n` and `φ(n) ≤ 8` (all 18 positive orders up to `n = 30`) satisfies
`1 ≤ |Ψ_n(γ_sub)| ^ 12 * ∏_{k=1}^{16} |Ψ_n(u_k)| ^ p_k`. -/
theorem universalD12Cert_sound_B8 {n : ℕ} (hn1 : 1 ≤ n) (hphi : Nat.totient n ≤ 8) :
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ 12 *
      (universalD12CertNodes.map fun t =>
        |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod := by
  have hmem : n ∈ cyclotomicOrdersB8 := (mem_cyclotomicOrdersB8_iff n).mp ⟨hn1, hphi⟩
  rw [← psiPolyB8_eq_cyclotomicTracePoly hmem]
  have hcheck : certCheckPolyB8 n = true :=
    (List.all_eq_true.mp universalD12Cert_check_decide) n hmem
  have hle : (prodCleared (psiCoeffsB8 n) universalD12CertFullNodes).2 ≤
      (prodCleared (psiCoeffsB8 n) universalD12CertFullNodes).1 :=
    of_decide_eq_true hcheck
  have hb : ∀ t ∈ universalD12CertFullNodes, 0 < t.2.1 := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · norm_num
    · exact (universalD12Cert_weights_and_domain.2.2 t ht').1
  have hprod := prodCleared_ge_one hb hle
  simp only [universalD12CertFullNodes, List.map_cons, List.prod_cons] at hprod
  have hgs : ((2026417 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) = (gammaSub : ℝ) := by
    simp [gammaSub]
  rwa [hgs] at hprod

private lemma lp_collapse_of_cert_nodes (S : Finset ℕ) (γ : ℝ) (N K d : ℕ)
    (u : Fin K → ℝ) (p : Fin K → ℕ) (hN : 1 ≤ N)
    (hu_in : ∀ k : Fin K, u k ∈ Set.Icc (-2 : ℝ) 2)
    (hp_sum : ∑ k : Fin K, p k = d * N)
    (hd : 1 ≤ d)
    (hcert : ∀ n ∈ S, (1 : ℝ) ≤ |aeval γ (cyclotomicTracePoly n)| ^ N *
      ∏ k : Fin K, |aeval (u k) (cyclotomicTracePoly n)| ^ (p k))
    (w : ℕ → ℝ) (M : ℝ) (hw : ∀ n ∈ S, 0 ≤ w n) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∏ n ∈ S, |aeval t (cyclotomicTracePoly n)| ^ w n ≤ M) :
    (1 : ℝ) ≤ (∏ n ∈ S, |aeval γ (cyclotomicTracePoly n)| ^ w n) * M ^ d := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ ∏ n ∈ S,
      (|aeval γ (cyclotomicTracePoly n)| ^ N *
        ∏ k : Fin K, |aeval (u k) (cyclotomicTracePoly n)| ^ (p k)) ^ (w n / (N : ℝ)) := by
    refine finset_one_le_prod S fun n hn => ?_
    exact Real.one_le_rpow (hcert n hn) (div_nonneg (hw n hn) (le_of_lt hNpos))
  have hsplit : ∀ n ∈ S,
      (|aeval γ (cyclotomicTracePoly n)| ^ N *
        ∏ k : Fin K, |aeval (u k) (cyclotomicTracePoly n)| ^ (p k)) ^ (w n / (N : ℝ)) =
      |aeval γ (cyclotomicTracePoly n)| ^ w n *
        ∏ k : Fin K, (|aeval (u k) (cyclotomicTracePoly n)| ^ w n) ^ ((p k : ℝ) / (N : ℝ)) := by
    intro n _
    rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun k _ => by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ (ne_of_gt hNpos),
      ← Real.finsetProd_rpow _ _ (fun k _ => by positivity)]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_comm] at h1
  have hnodes : ∏ k : Fin K, ∏ n ∈ S,
        (|aeval (u k) (cyclotomicTracePoly n)| ^ w n) ^ ((p k : ℝ) / (N : ℝ)) ≤ M ^ d := by
    have hinner : ∀ k : Fin K,
        ∏ n ∈ S, (|aeval (u k) (cyclotomicTracePoly n)| ^ w n) ^ ((p k : ℝ) / (N : ℝ)) ≤
          M ^ ((p k : ℝ) / (N : ℝ)) := by
      intro k
      rw [Real.finsetProd_rpow _ _ (fun n _ => Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (Finset.prod_nonneg fun n _ => Real.rpow_nonneg (abs_nonneg _) _)
        (hbound (u k) (hu_in k)) (by positivity)
    have hle1 := finset_prod_le_prod_real Finset.univ
      (fun k _ => Finset.prod_nonneg fun n _ => Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _)
      (fun k _ => hinner k)
    by_cases hM0 : M = 0
    · subst hM0
      have hexk : ∃ k : Fin K, 0 < p k := by
        by_contra hall; push Not at hall
        have h0 : ∑ k : Fin K, p k = 0 := Finset.sum_eq_zero fun k _ => Nat.eq_zero_of_le_zero (hall k)
        have hpos : 0 < d * N := Nat.mul_pos (by omega) (by omega)
        omega
      obtain ⟨k0, hk0⟩ := hexk
      have h0prod : ∏ k : Fin K, (0 : ℝ) ^ ((p k : ℝ) / (N : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k0) (Real.zero_rpow (ne_of_gt (by positivity)))
      rw [h0prod] at hle1
      have hd0 : (0 : ℝ) ^ d = 0 := zero_pow (by omega)
      rwa [hd0]
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      rw [← Real.rpow_sum_of_pos hMpos, ← Finset.sum_div] at hle1
      have hsumR : ∑ k : Fin K, (p k : ℝ) = (d : ℝ) * (N : ℝ) := by
        have := congrArg (fun t : ℕ => (t : ℝ)) hp_sum
        simpa [Nat.cast_sum, Nat.cast_mul] using this
      rw [hsumR, mul_div_cancel_right₀ _ (ne_of_gt hNpos), Real.rpow_natCast] at hle1
      exact hle1
  have hA_nn : 0 ≤ ∏ n ∈ S, |aeval γ (cyclotomicTracePoly n)| ^ w n :=
    Finset.prod_nonneg fun n _ => Real.rpow_nonneg (abs_nonneg _) _
  exact le_trans h1 (mul_le_mul_of_nonneg_left hnodes hA_nn)

/-- **LP Collapse Consequence at `γ_sub = 2026417/1000000` for all `B ≤ 8`:**
For every nonnegative weight function `w : ℕ → ℝ` on `B_8` and upper bound `M ≥ 0` on
`[-2, 2]`, `1 ≤ (∏_{n ∈ B_8} |Ψ_n(γ_sub)|^{w n}) * M ^ 5`. -/
theorem universalD12Cert_lp_collapse_B8 (w : ℕ → ℝ) (M : ℝ)
    (hw : ∀ n ∈ cyclotomicOrdersB8.toFinset, 0 ≤ w n) (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      ∏ n ∈ cyclotomicOrdersB8.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M) :
    (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB8.toFinset,
      |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 5 := by
  have hlen : universalD12CertNodes.length = 16 := universalD12Cert_weights_and_domain.1
  let fNode : Fin 16 → ℤ × ℕ × ℕ := fun k => universalD12CertNodes.get ⟨k.1, by omega⟩
  have hlist_prod : ∀ g : (ℤ × ℕ × ℕ) → ℝ,
      (universalD12CertNodes.map g).prod = ∏ k : Fin 16, g (fNode k) := by
    intro g
    rw [← List.prod_ofFn]
    congr 1
  have hp_sum : ∑ k : Fin 16, (fNode k).2.2 = 5 * 12 := by
    have h1 : (universalD12CertNodes.map fun t => t.2.2).sum = 60 :=
      universalD12Cert_weights_and_domain.2.1
    rw [show 5 * 12 = 60 by norm_num, ← h1, ← List.sum_ofFn]
    congr 1
  apply lp_collapse_of_cert_nodes cyclotomicOrdersB8.toFinset (gammaSub : ℝ) 12 16 5
    (fun k => ((fNode k).1 : ℝ) / ((fNode k).2.1 : ℝ)) (fun k => (fNode k).2.2)
    (by norm_num) _ hp_sum (by norm_num) _ w M hw hM hbound
  · intro k
    obtain ⟨hb, _, hlo, hhi⟩ := universalD12Cert_weights_and_domain.2.2 (fNode k) (List.get_mem _ _)
    have hbR : (0 : ℝ) < ((fNode k).2.1 : ℝ) := by exact_mod_cast hb
    have hloR : -2 * ((fNode k).2.1 : ℝ) < ((fNode k).1 : ℝ) := by exact_mod_cast hlo
    have hhiR : ((fNode k).1 : ℝ) < 2 * ((fNode k).2.1 : ℝ) := by exact_mod_cast hhi
    exact ⟨le_of_lt ((lt_div_iff₀ hbR).mpr hloR), le_of_lt ((div_lt_iff₀ hbR).mpr hhiR)⟩
  · intro n hn
    obtain ⟨hn1, hphi⟩ := (mem_cyclotomicOrdersB8_iff n).mpr (List.mem_toFinset.mp hn)
    have hcert := universalD12Cert_sound_B8 hn1 hphi
    rwa [hlist_prod] at hcert

/-- **Exact `d = 8` (`B = 1`, `N = 1`, `u₁ = -41/30`, multiplicity `3`) Blind-LP Collapse Witness:**
Certifies that the `B = 1` cyclotomic-trace (`{Ψ₁(u), Ψ₂(u)} = {u - 2, u + 2}`, orders `1, 2`)
blind resultant LP already drops strictly below `Ω₀` at degree `d = 8` (`m - 1 = 3`). -/
theorem singleCopyB1Deg8_cert :
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly 1)| *
      |aeval ((-41 : ℝ) / 30) (cyclotomicTracePoly 1)| ^ 3 ∧
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly 2)| *
      |aeval ((-41 : ℝ) / 30) (cyclotomicTracePoly 2)| ^ 3 := by
  constructor <;>
    · simp only [cyclotomicTracePoly, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_sub, map_add,
        aeval_X, map_ofNat, gammaSub]
      norm_num

/-- **LP Collapse Consequence at `d = 8` (`B = 1`):**
For every `w₁, w₂ ≥ 0` and `M ≥ 0` bounding `|u - 2|^{w₁} * |u + 2|^{w₂} ≤ M` on `[-2, 2]`,
`1 ≤ |γ_sub - 2|^{w₁} * |γ_sub + 2|^{w₂} * M ^ 3`. -/
theorem singleCopyB1Deg8_lp_collapse {w₁ w₂ M : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (_hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.Icc (-2 : ℝ) 2, |u - 2| ^ w₁ * |u + 2| ^ w₂ ≤ M) :
    (1 : ℝ) ≤ |(gammaSub : ℝ) - 2| ^ w₁ * |(gammaSub : ℝ) + 2| ^ w₂ * M ^ 3 := by
  obtain ⟨hc1, hc2⟩ := singleCopyB1Deg8_cert
  simp only [cyclotomicTracePoly, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_sub, map_add,
    aeval_X, map_ofNat] at hc1 hc2
  have h1 : (1 : ℝ) ≤ (|(gammaSub : ℝ) - 2| * |(-41 : ℝ) / 30 - 2| ^ 3) ^ w₁ :=
    Real.one_le_rpow hc1 hw₁
  have h2 : (1 : ℝ) ≤ (|(gammaSub : ℝ) + 2| * |(-41 : ℝ) / 30 + 2| ^ 3) ^ w₂ :=
    Real.one_le_rpow hc2 hw₂
  have hu : ((-41 : ℝ) / 30) ∈ Set.Icc (-2 : ℝ) 2 := by norm_num
  have hM_ge : |(-41 : ℝ) / 30 - 2| ^ w₁ * |(-41 : ℝ) / 30 + 2| ^ w₂ ≤ M := hbound _ hu
  have hM3 : (|(-41 : ℝ) / 30 - 2| ^ w₁ * |(-41 : ℝ) / 30 + 2| ^ w₂) ^ 3 ≤ M ^ 3 :=
    pow_le_pow_left₀ (by positivity) hM_ge 3
  rw [Real.mul_rpow (abs_nonneg _) (by positivity)] at h1 h2
  have hp1 : (|(-41 : ℝ) / 30 - 2| ^ 3) ^ w₁ = (|(-41 : ℝ) / 30 - 2| ^ w₁) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _), mul_comm]
  have hp2 : (|(-41 : ℝ) / 30 + 2| ^ 3) ^ w₂ = (|(-41 : ℝ) / 30 + 2| ^ w₂) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _), mul_comm]
  rw [hp1] at h1
  rw [hp2] at h2
  have hmul : (1 : ℝ) ≤ |(gammaSub : ℝ) - 2| ^ w₁ * |(gammaSub : ℝ) + 2| ^ w₂ *
      (|(-41 : ℝ) / 30 - 2| ^ w₁ * |(-41 : ℝ) / 30 + 2| ^ w₂) ^ 3 := by
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (|(gammaSub : ℝ) - 2| ^ w₁ * (|(-41 : ℝ) / 30 - 2| ^ w₁) ^ 3) *
          (|(gammaSub : ℝ) + 2| ^ w₂ * (|(-41 : ℝ) / 30 + 2| ^ w₂) ^ 3) :=
            mul_le_mul h1 h2 (by norm_num) (by positivity)
      _ = |(gammaSub : ℝ) - 2| ^ w₁ * |(gammaSub : ℝ) + 2| ^ w₂ *
          (|(-41 : ℝ) / 30 - 2| ^ w₁ * |(-41 : ℝ) / 30 + 2| ^ w₂) ^ 3 := by ring
  exact le_trans hmul (mul_le_mul_of_nonneg_left hM3 (by positivity))

/-! ### Theorem 3B (Part 4): Pure-Kernel Single-Copy (`N = 1`) LP Bounds for `B = 2, 4, 6, 8` (`d = 16, 20, 26, 50`) -/

private lemma mem_orders_of_mem_B8 {B : ℕ} {orders : List ℕ} {n : ℕ}
    (hn8 : n ∈ cyclotomicOrdersB8) (htot : Nat.totient n ≤ B)
    (hcheck : (cyclotomicOrdersB8.all fun k =>
      !(decide (Nat.totient k ≤ B)) || decide (k ∈ orders)) = true) :
    n ∈ orders := by
  have hall := (List.all_eq_true.mp hcheck) n hn8
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hall
  rcases hall with hnot | hmem
  · exact absurd htot hnot
  · exact hmem

private lemma totient_le_of_mem_orders {B : ℕ} {orders : List ℕ} {n : ℕ}
    (hn : n ∈ orders)
    (hcheck : (orders.all fun k => decide (1 ≤ k ∧ Nat.totient k ≤ B)) = true) :
    1 ≤ n ∧ Nat.totient n ≤ B :=
  of_decide_eq_true ((List.all_eq_true.mp hcheck) n hn)

/-- Exact completeness of `cyclotomicOrdersB2`: `1 ≤ n ∧ φ(n) ≤ 2 ↔ n ∈ cyclotomicOrdersB2`. -/
theorem mem_cyclotomicOrdersB2_iff (n : ℕ) :
    (1 ≤ n ∧ Nat.totient n ≤ 2) ↔ n ∈ cyclotomicOrdersB2 :=
  ⟨fun ⟨hn, htot⟩ =>
     mem_orders_of_mem_B8 ((mem_cyclotomicOrdersB8_iff n).mp ⟨hn, by omega⟩) htot (by decide),
   fun hn => totient_le_of_mem_orders hn (by decide)⟩

/-- Exact completeness of `cyclotomicOrdersB4`: `1 ≤ n ∧ φ(n) ≤ 4 ↔ n ∈ cyclotomicOrdersB4`. -/
theorem mem_cyclotomicOrdersB4_iff (n : ℕ) :
    (1 ≤ n ∧ Nat.totient n ≤ 4) ↔ n ∈ cyclotomicOrdersB4 :=
  ⟨fun ⟨hn, htot⟩ =>
     mem_orders_of_mem_B8 ((mem_cyclotomicOrdersB8_iff n).mp ⟨hn, by omega⟩) htot (by decide),
   fun hn => totient_le_of_mem_orders hn (by decide)⟩

/-- Exact completeness of `cyclotomicOrdersB6`: `1 ≤ n ∧ φ(n) ≤ 6 ↔ n ∈ cyclotomicOrdersB6`. -/
theorem mem_cyclotomicOrdersB6_iff (n : ℕ) :
    (1 ≤ n ∧ Nat.totient n ≤ 6) ↔ n ∈ cyclotomicOrdersB6 :=
  ⟨fun ⟨hn, htot⟩ =>
     mem_orders_of_mem_B8 ((mem_cyclotomicOrdersB8_iff n).mp ⟨hn, by omega⟩) htot (by decide),
   fun hn => totient_le_of_mem_orders hn (by decide)⟩

/-- Full node list prepending `(gammaSub = 2026417/1000000, N = 1)` to a single-copy node list. -/
def singleCopyCertFullNodes (nodes : List (ℤ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ) :=
  (2026417, 1000000, 1) :: nodes

/-- Pure-kernel Boolean verifier checking `|Ψ_n(γ_sub)| * ∏_k |Ψ_n(u_k)|^{p_k} ≥ 1` in cleared-denominator
arithmetic when `n ∈ cyclotomicOrdersB8` (via `psiCoeffsB8 n`) and every node has positive denominator `t.2.1 > 0`. -/
def singleCopyCertCheckPoly (nodes : List (ℤ × ℕ × ℕ)) (n : ℕ) : Bool :=
  let r := prodCleared (psiCoeffsB8 n) (singleCopyCertFullNodes nodes)
  decide (r.2 ≤ r.1)

/-- Pure-kernel Boolean verifier running `singleCopyCertCheckPoly nodes` over `orders` (valid for `orders ⊆ cyclotomicOrdersB8` and `∀ t ∈ nodes, 0 < t.2.1`). -/
def singleCopyCertCheckAll (orders : List ℕ) (nodes : List (ℤ × ℕ × ℕ)) : Bool :=
  orders.all (singleCopyCertCheckPoly nodes)

private lemma singleCopyCert_sound_of_check {B : ℕ} {orders : List ℕ}
    {nodes : List (ℤ × ℕ × ℕ)}
    (hmem_iff : ∀ n : ℕ, (1 ≤ n ∧ Nat.totient n ≤ B) ↔ n ∈ orders)
    (hsub : ∀ n ∈ orders, n ∈ cyclotomicOrdersB8)
    (hb_nodes : ∀ t ∈ nodes, 0 < t.2.1)
    (hdecide : singleCopyCertCheckAll orders nodes = true)
    {n : ℕ} (hn1 : 1 ≤ n) (hphi : Nat.totient n ≤ B) :
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| *
      (nodes.map fun t =>
        |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod := by
  have hmem : n ∈ orders := (hmem_iff n).mp ⟨hn1, hphi⟩
  rw [← psiPolyB8_eq_cyclotomicTracePoly (hsub n hmem)]
  have hcheck : singleCopyCertCheckPoly nodes n = true :=
    (List.all_eq_true.mp hdecide) n hmem
  have hle : (prodCleared (psiCoeffsB8 n) (singleCopyCertFullNodes nodes)).2 ≤
      (prodCleared (psiCoeffsB8 n) (singleCopyCertFullNodes nodes)).1 :=
    of_decide_eq_true hcheck
  have hb : ∀ t ∈ singleCopyCertFullNodes nodes, 0 < t.2.1 := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · norm_num
    · exact hb_nodes t ht'
  have hprod := prodCleared_ge_one hb hle
  simp only [singleCopyCertFullNodes, List.map_cons, List.prod_cons] at hprod
  rw [pow_one] at hprod
  have hgs : ((2026417 : ℤ) : ℝ) / ((1000000 : ℕ) : ℝ) = (gammaSub : ℝ) := by
    simp [gammaSub]
  rwa [hgs] at hprod

/-- Structural verification of `singleCopyB2Deg16CertNodes`: 7 nodes in `(-2, 2)`,
positive denominators, positive weights summing to `m - 1 = 7` (`d = 16`). -/
theorem singleCopyB2Deg16Cert_weights_and_domain :
    singleCopyB2Deg16CertNodes.length = 7 ∧
    (singleCopyB2Deg16CertNodes.map fun t => t.2.2).sum = 7 ∧
    ∀ t ∈ singleCopyB2Deg16CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ) := by
  decide

/-- Pure-kernel `decide` check of all 5 cyclotomic basis inequalities for `B = 2, d = 16`. -/
theorem singleCopyB2Deg16Cert_check_decide :
    singleCopyCertCheckAll cyclotomicOrdersB2 singleCopyB2Deg16CertNodes = true := by
  decide

/-- Soundness of the single-copy (`N = 1`) `B = 2, d = 16` certificate on all `1 ≤ n, φ(n) ≤ 2`. -/
theorem singleCopyB2Deg16Cert_sound {n : ℕ} (hn1 : 1 ≤ n) (hphi : Nat.totient n ≤ 2) :
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| *
      (singleCopyB2Deg16CertNodes.map fun t =>
        |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod :=
  singleCopyCert_sound_of_check mem_cyclotomicOrdersB2_iff (by decide)
    (fun t ht => (singleCopyB2Deg16Cert_weights_and_domain.2.2 t ht).1)
    singleCopyB2Deg16Cert_check_decide hn1 hphi

/-- **Single-Copy (`N = 1`) `B = 2, d = 16` Certificate & LP Collapse Bound (`m - 1 = 7`):**
Certifies exact `B = 2` basis completeness (`5` orders), the 7-node weight-sum-7 rational
certificate in `(-2, 2)` across all `1 ≤ n, φ(n) ≤ 2`, and the resulting LP bound
`1 ≤ (∏_{n ∈ B_2} |Ψ_n(γ_sub)|^{w n}) * M ^ 7`. -/
theorem singleCopyB2Deg16_lp_collapse (w : ℕ → ℝ) (M : ℝ)
    (hw : ∀ n ∈ cyclotomicOrdersB2.toFinset, 0 ≤ w n) (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      ∏ n ∈ cyclotomicOrdersB2.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M) :
    (∀ n : ℕ, (1 ≤ n ∧ Nat.totient n ≤ 2) ↔ n ∈ cyclotomicOrdersB2) ∧
    singleCopyB2Deg16CertNodes.length = 7 ∧
    (singleCopyB2Deg16CertNodes.map fun t => t.2.2).sum = 7 ∧
    (∀ t ∈ singleCopyB2Deg16CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.totient n ≤ 2 →
      (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| *
        (singleCopyB2Deg16CertNodes.map fun t =>
          |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod) ∧
    (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB2.toFinset,
      |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 7 := by
  refine ⟨mem_cyclotomicOrdersB2_iff, singleCopyB2Deg16Cert_weights_and_domain.1,
    singleCopyB2Deg16Cert_weights_and_domain.2.1, singleCopyB2Deg16Cert_weights_and_domain.2.2,
    fun _ hn1 hphi => singleCopyB2Deg16Cert_sound hn1 hphi, ?_⟩
  have hlen : singleCopyB2Deg16CertNodes.length = 7 := singleCopyB2Deg16Cert_weights_and_domain.1
  let fNode : Fin 7 → ℤ × ℕ × ℕ := fun k => singleCopyB2Deg16CertNodes.get ⟨k.1, by omega⟩
  have hlist_prod : ∀ g : (ℤ × ℕ × ℕ) → ℝ,
      (singleCopyB2Deg16CertNodes.map g).prod = ∏ k : Fin 7, g (fNode k) := by
    intro g
    rw [← List.prod_ofFn]
    congr 1
  have hp_sum : ∑ k : Fin 7, (fNode k).2.2 = 7 * 1 := by
    have h1 : (singleCopyB2Deg16CertNodes.map fun t => t.2.2).sum = 7 :=
      singleCopyB2Deg16Cert_weights_and_domain.2.1
    have h2 : ∑ k : Fin 7, (fNode k).2.2 = (singleCopyB2Deg16CertNodes.map fun t => t.2.2).sum := by
      rw [← List.sum_ofFn]; congr 1
    rw [h2, h1]
  apply lp_collapse_of_cert_nodes cyclotomicOrdersB2.toFinset (gammaSub : ℝ) 1 7 7
    (fun k => ((fNode k).1 : ℝ) / ((fNode k).2.1 : ℝ)) (fun k => (fNode k).2.2)
    (by norm_num) _ hp_sum (by norm_num) _ w M hw hM hbound
  · intro k
    obtain ⟨hb, _, hlo, hhi⟩ := singleCopyB2Deg16Cert_weights_and_domain.2.2 (fNode k) (List.get_mem _ _)
    have hbR : (0 : ℝ) < ((fNode k).2.1 : ℝ) := by exact_mod_cast hb
    have hloR : -2 * ((fNode k).2.1 : ℝ) < ((fNode k).1 : ℝ) := by exact_mod_cast hlo
    have hhiR : ((fNode k).1 : ℝ) < 2 * ((fNode k).2.1 : ℝ) := by exact_mod_cast hhi
    exact ⟨le_of_lt ((lt_div_iff₀ hbR).mpr hloR), le_of_lt ((div_lt_iff₀ hbR).mpr hhiR)⟩
  · intro n hn
    obtain ⟨hn1, hphi⟩ := (mem_cyclotomicOrdersB2_iff n).mpr (List.mem_toFinset.mp hn)
    have hcert := singleCopyB2Deg16Cert_sound hn1 hphi
    rw [pow_one]
    rwa [hlist_prod] at hcert

/-- Structural verification of `singleCopyB4Deg20CertNodes`: 9 nodes in `(-2, 2)`,
positive denominators, positive weights summing to `m - 1 = 9` (`d = 20`). -/
theorem singleCopyB4Deg20Cert_weights_and_domain :
    singleCopyB4Deg20CertNodes.length = 9 ∧
    (singleCopyB4Deg20CertNodes.map fun t => t.2.2).sum = 9 ∧
    ∀ t ∈ singleCopyB4Deg20CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ) := by
  decide

/-- Pure-kernel `decide` check of all 9 cyclotomic basis inequalities for `B = 4, d = 20`. -/
theorem singleCopyB4Deg20Cert_check_decide :
    singleCopyCertCheckAll cyclotomicOrdersB4 singleCopyB4Deg20CertNodes = true := by
  decide

/-- Soundness of the single-copy (`N = 1`) `B = 4, d = 20` certificate on all `1 ≤ n, φ(n) ≤ 4`. -/
theorem singleCopyB4Deg20Cert_sound {n : ℕ} (hn1 : 1 ≤ n) (hphi : Nat.totient n ≤ 4) :
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| *
      (singleCopyB4Deg20CertNodes.map fun t =>
        |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod :=
  singleCopyCert_sound_of_check mem_cyclotomicOrdersB4_iff (by decide)
    (fun t ht => (singleCopyB4Deg20Cert_weights_and_domain.2.2 t ht).1)
    singleCopyB4Deg20Cert_check_decide hn1 hphi

/-- **Single-Copy (`N = 1`) `B = 4, d = 20` Certificate & LP Collapse Bound (`m - 1 = 9`):**
Certifies exact `B = 4` basis completeness (`9` orders), the 9-node weight-sum-9 rational
certificate in `(-2, 2)` across all `1 ≤ n, φ(n) ≤ 4`, and the resulting LP bound
`1 ≤ (∏_{n ∈ B_4} |Ψ_n(γ_sub)|^{w n}) * M ^ 9`. -/
theorem singleCopyB4Deg20_lp_collapse (w : ℕ → ℝ) (M : ℝ)
    (hw : ∀ n ∈ cyclotomicOrdersB4.toFinset, 0 ≤ w n) (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      ∏ n ∈ cyclotomicOrdersB4.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M) :
    (∀ n : ℕ, (1 ≤ n ∧ Nat.totient n ≤ 4) ↔ n ∈ cyclotomicOrdersB4) ∧
    singleCopyB4Deg20CertNodes.length = 9 ∧
    (singleCopyB4Deg20CertNodes.map fun t => t.2.2).sum = 9 ∧
    (∀ t ∈ singleCopyB4Deg20CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.totient n ≤ 4 →
      (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| *
        (singleCopyB4Deg20CertNodes.map fun t =>
          |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod) ∧
    (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB4.toFinset,
      |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 9 := by
  refine ⟨mem_cyclotomicOrdersB4_iff, singleCopyB4Deg20Cert_weights_and_domain.1,
    singleCopyB4Deg20Cert_weights_and_domain.2.1, singleCopyB4Deg20Cert_weights_and_domain.2.2,
    fun _ hn1 hphi => singleCopyB4Deg20Cert_sound hn1 hphi, ?_⟩
  have hlen : singleCopyB4Deg20CertNodes.length = 9 := singleCopyB4Deg20Cert_weights_and_domain.1
  let fNode : Fin 9 → ℤ × ℕ × ℕ := fun k => singleCopyB4Deg20CertNodes.get ⟨k.1, by omega⟩
  have hlist_prod : ∀ g : (ℤ × ℕ × ℕ) → ℝ,
      (singleCopyB4Deg20CertNodes.map g).prod = ∏ k : Fin 9, g (fNode k) := by
    intro g
    rw [← List.prod_ofFn]
    congr 1
  have hp_sum : ∑ k : Fin 9, (fNode k).2.2 = 9 * 1 := by
    have h1 : (singleCopyB4Deg20CertNodes.map fun t => t.2.2).sum = 9 :=
      singleCopyB4Deg20Cert_weights_and_domain.2.1
    have h2 : ∑ k : Fin 9, (fNode k).2.2 = (singleCopyB4Deg20CertNodes.map fun t => t.2.2).sum := by
      rw [← List.sum_ofFn]; congr 1
    rw [h2, h1]
  apply lp_collapse_of_cert_nodes cyclotomicOrdersB4.toFinset (gammaSub : ℝ) 1 9 9
    (fun k => ((fNode k).1 : ℝ) / ((fNode k).2.1 : ℝ)) (fun k => (fNode k).2.2)
    (by norm_num) _ hp_sum (by norm_num) _ w M hw hM hbound
  · intro k
    obtain ⟨hb, _, hlo, hhi⟩ := singleCopyB4Deg20Cert_weights_and_domain.2.2 (fNode k) (List.get_mem _ _)
    have hbR : (0 : ℝ) < ((fNode k).2.1 : ℝ) := by exact_mod_cast hb
    have hloR : -2 * ((fNode k).2.1 : ℝ) < ((fNode k).1 : ℝ) := by exact_mod_cast hlo
    have hhiR : ((fNode k).1 : ℝ) < 2 * ((fNode k).2.1 : ℝ) := by exact_mod_cast hhi
    exact ⟨le_of_lt ((lt_div_iff₀ hbR).mpr hloR), le_of_lt ((div_lt_iff₀ hbR).mpr hhiR)⟩
  · intro n hn
    obtain ⟨hn1, hphi⟩ := (mem_cyclotomicOrdersB4_iff n).mpr (List.mem_toFinset.mp hn)
    have hcert := singleCopyB4Deg20Cert_sound hn1 hphi
    rw [pow_one]
    rwa [hlist_prod] at hcert

/-- Structural verification of `singleCopyB6Deg26CertNodes`: 12 nodes in `(-2, 2)`,
positive denominators, positive weights summing to `m - 1 = 12` (`d = 26`). -/
theorem singleCopyB6Deg26Cert_weights_and_domain :
    singleCopyB6Deg26CertNodes.length = 12 ∧
    (singleCopyB6Deg26CertNodes.map fun t => t.2.2).sum = 12 ∧
    ∀ t ∈ singleCopyB6Deg26CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ) := by
  decide

/-- Pure-kernel `decide` check of all 13 cyclotomic basis inequalities for `B = 6, d = 26`. -/
theorem singleCopyB6Deg26Cert_check_decide :
    singleCopyCertCheckAll cyclotomicOrdersB6 singleCopyB6Deg26CertNodes = true := by
  decide

/-- Soundness of the single-copy (`N = 1`) `B = 6, d = 26` certificate on all `1 ≤ n, φ(n) ≤ 6`. -/
theorem singleCopyB6Deg26Cert_sound {n : ℕ} (hn1 : 1 ≤ n) (hphi : Nat.totient n ≤ 6) :
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| *
      (singleCopyB6Deg26CertNodes.map fun t =>
        |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod :=
  singleCopyCert_sound_of_check mem_cyclotomicOrdersB6_iff (by decide)
    (fun t ht => (singleCopyB6Deg26Cert_weights_and_domain.2.2 t ht).1)
    singleCopyB6Deg26Cert_check_decide hn1 hphi

/-- **Single-Copy (`N = 1`) `B = 6, d = 26` Certificate & LP Collapse Bound (`m - 1 = 12`):**
Certifies exact `B = 6` basis completeness (`13` orders), the 12-node weight-sum-12 rational
certificate in `(-2, 2)` across all `1 ≤ n, φ(n) ≤ 6`, and the resulting LP bound
`1 ≤ (∏_{n ∈ B_6} |Ψ_n(γ_sub)|^{w n}) * M ^ 12`. -/
theorem singleCopyB6Deg26_lp_collapse (w : ℕ → ℝ) (M : ℝ)
    (hw : ∀ n ∈ cyclotomicOrdersB6.toFinset, 0 ≤ w n) (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      ∏ n ∈ cyclotomicOrdersB6.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M) :
    (∀ n : ℕ, (1 ≤ n ∧ Nat.totient n ≤ 6) ↔ n ∈ cyclotomicOrdersB6) ∧
    singleCopyB6Deg26CertNodes.length = 12 ∧
    (singleCopyB6Deg26CertNodes.map fun t => t.2.2).sum = 12 ∧
    (∀ t ∈ singleCopyB6Deg26CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.totient n ≤ 6 →
      (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| *
        (singleCopyB6Deg26CertNodes.map fun t =>
          |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod) ∧
    (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB6.toFinset,
      |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 12 := by
  refine ⟨mem_cyclotomicOrdersB6_iff, singleCopyB6Deg26Cert_weights_and_domain.1,
    singleCopyB6Deg26Cert_weights_and_domain.2.1, singleCopyB6Deg26Cert_weights_and_domain.2.2,
    fun _ hn1 hphi => singleCopyB6Deg26Cert_sound hn1 hphi, ?_⟩
  have hlen : singleCopyB6Deg26CertNodes.length = 12 := singleCopyB6Deg26Cert_weights_and_domain.1
  let fNode : Fin 12 → ℤ × ℕ × ℕ := fun k => singleCopyB6Deg26CertNodes.get ⟨k.1, by omega⟩
  have hlist_prod : ∀ g : (ℤ × ℕ × ℕ) → ℝ,
      (singleCopyB6Deg26CertNodes.map g).prod = ∏ k : Fin 12, g (fNode k) := by
    intro g
    rw [← List.prod_ofFn]
    congr 1
  have hp_sum : ∑ k : Fin 12, (fNode k).2.2 = 12 * 1 := by
    have h1 : (singleCopyB6Deg26CertNodes.map fun t => t.2.2).sum = 12 :=
      singleCopyB6Deg26Cert_weights_and_domain.2.1
    have h2 : ∑ k : Fin 12, (fNode k).2.2 = (singleCopyB6Deg26CertNodes.map fun t => t.2.2).sum := by
      rw [← List.sum_ofFn]; congr 1
    rw [h2, h1]
  apply lp_collapse_of_cert_nodes cyclotomicOrdersB6.toFinset (gammaSub : ℝ) 1 12 12
    (fun k => ((fNode k).1 : ℝ) / ((fNode k).2.1 : ℝ)) (fun k => (fNode k).2.2)
    (by norm_num) _ hp_sum (by norm_num) _ w M hw hM hbound
  · intro k
    obtain ⟨hb, _, hlo, hhi⟩ := singleCopyB6Deg26Cert_weights_and_domain.2.2 (fNode k) (List.get_mem _ _)
    have hbR : (0 : ℝ) < ((fNode k).2.1 : ℝ) := by exact_mod_cast hb
    have hloR : -2 * ((fNode k).2.1 : ℝ) < ((fNode k).1 : ℝ) := by exact_mod_cast hlo
    have hhiR : ((fNode k).1 : ℝ) < 2 * ((fNode k).2.1 : ℝ) := by exact_mod_cast hhi
    exact ⟨le_of_lt ((lt_div_iff₀ hbR).mpr hloR), le_of_lt ((div_lt_iff₀ hbR).mpr hhiR)⟩
  · intro n hn
    obtain ⟨hn1, hphi⟩ := (mem_cyclotomicOrdersB6_iff n).mpr (List.mem_toFinset.mp hn)
    have hcert := singleCopyB6Deg26Cert_sound hn1 hphi
    rw [pow_one]
    rwa [hlist_prod] at hcert

/-- Structural verification of `singleCopyB8Deg50CertNodes`: 22 nodes in `(-2, 2)`,
positive denominators, positive weights summing to `m - 1 = 24` (`d = 50`). -/
theorem singleCopyB8Deg50Cert_weights_and_domain :
    singleCopyB8Deg50CertNodes.length = 22 ∧
    (singleCopyB8Deg50CertNodes.map fun t => t.2.2).sum = 24 ∧
    ∀ t ∈ singleCopyB8Deg50CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ) := by
  decide

/-- Pure-kernel `decide` check of all 18 cyclotomic basis inequalities for `B = 8, d = 50`. -/
theorem singleCopyB8Deg50Cert_check_decide :
    singleCopyCertCheckAll cyclotomicOrdersB8 singleCopyB8Deg50CertNodes = true := by
  decide

/-- Soundness of the single-copy (`N = 1`) `B = 8, d = 50` certificate on all `1 ≤ n, φ(n) ≤ 8`. -/
theorem singleCopyB8Deg50Cert_sound {n : ℕ} (hn1 : 1 ≤ n) (hphi : Nat.totient n ≤ 8) :
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| *
      (singleCopyB8Deg50CertNodes.map fun t =>
        |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod :=
  singleCopyCert_sound_of_check mem_cyclotomicOrdersB8_iff (fun _ hn => hn)
    (fun t ht => (singleCopyB8Deg50Cert_weights_and_domain.2.2 t ht).1)
    singleCopyB8Deg50Cert_check_decide hn1 hphi

/-- **Single-Copy (`N = 1`) `B = 8, d = 50` Certificate & LP Collapse Bound (`m - 1 = 24`):**
Certifies exact `B = 8` basis completeness (`18` orders), the 22-node weight-sum-24 rational
certificate in `(-2, 2)` across all `1 ≤ n, φ(n) ≤ 8`, and the resulting LP bound
`1 ≤ (∏_{n ∈ B_8} |Ψ_n(γ_sub)|^{w n}) * M ^ 24`. -/
theorem singleCopyB8Deg50_lp_collapse (w : ℕ → ℝ) (M : ℝ)
    (hw : ∀ n ∈ cyclotomicOrdersB8.toFinset, 0 ≤ w n) (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      ∏ n ∈ cyclotomicOrdersB8.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M) :
    (∀ n : ℕ, (1 ≤ n ∧ Nat.totient n ≤ 8) ↔ n ∈ cyclotomicOrdersB8) ∧
    singleCopyB8Deg50CertNodes.length = 22 ∧
    (singleCopyB8Deg50CertNodes.map fun t => t.2.2).sum = 24 ∧
    (∀ t ∈ singleCopyB8Deg50CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ)) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.totient n ≤ 8 →
      (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| *
        (singleCopyB8Deg50CertNodes.map fun t =>
          |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod) ∧
    (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB8.toFinset,
      |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 24 := by
  refine ⟨mem_cyclotomicOrdersB8_iff, singleCopyB8Deg50Cert_weights_and_domain.1,
    singleCopyB8Deg50Cert_weights_and_domain.2.1, singleCopyB8Deg50Cert_weights_and_domain.2.2,
    fun _ hn1 hphi => singleCopyB8Deg50Cert_sound hn1 hphi, ?_⟩
  have hlen : singleCopyB8Deg50CertNodes.length = 22 := singleCopyB8Deg50Cert_weights_and_domain.1
  let fNode : Fin 22 → ℤ × ℕ × ℕ := fun k => singleCopyB8Deg50CertNodes.get ⟨k.1, by omega⟩
  have hlist_prod : ∀ g : (ℤ × ℕ × ℕ) → ℝ,
      (singleCopyB8Deg50CertNodes.map g).prod = ∏ k : Fin 22, g (fNode k) := by
    intro g
    rw [← List.prod_ofFn]
    congr 1
  have hp_sum : ∑ k : Fin 22, (fNode k).2.2 = 24 * 1 := by
    have h1 : (singleCopyB8Deg50CertNodes.map fun t => t.2.2).sum = 24 :=
      singleCopyB8Deg50Cert_weights_and_domain.2.1
    rw [show 24 * 1 = 24 by norm_num, ← h1, ← List.sum_ofFn]
    congr 1
  apply lp_collapse_of_cert_nodes cyclotomicOrdersB8.toFinset (gammaSub : ℝ) 1 22 24
    (fun k => ((fNode k).1 : ℝ) / ((fNode k).2.1 : ℝ)) (fun k => (fNode k).2.2)
    (by norm_num) _ hp_sum (by norm_num) _ w M hw hM hbound
  · intro k
    obtain ⟨hb, _, hlo, hhi⟩ := singleCopyB8Deg50Cert_weights_and_domain.2.2 (fNode k) (List.get_mem _ _)
    have hbR : (0 : ℝ) < ((fNode k).2.1 : ℝ) := by exact_mod_cast hb
    have hloR : -2 * ((fNode k).2.1 : ℝ) < ((fNode k).1 : ℝ) := by exact_mod_cast hlo
    have hhiR : ((fNode k).1 : ℝ) < 2 * ((fNode k).2.1 : ℝ) := by exact_mod_cast hhi
    exact ⟨le_of_lt ((lt_div_iff₀ hbR).mpr hloR), le_of_lt ((div_lt_iff₀ hbR).mpr hhiR)⟩
  · intro n hn
    obtain ⟨hn1, hphi⟩ := (mem_cyclotomicOrdersB8_iff n).mpr (List.mem_toFinset.mp hn)
    have hcert := singleCopyB8Deg50Cert_sound hn1 hphi
    rw [pow_one]
    rwa [hlist_prod] at hcert

/-! ## Theorem 3C: Exact `d = 8` SOS Barrier Crossing (`M(P) > 6 / 5 > Ω₀`) -/

/-- Exact polynomial SOS identity in `ℤ[X]` certifying `(2 - u)^3 (2 + u) ≤ 27`. -/
theorem sos_deg8_poly_identity :
    (27 : Polynomial ℤ) - (2 - X) ^ 3 * (2 + X) = (X + 1) ^ 2 * ((X - 3) ^ 2 + 2) := by
  ring

/-- Real SOS inequality `(2 - u)^3 (2 + u) ≤ 27` for all `u ∈ ℝ`. -/
theorem sos_deg8_real_bound (u : ℝ) : (2 - u) ^ 3 * (2 + u) ≤ 27 := by
  have h : 27 - (2 - u) ^ 3 * (2 + u) = (u + 1) ^ 2 * ((u - 3) ^ 2 + 2) := by ring
  nlinarith [sq_nonneg (u + 1), sq_nonneg (u - 3)]

/-- Exact rational clearance at `γ_{6/5} = 6/5 + 5/6 = 61/30`:
`((61/30 - 2)^3 * (61/30 + 2) * 27^3) = 29403 / 10000 < 3`. -/
theorem sos_deg8_rational_clearance :
    (((61 : ℚ) / 30 - 2) ^ 3 * ((61 : ℚ) / 30 + 2) * 27 ^ 3 = 29403 / 10000) ∧
    ((29403 : ℚ) / 10000 < 3) := by
  norm_num

/-- **Theorem 3C (Normalized Degree-8 Salem Crossing):**
For every `P : Polynomial ℤ` satisfying `IsNormalizedSalemPoly P 4`, both `(6 : ℝ) / 5 < mahlerMeasure P`
and `omega0 < mahlerMeasure P` hold, combining `salem_even_Q_signs` and `salem_even_gross_mcmullen`,
`salemPoly_mahlerMeasure_trace` (linking `mahlerMeasure P` to the outer real trace root), the real
SOS bound `sos_deg8_real_bound` (direct real polynomial identity), and `omega0_lt_six_fifths`. -/
theorem deg8_salem_mahlerMeasure_gt_six_fifths {P : Polynomial ℤ}
    (hP : IsNormalizedSalemPoly P 4) :
    (6 : ℝ) / 5 < mahlerMeasure P ∧ omega0 < mahlerMeasure P := by
  have hQ : IsNormalizedSalemTrace (tracePoly P) (2 * 2) := hP.2.2.2.2
  obtain ⟨hQ2_neg, hQm2_pos⟩ := salem_even_Q_signs hQ
  obtain ⟨hsum4, _⟩ := salem_even_gross_mcmullen hQ
  -- Step 1: Mod-4 congruence forces 3 ≤ |Q(2)|^3 * |Q(-2)|
  have hmod_prod : (3 : ℤ) ≤ |(tracePoly P).eval 2| ^ 3 * |(tracePoly P).eval (-2)| := by
    have ha1 : 1 ≤ |(tracePoly P).eval 2| := by
      have := abs_of_nonpos (by omega : (tracePoly P).eval 2 ≤ 0); omega
    have hb1 : 1 ≤ |(tracePoly P).eval (-2)| := by
      have := abs_of_nonneg (by omega : 0 ≤ (tracePoly P).eval (-2)); omega
    by_cases ha : |(tracePoly P).eval 2| = 1
    · rw [ha]; norm_num; omega
    · have ha2 : 2 ≤ |(tracePoly P).eval 2| := by omega
      have hsq : 4 ≤ |(tracePoly P).eval 2| ^ 2 := by nlinarith
      have hcub : 8 ≤ |(tracePoly P).eval 2| ^ 3 := by nlinarith
      nlinarith
  -- Step 2: Unpack roots γ₁ > 2 and γs : Fin 3 → (-2, 2)
  obtain ⟨_, _, _, γ₁, γs, hγ₁, hγs, hfac⟩ := hP.2.2.2.2
  obtain ⟨hM_gt1, hM_sum⟩ := salemPoly_mahlerMeasure_trace hP hγ₁ hγs hfac
  have hevalR : ∀ u : ℤ, (((tracePoly P).eval u : ℤ) : ℝ) =
      ((u : ℝ) - γ₁) * ∏ i : Fin 3, ((u : ℝ) - γs i) := by
    intro u
    have h1 := congrArg (Polynomial.eval (u : ℝ)) hfac
    have hL : ((tracePoly P).map (Int.castRingHom ℝ)).eval (u : ℝ) =
        (((tracePoly P).eval u : ℤ) : ℝ) := by
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ (tracePoly P) (RingHom.id ℤ) (Int.castRingHom ℝ) u).symm
    rw [hL, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at h1
    simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h1
  have habs2 : |(((tracePoly P).eval 2 : ℤ) : ℝ)| =
      (γ₁ - 2) * ∏ i : Fin 3, (2 - γs i) := by
    rw [hevalR 2, abs_mul, Finset.abs_prod]
    have h1 : |((2 : ℤ) : ℝ) - γ₁| = γ₁ - 2 := by
      rw [abs_of_neg (by norm_num; linarith)]; norm_num
    have h2 : ∏ i : Fin 3, |((2 : ℤ) : ℝ) - γs i| = ∏ i : Fin 3, (2 - γs i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [abs_of_pos (by norm_num; linarith [(hγs i).2])]; norm_num
    rw [h1, h2]
  have habsm2 : |(((tracePoly P).eval (-2) : ℤ) : ℝ)| =
      (γ₁ + 2) * ∏ i : Fin 3, (2 + γs i) := by
    rw [hevalR (-2), abs_mul, Finset.abs_prod]
    have h1 : |((-2 : ℤ) : ℝ) - γ₁| = γ₁ + 2 := by
      rw [abs_of_neg (by norm_num; linarith)]; norm_num
    have h2 : ∏ i : Fin 3, |((-2 : ℤ) : ℝ) - γs i| = ∏ i : Fin 3, (2 + γs i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [abs_of_neg (by norm_num; linarith [(hγs i).1])]; norm_num; ring
    rw [h1, h2]
  -- Step 3: Apply SOS bound (2 - γs i)^3 * (2 + γs i) ≤ 27 to each interior root
  have hprod_le : (∏ i : Fin 3, (2 - γs i)) ^ 3 * ∏ i : Fin 3, (2 + γs i) ≤ 27 ^ 3 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have h27 : (27 : ℝ) ^ 3 = ∏ _i : Fin 3, (27 : ℝ) := by simp
    rw [h27]
    refine finset_prod_le_prod_real Finset.univ (fun i _ => ?_) (fun i _ => sos_deg8_real_bound (γs i))
    have h1 : 0 < 2 - γs i := by linarith [(hγs i).2]
    have h2 : 0 < 2 + γs i := by linarith [(hγs i).1]
    positivity
  have hmod_R : (3 : ℝ) ≤ |(((tracePoly P).eval 2 : ℤ) : ℝ)| ^ 3 *
      |(((tracePoly P).eval (-2) : ℤ) : ℝ)| := by
    exact_mod_cast hmod_prod
  have hgamma_ineq : (3 : ℝ) ≤ (γ₁ - 2) ^ 3 * (γ₁ + 2) * 27 ^ 3 := by
    rw [habs2, habsm2] at hmod_R
    have hre : ((γ₁ - 2) * ∏ i : Fin 3, (2 - γs i)) ^ 3 * ((γ₁ + 2) * ∏ i : Fin 3, (2 + γs i)) =
        ((γ₁ - 2) ^ 3 * (γ₁ + 2)) * ((∏ i : Fin 3, (2 - γs i)) ^ 3 * ∏ i : Fin 3, (2 + γs i)) := by
      ring
    rw [hre] at hmod_R
    have hgpos : 0 ≤ (γ₁ - 2) ^ 3 * (γ₁ + 2) := by
      have h1 : 0 < γ₁ - 2 := by linarith
      have h2 : 0 < γ₁ + 2 := by linarith
      positivity
    exact le_trans hmod_R (mul_le_mul_of_nonneg_left hprod_le hgpos)
  -- Step 4: Strict monotonicity of g(γ) = (γ - 2)^3 (γ + 2) on (2, ∞) gives γ₁ > 61/30
  have hγ₁_gt : (61 : ℝ) / 30 < γ₁ := by
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ γ₁ - 2 := by linarith
    have h2 : γ₁ - 2 ≤ (61 : ℝ) / 30 - 2 := by linarith
    have h3 : (γ₁ - 2) ^ 3 ≤ ((61 : ℝ) / 30 - 2) ^ 3 := pow_le_pow_left₀ h1 h2 3
    have h4 : 0 ≤ γ₁ + 2 := by linarith
    have h5 : γ₁ + 2 ≤ (61 : ℝ) / 30 + 2 := by linarith
    have h6 : (γ₁ - 2) ^ 3 * (γ₁ + 2) ≤ ((61 : ℝ) / 30 - 2) ^ 3 * ((61 : ℝ) / 30 + 2) :=
      mul_le_mul h3 h5 h4 (by positivity)
    have h7 : ((61 : ℝ) / 30 - 2) ^ 3 * ((61 : ℝ) / 30 + 2) * 27 ^ 3 < 3 := by norm_num
    nlinarith
  -- Step 5: τ + τ⁻¹ = γ₁ > 61/30 = 6/5 + 5/6 with τ > 1 forces τ > 6/5
  have hM_gt : (6 : ℝ) / 5 < mahlerMeasure P := by
    by_contra hle
    push Not at hle
    have hpos : 0 < mahlerMeasure P := by linarith
    have hquad : (mahlerMeasure P - 6 / 5) * (mahlerMeasure P - 5 / 6) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr (by linarith))
    have hexp : (mahlerMeasure P - 6 / 5) * (mahlerMeasure P - 5 / 6) =
        mahlerMeasure P * ((mahlerMeasure P + (mahlerMeasure P)⁻¹) - 61 / 30) := by
      field_simp [ne_of_gt hpos]; ring
    rw [hexp, hM_sum] at hquad
    have : 0 < mahlerMeasure P * (γ₁ - 61 / 30) := mul_pos hpos (by linarith)
    linarith
  exact ⟨hM_gt, lt_trans omega0_lt_six_fifths hM_gt⟩

/-- **Theorem 3C (Complete Degree-8 Barrier Crossing — Leading Magnitude `≥ 2` or Signed/Reflected Normalized Degree-8 Salem):**
Every integer polynomial `P` satisfying `2 ≤ |P.leadingCoeff|` (any degree) or one of the four
signed/reflected normalized degree-8 Salem alternatives (`IsNormalizedSalemPoly` at `m = 4` for
`P`, `-P`, `P.comp (-X)`, or `(-P).comp (-X)`) satisfies `M(P) > 6 / 5 > Ω₀`. -/
theorem deg8_barrier_crossing {P : Polynomial ℤ}
    (hcase :
      2 ≤ |P.leadingCoeff| ∨
      IsNormalizedSalemPoly P 4 ∨
      IsNormalizedSalemPoly (-P) 4 ∨
      IsNormalizedSalemPoly (P.comp (-X)) 4 ∨
      IsNormalizedSalemPoly ((-P).comp (-X)) 4) :
    (6 : ℝ) / 5 < mahlerMeasure P ∧ omega0 < mahlerMeasure P := by
  rcases hcase with hnm | h1 | h2 | h3 | h4
  · have h2 : (2 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by exact_mod_cast hnm
    have hM := le_trans h2 (mahlerMeasure_ge_leadingCoeff P)
    exact ⟨by linarith, lt_trans omega0_lt_six_fifths (by linarith)⟩
  · exact deg8_salem_mahlerMeasure_gt_six_fifths h1
  · have h := deg8_salem_mahlerMeasure_gt_six_fifths h2
    rwa [mahlerMeasure_neg] at h
  · have h := deg8_salem_mahlerMeasure_gt_six_fifths h3
    rwa [mahlerMeasure_comp_neg_X] at h
  · have h := deg8_salem_mahlerMeasure_gt_six_fifths h4
    rwa [mahlerMeasure_comp_neg_X, mahlerMeasure_neg] at h

end LehmerMahler
