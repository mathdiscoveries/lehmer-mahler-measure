/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LehmerMahler

import Mathlib.Tactic

/-!
# Sanity, Hypothesis-Satisfiability Witnesses, and Definition Tests (`LehmerMahler.Sanity`)

Provides:
1. Exact kernel-checked canonical hypothesis-satisfiability witnesses (`∃ ..., True`) for all 48
   binder-bearing compared theorems of `Challenge.lean`. The `SmythHypothesis` binder of the 5
   `SmythHypothesis`-conditional theorems is part of each of their witnesses and is supplied by
   the proved `smyth_theorem`; the statement `smyth_theorem : SmythHypothesis` is read through
   the definition of `SmythHypothesis`, whose binders are a polynomial `P`, `Irreducible P`,
   `P.coeff 0 ≠ 0` and `¬ IsSignedSelfRecip P`.
2. Concrete affirmative and negative definition tests for all 36 non-`Sort` public
   definitions in the Trusted Definition Surface of `Challenge.lean` (`72` tests).

Zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate Real
open Polynomial Complex MeasureTheory Real

namespace LehmerMahler.Sanity

open LehmerMahler

/-! ### Private Witness Helpers -/

private lemma lehmerPoly_monic : lehmerPoly.Monic := by
  rw [Polynomial.Monic, ← lehmerPoly_eq_recipFromTrace,
    recipFromTrace_leadingCoeff lehmerTracePoly_natDegree lehmerTracePoly_ne_zero,
    Polynomial.leadingCoeff, lehmerTracePoly_natDegree]
  simp [lehmerTracePoly, Polynomial.coeff_X]

private lemma lehmerPoly_coeff_zero : lehmerPoly.coeff 0 = 1 := by
  simp [lehmerPoly, Polynomial.coeff_X]

private lemma lehmerPoly_mahler_lt_theta0 : mahlerMeasure lehmerPoly < theta0 :=
  lt_trans omega0_lt_six_fifths six_fifths_lt_theta0

private lemma linearTwo_not_isSignedSelfRecip :
    ¬ IsSignedSelfRecip (X + C 2 : Polynomial ℤ) := by
  rintro (h | h)
  all_goals
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
    rw [recipPoly_coeff_zero, (Polynomial.monic_X_add_C (2 : ℤ)).leadingCoeff] at hc
    simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_X,
      Polynomial.coeff_C_zero] at hc
    norm_num at hc

private lemma salemDeg8Branch1Trace_isSalem :
    IsNormalizedSalemTrace salemDeg8Branch1Trace (2 * 2) := by
  have h := salemDeg8Branch1_sharp.1.2.2.2.2
  rw [salemDeg8Branch1_sharp.2.1] at h
  exact h

private lemma salemDeg8Branch2Trace_isSalem :
    IsNormalizedSalemTrace salemDeg8Branch2Trace (2 * 2) := by
  have h := salemDeg8Branch2_sharp.1.2.2.2.2
  rw [salemDeg8Branch2_sharp.2.1] at h
  exact h

/-! ### Part 1: Canonical Hypothesis-Satisfiability Witnesses (`48` Binder-Bearing Compared Theorems) -/

theorem log_mahlerMeasure_eq_circleAverage_nonvacuous :
    ∃ (P : Polynomial ℤ) (_ : P ≠ 0), True :=
  ⟨1, one_ne_zero, trivial⟩

theorem mahlerMeasureC_expand_nonvacuous :
    ∃ (P : Polynomial ℂ) (_ : P ≠ 0) (g : ℕ) (_ : 1 ≤ g), True :=
  ⟨1, one_ne_zero, 1, le_rfl, trivial⟩

theorem mahlerMeasure_expand_nonvacuous :
    ∃ (P : Polynomial ℤ) (_ : P ≠ 0) (g : ℕ) (_ : 1 ≤ g), True :=
  ⟨1, one_ne_zero, 1, le_rfl, trivial⟩

theorem recipPoly_eq_constCoeff_mul_of_mahler_eq_one_nonvacuous :
    ∃ (P : Polynomial ℤ) (_ : P.Monic) (_ : P.coeff 0 ≠ 0) (_ : mahlerMeasure P = 1), True :=
  ⟨1, Polynomial.monic_one, by simp, mahlerMeasure_one, trivial⟩

theorem mahlerMeasure_monomial_barrier_nonvacuous :
    ∃ (c : ℤ) (_ : c ≠ 0), True :=
  ⟨1, one_ne_zero, trivial⟩

theorem mahlerMeasure_binomial_barrier_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (c₁ c₀ : ℤ) (_ : c₁ ≠ 0) (_ : c₀ ≠ 0), True :=
  ⟨1, le_rfl, 1, 1, one_ne_zero, one_ne_zero, trivial⟩

theorem trinomial_unit_dichotomy_nonvacuous :
    ∃ (a d : ℕ) (_ : 0 < a) (_ : a < d) (a_d c a_0 : ℤ)
      (_ : a_d * a_d = 1) (_ : a_0 * a_0 = 1) (_ : c ≠ 0), True :=
  ⟨1, 3, by omega, by omega, 1, -1, -1, by norm_num, by norm_num, by norm_num, trivial⟩

theorem trinomial_mahlerMeasure_barrier_nonvacuous :
    ∃ (_ : SmythHypothesis) (a d : ℕ) (_ : 0 < a) (_ : a < d) (a_d c a_0 : ℤ)
      (_ : a_d ≠ 0) (_ : c ≠ 0) (_ : a_0 ≠ 0), True :=
  ⟨smyth_theorem, 1, 3, by omega, by omega, 1, -1, -1,
    by norm_num, by norm_num, by norm_num, trivial⟩

theorem quadrinomial_diff_factorization_nonvacuous :
    ∃ (a b d : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < d) (_ : ℤ) (σ η : ℤ)
      (_ : σ * σ = 1) (_ : η * η = 1), True :=
  ⟨1, 2, 4, by omega, by omega, by omega, -1, 1, 1, by norm_num, by norm_num, trivial⟩

theorem quadrinomial_diff_eq_zero_iff_nonvacuous :
    ∃ (a b d : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < d) (c₁ σ η : ℤ)
      (_ : c₁ ≠ 0) (_ : σ * σ = 1) (_ : η * η = 1), True :=
  ⟨1, 2, 4, by omega, by omega, by omega, -1, 1, 1, by norm_num, by norm_num, by norm_num, trivial⟩

theorem quadrinomial_height1_selfRecip_factor_nonvacuous :
    ∃ (a b d : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < d) (c₁ σ : ℤ)
      (_ : c₁ * c₁ = 1) (_ : σ * σ = 1) (_ : a + b = d), True :=
  ⟨1, 2, 3, by omega, by omega, by omega, 1, 1, by norm_num, by norm_num, by omega, trivial⟩

theorem quadrinomial_equal_inner_barrier_nonvacuous :
    ∃ (_ : SmythHypothesis) (a b d : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < d) (c₁ σ η : ℤ)
      (_ : c₁ ≠ 0) (_ : σ * σ = 1) (_ : η * η = 1) (_ : ¬ (a + b = d ∧ σ = η)), True :=
  ⟨smyth_theorem, 1, 2, 4, by omega, by omega, by omega, -1, 1, 1,
    by norm_num, by norm_num, by norm_num, fun h => by omega, trivial⟩

theorem quadrinomial_height1_barrier_nonvacuous :
    ∃ (_ : SmythHypothesis) (a b d : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < d) (c₂ c₁ σ : ℤ)
      (_ : c₂ * c₂ = 1) (_ : c₁ * c₁ = 1) (_ : σ * σ = 1), True :=
  ⟨smyth_theorem, 1, 2, 4, by omega, by omega, by omega, -1, -1, 1,
    by norm_num, by norm_num, by norm_num, trivial⟩

theorem self_inversive_below_theta0_nonvacuous :
    ∃ (_ : SmythHypothesis) (P : Polynomial ℤ) (_ : P.Monic) (σ : ℤ) (_ : σ = 1 ∨ σ = -1)
      (_ : P.coeff 0 = σ) (_ : mahlerMeasure P < theta0), True :=
  ⟨smyth_theorem, lehmerPoly, lehmerPoly_monic, 1, Or.inl rfl, lehmerPoly_coeff_zero,
    lehmerPoly_mahler_lt_theta0, trivial⟩

theorem height1_pentanomial_selfRecip_canonical_nonvacuous :
    ∃ (a b c d : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < c) (_ : c < d)
      (c₁ c₂ c₃ σ : ℤ) (_ : c₁ * c₁ = 1) (_ : c₂ * c₂ = 1) (_ : c₃ * c₃ = 1) (_ : σ * σ = 1)
      (_ : recipPoly (X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ) =
        C σ * (X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ)), True := by
  refine ⟨1, 2, 3, 4, by omega, by omega, by omega, by omega,
    1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_, trivial⟩
  have h5 : (X ^ 4 + C (1 : ℤ) * X ^ 3 + C 1 * X ^ 2 + C 1 * X ^ 1 + C 1 : Polynomial ℤ) =
      cyclotomic 5 ℤ := by
    rw [cyclotomic_five_int]
    simp only [map_one, one_mul, pow_one]
  have hc0 : (cyclotomic 5 ℤ).coeff 0 = 1 := by
    rw [cyclotomic_five_int]
    simp [Polynomial.coeff_X]
  rw [h5, recipPoly_cyclotomic (by norm_num : 1 ≤ 5), hc0]

theorem prefilter_eval_four_lower_bound_nonvacuous :
    ∃ (R : Polynomial ℤ) (r : ℕ) (_ : IsSelfRecip R) (_ : R.Monic)
      (_ : R.natDegree = 2 * r) (_ : 2 ≤ r)
      (_ : mahlerMeasure R < (1324718 : ℝ) / 1000000), True :=
  ⟨lehmerPoly, 5, lehmerPoly_isSelfRecip, lehmerPoly_monic,
    lehmerPoly_natDegree, by omega,
    lt_trans (show mahlerMeasure lehmerPoly < (6 : ℝ) / 5 from omega0_lt_six_fifths) (by norm_num),
    trivial⟩

theorem prefilter_gcd_sound_nonvacuous :
    ∃ (_ : SmythHypothesis) (P : Polynomial ℤ) (_ : P.Monic) (σ : ℤ) (_ : σ = 1 ∨ σ = -1)
      (_ : P.coeff 0 = σ) (_ : mahlerMeasure P < theta0), True :=
  ⟨smyth_theorem, lehmerPoly, lehmerPoly_monic, 1, Or.inl rfl, lehmerPoly_coeff_zero,
    lehmerPoly_mahler_lt_theta0, trivial⟩

theorem trace_eval_two_sub_neg_two_mod_four_nonvacuous :
    ∃ (_ : Polynomial ℤ), True :=
  ⟨1, trivial⟩

theorem trace_eval_two_add_neg_two_sub_two_zero_mod_eight_nonvacuous :
    ∃ (_ : Polynomial ℤ), True :=
  ⟨1, trivial⟩

theorem salem_even_gross_mcmullen_nonvacuous :
    ∃ (Q : Polynomial ℤ) (s : ℕ) (_ : IsNormalizedSalemTrace Q (2 * s)), True :=
  ⟨salemDeg8Branch1Trace, 2, salemDeg8Branch1Trace_isSalem, trivial⟩

theorem salem_even_mod8_second_branch_nonvacuous :
    ∃ (Q : Polynomial ℤ) (s : ℕ) (_ : IsNormalizedSalemTrace Q (2 * s))
      (_ : |Q.eval 2| = 2) (_ : |Q.eval (-2)| = 2) (_ : Q.eval 0 ≠ 0), True :=
  ⟨salemDeg8Branch2Trace, 2, salemDeg8Branch2Trace_isSalem,
    by rw [salemDeg8Branch2_sharp.2.2.1]; norm_num,
    by rw [salemDeg8Branch2_sharp.2.2.2.1]; norm_num,
    by rw [salemDeg8Branch2_sharp.2.2.2.2.1]; norm_num, trivial⟩

theorem salemPoly_mod8_dichotomy_nonvacuous :
    ∃ (P : Polynomial ℤ) (s : ℕ) (_ : IsNormalizedSalemPoly P (2 * s)), True :=
  ⟨salemDeg8Branch1Poly, 2, salemDeg8Branch1_sharp.1, trivial⟩

theorem twoBlockPoly_mahlerMeasure_lower_bound_nonvacuous :
    ∃ (m a : ℕ) (_ : 1 ≤ a) (_ : a < m) (ε c : ℤ)
      (_ : ε = 1 ∨ ε = -1) (_ : 4 ≤ |c|), True :=
  ⟨2, 1, le_rfl, by omega, 1, 4, Or.inl rfl, by norm_num, trivial⟩

theorem twoBlockPoly_mahlerMeasure_ge_two_nonvacuous :
    ∃ (m a : ℕ) (_ : 1 ≤ a) (_ : a < m) (ε c : ℤ)
      (_ : ε = 1 ∨ ε = -1) (_ : 4 ≤ |c|), True :=
  ⟨2, 1, le_rfl, by omega, 1, 4, Or.inl rfl, by norm_num, trivial⟩

theorem arcsine_jensen_eq_log_mahlerMeasure_nonvacuous :
    ∃ (Ψ : Polynomial ℤ) (_ : Ψ ≠ 0), True :=
  ⟨1, one_ne_zero, trivial⟩

theorem arcsine_jensen_nonneg_nonvacuous :
    ∃ (Ψ : Polynomial ℤ) (_ : Ψ ≠ 0), True :=
  ⟨1, one_ne_zero, trivial⟩

theorem theta_excision_duality_nonvacuous :
    ∃ (J : ℕ) (_ : 1 ≤ J) (Ψs : Fin J → Polynomial ℤ)
      (_ : ∀ j : Fin J, 1 ≤ (Ψs j).natDegree), True :=
  ⟨1, le_rfl, fun _ => X, fun _ => by simp, trivial⟩

theorem finite_resultant_cone_pos_sup_nonvacuous :
    ∃ (J : ℕ) (_ : 1 ≤ J) (Ψs : Fin J → Polynomial ℤ)
      (_ : ∀ j : Fin J, 1 ≤ (Ψs j).natDegree), True :=
  ⟨1, le_rfl, fun _ => X, fun _ => by simp, trivial⟩

theorem finite_resultant_cone_impossibility_nonvacuous :
    ∃ (J : ℕ) (_ : 1 ≤ J) (Ψs : Fin J → Polynomial ℤ)
      (_ : ∀ j : Fin J, 1 ≤ (Ψs j).natDegree) (η : ℝ) (_ : 0 < η), True :=
  ⟨1, le_rfl, fun _ => X, fun _ => by simp, 1, zero_lt_one, trivial⟩

theorem cyclotomicTracePoly_lehmer_resultant_ge_one_nonvacuous :
    ∃ (γ₁ : ℝ) (γs : Fin 4 → ℝ) (_ : 2 < γ₁)
      (_ : lehmerTracePoly.map (Int.castRingHom ℝ) =
        (X - C γ₁) * ∏ i : Fin 4, (X - C (γs i)))
      (n : ℕ) (_ : 1 ≤ n), True := by
  obtain ⟨γ₁, γs, hgt, _, _, hfac, _, _⟩ := lehmerTracePoly_roots_structure
  refine ⟨γ₁, γs, ?_, hfac, 1, le_rfl, trivial⟩
  have hsub : (2 : ℝ) < (gammaSub : ℝ) := by
    unfold gammaSub
    norm_num
  exact lt_trans hsub hgt

theorem universal_d12_continuous_lp_collapse_all_B_nonvacuous :
    ∃ (S : Finset ℕ) (_ : S.Nonempty) (_ : ∀ n ∈ S, 1 ≤ n), True :=
  ⟨{1}, Finset.singleton_nonempty 1, fun n hn => by
    rw [Finset.mem_singleton.mp hn], trivial⟩

theorem universal_d12_lp_bound_all_B_nonvacuous :
    ∃ (S : Finset ℕ) (_ : S.Nonempty) (_ : ∀ n ∈ S, 1 ≤ n), True :=
  ⟨{1}, Finset.singleton_nonempty 1, fun n hn => by
    rw [Finset.mem_singleton.mp hn], trivial⟩

theorem mem_cyclotomicOrdersB8_iff_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨1, trivial⟩

theorem universalD12Cert_sound_B8_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : Nat.totient n ≤ 8), True :=
  ⟨1, le_rfl, by decide, trivial⟩

theorem universalD12Cert_lp_collapse_B8_nonvacuous :
    ∃ (w : ℕ → ℝ) (M : ℝ) (_ : ∀ n ∈ cyclotomicOrdersB8.toFinset, 0 ≤ w n) (_ : 0 ≤ M)
      (_ : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
        ∏ n ∈ cyclotomicOrdersB8.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M),
      True :=
  ⟨fun _ => 0, 1, fun _ _ => le_rfl, zero_le_one, fun _ _ => by simp, trivial⟩

theorem singleCopyB1Deg8_lp_collapse_nonvacuous :
    ∃ (w₁ w₂ M : ℝ) (_ : 0 ≤ w₁) (_ : 0 ≤ w₂) (_ : 0 ≤ M)
      (_ : ∀ u ∈ Set.Icc (-2 : ℝ) 2, |u - 2| ^ w₁ * |u + 2| ^ w₂ ≤ M), True :=
  ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, fun _ _ => by simp, trivial⟩

theorem deg8_salem_mahlerMeasure_gt_six_fifths_nonvacuous :
    ∃ (P : Polynomial ℤ) (_ : IsNormalizedSalemPoly P 4), True :=
  ⟨salemDeg8Branch1Poly, salemDeg8Branch1_sharp.1, trivial⟩

theorem deg8_barrier_crossing_nonvacuous :
    ∃ (P : Polynomial ℤ)
      (_ : 2 ≤ |P.leadingCoeff| ∨
        IsNormalizedSalemPoly P 4 ∨
        IsNormalizedSalemPoly (-P) 4 ∨
        IsNormalizedSalemPoly (P.comp (-X)) 4 ∨
        IsNormalizedSalemPoly ((-P).comp (-X)) 4), True :=
  ⟨salemDeg8Branch1Poly, Or.inr (Or.inl salemDeg8Branch1_sharp.1), trivial⟩

theorem singleCopyB2Deg16_lp_collapse_nonvacuous :
    ∃ (w : ℕ → ℝ) (M : ℝ) (_ : ∀ n ∈ cyclotomicOrdersB2.toFinset, 0 ≤ w n) (_ : 0 ≤ M)
      (_ : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
        ∏ n ∈ cyclotomicOrdersB2.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M),
      True :=
  ⟨fun _ => 0, 1, fun _ _ => le_rfl, zero_le_one, fun _ _ => by simp, trivial⟩

theorem singleCopyB4Deg20_lp_collapse_nonvacuous :
    ∃ (w : ℕ → ℝ) (M : ℝ) (_ : ∀ n ∈ cyclotomicOrdersB4.toFinset, 0 ≤ w n) (_ : 0 ≤ M)
      (_ : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
        ∏ n ∈ cyclotomicOrdersB4.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M),
      True :=
  ⟨fun _ => 0, 1, fun _ _ => le_rfl, zero_le_one, fun _ _ => by simp, trivial⟩

theorem singleCopyB6Deg26_lp_collapse_nonvacuous :
    ∃ (w : ℕ → ℝ) (M : ℝ) (_ : ∀ n ∈ cyclotomicOrdersB6.toFinset, 0 ≤ w n) (_ : 0 ≤ M)
      (_ : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
        ∏ n ∈ cyclotomicOrdersB6.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M),
      True :=
  ⟨fun _ => 0, 1, fun _ _ => le_rfl, zero_le_one, fun _ _ => by simp, trivial⟩

theorem singleCopyB8Deg50_lp_collapse_nonvacuous :
    ∃ (w : ℕ → ℝ) (M : ℝ) (_ : ∀ n ∈ cyclotomicOrdersB8.toFinset, 0 ≤ w n) (_ : 0 ≤ M)
      (_ : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
        ∏ n ∈ cyclotomicOrdersB8.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M),
      True :=
  ⟨fun _ => 0, 1, fun _ _ => le_rfl, zero_le_one, fun _ _ => by simp, trivial⟩

-- Smyth's theorem and the five hypothesis-free restatements

theorem smyth_theorem_nonvacuous :
    ∃ (P : Polynomial ℤ) (_ : Irreducible P) (_ : P.coeff 0 ≠ 0)
      (_ : ¬ IsSignedSelfRecip P), True :=
  ⟨X + C 2,
    Polynomial.Monic.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C (2 : ℤ))
      (Polynomial.monic_X_add_C (2 : ℤ)),
    by simp, linearTwo_not_isSignedSelfRecip, trivial⟩

theorem trinomial_mahlerMeasure_barrier_unconditional_nonvacuous :
    ∃ (a d : ℕ) (_ : 0 < a) (_ : a < d) (a_d c a_0 : ℤ)
      (_ : a_d ≠ 0) (_ : c ≠ 0) (_ : a_0 ≠ 0), True :=
  ⟨1, 3, by omega, by omega, 1, -1, -1, by norm_num, by norm_num, by norm_num, trivial⟩

theorem quadrinomial_equal_inner_barrier_unconditional_nonvacuous :
    ∃ (a b d : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < d) (c₁ σ η : ℤ)
      (_ : c₁ ≠ 0) (_ : σ * σ = 1) (_ : η * η = 1) (_ : ¬ (a + b = d ∧ σ = η)), True :=
  ⟨1, 2, 4, by omega, by omega, by omega, -1, 1, 1,
    by norm_num, by norm_num, by norm_num, fun h => by omega, trivial⟩

theorem quadrinomial_height1_barrier_unconditional_nonvacuous :
    ∃ (a b d : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < d) (c₂ c₁ σ : ℤ)
      (_ : c₂ * c₂ = 1) (_ : c₁ * c₁ = 1) (_ : σ * σ = 1), True :=
  ⟨1, 2, 4, by omega, by omega, by omega, -1, -1, 1,
    by norm_num, by norm_num, by norm_num, trivial⟩

theorem self_inversive_below_theta0_unconditional_nonvacuous :
    ∃ (P : Polynomial ℤ) (_ : P.Monic) (σ : ℤ) (_ : σ = 1 ∨ σ = -1)
      (_ : P.coeff 0 = σ) (_ : mahlerMeasure P < theta0), True :=
  ⟨lehmerPoly, lehmerPoly_monic, 1, Or.inl rfl, lehmerPoly_coeff_zero,
    lehmerPoly_mahler_lt_theta0, trivial⟩

theorem prefilter_gcd_sound_unconditional_nonvacuous :
    ∃ (P : Polynomial ℤ) (_ : P.Monic) (σ : ℤ) (_ : σ = 1 ∨ σ = -1)
      (_ : P.coeff 0 = σ) (_ : mahlerMeasure P < theta0), True :=
  ⟨lehmerPoly, lehmerPoly_monic, 1, Or.inl rfl, lehmerPoly_coeff_zero,
    lehmerPoly_mahler_lt_theta0, trivial⟩

/-! ### Part 2: Affirmative & Negative Definition Tests (`36` Non-`Sort` Definitions) -/

-- 1. recipPoly
theorem recipPoly_aff : recipPoly (1 : Polynomial ℤ) = 1 :=
  recipPoly_one

theorem recipPoly_neg_test : recipPoly (X + C 2 : Polynomial ℤ) ≠ X + C 2 := by
  intro h
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
  rw [recipPoly_coeff_zero, (Polynomial.monic_X_add_C (2 : ℤ)).leadingCoeff] at hc
  simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_zero] at hc
  norm_num at hc

-- 2. IsSelfRecip
theorem isSelfRecip_aff : IsSelfRecip (1 : Polynomial ℤ) :=
  recipPoly_one

theorem isSelfRecip_neg : ¬ IsSelfRecip (X + C 2 : Polynomial ℤ) :=
  recipPoly_neg_test

-- 3. IsSignedSelfRecip
theorem isSignedSelfRecip_aff : IsSignedSelfRecip (1 : Polynomial ℤ) :=
  Or.inl recipPoly_one

theorem isSignedSelfRecip_neg : ¬ IsSignedSelfRecip (X + C 2 : Polynomial ℤ) := by
  rintro (h1 | h2)
  · exact recipPoly_neg_test h1
  · have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h2
    rw [recipPoly_coeff_zero, (Polynomial.monic_X_add_C (2 : ℤ)).leadingCoeff] at hc
    simp only [Polynomial.coeff_neg, Polynomial.coeff_add, Polynomial.coeff_X,
      Polynomial.coeff_C_zero] at hc
    norm_num at hc

-- 4. recipFromTrace
theorem recipFromTrace_aff : recipFromTrace 0 (1 : Polynomial ℤ) = 1 := by
  rw [recipFromTrace_zero]
  simp

theorem recipFromTrace_neg : recipFromTrace 0 (1 : Polynomial ℤ) ≠ 0 := by
  rw [recipFromTrace_aff]
  exact one_ne_zero

-- 5. tracePolyAux
theorem tracePolyAux_aff : tracePolyAux 0 (1 : Polynomial ℤ) = 1 := by
  simp [tracePolyAux]

theorem tracePolyAux_neg : tracePolyAux 0 (1 : Polynomial ℤ) ≠ 0 := by
  rw [tracePolyAux_aff]
  exact one_ne_zero

-- 6. tracePoly
theorem tracePoly_aff : tracePoly lehmerPoly = lehmerTracePoly :=
  lehmerPoly_tracePoly

theorem tracePoly_neg : tracePoly lehmerPoly ≠ 0 := by
  rw [lehmerPoly_tracePoly]
  exact lehmerTracePoly_ne_zero

-- 7. mahlerMeasureC
theorem mahlerMeasureC_aff : mahlerMeasureC (1 : Polynomial ℂ) = 1 :=
  mahlerMeasureC_one

theorem mahlerMeasureC_neg : mahlerMeasureC (1 : Polynomial ℂ) ≠ 0 := by
  rw [mahlerMeasureC_one]
  norm_num

-- 8. mahlerMeasure
theorem mahlerMeasure_aff : mahlerMeasure (1 : Polynomial ℤ) = 1 :=
  mahlerMeasure_one

theorem mahlerMeasure_neg_test : mahlerMeasure (C (2 : ℤ)) ≠ 1 := by
  rw [mahlerMeasure_C]
  norm_num

-- 9. plasticPoly
theorem plasticPoly_aff : plasticPoly.eval 0 = -1 := by
  unfold plasticPoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  norm_num

theorem plasticPoly_neg : plasticPoly.eval 0 ≠ 0 := by
  rw [plasticPoly_aff]
  norm_num

-- 10. theta0
theorem theta0_aff : (6 : ℝ) / 5 < theta0 :=
  six_fifths_lt_theta0

theorem theta0_neg : theta0 ≠ 1 := by
  linarith [theta0_gt_lo]

-- 11. lehmerPoly
theorem lehmerPoly_aff : lehmerPoly.natDegree = 10 :=
  lehmerPoly_natDegree

theorem lehmerPoly_neg : lehmerPoly.natDegree ≠ 0 := by
  rw [lehmerPoly_natDegree]
  decide

-- 12. lehmerTracePoly
theorem lehmerTracePoly_aff : lehmerTracePoly.natDegree = 5 :=
  lehmerTracePoly_natDegree

theorem lehmerTracePoly_neg : lehmerTracePoly ≠ 0 :=
  lehmerTracePoly_ne_zero

-- 13. omega0
theorem omega0_aff : (1 : ℝ) < omega0 :=
  omega0_gt_one

theorem omega0_neg : omega0 ≠ 1 := by
  linarith [omega0_gt_one]

-- 14. gammaSub
theorem gammaSub_aff : gammaSub = 2026417 / 1000000 :=
  rfl

theorem gammaSub_neg : gammaSub ≠ 2 := by
  unfold gammaSub
  norm_num

-- 15. gammaSup
theorem gammaSup_aff : gammaSup = 2026418 / 1000000 :=
  rfl

theorem gammaSup_neg : gammaSup ≠ gammaSub := by
  unfold gammaSup gammaSub
  norm_num

-- 16. pentaDeg12A
theorem pentaDeg12A_aff : mahlerMeasure pentaDeg12A = omega0 :=
  pentaDeg12A_mahlerMeasure

theorem pentaDeg12A_neg : pentaDeg12A.eval 0 ≠ 0 := by
  unfold pentaDeg12A
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  norm_num

-- 17. pentaDeg12B
theorem pentaDeg12B_aff : mahlerMeasure pentaDeg12B = omega0 :=
  pentaDeg12B_mahlerMeasure

theorem pentaDeg12B_neg : pentaDeg12B.eval 0 ≠ 0 := by
  unfold pentaDeg12B
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  norm_num

-- 18. pentaDeg14Neg
theorem pentaDeg14Neg_aff : mahlerMeasure pentaDeg14Neg = omega0 :=
  pentaDeg14Neg_mahlerMeasure

theorem pentaDeg14Neg_neg : pentaDeg14Neg.eval 0 ≠ 0 := by
  unfold pentaDeg14Neg
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  norm_num

-- 19. pentaNewmanDeg14
theorem pentaNewmanDeg14_aff : mahlerMeasure pentaNewmanDeg14 = omega0 :=
  pentaNewmanDeg14_mahlerMeasure

theorem pentaNewmanDeg14_neg : pentaNewmanDeg14.eval 0 ≠ 0 := by
  unfold pentaNewmanDeg14
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  norm_num

-- 20. IsNormalizedSalemTrace
theorem isNormalizedSalemTrace_aff : IsNormalizedSalemTrace salemDeg8Branch1Trace 4 :=
  salemDeg8Branch1Trace_isSalem

theorem isNormalizedSalemTrace_neg : ¬ IsNormalizedSalemTrace (1 : Polynomial ℤ) 4 := by
  intro h
  have hdeg := h.2.1
  simp at hdeg

-- 21. IsNormalizedSalemPoly
theorem isNormalizedSalemPoly_aff : IsNormalizedSalemPoly salemDeg8Branch1Poly 4 :=
  salemDeg8Branch1_sharp.1

theorem isNormalizedSalemPoly_neg : ¬ IsNormalizedSalemPoly (1 : Polynomial ℤ) 4 := by
  intro h
  have hdeg := h.2.2.1
  simp at hdeg

-- 22. salemDeg8Branch1Poly
theorem salemDeg8Branch1Poly_aff : salemDeg8Branch1Poly.eval 0 = 1 := by
  unfold salemDeg8Branch1Poly
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  norm_num

theorem salemDeg8Branch1Poly_neg : salemDeg8Branch1Poly.eval 0 ≠ 0 := by
  rw [salemDeg8Branch1Poly_aff]
  norm_num

-- 23. salemDeg8Branch1Trace
theorem salemDeg8Branch1Trace_aff : salemDeg8Branch1Trace.eval 2 = -1 :=
  salemDeg8Branch1_sharp.2.2.1

theorem salemDeg8Branch1Trace_neg : salemDeg8Branch1Trace.eval 2 ≠ 0 := by
  rw [salemDeg8Branch1_sharp.2.2.1]
  norm_num

-- 24. salemDeg8Branch2Poly
theorem salemDeg8Branch2Poly_aff : salemDeg8Branch2Poly.eval 0 = 1 := by
  unfold salemDeg8Branch2Poly
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one]
  norm_num

theorem salemDeg8Branch2Poly_neg : salemDeg8Branch2Poly.eval 0 ≠ 0 := by
  rw [salemDeg8Branch2Poly_aff]
  norm_num

-- 25. salemDeg8Branch2Trace
theorem salemDeg8Branch2Trace_aff : salemDeg8Branch2Trace.eval 0 = 4 :=
  salemDeg8Branch2_sharp.2.2.2.2.1

theorem salemDeg8Branch2Trace_neg : salemDeg8Branch2Trace.eval 0 ≠ 0 := by
  rw [salemDeg8Branch2_sharp.2.2.2.2.1]
  norm_num

-- 26. twoBlockPoly
theorem twoBlockPoly_aff : twoBlockPoly 2 1 (-1) 2 = cyclotomic 4 ℤ * cyclotomic 6 ℤ :=
  twoBlockPoly_c2_deg4_cyclotomic.1.1

theorem twoBlockPoly_neg : (twoBlockPoly 2 1 1 4).eval 1 ≠ 0 := by
  unfold twoBlockPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  norm_num

-- 27. cyclotomicTracePoly
theorem cyclotomicTracePoly_aff : cyclotomicTracePoly 1 = X - 2 := by
  simp [cyclotomicTracePoly]

theorem cyclotomicTracePoly_neg : cyclotomicTracePoly 1 ≠ X + 2 := by
  intro h
  rw [cyclotomicTracePoly_aff] at h
  have hc := congrArg (Polynomial.eval 0) h
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  norm_num at hc

-- 28. cyclotomicOrdersB8
theorem cyclotomicOrdersB8_aff : cyclotomicOrdersB8.length = 18 := by
  decide

theorem cyclotomicOrdersB8_neg : ¬ (11 ∈ cyclotomicOrdersB8) := by
  decide

-- 29. universalD12CertNodes
theorem universalD12CertNodes_aff : universalD12CertNodes.length = 16 :=
  universalD12Cert_weights_and_domain.1

theorem universalD12CertNodes_neg : universalD12CertNodes.length ≠ 0 := by
  rw [universalD12Cert_weights_and_domain.1]
  decide

-- 30. cyclotomicOrdersB2
theorem cyclotomicOrdersB2_aff : cyclotomicOrdersB2.length = 5 := by
  decide

theorem cyclotomicOrdersB2_neg : ¬ (5 ∈ cyclotomicOrdersB2) := by
  decide

-- 31. cyclotomicOrdersB4
theorem cyclotomicOrdersB4_aff : cyclotomicOrdersB4.length = 9 := by
  decide

theorem cyclotomicOrdersB4_neg : ¬ (7 ∈ cyclotomicOrdersB4) := by
  decide

-- 32. cyclotomicOrdersB6
theorem cyclotomicOrdersB6_aff : cyclotomicOrdersB6.length = 13 := by
  decide

theorem cyclotomicOrdersB6_neg : ¬ (15 ∈ cyclotomicOrdersB6) := by
  decide

-- 33. singleCopyB2Deg16CertNodes
theorem singleCopyB2Deg16CertNodes_aff : singleCopyB2Deg16CertNodes.length = 7 :=
  singleCopyB2Deg16Cert_weights_and_domain.1

theorem singleCopyB2Deg16CertNodes_neg : singleCopyB2Deg16CertNodes.length ≠ 0 := by
  rw [singleCopyB2Deg16Cert_weights_and_domain.1]
  decide

-- 34. singleCopyB4Deg20CertNodes
theorem singleCopyB4Deg20CertNodes_aff : singleCopyB4Deg20CertNodes.length = 9 :=
  singleCopyB4Deg20Cert_weights_and_domain.1

theorem singleCopyB4Deg20CertNodes_neg : singleCopyB4Deg20CertNodes.length ≠ 0 := by
  rw [singleCopyB4Deg20Cert_weights_and_domain.1]
  decide

-- 35. singleCopyB6Deg26CertNodes
theorem singleCopyB6Deg26CertNodes_aff : singleCopyB6Deg26CertNodes.length = 12 :=
  singleCopyB6Deg26Cert_weights_and_domain.1

theorem singleCopyB6Deg26CertNodes_neg : singleCopyB6Deg26CertNodes.length ≠ 0 := by
  rw [singleCopyB6Deg26Cert_weights_and_domain.1]
  decide

-- 36. singleCopyB8Deg50CertNodes
theorem singleCopyB8Deg50CertNodes_aff : singleCopyB8Deg50CertNodes.length = 22 :=
  singleCopyB8Deg50Cert_weights_and_domain.1

theorem singleCopyB8Deg50CertNodes_neg : singleCopyB8Deg50CertNodes.length ≠ 0 := by
  rw [singleCopyB8Deg50Cert_weights_and_domain.1]
  decide

end LehmerMahler.Sanity
