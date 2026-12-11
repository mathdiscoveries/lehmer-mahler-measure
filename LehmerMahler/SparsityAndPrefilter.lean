/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LehmerMahler.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

import Mathlib.Tactic

/-!
# LehmerMahler.SparsityAndPrefilter

Pure-kernel formalization of sparsity barriers, quadrinomial factorization,
self-inversiveness below `θ₀`, `x = 4` GCD pre-filter soundness, and `k = 5`
pentanomial witnesses attaining `Ω₀`:
- **Theorem 1A (`trinomial_mahlerMeasure_barrier`):** All-degree, arbitrary-height
  `k ≤ 3` Mahler-measure barrier `M(P) = 1 ∨ θ₀ ≤ M(P)` proved here conditionally
  on `SmythHypothesis` (with Ljunggren 1960 as a sparse-polynomial factorization
  antecedent), with unconditional algebraic dichotomy and attainment witnesses.
- **Theorem 1B (`quadrinomial_diff_factorization`, `quadrinomial_height1_barrier`):**
  Unconditional 1-line equal-inner-magnitude factorization
  `σ P - P* = c₁ (σ X^a - η X^(d-b)) (η X^(b-a) + 1)`, exact non-reciprocity criterion,
  Smyth-free exclusion of `M(P) = 1` when `c₁ ≠ 0` and `¬(a + b = d ∧ σ = η)`, and all-degree
  height-1 quadrinomial barrier (given `SmythHypothesis`, zero Kronecker hypothesis).
- **Lemma 1.2 (`self_inversive_below_theta0`, `height1_pentanomial_selfRecip_canonical`,
  `prefilter_eval_four_lower_bound`, `prefilter_gcd_sound`):** Self-inversiveness below
  `θ₀` (given `SmythHypothesis`), unconditional canonical reciprocal height-1 pentanomial
  form, unconditional `|R(4)| > 47089/625 > 75` for monic self-reciprocal `R` of even degree
  `2r ≥ 4` with `M(R) < 1324718/10^6`, and `SmythHypothesis`-conditional `x = 4` GCD pre-filter.
- **Proposition 1C (`prop1C_pentanomial_omega0_witnesses`):**
  Pure-kernel verification of the four named height-1 / Newman `{0, 1}` pentanomial witnesses
  attaining Lehmer's `Ω₀`, including exact cyclotomic factorizations, Mahler measures,
  5-term supports, and coefficient bounds.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial Complex Real

namespace LehmerMahler

/-! ## Helper Lemmas: Cyclotomic Formulas, Monomials, Binomials, Quadratics, & Divisors -/

/-- Explicit formula `Φ_4(x) = x^2 + 1` in `ℤ[x]`. -/
theorem cyclotomic_four_int : cyclotomic 4 ℤ = X ^ 2 + 1 := by
  have h := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_refl 2) ℤ
  rw [show 2 * 2 = 4 by rfl, Polynomial.cyclotomic_two] at h
  rw [← h]
  simp [map_add, Polynomial.expand_X]

/-- Every nonzero constant integer polynomial satisfies `M(C c) = 1` or `2 ≤ M(C c)`. -/
theorem mahlerMeasure_monomial_barrier {c : ℤ} (hc : c ≠ 0) :
    mahlerMeasure (C c) = 1 ∨ (2 : ℝ) ≤ mahlerMeasure (C c) := by
  rw [mahlerMeasure_C]
  have habs : 1 ≤ |c| := Int.one_le_abs hc
  rcases eq_or_lt_of_le habs with h1 | hgt
  · left; exact_mod_cast h1.symm
  · right
    have h2 : (2 : ℤ) ≤ |c| := by omega
    exact_mod_cast h2

/-- Exact Mahler measure of an integer binomial `c₁ X^d + c₀` (`d ≥ 1`, `c₁ c₀ ≠ 0`). -/
theorem mahlerMeasure_binomial {d : ℕ} (hd : 1 ≤ d) {c₁ c₀ : ℤ} (hc₁ : c₁ ≠ 0) (hc₀ : c₀ ≠ 0) :
    mahlerMeasure (C c₁ * X ^ d + C c₀) = max |(c₁ : ℝ)| |(c₀ : ℝ)| := by
  have hlin_ne : C c₁ * X + C c₀ ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
    simp [hc₀] at this
  have hexp : Polynomial.expand ℤ d (C c₁ * X + C c₀) = C c₁ * X ^ d + C c₀ := by
    simp [map_add, map_mul, Polynomial.expand_X]
  rw [← hexp, mahlerMeasure_expand hlin_ne hd, mahlerMeasure_eq_mahlerMeasureC]
  have hfac : (C c₁ * X + C c₀).map (Int.castRingHom ℂ) =
      C (c₁ : ℂ) * (X - C (-(c₀ : ℂ) / (c₁ : ℂ))) := by
    have hc₁C : (c₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc₁
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    simp only [eq_intCast]
    calc C (c₁ : ℂ) * X + C (c₀ : ℂ)
        = C (c₁ : ℂ) * X - C ((c₁ : ℂ) * (-(c₀ : ℂ) / (c₁ : ℂ))) := by
            rw [mul_div_cancel₀ _ hc₁C, map_neg, sub_neg_eq_add]
      _ = C (c₁ : ℂ) * (X - C (-(c₀ : ℂ) / (c₁ : ℂ))) := by
            rw [map_mul]; ring
  rw [hfac, mahlerMeasureC_mul, mahlerMeasureC_C, mahlerMeasureC_X_sub_C]
  rw [norm_div, norm_neg, Complex.norm_intCast, Complex.norm_intCast]
  have hpos : (0 : ℝ) < |(c₁ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc₁)
  rw [mul_max_of_nonneg _ _ (le_of_lt hpos), mul_one, mul_div_cancel₀ _ (ne_of_gt hpos)]

/-- Every nonzero integer binomial with `d ≥ 1` satisfies `M = 1` or `M ≥ 2`. -/
theorem mahlerMeasure_binomial_barrier {d : ℕ} (hd : 1 ≤ d) {c₁ c₀ : ℤ}
    (hc₁ : c₁ ≠ 0) (hc₀ : c₀ ≠ 0) :
    mahlerMeasure (C c₁ * X ^ d + C c₀) = 1 ∨ (2 : ℝ) ≤ mahlerMeasure (C c₁ * X ^ d + C c₀) := by
  rw [mahlerMeasure_binomial hd hc₁ hc₀]
  have h1 : 1 ≤ |c₁| := Int.one_le_abs hc₁
  have h0 : 1 ≤ |c₀| := Int.one_le_abs hc₀
  by_cases hm : max |c₁| |c₀| = 1
  · left
    have h1' : |c₁| = 1 := by omega
    have h0' : |c₀| = 1 := by omega
    have hr1 : |(c₁ : ℝ)| = 1 := by exact_mod_cast h1'
    have hr0 : |(c₀ : ℝ)| = 1 := by exact_mod_cast h0'
    rw [hr1, hr0, max_self]
  · right
    have h2 : (2 : ℤ) ≤ max |c₁| |c₀| := by omega
    have hr : (2 : ℝ) ≤ max |(c₁ : ℝ)| |(c₀ : ℝ)| := by exact_mod_cast h2
    exact hr

/-- Exact Mahler measure classification for monic self-reciprocal quadratics `X^2 + c X + 1`. -/
theorem mahlerMeasure_unit_quad_pos (c : ℤ) :
    (|c| ≤ 2 → mahlerMeasure (X ^ 2 + C c * X + 1) = 1) ∧
    (3 ≤ |c| → (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2 ≤ mahlerMeasure (X ^ 2 + C c * X + 1) ∧
      (3 + Real.sqrt 5) / 2 ≤ mahlerMeasure (X ^ 2 + C c * X + 1) ∧
      theta0 < mahlerMeasure (X ^ 2 + C c * X + 1)) := by
  constructor
  · intro hle
    rcases abs_le.mp hle with ⟨hlo, hhi⟩
    have hcases : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hfac : (X ^ 2 + C (-2 : ℤ) * X + 1 : Polynomial ℤ) = (X - 1) * (X - 1) := by
        simp only [map_neg, map_ofNat]; ring
      rw [hfac, mahlerMeasure_mul]
      have h1 : X - (1 : Polynomial ℤ) = cyclotomic 1 ℤ := (Polynomial.cyclotomic_one ℤ).symm
      rw [h1, mahlerMeasure_cyclotomic le_rfl, mul_one]
    · have hfac : (X ^ 2 + C (-1 : ℤ) * X + 1 : Polynomial ℤ) = cyclotomic 6 ℤ := by
        rw [Polynomial.cyclotomic_six]; simp only [map_neg, map_one]; ring
      rw [hfac, mahlerMeasure_cyclotomic (by norm_num)]
    · have hfac : (X ^ 2 + C (0 : ℤ) * X + 1 : Polynomial ℤ) = cyclotomic 4 ℤ := by
        rw [cyclotomic_four_int]; simp
      rw [hfac, mahlerMeasure_cyclotomic (by norm_num)]
    · have hfac : (X ^ 2 + C (1 : ℤ) * X + 1 : Polynomial ℤ) = cyclotomic 3 ℤ := by
        rw [Polynomial.cyclotomic_three]; simp only [map_one]; ring
      rw [hfac, mahlerMeasure_cyclotomic (by norm_num)]
    · have hfac : (X ^ 2 + C (2 : ℤ) * X + 1 : Polynomial ℤ) = (X + 1) * (X + 1) := by
        simp only [map_ofNat]; ring
      rw [hfac, mahlerMeasure_mul]
      have h2 : X + (1 : Polynomial ℤ) = cyclotomic 2 ℤ := (Polynomial.cyclotomic_two ℤ).symm
      rw [h2, mahlerMeasure_cyclotomic (by norm_num), mul_one]
  · intro hge
    have hcR : (3 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hge
    have hPne : (X ^ 2 + C c * X + 1 : Polynomial ℤ) ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
      simp at this
    have hdisc : 0 ≤ (c : ℝ) ^ 2 - 4 := by
      have : (9 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith [sq_abs (c : ℝ)]
      linarith
    set s : ℝ := if (0 : ℝ) ≤ (c : ℝ) then -1 else 1
    have hs_sq : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
    have hsc : s * (c : ℝ) = -|(c : ℝ)| := by
      simp only [s]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · push Not at h; rw [abs_of_neg h]; ring
    set r : ℝ := (-(c : ℝ) + s * Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2
    have hr_root : aeval (r : ℂ) (X ^ 2 + C c * X + 1) = 0 := by
      have hrR : r ^ 2 + (c : ℝ) * r + 1 = 0 := by
        have hsq : Real.sqrt ((c : ℝ) ^ 2 - 4) ^ 2 = (c : ℝ) ^ 2 - 4 := Real.sq_sqrt hdisc
        calc r ^ 2 + (c : ℝ) * r + 1
            = (s ^ 2 * Real.sqrt ((c : ℝ) ^ 2 - 4) ^ 2 - (c : ℝ) ^ 2 + 4) / 4 := by
              simp only [r]; ring
          _ = 0 := by rw [hs_sq, hsq]; ring
      have hrC : (r : ℂ) ^ 2 + (c : ℂ) * (r : ℂ) + 1 = 0 := by exact_mod_cast hrR
      simpa [map_add, map_mul, map_pow, map_one, aeval_X, map_intCast] using hrC
    have habs_r : |r| = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2 := by
      have hsr : s * r = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2 := by
        simp only [r]
        calc s * ((-(c : ℝ) + s * Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2)
            = (-(s * (c : ℝ)) + s ^ 2 * Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2 := by ring
          _ = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2 := by rw [hsc, hs_sq]; ring
      have hnn : 0 ≤ (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2 := by positivity
      have habs_s : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
      calc |r| = |s| * |r| := by rw [habs_s, one_mul]
        _ = |s * r| := (abs_mul s r).symm
        _ = |(|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2| := by rw [hsr]
        _ = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2 := abs_of_nonneg hnn
    have hle_mm : (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2 ≤
        mahlerMeasure (X ^ 2 + C c * X + 1) := by
      have hroot_le := mahlerMeasure_root_le hPne hr_root
      have hnr : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnr, habs_r] at hroot_le
      exact le_trans (le_max_right _ _) hroot_le
    have hphi2 : (3 + Real.sqrt 5) / 2 ≤ (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 4)) / 2 := by
      have h5 : (5 : ℝ) ≤ (c : ℝ) ^ 2 - 4 := by nlinarith [sq_abs (c : ℝ)]
      have hsq5 : Real.sqrt 5 ≤ Real.sqrt ((c : ℝ) ^ 2 - 4) := Real.sqrt_le_sqrt h5
      linarith
    have hgt_th : theta0 < (3 + Real.sqrt 5) / 2 := by
      have hth := theta0_lt_hi
      have hsq5 : (2 : ℝ) < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    exact ⟨hle_mm, le_trans hphi2 hle_mm, lt_of_lt_of_le hgt_th (le_trans hphi2 hle_mm)⟩

/-- Exact Mahler measure lower bound for monic quadratics `X^2 + c X - 1` with constant coefficient `-1` (`c ≠ 0`). -/
theorem mahlerMeasure_unit_quad_neg {c : ℤ} (hc : c ≠ 0) :
    (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 ≤ mahlerMeasure (X ^ 2 + C c * X - 1) ∧
    (1 + Real.sqrt 5) / 2 ≤ mahlerMeasure (X ^ 2 + C c * X - 1) ∧
    theta0 < mahlerMeasure (X ^ 2 + C c * X - 1) := by
  have hcR : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  have hPne : (X ^ 2 + C c * X - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
    simp at this
  have hdisc : 0 ≤ (c : ℝ) ^ 2 + 4 := by positivity
  set s : ℝ := if (0 : ℝ) ≤ (c : ℝ) then -1 else 1
  have hs_sq : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
  have hsc : s * (c : ℝ) = -|(c : ℝ)| := by
    simp only [s]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · push Not at h; rw [abs_of_neg h]; ring
  set r : ℝ := (-(c : ℝ) + s * Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2
  have hr_root : aeval (r : ℂ) (X ^ 2 + C c * X - 1) = 0 := by
    have hrR : r ^ 2 + (c : ℝ) * r - 1 = 0 := by
      have hsq : Real.sqrt ((c : ℝ) ^ 2 + 4) ^ 2 = (c : ℝ) ^ 2 + 4 := Real.sq_sqrt hdisc
      calc r ^ 2 + (c : ℝ) * r - 1
          = (s ^ 2 * Real.sqrt ((c : ℝ) ^ 2 + 4) ^ 2 - (c : ℝ) ^ 2 - 4) / 4 := by
            simp only [r]; ring
        _ = 0 := by rw [hs_sq, hsq]; ring
    have hrC : (r : ℂ) ^ 2 + (c : ℂ) * (r : ℂ) - 1 = 0 := by exact_mod_cast hrR
    simpa [map_sub, map_add, map_mul, map_pow, map_one, aeval_X, map_intCast] using hrC
  have habs_r : |r| = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 := by
    have hsr : s * r = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 := by
      simp only [r]
      calc s * ((-(c : ℝ) + s * Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2)
          = (-(s * (c : ℝ)) + s ^ 2 * Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 := by ring
        _ = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 := by rw [hsc, hs_sq]; ring
    have hnn : 0 ≤ (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 := by positivity
    have habs_s : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
    calc |r| = |s| * |r| := by rw [habs_s, one_mul]
      _ = |s * r| := (abs_mul s r).symm
      _ = |(|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2| := by rw [hsr]
      _ = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 := abs_of_nonneg hnn
  have hle_mm : (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 ≤
      mahlerMeasure (X ^ 2 + C c * X - 1) := by
    have hroot_le := mahlerMeasure_root_le hPne hr_root
    have hnr : ‖(r : ℂ)‖ = |r| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnr, habs_r] at hroot_le
    exact le_trans (le_max_right _ _) hroot_le
  have hphi : (1 + Real.sqrt 5) / 2 ≤ (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 := by
    have h5 : (5 : ℝ) ≤ (c : ℝ) ^ 2 + 4 := by nlinarith [sq_abs (c : ℝ)]
    have hsq5 : Real.sqrt 5 ≤ Real.sqrt ((c : ℝ) ^ 2 + 4) := Real.sqrt_le_sqrt h5
    linarith
  have hgt_th : theta0 < (1 + Real.sqrt 5) / 2 := by
    have hth := theta0_lt_hi
    have hsq5 : (165 : ℝ) / 100 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  exact ⟨hle_mm, le_trans hphi hle_mm, lt_of_lt_of_le hgt_th (le_trans hphi hle_mm)⟩

/-- Key algebraic lemma: if `R ∣ P` where `|leadingCoeff P| = 1`, `R(0) ≠ 0`, and `R ∣ Q`
for a nonzero `Q` whose every nonzero complex root has modulus `1`, then `M(R) = 1`. -/
theorem unit_root_divisor_mahler_eq_one {P R Q : Polynomial ℤ}
    (hlcP : |P.leadingCoeff| = 1) (hRP : R ∣ P) (hR0 : R.coeff 0 ≠ 0)
    (hQne : Q ≠ 0) (hRQ : R ∣ Q)
    (hQroots : ∀ z : ℂ, z ≠ 0 → aeval z Q = 0 → ‖z‖ = 1) :
    mahlerMeasure R = 1 := by
  have hRne : R ≠ 0 := fun h => hR0 (by simp [h])
  have hlcR : |R.leadingCoeff| = 1 := by
    obtain ⟨S, hS⟩ := hRP
    have hmul := congrArg Polynomial.leadingCoeff hS
    rw [Polynomial.leadingCoeff_mul] at hmul
    have habs : |R.leadingCoeff| * |S.leadingCoeff| = 1 := by
      rw [← abs_mul, ← hmul, hlcP]
    have hR1 : 1 ≤ |R.leadingCoeff| := Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hRne)
    have hS1 : 1 ≤ |S.leadingCoeff| := by
      have hSne : S ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hS
        rw [hS, Polynomial.leadingCoeff_zero, abs_zero] at hlcP
        norm_num at hlcP
      exact Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hSne)
    nlinarith
  rw [mahlerMeasure]
  have hlcR_real : |(R.leadingCoeff : ℝ)| = 1 := by exact_mod_cast hlcR
  rw [hlcR_real, one_mul]
  have h1 : ∀ z ∈ R.aroots ℂ, max (1 : ℝ) ‖z‖ = 1 := by
    intro z hz
    have hRmap : R.map (Int.castRingHom ℂ) ≠ 0 :=
      fun h => hRne (Polynomial.map_injective _ Int.cast_injective (by simpa using h))
    have hRz : aeval z R = 0 := by
      have hmem : z ∈ (R.map (Int.castRingHom ℂ)).roots := hz
      have hr := (Polynomial.mem_roots hRmap).mp hmem
      simpa [Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hr
    have hz0 : z ≠ 0 := by
      intro hzero
      rw [hzero] at hRz
      have h0' : aeval (0 : ℂ) R = (R.coeff 0 : ℂ) := by
        simp [Polynomial.aeval_def, Polynomial.eval₂_at_zero]
      rw [h0'] at hRz
      exact hR0 (Int.cast_eq_zero.mp hRz)
    have hQz : aeval z Q = 0 := by
      obtain ⟨T, rfl⟩ := hRQ
      rw [map_mul, hRz, zero_mul]
    rw [hQroots z hz0 hQz, max_self]
  have hprod1 : ∀ s : Multiset ℂ, (∀ z ∈ s, max (1 : ℝ) ‖z‖ = 1) →
      (s.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod = 1 := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons,
        hs a (Multiset.mem_cons_self a s), one_mul]
      exact ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
  exact hprod1 _ h1

/-- Helper: every nonzero complex root of `C σ * X^a - C η * X^b` (`σ, η ∈ {±1}`, `a ≠ b`)
has modulus `1`. -/
theorem binomial_unit_diff_roots_norm_one {a b : ℕ} (hab : a ≠ b) {σ η : ℤ}
    (hσ : σ * σ = 1) (hη : η * η = 1) {z : ℂ} (hz : z ≠ 0)
    (hroot : aeval z (C σ * X ^ a - C η * X ^ b) = 0) :
    ‖z‖ = 1 := by
  have heq : (σ : ℂ) * z ^ a = (η : ℂ) * z ^ b := by
    have h' : (σ : ℂ) * z ^ a - (η : ℂ) * z ^ b = 0 := by
      simpa [map_sub, map_mul, map_pow, aeval_X, map_intCast] using hroot
    exact sub_eq_zero.mp h'
  have hnorm_eq := congrArg norm heq
  simp only [norm_mul, norm_pow, Complex.norm_intCast] at hnorm_eq
  have hσ1 : |(σ : ℝ)| = 1 := by
    rcases mul_self_eq_one_iff.mp hσ with rfl | rfl <;> norm_num
  have hη1 : |(η : ℝ)| = 1 := by
    rcases mul_self_eq_one_iff.mp hη with rfl | rfl <;> norm_num
  rw [hσ1, hη1, one_mul, one_mul] at hnorm_eq
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hpow : ‖z‖ ^ (b - a) = 1 := by
      have h1 : ‖z‖ ^ a * ‖z‖ ^ (b - a) = ‖z‖ ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one]
        exact hnorm_eq.symm
      exact mul_left_cancel₀ (pow_ne_zero a (ne_of_gt hzpos)) h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hpow
  · have hpow : ‖z‖ ^ (a - b) = 1 := by
      have h1 : ‖z‖ ^ b * ‖z‖ ^ (a - b) = ‖z‖ ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one]
        exact hnorm_eq
      exact mul_left_cancel₀ (pow_ne_zero b (ne_of_gt hzpos)) h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).mp hpow

/-! ## Theorem 1A: All-Degree Arbitrary-Height `k ≤ 3` Sparsity Barrier -/

/-- Exact reciprocal polynomial of a trinomial `a_d X^d + c X^a + a_0` (`0 < a < d`, `a_d ≠ 0`). -/
theorem recipPoly_trinomial {a d : ℕ} (ha : 0 < a) (had : a < d)
    {a_d c a_0 : ℤ} (had_ne : a_d ≠ 0) :
    recipPoly (C a_d * X ^ d + C c * X ^ a + C a_0) =
      C a_0 * X ^ d + C c * X ^ (d - a) + C a_d := by
  set P : Polynomial ℤ := C a_d * X ^ d + C c * X ^ a + C a_0
  have hdeg : P.natDegree = d := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      have hc : P.coeff d = a_d := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C, ite_true, mul_one]
        rw [ite_eq_right (ne_of_gt had), ite_eq_right (by omega : d ≠ 0)]
        ring
      rwa [hc]
  rw [recipPoly, Polynomial.reverse, hdeg]
  simp only [P, Polynomial.reflect_add, Polynomial.reflect_C_mul_X_pow, Polynomial.reflect_C]
  rw [Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero, mul_one,
    Polynomial.revAt_le (le_of_lt had)]
  ring

/-- **Theorem 1A (Unconditional Algebraic Dichotomy for Unit-Endpoint Trinomials):**
For `P = a_d X^d + c X^a + a_0` (`0 < a < d`, `|a_d| = |a_0| = 1`, `c ≠ 0`), either
`d = 2a` (exact quadratic deflation) or `a_0 P - a_d P*` is nonzero with only `0` and
unit-circle complex roots. -/
theorem trinomial_unit_dichotomy {a d : ℕ} (ha : 0 < a) (had : a < d)
    {a_d c a_0 : ℤ} (had_unit : a_d * a_d = 1) (ha0_unit : a_0 * a_0 = 1) (hc : c ≠ 0) :
    let P : Polynomial ℤ := C a_d * X ^ d + C c * X ^ a + C a_0
    (d = 2 * a ∧ a_0 = a_d ∧
      P = C a_d * Polynomial.expand ℤ a (X ^ 2 + C (a_d * c) * X + 1)) ∨
    (d = 2 * a ∧ a_0 = -a_d ∧
      P = C a_d * Polynomial.expand ℤ a (X ^ 2 + C (a_d * c) * X - 1)) ∨
    (d ≠ 2 * a ∧
      C a_0 * P - C a_d * recipPoly P = C c * (C a_0 * X ^ a - C a_d * X ^ (d - a)) ∧
      C a_0 * P - C a_d * recipPoly P ≠ 0 ∧
      ∀ z : ℂ, z ≠ 0 → aeval z (C a_0 * P - C a_d * recipPoly P) = 0 → ‖z‖ = 1) := by
  intro P
  have had_ne : a_d ≠ 0 := by intro h; rw [h] at had_unit; norm_num at had_unit
  by_cases h2a : d = 2 * a
  · have hsign : a_0 = a_d ∨ a_0 = -a_d := by
      have : (a_0 - a_d) * (a_0 + a_d) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · left; linarith
      · right; linarith
    rcases hsign with rfl | rfl
    · left
      refine ⟨h2a, rfl, ?_⟩
      have hC : C a_0 * (C a_0 * C c) = C c := by
        rw [← mul_assoc, ← map_mul, had_unit, map_one, one_mul]
      have hpow : (X ^ a : Polynomial ℤ) ^ 2 = X ^ (2 * a) := by
        rw [← pow_mul, mul_comm]
      simp only [P, h2a, map_add, map_mul, map_one, Polynomial.expand_C, Polynomial.expand_X,
        map_pow]
      rw [mul_add, mul_add, mul_one, ← mul_assoc (C a_0), hC, hpow]
    · right; left
      refine ⟨h2a, rfl, ?_⟩
      have hC : C a_d * (C a_d * C c) = C c := by
        rw [← mul_assoc, ← map_mul, had_unit, map_one, one_mul]
      have hpow : (X ^ a : Polynomial ℤ) ^ 2 = X ^ (2 * a) := by
        rw [← pow_mul, mul_comm]
      simp only [P, h2a, map_sub, map_add, map_mul, map_one, map_neg, Polynomial.expand_C,
        Polynomial.expand_X, map_pow]
      rw [mul_sub, mul_add, mul_one, ← mul_assoc (C a_d), hC, hpow]
      ring
  · right; right
    have hrec := recipPoly_trinomial ha had had_ne (c := c) (a_0 := a_0)
    have hdiff : C a_0 * P - C a_d * recipPoly P =
        C c * (C a_0 * X ^ a - C a_d * X ^ (d - a)) := by
      rw [hrec]
      simp only [P]
      have h1 : C a_0 * C a_0 = (1 : Polynomial ℤ) := by rw [← map_mul, ha0_unit, map_one]
      have h2 : C a_d * C a_d = (1 : Polynomial ℤ) := by rw [← map_mul, had_unit, map_one]
      calc C a_0 * (C a_d * X ^ d + C c * X ^ a + C a_0) -
            C a_d * (C a_0 * X ^ d + C c * X ^ (d - a) + C a_d)
          = (C a_0 * C a_0 - C a_d * C a_d) +
            C c * (C a_0 * X ^ a - C a_d * X ^ (d - a)) := by ring
        _ = C c * (C a_0 * X ^ a - C a_d * X ^ (d - a)) := by rw [h1, h2, sub_self, zero_add]
    have hne_exp : a ≠ d - a := by omega
    have hne : C a_0 * P - C a_d * recipPoly P ≠ 0 := by
      rw [hdiff]
      intro h0
      have := congrArg (fun p : Polynomial ℤ => p.coeff a) h0
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_true, mul_one, Polynomial.coeff_zero] at this
      rw [ite_eq_right hne_exp, mul_zero, sub_zero] at this
      rcases mul_eq_zero.mp this with hc0 | ha0
      · exact hc hc0
      · rw [ha0] at ha0_unit; norm_num at ha0_unit
    refine ⟨h2a, hdiff, hne, ?_⟩
    intro z hz hroot
    rw [hdiff, map_mul] at hroot
    have hcC : aeval z (C c) ≠ 0 := by
      rw [Polynomial.aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr hc
    have hroot' : aeval z (C a_0 * X ^ a - C a_d * X ^ (d - a)) = 0 :=
      (mul_eq_zero.mp hroot).resolve_left hcC
    exact binomial_unit_diff_roots_norm_one hne_exp ha0_unit had_unit hz hroot'

/-- **Theorem 1A (All-Degree Arbitrary-Height Trinomial Barrier):**
For every integer trinomial `P(x) = a_d x^d + c x^a + a_0` (`0 < a < d`, `a_d, c, a_0 ≠ 0`),
under `SmythHypothesis`, either `M(P) = 1` or `θ₀ ≤ M(P)`. -/
theorem trinomial_mahlerMeasure_barrier (hS : SmythHypothesis)
    {a d : ℕ} (ha : 0 < a) (had : a < d)
    {a_d c a_0 : ℤ} (had_ne : a_d ≠ 0) (hc : c ≠ 0) (ha0_ne : a_0 ≠ 0) :
    let P : Polynomial ℤ := C a_d * X ^ d + C c * X ^ a + C a_0
    mahlerMeasure P = 1 ∨ theta0 ≤ mahlerMeasure P := by
  intro P
  have hP0 : P.coeff 0 = a_0 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_zero, ite_eq_right (by omega : 0 ≠ d),
      ite_eq_right (by omega : 0 ≠ a), mul_zero, zero_add]
  have hPdeg : P.natDegree = d := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      have hc_d : P.coeff d = a_d := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C, ite_true, mul_one, ite_eq_right (ne_of_gt had),
          ite_eq_right (by omega : d ≠ 0)]
        ring
      rwa [hc_d]
  have hPlc : P.leadingCoeff = a_d := by
    rw [Polynomial.leadingCoeff, hPdeg]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, ite_true, mul_one, ite_eq_right (ne_of_gt had),
      ite_eq_right (by omega : d ≠ 0)]
    ring
  have hPne : P ≠ 0 := fun h => ha0_ne (by rw [← hP0, h, Polynomial.coeff_zero])
  have hth2 : theta0 ≤ 2 := by have := theta0_lt_hi; linarith
  by_cases hbig : 2 ≤ |a_d| ∨ 2 ≤ |a_0|
  · right
    rcases hbig with h1 | h2
    · have hle : (2 : ℝ) ≤ |(P.leadingCoeff : ℝ)| := by rw [hPlc]; exact_mod_cast h1
      exact le_trans hth2 (le_trans hle (mahlerMeasure_ge_leadingCoeff P))
    · have hle : (2 : ℝ) ≤ |(P.coeff 0 : ℝ)| := by rw [hP0]; exact_mod_cast h2
      exact le_trans hth2 (le_trans hle (mahlerMeasure_ge_constCoeff (by rw [hP0]; exact ha0_ne)))
  · push Not at hbig
    have had1 : |a_d| = 1 := by have := Int.one_le_abs had_ne; omega
    have ha01 : |a_0| = 1 := by have := Int.one_le_abs ha0_ne; omega
    have had_unit : a_d * a_d = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp had1 with rfl | rfl <;> norm_num
    have ha0_unit : a_0 * a_0 = 1 := by
      rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp ha01 with rfl | rfl <;> norm_num
    rcases trinomial_unit_dichotomy ha had had_unit ha0_unit hc with
      ⟨_, _, hPeq⟩ | ⟨_, _, hPeq⟩ | ⟨_, _, hQne, hQroots⟩
    · have hC1 : mahlerMeasure (C a_d) = 1 := by rw [mahlerMeasure_C]; exact_mod_cast had1
      have hQne' : (X ^ 2 + C (a_d * c) * X + 1 : Polynomial ℤ) ≠ 0 := by
        intro h0; have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0; simp at this
      have hMP : mahlerMeasure P = mahlerMeasure (X ^ 2 + C (a_d * c) * X + 1) := by
        rw [show P = C a_d * Polynomial.expand ℤ a (X ^ 2 + C (a_d * c) * X + 1) from hPeq,
          mahlerMeasure_mul, hC1, one_mul, mahlerMeasure_expand hQne' ha]
      rw [hMP]
      by_cases hcle : |a_d * c| ≤ 2
      · left; exact (mahlerMeasure_unit_quad_pos (a_d * c)).1 hcle
      · right; exact le_of_lt ((mahlerMeasure_unit_quad_pos (a_d * c)).2 (by omega)).2.2
    · right
      have hC1 : mahlerMeasure (C a_d) = 1 := by rw [mahlerMeasure_C]; exact_mod_cast had1
      have hQne' : (X ^ 2 + C (a_d * c) * X - 1 : Polynomial ℤ) ≠ 0 := by
        intro h0; have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0; simp at this
      have hMP : mahlerMeasure P = mahlerMeasure (X ^ 2 + C (a_d * c) * X - 1) := by
        rw [show P = C a_d * Polynomial.expand ℤ a (X ^ 2 + C (a_d * c) * X - 1) from hPeq,
          mahlerMeasure_mul, hC1, one_mul, mahlerMeasure_expand hQne' ha]
      rw [hMP]
      exact le_of_lt (mahlerMeasure_unit_quad_neg (mul_ne_zero had_ne hc)).2.2
    · rcases eq_or_lt_of_le (mahlerMeasure_ge_one hPne) with h1 | hgt
      · left; exact h1.symm
      · right
        obtain ⟨R, hRirr, hRP, hR0, hRgt⟩ :=
          exists_irreducible_factor_mahler_gt_one hPne (by rw [hP0]; exact ha0_ne) hgt
        have hnot_rec : ¬ IsSignedSelfRecip R := by
          intro hrec
          have hRrec_dvd : R ∣ recipPoly P := by
            obtain ⟨S, hS'⟩ := hRP
            rw [hS', recipPoly_mul]
            rcases hrec with h1 | h2
            · rw [h1]; exact dvd_mul_right R _
            · rw [h2]; exact ⟨-recipPoly S, by ring⟩
          have hRQ : R ∣ C a_0 * P - C a_d * recipPoly P :=
            dvd_sub (dvd_mul_of_dvd_right hRP _) (dvd_mul_of_dvd_right hRrec_dvd _)
          have hMR1 : mahlerMeasure R = 1 :=
            unit_root_divisor_mahler_eq_one (by rw [hPlc]; exact had1) hRP hR0 hQne hRQ hQroots
          linarith
        exact le_trans (hS R hRirr hR0 hnot_rec) (mahlerMeasure_dvd_le hPne hRP)

/-- Newman trinomial witness attaining `θ₀`: `x^5 + x^4 + 1 = Φ_3(x)(x^3 - x + 1)`. -/
theorem newmanTrinomial_deg5_mahlerMeasure :
    X ^ 5 + X ^ 4 + (1 : Polynomial ℤ) = cyclotomic 3 ℤ * (X ^ 3 - X + 1) ∧
    mahlerMeasure (X ^ 5 + X ^ 4 + 1) = theta0 := by
  have hfac : X ^ 5 + X ^ 4 + (1 : Polynomial ℤ) = cyclotomic 3 ℤ * (X ^ 3 - X + 1) := by
    rw [Polynomial.cyclotomic_three]
    ring
  refine ⟨hfac, ?_⟩
  rw [hfac, mahlerMeasure_mul, mahlerMeasure_cyclotomic (by norm_num), one_mul]
  have hneg : X ^ 3 - X + (1 : Polynomial ℤ) = -(plasticPoly.comp (-X)) := by
    simp [plasticPoly, Polynomial.sub_comp, Polynomial.pow_comp]
    ring
  rw [hneg, mahlerMeasure_neg, mahlerMeasure_comp_neg_X, theta0]

/-! ## Theorem 1B: Equal-Inner-Magnitude Quadrinomial Factorization -/

/-- Exact reciprocal polynomial of `X^d + c₂ X^b + c₁ X^a + σ` (`0 < a < b < d`). -/
theorem recipPoly_quadrinomial {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    (c₂ c₁ σ : ℤ) :
    recipPoly (X ^ d + C c₂ * X ^ b + C c₁ * X ^ a + C σ) =
      C σ * X ^ d + C c₁ * X ^ (d - a) + C c₂ * X ^ (d - b) + 1 := by
  set P : Polynomial ℤ := X ^ d + C c₂ * X ^ b + C c₁ * X ^ a + C σ
  have hdeg : P.natDegree = d := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      have hcd : P.coeff d = 1 := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C, ite_true, ite_eq_right (ne_of_gt hbd),
          ite_eq_right (by omega : d ≠ a), ite_eq_right (by omega : d ≠ 0)]
        ring
      rw [hcd]; exact one_ne_zero
  rw [recipPoly, Polynomial.reverse, hdeg]
  simp only [P, Polynomial.reflect_add, Polynomial.reflect_monomial, Polynomial.reflect_C_mul_X_pow,
    Polynomial.reflect_C]
  rw [Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero,
    Polynomial.revAt_le (le_of_lt hbd), Polynomial.revAt_le (by omega : a ≤ d)]
  ring

/-- **Theorem 1B (1-Line Equal-Inner-Magnitude Quadrinomial Factorization — Unconditional):**
For `P(x) = x^d + (η c₁) x^b + c₁ x^a + σ` (`0 < a < b < d`, `σ, η ∈ {±1}`),
`σ P - P* = c₁ (σ x^a - η x^(d - b)) (η x^(b - a) + 1)`. -/
theorem quadrinomial_diff_factorization {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    (c₁ : ℤ) {σ η : ℤ} (hσ : σ * σ = 1) (hη : η * η = 1) :
    let P : Polynomial ℤ := X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ
    C σ * P - recipPoly P =
      C c₁ * (C σ * X ^ a - C η * X ^ (d - b)) * (C η * X ^ (b - a) + 1) := by
  intro P
  rw [recipPoly_quadrinomial ha hab hbd (η * c₁) c₁ σ]
  have hσ2 : C σ * C σ = (1 : Polynomial ℤ) := by rw [← map_mul, hσ, map_one]
  have hη2 : C η * C η = (1 : Polynomial ℤ) := by rw [← map_mul, hη, map_one]
  have hba : X ^ a * (X : Polynomial ℤ) ^ (b - a) = X ^ b := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hab)]
  have hda : X ^ (d - b) * (X : Polynomial ℤ) ^ (b - a) = X ^ (d - a) := by
    rw [← pow_add]
    congr 1
    omega
  calc C σ * (X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ) -
        (C σ * X ^ d + C c₁ * X ^ (d - a) + C (η * c₁) * X ^ (d - b) + 1)
      = (C σ * C σ - 1) + C σ * C η * C c₁ * X ^ b + C σ * C c₁ * X ^ a -
          C c₁ * X ^ (d - a) - C η * C c₁ * X ^ (d - b) := by
        simp only [map_mul]; ring
    _ = C σ * C η * C c₁ * (X ^ a * X ^ (b - a)) + C σ * C c₁ * X ^ a -
          C c₁ * (C η * C η) * (X ^ (d - b) * X ^ (b - a)) - C η * C c₁ * X ^ (d - b) := by
        rw [hσ2, sub_self, zero_add, hη2, mul_one, hba, hda]
    _ = C c₁ * (C σ * X ^ a - C η * X ^ (d - b)) * (C η * X ^ (b - a) + 1) := by ring

/-- Exact non-reciprocity criterion for equal-inner-magnitude quadrinomials. -/
theorem quadrinomial_diff_eq_zero_iff {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₁ σ η : ℤ} (hc₁ : c₁ ≠ 0) (hσ : σ * σ = 1) (hη : η * η = 1) :
    let P : Polynomial ℤ := X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ
    C σ * P = recipPoly P ↔ a + b = d ∧ σ = η := by
  intro P
  rw [← sub_eq_zero, quadrinomial_diff_factorization ha hab hbd c₁ hσ hη]
  have hc₁_ne : (C c₁ : Polynomial ℤ) ≠ 0 := by simp [hc₁]
  have hfac2_ne : (C η * X ^ (b - a) + 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
    simp [Polynomial.coeff_X_pow, ite_eq_right (by omega : 0 ≠ b - a)] at this
  constructor
  · intro h0
    have hmul0 : C c₁ * (C σ * X ^ a - C η * X ^ (d - b)) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hfac2_ne
    have hfac1 : C σ * X ^ a - C η * X ^ (d - b) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_left hc₁_ne
    have hσne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
    have hEq : a = d - b := by
      by_contra hne
      have := congrArg (fun p : Polynomial ℤ => p.coeff a) hfac1
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_true, mul_one, ite_eq_right hne, mul_zero, sub_zero, Polynomial.coeff_zero] at this
      exact hσne this
    have hση : σ = η := by
      have := congrArg (fun p : Polynomial ℤ => p.coeff a) hfac1
      simp only [hEq, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_true, mul_one, Polynomial.coeff_zero] at this
      omega
    exact ⟨by omega, hση⟩
  · rintro ⟨habd, rfl⟩
    have hdb : d - b = a := by omega
    rw [hdb, sub_self, mul_zero, zero_mul]

/-- Monic height-1 quadrinomials `X^d + (σ c₁) X^b + c₁ X^a + σ` (`0 < a < b < d`, `a + b = d`, `c₁^2 = σ^2 = 1`) factor into binomials and have `M(P) = 1`. -/
theorem quadrinomial_height1_selfRecip_factor {a b d : ℕ} (ha : 0 < a) (hab : a < b) (_hbd : b < d)
    {c₁ σ : ℤ} (hc₁ : c₁ * c₁ = 1) (hσ : σ * σ = 1) (habd : a + b = d) :
    let P : Polynomial ℤ := X ^ d + C (σ * c₁) * X ^ b + C c₁ * X ^ a + C σ
    P = (X ^ (d - a) + C c₁) * (X ^ a + C (σ * c₁)) ∧ mahlerMeasure P = 1 := by
  intro P
  have hba : d - a = b := by omega
  have hc1_sq : C c₁ * C c₁ = (1 : Polynomial ℤ) := by rw [← map_mul, hc₁, map_one]
  have hfac : P = (X ^ (d - a) + C c₁) * (X ^ a + C (σ * c₁)) := by
    rw [hba]
    have hadd : X ^ b * (X : Polynomial ℤ) ^ a = X ^ d := by rw [← pow_add]; congr 1; omega
    calc P = X ^ b * X ^ a + C σ * C c₁ * X ^ b + C c₁ * X ^ a + C σ * (C c₁ * C c₁) := by
            simp only [P, map_mul, hadd, hc1_sq, mul_one]
      _ = (X ^ b + C c₁) * (X ^ a + C (σ * c₁)) := by simp only [map_mul]; ring
  refine ⟨hfac, ?_⟩
  rw [hfac, mahlerMeasure_mul]
  have hc₁_ne : c₁ ≠ 0 := by intro h; rw [h] at hc₁; norm_num at hc₁
  have hσ_ne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have h1 : |(c₁ : ℝ)| = 1 := by
    rcases mul_self_eq_one_iff.mp hc₁ with rfl | rfl <;> norm_num
  have hσ1 : |(σ : ℝ)| = 1 := by
    rcases mul_self_eq_one_iff.mp hσ with rfl | rfl <;> norm_num
  have hm1 : mahlerMeasure (X ^ (d - a) + C c₁) = 1 := by
    have hbin := mahlerMeasure_binomial (d := d - a) (by omega) (c₁ := 1) (c₀ := c₁)
      one_ne_zero hc₁_ne
    simpa [h1] using hbin
  have hm2 : mahlerMeasure (X ^ a + C (σ * c₁)) = 1 := by
    have hbin := mahlerMeasure_binomial (d := a) ha (c₁ := 1) (c₀ := σ * c₁)
      one_ne_zero (mul_ne_zero hσ_ne hc₁_ne)
    simpa [h1, hσ1] using hbin
  rw [hm1, hm2, mul_one]

/-- **Theorem 1B (Non-Reciprocal Equal-Inner-Magnitude Quadrinomials):**
When `c₁ ≠ 0` and `¬(a + b = d ∧ σ = η)`, unconditional unit-circle reciprocity excludes
`M(P) = 1` and `SmythHypothesis` yields `θ₀ ≤ M(P)` across all degrees and all equal heights
`|c₁|` (no Kronecker hypothesis needed). -/
theorem quadrinomial_equal_inner_barrier (hS : SmythHypothesis)
    {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₁ σ η : ℤ} (hc₁ : c₁ ≠ 0) (hσ : σ * σ = 1) (hη : η * η = 1)
    (hnot : ¬ (a + b = d ∧ σ = η)) :
    let P : Polynomial ℤ := X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ
    1 < mahlerMeasure P ∧ theta0 ≤ mahlerMeasure P := by
  intro P
  have hσne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have hP0 : P.coeff 0 = σ := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_zero, ite_eq_right (by omega : 0 ≠ d),
      ite_eq_right (by omega : 0 ≠ b), ite_eq_right (by omega : 0 ≠ a), mul_zero, zero_add]
  have hPdeg : P.natDegree = d := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      have hcd : P.coeff d = 1 := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C, ite_true, ite_eq_right (ne_of_gt hbd),
          ite_eq_right (by omega : d ≠ a), ite_eq_right (by omega : d ≠ 0)]
        ring
      rw [hcd]; exact one_ne_zero
  have hPmon : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPdeg]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, ite_true, ite_eq_right (ne_of_gt hbd),
      ite_eq_right (by omega : d ≠ a), ite_eq_right (by omega : d ≠ 0)]
    ring
  have hdiff_ne : C σ * P - recipPoly P ≠ 0 := by
    intro h0
    have heq : C σ * P = recipPoly P := sub_eq_zero.mp h0
    exact hnot ((quadrinomial_diff_eq_zero_iff ha hab hbd hc₁ hσ hη).mp heq)
  have hMgt : 1 < mahlerMeasure P := by
    rcases eq_or_lt_of_le (mahlerMeasure_ge_one hPmon.ne_zero) with h1 | hgt
    · exfalso
      have hrec := recipPoly_eq_constCoeff_mul_of_mahler_eq_one hPmon
        (by rw [hP0]; exact hσne) h1.symm
      rw [hP0] at hrec
      exact hdiff_ne (sub_eq_zero.mpr hrec.symm)
    · exact hgt
  refine ⟨hMgt, ?_⟩
  obtain ⟨R, hRirr, hRP, hR0, hRgt⟩ :=
    exists_irreducible_factor_mahler_gt_one hPmon.ne_zero (by rw [hP0]; exact hσne) hMgt
  have hQroots : ∀ z : ℂ, z ≠ 0 → aeval z (C σ * P - recipPoly P) = 0 → ‖z‖ = 1 := by
    intro z hz hroot
    rw [quadrinomial_diff_factorization ha hab hbd c₁ hσ hη, map_mul, map_mul] at hroot
    have hc₁C : aeval z (C c₁) ≠ 0 := by
      rw [Polynomial.aeval_C, eq_intCast]
      exact Int.cast_ne_zero.mpr hc₁
    rcases mul_eq_zero.mp hroot with h12 | h3
    · have h2 : aeval z (C σ * X ^ a - C η * X ^ (d - b)) = 0 :=
        (mul_eq_zero.mp h12).resolve_left hc₁C
      by_cases habd : a = d - b
      · rw [habd] at h2
        have hση_ne : σ ≠ η := fun h => hnot ⟨by omega, h⟩
        have hfac : ((σ - η : ℤ) : ℂ) * z ^ (d - b) = 0 := by
          have h2' : (σ : ℂ) * z ^ (d - b) - (η : ℂ) * z ^ (d - b) = 0 := by
            simpa [map_sub, map_mul, map_pow, aeval_X, map_intCast] using h2
          push_cast
          linear_combination h2'
        have hneC : ((σ - η : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hση_ne)
        have hpow0 : z ^ (d - b) = 0 := (mul_eq_zero.mp hfac).resolve_left hneC
        exact absurd (pow_eq_zero_iff (by omega : d - b ≠ 0) |>.mp hpow0) hz
      · exact binomial_unit_diff_roots_norm_one habd hσ hη hz h2
    · have h3' : aeval z (C η * X ^ (b - a) - C (-1 : ℤ) * X ^ 0) = 0 := by
        simpa [pow_zero, mul_one, sub_neg_eq_add] using h3
      exact binomial_unit_diff_roots_norm_one (by omega : b - a ≠ 0) hη (by norm_num) hz h3'
  have hnot_rec : ¬ IsSignedSelfRecip R := by
    intro hrec
    have hRrec_dvd : R ∣ recipPoly P := by
      obtain ⟨S, hS'⟩ := hRP
      rw [hS', recipPoly_mul]
      rcases hrec with h1 | h2
      · rw [h1]; exact dvd_mul_right R _
      · rw [h2]; exact ⟨-recipPoly S, by ring⟩
    have hRQ : R ∣ C σ * P - recipPoly P :=
      dvd_sub (dvd_mul_of_dvd_right hRP _) hRrec_dvd
    have hMR1 : mahlerMeasure R = 1 :=
      unit_root_divisor_mahler_eq_one (by rw [hPmon.leadingCoeff]; norm_num)
        hRP hR0 hdiff_ne hRQ hQroots
    linarith
  exact le_trans (hS R hRirr hR0 hnot_rec) (mahlerMeasure_dvd_le hPmon.ne_zero hRP)

/-- **Theorem 1B (Complete All-Degree Height-1 Quadrinomial Barrier):**
For every height-1 quadrinomial `P = X^d + c₂ X^b + c₁ X^a + σ` (`0 < a < b < d`,
`c₂, c₁, σ ∈ {±1}`), given `SmythHypothesis`, either `M(P) = 1` or `θ₀ ≤ M(P)`. -/
theorem quadrinomial_height1_barrier (hS : SmythHypothesis)
    {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₂ c₁ σ : ℤ} (hc₂ : c₂ * c₂ = 1) (hc₁ : c₁ * c₁ = 1) (hσ : σ * σ = 1) :
    let P : Polynomial ℤ := X ^ d + C c₂ * X ^ b + C c₁ * X ^ a + C σ
    mahlerMeasure P = 1 ∨ theta0 ≤ mahlerMeasure P := by
  intro P
  set η : ℤ := c₂ * c₁
  have hη : η * η = 1 := by simp only [η]; nlinarith
  have hc₂_eq : c₂ = η * c₁ := by simp only [η]; nlinarith
  have hc₁_ne : c₁ ≠ 0 := by intro h; rw [h] at hc₁; norm_num at hc₁
  have hPeq : P = X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ := by
    simp only [P, hc₂_eq]
  rw [hPeq]
  by_cases hcase : a + b = d ∧ σ = η
  · left
    rw [← hcase.2]
    exact (quadrinomial_height1_selfRecip_factor ha hab hbd hc₁ hσ hcase.1).2
  · right
    exact (quadrinomial_equal_inner_barrier hS ha hab hbd hc₁_ne hσ hη hcase).2

/-- Height-1 and Newman quadrinomial attainment witnesses for `θ₀`. -/
theorem quadrinomial_theta0_witnesses :
    (X ^ 4 - X ^ 2 - X + (1 : Polynomial ℤ) = cyclotomic 1 ℤ * (X ^ 3 + X ^ 2 - 1) ∧
      mahlerMeasure (X ^ 4 - X ^ 2 - X + 1) = theta0) ∧
    (X ^ 6 + X ^ 5 + X ^ 3 + (1 : Polynomial ℤ) =
        cyclotomic 2 ℤ * cyclotomic 4 ℤ * (X ^ 3 - X + 1) ∧
      mahlerMeasure (X ^ 6 + X ^ 5 + X ^ 3 + 1) = theta0) := by
  constructor
  · have hfac : X ^ 4 - X ^ 2 - X + (1 : Polynomial ℤ) = cyclotomic 1 ℤ * (X ^ 3 + X ^ 2 - 1) := by
      rw [Polynomial.cyclotomic_one]; ring
    refine ⟨hfac, ?_⟩
    rw [hfac, mahlerMeasure_mul, mahlerMeasure_cyclotomic le_rfl, one_mul]
    have hrec : recipPoly plasticPoly = -(X ^ 3 + X ^ 2 - 1) := by
      have htri := recipPoly_trinomial (a := 1) (d := 3) (by norm_num) (by norm_num)
        (a_d := 1) (c := -1) (a_0 := -1) one_ne_zero
      have hpl : plasticPoly = C (1 : ℤ) * X ^ 3 + C (-1 : ℤ) * X ^ 1 + C (-1 : ℤ) := by
        simp [plasticPoly]; ring
      rw [hpl, htri]
      simp only [map_neg, map_one]
      ring
    have hpl0 : plasticPoly.coeff 0 ≠ 0 := by simp [plasticPoly]
    calc mahlerMeasure (X ^ 3 + X ^ 2 - 1)
        = mahlerMeasure (-(X ^ 3 + X ^ 2 - 1)) := (mahlerMeasure_neg _).symm
      _ = mahlerMeasure (recipPoly plasticPoly) := by rw [hrec]
      _ = theta0 := mahlerMeasure_recip hpl0
  · have hfac : X ^ 6 + X ^ 5 + X ^ 3 + (1 : Polynomial ℤ) =
        cyclotomic 2 ℤ * cyclotomic 4 ℤ * (X ^ 3 - X + 1) := by
      rw [Polynomial.cyclotomic_two, cyclotomic_four_int]; ring
    refine ⟨hfac, ?_⟩
    rw [hfac, mahlerMeasure_mul, mahlerMeasure_mul,
      mahlerMeasure_cyclotomic (by norm_num), mahlerMeasure_cyclotomic (by norm_num),
      one_mul, one_mul]
    have hneg : X ^ 3 - X + (1 : Polynomial ℤ) = -(plasticPoly.comp (-X)) := by
      simp [plasticPoly, Polynomial.sub_comp, Polynomial.pow_comp]
      ring
    rw [hneg, mahlerMeasure_neg, mahlerMeasure_comp_neg_X, theta0]

/-! ## Lemma 1.2: Self-Inversiveness Below `θ₀` & `x = 4` GCD Pre-Filter Soundness -/

private lemma irreducible_self_inversive_of_mahler_lt_theta0
    (hS : SmythHypothesis)
    {F : Polynomial ℤ} (hFirr : Irreducible F) (hFmon : F.Monic)
    (hF0 : F.coeff 0 = 1 ∨ F.coeff 0 = -1) (hFlt : mahlerMeasure F < theta0) :
    recipPoly F = C (F.coeff 0) * F := by
  have hF0ne : F.coeff 0 ≠ 0 := by rcases hF0 with h | h <;> rw [h] <;> norm_num
  rcases eq_or_lt_of_le (mahlerMeasure_ge_one hFmon.ne_zero) with h1 | hgt
  · exact recipPoly_eq_constCoeff_mul_of_mahler_eq_one hFmon hF0ne h1.symm
  · have hrec : IsSignedSelfRecip F := by
      by_contra hnot
      have := hS F hFirr hF0ne hnot
      linarith
    rcases hrec with hpos | hneg
    · have hlc := congrArg Polynomial.leadingCoeff hpos
      rw [recipPoly_leadingCoeff hF0ne, hFmon.leadingCoeff] at hlc
      rw [hlc, map_one, one_mul]
      exact hpos
    · have hlc := congrArg Polynomial.leadingCoeff hneg
      rw [recipPoly_leadingCoeff hF0ne, Polynomial.leadingCoeff_neg, hFmon.leadingCoeff] at hlc
      rw [hlc, map_neg, map_one, neg_mul, one_mul]
      exact hneg

private lemma multiset_prod_associated_monic (f : Multiset (Polynomial ℤ))
    (hunit_lc : ∀ F ∈ f, F.leadingCoeff = 1 ∨ F.leadingCoeff = -1) :
    Associated (f.map fun F => C F.leadingCoeff * F).prod f.prod := by
  induction f using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a.leadingCoeff = 1 ∨ a.leadingCoeff = -1 :=
      hunit_lc a (Multiset.mem_cons_self a s)
    have hs := ih (fun F hF => hunit_lc F (Multiset.mem_cons_of_mem hF))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have huA : IsUnit (C a.leadingCoeff : Polynomial ℤ) := by
      rcases ha with h1 | h1
      · rw [h1, map_one]; exact isUnit_one
      · rw [h1, map_neg, map_one]; exact isUnit_one.neg
    exact (associated_unit_mul_left a _ huA).mul_mul hs

private lemma multiset_prod_recipPoly (g : Multiset (Polynomial ℤ))
    (hg_rec : ∀ G ∈ g, recipPoly G = C (G.coeff 0) * G) :
    recipPoly g.prod = C (g.prod.coeff 0) * g.prod := by
  induction g using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.prod_cons, recipPoly_mul, Polynomial.mul_coeff_zero, map_mul]
    rw [hg_rec a (Multiset.mem_cons_self a s), ih fun G hG => hg_rec G (Multiset.mem_cons_of_mem hG)]
    ring

/-- **Lemma 1.2 (Part 1 — Self-Inversiveness Below `θ₀`):**
For every monic `P ∈ ℤ[X]` with `P(0) = σ ∈ {±1}`, given `SmythHypothesis`, if `M(P) < θ₀`,
then `P* = σ P` (no Kronecker hypothesis needed). -/
theorem self_inversive_below_theta0 (hS : SmythHypothesis)
    {P : Polynomial ℤ} (hmon : P.Monic) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hP0 : P.coeff 0 = σ) (hMlt : mahlerMeasure P < theta0) :
    recipPoly P = C σ * P := by
  have hPne : P ≠ 0 := hmon.ne_zero
  obtain ⟨f, hf_prime, u, hu⟩ := UniqueFactorizationMonoid.exists_prime_factors P hPne
  have hunit_lc : ∀ F ∈ f, F.leadingCoeff = 1 ∨ F.leadingCoeff = -1 := by
    intro F hF
    have hFP : F ∣ P := by rw [← hu]; exact dvd_mul_of_dvd_left (Multiset.dvd_prod hF) _
    obtain ⟨S, hS'⟩ := hFP
    have hlc := congrArg Polynomial.leadingCoeff hS'
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
    have h1 : |F.leadingCoeff| * |S.leadingCoeff| = 1 := by
      rw [← abs_mul, ← hlc]; norm_num
    have hF1 : 1 ≤ |F.leadingCoeff| :=
      Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr (hf_prime F hF).ne_zero)
    have hS1 : 1 ≤ |S.leadingCoeff| := by
      have hSne : S ≠ 0 := fun h => by rw [h, mul_zero] at hS'; exact hPne hS'
      exact Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hSne)
    have hFabs : |F.leadingCoeff| = 1 := by nlinarith
    exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hFabs
  let g : Multiset (Polynomial ℤ) := f.map fun F => C F.leadingCoeff * F
  have hg_mon : ∀ G ∈ g, G.Monic := by
    intro G hG
    rcases Multiset.mem_map.mp hG with ⟨F, hF, rfl⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    rcases hunit_lc F hF with h1 | h1 <;> rw [h1] <;> norm_num
  have hg_irr : ∀ G ∈ g, Irreducible G := by
    intro G hG
    rcases Multiset.mem_map.mp hG with ⟨F, hF, rfl⟩
    have huF : IsUnit (C F.leadingCoeff : Polynomial ℤ) := by
      rcases hunit_lc F hF with h1 | h1
      · rw [h1, map_one]; exact isUnit_one
      · rw [h1, map_neg, map_one]; exact isUnit_one.neg
    exact (associated_unit_mul_left F _ huF).symm.irreducible (hf_prime F hF).irreducible
  have hg_prod : g.prod = P := by
    have hassoc : Associated g.prod P :=
      (multiset_prod_associated_monic f hunit_lc).trans ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hassoc
    have hg_pmon : g.prod.Monic := by
      have hpm : ∀ s : Multiset (Polynomial ℤ), (∀ G ∈ s, G.Monic) → s.prod.Monic := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          rw [Multiset.prod_cons]
          exact (hs a (Multiset.mem_cons_self a t)).mul
            (ih fun G hG => hs G (Multiset.mem_cons_of_mem hG))
      exact hpm g hg_mon
    have hv_unit : (v : Polynomial ℤ) = 1 ∨ (v : Polynomial ℤ) = -1 := by
      obtain ⟨r, hr, hrv⟩ := Polynomial.isUnit_iff.mp v.isUnit
      rcases Int.isUnit_iff.mp hr with rfl | rfl
      · left; rw [← hrv, map_one]
      · right; rw [← hrv, map_neg, map_one]
    rcases hv_unit with h1 | hneg
    · rw [← hv, h1, mul_one]
    · exfalso
      have hlc := congrArg Polynomial.leadingCoeff hv
      rw [hneg, mul_neg, mul_one, Polynomial.leadingCoeff_neg, hg_pmon.leadingCoeff,
        hmon.leadingCoeff] at hlc
      norm_num at hlc
  have hg_rec : ∀ G ∈ g, recipPoly G = C (G.coeff 0) * G := by
    intro G hG
    have hGP : G ∣ P := by rw [← hg_prod]; exact Multiset.dvd_prod hG
    have hG0 : G.coeff 0 = 1 ∨ G.coeff 0 = -1 := by
      obtain ⟨S, hS'⟩ := hGP
      have h0 := congrArg (fun p : Polynomial ℤ => p.coeff 0) hS'
      rw [Polynomial.mul_coeff_zero, hP0] at h0
      have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have h1 : |G.coeff 0| * |S.coeff 0| = 1 := by rw [← abs_mul, ← h0, hσ1]
      have hG0ne : G.coeff 0 ≠ 0 := fun hz => by rw [hz, abs_zero, zero_mul] at h1; norm_num at h1
      have hS0ne : S.coeff 0 ≠ 0 := fun hz => by rw [hz, abs_zero, mul_zero] at h1; norm_num at h1
      have hG1 : 1 ≤ |G.coeff 0| := Int.one_le_abs hG0ne
      have hS1 : 1 ≤ |S.coeff 0| := Int.one_le_abs hS0ne
      exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (by nlinarith)
    have hGlt : mahlerMeasure G < theta0 := lt_of_le_of_lt (mahlerMeasure_dvd_le hPne hGP) hMlt
    exact irreducible_self_inversive_of_mahler_lt_theta0 hS (hg_irr G hG) (hg_mon G hG) hG0 hGlt
  rw [← hP0, ← hg_prod]
  exact multiset_prod_recipPoly g hg_rec

/-- **Lemma 1.2 (Part 1 — Canonical Reciprocal Height-1 Pentanomial Form):**
Every self-inversive height-1 pentanomial `X^d + c₃ X^c + c₂ X^b + c₁ X^a + σ`
(`0 < a < b < c < d`, `c_i, σ ∈ {±1}`) has `d = 2b`, `σ = 1`, `c = 2b - a`, `c₃ = c₁`,
and equals `(X^(2b - a) + c₁)(X^a + c₁) + c₂ X^b`. -/
theorem height1_pentanomial_selfRecip_canonical {a b c d : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    {c₁ c₂ c₃ σ : ℤ} (hc₁ : c₁ * c₁ = 1) (hc₂ : c₂ * c₂ = 1) (hc₃ : c₃ * c₃ = 1)
    (hσ : σ * σ = 1)
    (hrec : recipPoly (X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ) =
      C σ * (X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ)) :
    d = 2 * b ∧ σ = 1 ∧ c = 2 * b - a ∧ c₃ = c₁ ∧
      X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ =
        (X ^ (2 * b - a) + C c₁) * (X ^ a + C c₁) + C c₂ * X ^ b := by
  set P : Polynomial ℤ := X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ
  have hc₁ne : c₁ ≠ 0 := by intro h; rw [h] at hc₁; norm_num at hc₁
  have hc₂ne : c₂ ≠ 0 := by intro h; rw [h] at hc₂; norm_num at hc₂
  have hc₃ne : c₃ ≠ 0 := by intro h; rw [h] at hc₃; norm_num at hc₃
  have hPdeg : P.natDegree = d := by
    apply le_antisymm
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      have hcoeff : P.coeff d = 1 := by
        simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_C, ite_true, ite_eq_right (by omega : d ≠ c),
          ite_eq_right (by omega : d ≠ b), ite_eq_right (by omega : d ≠ a),
          ite_eq_right (by omega : d ≠ 0)]
        ring
      rw [hcoeff]; exact one_ne_zero
  have hcoeff_P : ∀ k : ℕ, P.coeff k =
      (if k = d then 1 else 0) + (if k = c then c₃ else 0) + (if k = b then c₂ else 0) +
      (if k = a then c₁ else 0) + (if k = 0 then σ else 0) := by
    intro k
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    split_ifs <;> ring
  have hsym : ∀ k : ℕ, k ≤ d → P.coeff (d - k) = σ * P.coeff k := by
    intro k hk
    have h := congrArg (fun p : Polynomial ℤ => p.coeff k) hrec
    rw [recipPoly, Polynomial.coeff_reverse, hPdeg, Polynomial.revAt_le hk,
      Polynomial.coeff_C_mul] at h
    exact h
  have hmem_inner : ∀ k : ℕ, 0 < k → k < d → P.coeff k ≠ 0 → k = a ∨ k = b ∨ k = c := by
    intro k hk0 hkd hne
    rw [hcoeff_P k, ite_eq_right (ne_of_lt hkd), ite_eq_right (ne_of_gt hk0)] at hne
    by_contra hall
    push Not at hall
    rw [ite_eq_right hall.2.2, ite_eq_right hall.2.1, ite_eq_right hall.1] at hne
    norm_num at hne
  have hPa_val : P.coeff a = c₁ := by
    rw [hcoeff_P a]
    simp [Nat.ne_of_lt (by omega : a < d), Nat.ne_of_lt (by omega : a < c),
      Nat.ne_of_lt hab, Nat.ne_of_gt ha]
  have hPb_val : P.coeff b = c₂ := by
    rw [hcoeff_P b]
    simp [Nat.ne_of_lt (by omega : b < d), Nat.ne_of_lt hbc,
      Nat.ne_of_gt hab, Nat.ne_of_gt (by omega : 0 < b)]
  have hPc_val : P.coeff c = c₃ := by
    rw [hcoeff_P c]
    simp [Nat.ne_of_lt hcd, Nat.ne_of_gt hbc,
      Nat.ne_of_gt (by omega : a < c), Nat.ne_of_gt (by omega : 0 < c)]
  have hσne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have hda : d - a = a ∨ d - a = b ∨ d - a = c :=
    hmem_inner (d - a) (by omega) (by omega)
      (by rw [hsym a (by omega), hPa_val]; exact mul_ne_zero hσne hc₁ne)
  have hdb : d - b = a ∨ d - b = b ∨ d - b = c :=
    hmem_inner (d - b) (by omega) (by omega)
      (by rw [hsym b (by omega), hPb_val]; exact mul_ne_zero hσne hc₂ne)
  have hdc : d - c = a ∨ d - c = b ∨ d - c = c :=
    hmem_inner (d - c) (by omega) (by omega)
      (by rw [hsym c (by omega), hPc_val]; exact mul_ne_zero hσne hc₃ne)
  have hd_eq : d = 2 * b := by omega
  have hc_eq : c = 2 * b - a := by omega
  have hσ1 : σ = 1 := by
    have h := hsym b (by omega)
    have hdb' : d - b = b := by omega
    rw [hdb', hPb_val] at h
    nlinarith
  have hc₃_eq : c₃ = c₁ := by
    have h := hsym a (by omega)
    have hda' : d - a = c := by omega
    rw [hda', hσ1, one_mul, hPc_val, hPa_val] at h
    exact h
  refine ⟨hd_eq, hσ1, hc_eq, hc₃_eq, ?_⟩
  change X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ = _
  rw [hd_eq, hc_eq, hσ1, hc₃_eq]
  have hmulX : X ^ (2 * b - a) * (X : Polynomial ℤ) ^ a = X ^ (2 * b) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hc1_sq : C c₁ * C c₁ = (1 : Polynomial ℤ) := by rw [← map_mul, hc₁, map_one]
  calc X ^ (2 * b) + C c₁ * X ^ (2 * b - a) + C c₂ * X ^ b + C c₁ * X ^ a + C 1
      = X ^ (2 * b - a) * X ^ a + C c₁ * X ^ (2 * b - a) + C c₁ * X ^ a +
          C c₁ * C c₁ + C c₂ * X ^ b := by
        rw [hmulX, hc1_sq, map_one]; ring
    _ = (X ^ (2 * b - a) + C c₁) * (X ^ a + C c₁) + C c₂ * X ^ b := by ring

/-- **Lemma 1.2 (Part 2a — Trace-Root Bound Below Plastic):**
For any monic self-reciprocal `R ∈ ℤ[X]` of even degree `2r` (`r ≥ 1`) with
`M(R) < 1324718 / 1000000`, every complex root `γ` of `tracePoly R` satisfies `‖γ‖ < 52 / 25`. -/
theorem trace_root_bound_of_mahler_lt_plastic {R : Polynomial ℤ} {r : ℕ}
    (hrec : IsSelfRecip R) (hmon : R.Monic) (hdeg : R.natDegree = 2 * r)
    (hMlt : mahlerMeasure R < (1324718 : ℝ) / 1000000)
    {γ : ℂ} (hγ : aeval γ (tracePoly R) = 0) :
    ‖γ‖ < (52 : ℝ) / 25 := by
  have hquad_deg : (X ^ 2 - C γ * X + 1 : Polynomial ℂ).degree ≠ 0 := by
    have h2 : (X ^ 2 - C γ * X + 1 : Polynomial ℂ).natDegree = 2 := by compute_degree!
    rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at h2), h2]
    norm_num
  obtain ⟨β, hβroot⟩ := IsAlgClosed.exists_root (X ^ 2 - C γ * X + 1 : Polynomial ℂ) hquad_deg
  have hβeq : β ^ 2 - γ * β + 1 = 0 := by
    simpa [Polynomial.IsRoot.def] using hβroot
  have hβ0 : β ≠ 0 := by
    intro h0; rw [h0] at hβeq; norm_num at hβeq
  have hγ_eq : β + β⁻¹ = γ := by
    field_simp [hβ0]
    linear_combination hβeq
  have hRβ : aeval β R = 0 := by
    rw [tracePoly_spec hrec hdeg hβ0, hγ_eq, hγ, mul_zero]
  have hRβinv : aeval β⁻¹ R = 0 := by
    have hspec := recipPoly_aeval_inv (K := ℂ) R hβ0
    rw [hrec, hRβ] at hspec
    have hpow0 : β ^ R.natDegree ≠ 0 := pow_ne_zero _ hβ0
    exact (mul_eq_zero.mp hspec.symm).resolve_left hpow0
  have hβ_le : ‖β‖ < (1324718 : ℝ) / 1000000 :=
    lt_of_le_of_lt (le_trans (le_max_right 1 ‖β‖) (mahlerMeasure_root_le hmon.ne_zero hRβ)) hMlt
  have hβinv_le : ‖β⁻¹‖ < (1324718 : ℝ) / 1000000 :=
    lt_of_le_of_lt (le_trans (le_max_right 1 ‖β⁻¹‖) (mahlerMeasure_root_le hmon.ne_zero hRβinv)) hMlt
  set ρ : ℝ := max ‖β‖ ‖β‖⁻¹
  have hβpos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
  have hρ_ge1 : 1 ≤ ρ := by
    by_cases h1 : 1 ≤ ‖β‖
    · exact le_trans h1 (le_max_left _ _)
    · push Not at h1
      exact le_trans ((one_le_inv₀ hβpos).mpr (le_of_lt h1)) (le_max_right _ _)
  have hρ_lt : ρ < (1324718 : ℝ) / 1000000 := by
    rw [norm_inv] at hβinv_le
    exact max_lt hβ_le hβinv_le
  have hsum_eq : ‖β‖ + ‖β‖⁻¹ = ρ + ρ⁻¹ := by
    by_cases h1 : 1 ≤ ‖β‖
    · have : ρ = ‖β‖ := max_eq_left (le_trans (inv_le_one_of_one_le₀ h1) h1)
      rw [this]
    · push Not at h1
      have hinv : 1 ≤ ‖β‖⁻¹ := (one_le_inv₀ hβpos).mpr (le_of_lt h1)
      have : ρ = ‖β‖⁻¹ := max_eq_right (le_trans (le_of_lt h1) hinv)
      rw [this, inv_inv, add_comm]
  have hρ_pos : 0 < ρ := by linarith
  have hinc : ρ + ρ⁻¹ < (1324718 : ℝ) / 1000000 + 1000000 / 1324718 := by
    set B : ℝ := (1324718 : ℝ) / 1000000
    have hBpos : 0 < B := by norm_num [B]
    have hdiff : (B + B⁻¹) - (ρ + ρ⁻¹) = (B - ρ) * (1 - (B * ρ)⁻¹) := by
      field_simp [ne_of_gt hBpos, ne_of_gt hρ_pos]
      ring
    have h1 : 0 < B - ρ := sub_pos.mpr hρ_lt
    have h2 : 0 < 1 - (B * ρ)⁻¹ := by
      have hBρ : 1 < B * ρ := by
        have hB1 : 1 < B := by norm_num [B]
        nlinarith
      have : (B * ρ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hBρ
      linarith
    have hpos_diff : 0 < (B + B⁻¹) - (ρ + ρ⁻¹) := by rw [hdiff]; exact mul_pos h1 h2
    have hBinv : B⁻¹ = (1000000 : ℝ) / 1324718 := by norm_num [B]
    linarith
  have h52 : (1324718 : ℝ) / 1000000 + 1000000 / 1324718 < (52 : ℝ) / 25 := by norm_num
  calc ‖γ‖ = ‖β + β⁻¹‖ := by rw [hγ_eq]
    _ ≤ ‖β‖ + ‖β⁻¹‖ := norm_add_le _ _
    _ = ‖β‖ + ‖β‖⁻¹ := by rw [norm_inv]
    _ = ρ + ρ⁻¹ := hsum_eq
    _ < (52 : ℝ) / 25 := lt_trans hinc h52

/-- **Lemma 1.2 (Part 2b — Unconditional `|R(4)| > 47089 / 625 > 75 > 7` Bound):**
For any monic self-reciprocal `R ∈ ℤ[X]` of even degree `2r` (`r ≥ 2`) with
`M(R) < 1324718 / 1000000`, `(47089 : ℝ) / 625 < |(R.eval 4 : ℝ)|` and `75 < (R.eval 4).natAbs`. -/
theorem prefilter_eval_four_lower_bound {R : Polynomial ℤ} {r : ℕ}
    (hrec : IsSelfRecip R) (hmon : R.Monic) (hdeg : R.natDegree = 2 * r) (hr : 2 ≤ r)
    (hMlt : mahlerMeasure R < (1324718 : ℝ) / 1000000) :
    (47089 : ℝ) / 625 < |((R.eval 4 : ℤ) : ℝ)| ∧ 75 < (R.eval 4).natAbs := by
  set Q : Polynomial ℤ := tracePoly R
  have hQmon : Q.Monic := tracePoly_monic hrec hmon hdeg
  have hQdeg : Q.natDegree = r := tracePoly_natDegree hrec hmon.ne_zero hdeg
  set QC : Polynomial ℂ := Q.map (Int.castRingHom ℂ)
  have hQCmon : QC.Monic := hQmon.map (Int.castRingHom ℂ)
  have hQCdeg : QC.natDegree = r := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hQdeg]
  have hcard : QC.roots.card = r := by
    rw [← (IsAlgClosed.splits QC).natDegree_eq_card_roots, hQCdeg]
  have hQfac : QC = (QC.roots.map fun γ : ℂ => X - C γ).prod := by
    simpa [hQCmon.leadingCoeff] using mahlerMeasureC_prod_linear QC
  have hR4 : ((R.eval 4 : ℤ) : ℂ) = (4 : ℂ) ^ r * QC.eval ((17 : ℂ) / 4) := by
    have hsp := tracePoly_spec (K := ℂ) hrec hdeg (x := (4 : ℂ)) (by norm_num)
    have h4 : (4 : ℂ) + (4 : ℂ)⁻¹ = (17 : ℂ) / 4 := by norm_num
    rw [h4] at hsp
    have hL : aeval (4 : ℂ) R = ((R.eval 4 : ℤ) : ℂ) := by
      have hhom := Polynomial.hom_eval₂ R (RingHom.id ℤ) (Int.castRingHom ℂ) (4 : ℤ)
      change (Int.castRingHom ℂ) (R.eval 4) = eval₂ (Int.castRingHom ℂ) (4 : ℂ) R at hhom
      exact hhom.symm
    have hR' : aeval ((17 : ℂ) / 4) Q = QC.eval ((17 : ℂ) / 4) := by
      simp [QC, Polynomial.aeval_def, Polynomial.eval_map]
    rw [← hL, hsp, hR']
  have hnorm_R4 : |((R.eval 4 : ℤ) : ℝ)| = (4 : ℝ) ^ r * ‖QC.eval ((17 : ℂ) / 4)‖ := by
    have h := congrArg norm hR4
    simp only [Complex.norm_intCast, norm_mul, norm_pow] at h
    have h4n : ‖(4 : ℂ)‖ = 4 := by norm_num
    rwa [h4n] at h
  have hnorm_prod : ‖QC.eval ((17 : ℂ) / 4)‖ =
      (QC.roots.map fun γ : ℂ => ‖((17 : ℂ) / 4) - γ‖).prod := by
    conv_lhs => rw [hQfac]
    clear hQfac hR4 hnorm_R4 hcard
    induction QC.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul, ih]
  have hfactor_gt : ∀ γ ∈ QC.roots, (17 : ℝ) / 4 - 52 / 25 < ‖((17 : ℂ) / 4) - γ‖ := by
    intro γ hγ
    have hQγ : aeval γ Q = 0 := by
      have hroot := (Polynomial.mem_roots hQCmon.ne_zero).mp hγ
      simpa [QC, Polynomial.IsRoot.def, Polynomial.aeval_def, Polynomial.eval_map] using hroot
    have hbd := trace_root_bound_of_mahler_lt_plastic hrec hmon hdeg hMlt hQγ
    have htri := norm_sub_norm_le ((17 : ℂ) / 4) γ
    have h17 : ‖((17 : ℂ) / 4)‖ = (17 : ℝ) / 4 := by
      rw [show ((17 : ℂ) / 4) = (((17 : ℝ) / 4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [h17] at htri
    linarith
  have hprod_gt : ∀ s : Multiset ℂ, (∀ γ ∈ s, (17 : ℝ) / 4 - 52 / 25 < ‖((17 : ℂ) / 4) - γ‖) →
      s ≠ 0 → ((17 : ℝ) / 4 - 52 / 25) ^ s.card < (s.map fun γ : ℂ => ‖((17 : ℂ) / 4) - γ‖).prod := by
    intro s hs hne
    induction s using Multiset.induction_on with
    | empty => exact absurd rfl hne
    | cons a t ih =>
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
      have ha := hs a (Multiset.mem_cons_self a t)
      have hcpos : (0 : ℝ) < (17 : ℝ) / 4 - 52 / 25 := by norm_num
      by_cases ht : t = 0
      · subst ht; simpa using ha
      · have iht := ih (fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)) ht
        have hpow_pos : 0 < ((17 : ℝ) / 4 - 52 / 25) ^ t.card := pow_pos hcpos _
        exact mul_lt_mul'' ha iht (le_of_lt hcpos) (le_of_lt hpow_pos)
  have hroots_ne : QC.roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  have hQgt : ((17 : ℝ) / 4 - 52 / 25) ^ r < ‖QC.eval ((17 : ℂ) / 4)‖ := by
    rw [hnorm_prod, ← hcard]
    exact hprod_gt QC.roots hfactor_gt hroots_ne
  have hRgt_r : (4 * ((17 : ℝ) / 4 - 52 / 25)) ^ r < |((R.eval 4 : ℤ) : ℝ)| := by
    rw [hnorm_R4, mul_pow]
    exact mul_lt_mul_of_pos_left hQgt (pow_pos (by norm_num) r)
  have hpow_ge : (4 * ((17 : ℝ) / 4 - 52 / 25)) ^ 2 ≤ (4 * ((17 : ℝ) / 4 - 52 / 25)) ^ r :=
    pow_le_pow_right₀ (by norm_num) hr
  have hval : (4 * ((17 : ℝ) / 4 - 52 / 25)) ^ 2 = (47089 : ℝ) / 625 := by norm_num
  have hreal_gt : (47089 : ℝ) / 625 < |((R.eval 4 : ℤ) : ℝ)| := by linarith
  refine ⟨hreal_gt, ?_⟩
  have h75 : (75 : ℝ) < |((R.eval 4 : ℤ) : ℝ)| := by linarith
  have hnat : ((R.eval 4).natAbs : ℝ) = |((R.eval 4 : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← hnat] at h75
  exact_mod_cast h75

/-- **Lemma 1.2 (Part 2c — Full `x = 4` GCD Pre-Filter Soundness):**
Under `SmythHypothesis`, for every monic `P ∈ ℤ[X]` with `P(0) = σ ∈ {±1}` and `M(P) < θ₀`,
setting `Q := σ P - P*`, either `Q(4) = 0` or
`75 < Nat.gcd (P.eval 4).natAbs (Q.eval 4).natAbs` (hence `> 7`). -/
theorem prefilter_gcd_sound (hS : SmythHypothesis)
    {P : Polynomial ℤ} (hmon : P.Monic) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hP0 : P.coeff 0 = σ) (hMlt : mahlerMeasure P < theta0) :
    let Q : Polynomial ℤ := C σ * P - recipPoly P
    Q.eval 4 = 0 ∨ 75 < Nat.gcd (P.eval 4).natAbs (Q.eval 4).natAbs := by
  intro Q
  have hrec := self_inversive_below_theta0 hS hmon hσ hP0 hMlt
  left
  have hQ0 : Q = 0 := sub_eq_zero.mpr hrec.symm
  simp [hQ0]

/-- **Independent `x = 4` GCD Pre-Filter Soundness (`1 < M(P) < θ₀` via Smyth alone):**
Even without invoking self-inversiveness of all cyclotomic factors of `P`, any monic `P`
with `P(0) = σ ∈ {±1}` and `1 < M(P) < θ₀` has an irreducible monic self-reciprocal factor
`R ∣ P` of even degree `2r ≥ 4`, forcing `R(4) ∣ gcd(|P(4)|, |Q(4)|)` and `75 < gcd`
whenever `Q(4) ≠ 0`. -/
theorem prefilter_gcd_sound_independent (hS : SmythHypothesis)
    {P : Polynomial ℤ} (hmon : P.Monic) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hP0 : P.coeff 0 = σ) (hMgt : 1 < mahlerMeasure P) (hMlt : mahlerMeasure P < theta0) :
    let Q : Polynomial ℤ := C σ * P - recipPoly P
    Q.eval 4 = 0 ∨ 75 < Nat.gcd (P.eval 4).natAbs (Q.eval 4).natAbs := by
  intro Q
  by_cases hQ4 : Q.eval 4 = 0
  · exact Or.inl hQ4
  · right
    have hσne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨R₀, hR₀irr, hR₀P, hR₀0, hR₀gt⟩ :=
      exists_irreducible_factor_mahler_gt_one hmon.ne_zero (by rw [hP0]; exact hσne) hMgt
    have hR₀lc : R₀.leadingCoeff = 1 ∨ R₀.leadingCoeff = -1 := by
      obtain ⟨S, hS'⟩ := hR₀P
      have hlc := congrArg Polynomial.leadingCoeff hS'
      rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul] at hlc
      have h1 : |R₀.leadingCoeff| * |S.leadingCoeff| = 1 := by rw [← abs_mul, ← hlc]; norm_num
      have hR1 : 1 ≤ |R₀.leadingCoeff| :=
        Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hR₀irr.ne_zero)
      have hS1 : 1 ≤ |S.leadingCoeff| := by
        have hSne : S ≠ 0 := fun h => by rw [h, mul_zero] at hS'; exact hmon.ne_zero hS'
        exact Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hSne)
      exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (by nlinarith)
    set R : Polynomial ℤ := C R₀.leadingCoeff * R₀
    have huR : IsUnit (C R₀.leadingCoeff : Polynomial ℤ) := by
      rcases hR₀lc with h | h
      · rw [h, map_one]; exact isUnit_one
      · rw [h, map_neg, map_one]; exact isUnit_one.neg
    have hRmon : R.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      rcases hR₀lc with h | h <;> rw [h] <;> norm_num
    have hRirr : Irreducible R := (associated_unit_mul_left R₀ _ huR).symm.irreducible hR₀irr
    have hRP : R ∣ P := by
      obtain ⟨S, hS'⟩ := hR₀P
      refine ⟨C R₀.leadingCoeff * S, ?_⟩
      have hsq : C R₀.leadingCoeff * C R₀.leadingCoeff = (1 : Polynomial ℤ) := by
        rw [← map_mul]; rcases hR₀lc with h | h <;> rw [h] <;> norm_num
      calc P = R₀ * S := hS'
        _ = (C R₀.leadingCoeff * C R₀.leadingCoeff) * (R₀ * S) := by rw [hsq, one_mul]
        _ = R * (C R₀.leadingCoeff * S) := by ring
    have hRgt : 1 < mahlerMeasure R := by
      rw [mahlerMeasure_mul, mahlerMeasure_C]
      have h1 : |(R₀.leadingCoeff : ℝ)| = 1 := by rcases hR₀lc with h | h <;> rw [h] <;> norm_num
      rwa [h1, one_mul]
    have hRlt : mahlerMeasure R < theta0 :=
      lt_of_le_of_lt (mahlerMeasure_dvd_le hmon.ne_zero hRP) hMlt
    have hR0 : R.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_C_mul]
      rcases hR₀lc with h | h <;> rw [h] <;> simpa using hR₀0
    have hRsigned : IsSignedSelfRecip R := by
      by_contra hnot
      have := hS R hRirr hR0 hnot
      linarith
    have hRrec : IsSelfRecip R := by
      rcases hRsigned with hpos | hneg
      · exact hpos
      · exfalso
        have hev := congrArg (Polynomial.eval 1) hneg
        rw [recipPoly_eval_one, Polynomial.eval_neg] at hev
        have hR1 : R.eval 1 = 0 := by linarith
        have hdvd1 : X - (1 : Polynomial ℤ) ∣ R := Polynomial.dvd_iff_isRoot.mpr hR1
        obtain ⟨T, hT⟩ := hdvd1
        have hX1_not_unit : ¬ IsUnit (X - (1 : Polynomial ℤ)) := by
          intro hu
          have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          have hdeg1 : (X - (1 : Polynomial ℤ)).natDegree = 1 := by compute_degree!
          omega
        rcases hRirr.isUnit_or_isUnit hT with h1 | h2
        · exact hX1_not_unit h1
        · obtain ⟨u, hu, hTu⟩ := Polynomial.isUnit_iff.mp h2
          have hMT : mahlerMeasure T = 1 := by
            rw [← hTu, mahlerMeasure_C]
            rcases Int.isUnit_iff.mp hu with rfl | rfl <;> norm_num
          have hMR1 : mahlerMeasure R = 1 := by
            rw [hT, mahlerMeasure_mul, hMT, mul_one,
              show X - (1 : Polynomial ℤ) = cyclotomic 1 ℤ from (Polynomial.cyclotomic_one ℤ).symm,
              mahlerMeasure_cyclotomic le_rfl]
          linarith
    have heven : Even R.natDegree := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have hev := congrArg (Polynomial.eval (-1)) hRrec
      rw [recipPoly_eval_neg_one, Odd.neg_one_pow hodd] at hev
      have hRm1 : R.eval (-1) = 0 := by linarith
      have hdvd2 : X + (1 : Polynomial ℤ) ∣ R := by
        have : X - C (-1 : ℤ) ∣ R := Polynomial.dvd_iff_isRoot.mpr hRm1
        simpa [sub_neg_eq_add] using this
      obtain ⟨T, hT⟩ := hdvd2
      have hX2_not_unit : ¬ IsUnit (X + (1 : Polynomial ℤ)) := by
        intro hu
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hdeg1 : (X + (1 : Polynomial ℤ)).natDegree = 1 := by compute_degree!
        omega
      rcases hRirr.isUnit_or_isUnit hT with h1 | h2
      · exact hX2_not_unit h1
      · obtain ⟨u, hu, hTu⟩ := Polynomial.isUnit_iff.mp h2
        have hMT : mahlerMeasure T = 1 := by
          rw [← hTu, mahlerMeasure_C]
          rcases Int.isUnit_iff.mp hu with rfl | rfl <;> norm_num
        have hMR1 : mahlerMeasure R = 1 := by
          rw [hT, mahlerMeasure_mul, hMT, mul_one,
            show X + (1 : Polynomial ℤ) = cyclotomic 2 ℤ from (Polynomial.cyclotomic_two ℤ).symm,
            mahlerMeasure_cyclotomic (by norm_num)]
        linarith
    obtain ⟨r, hr_eq⟩ := heven
    have hdeg : R.natDegree = 2 * r := by omega
    have hr2 : 2 ≤ r := by
      by_contra hlt2
      have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with rfl | rfl
      · have hR1 : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hRmon (by omega)
        rw [hR1, mahlerMeasure_one] at hRgt; linarith
      · have hR2 : R = X ^ 2 + C (R.coeff 1) * X + 1 := by
          have hR0_eq : R.coeff 0 = 1 := by
            have := congrArg Polynomial.leadingCoeff hRrec
            rw [recipPoly_leadingCoeff hR0, hRmon.leadingCoeff] at this
            exact this
          ext i
          rcases i with _ | _ | _ | i
          · simp [hR0_eq]
          · simp [Polynomial.coeff_one]
          · have hlc2 : R.coeff 2 = 1 := by
              have := hRmon.leadingCoeff; rw [Polynomial.leadingCoeff, hdeg] at this; exact this
            rw [hlc2, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
            simp
          · have h0i : R.coeff (i + 3) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [h0i, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
            simp
        rw [hR2] at hRgt hRlt
        by_cases hcle : |R.coeff 1| ≤ 2
        · have := (mahlerMeasure_unit_quad_pos (R.coeff 1)).1 hcle; linarith
        · have := ((mahlerMeasure_unit_quad_pos (R.coeff 1)).2 (by omega)).2.2; linarith
    have hR4_gt : 75 < (R.eval 4).natAbs :=
      (prefilter_eval_four_lower_bound hRrec hRmon hdeg hr2 (lt_trans hRlt theta0_lt_hi)).2
    have hRQ : R ∣ Q := by
      have hRrec_dvd : R ∣ recipPoly P := by
        obtain ⟨S, hS'⟩ := hRP
        rw [hS', recipPoly_mul, hRrec]
        exact dvd_mul_right R _
      exact dvd_sub (dvd_mul_of_dvd_right hRP _) hRrec_dvd
    have hdvd_P4 : (R.eval 4).natAbs ∣ (P.eval 4).natAbs := by
      obtain ⟨S, hS'⟩ := hRP
      have hev : P.eval 4 = R.eval 4 * S.eval 4 := by rw [hS', Polynomial.eval_mul]
      rw [hev, Int.natAbs_mul]
      exact dvd_mul_right _ _
    have hdvd_Q4 : (R.eval 4).natAbs ∣ (Q.eval 4).natAbs := by
      obtain ⟨S, hS'⟩ := hRQ
      have hev : Q.eval 4 = R.eval 4 * S.eval 4 := by rw [hS', Polynomial.eval_mul]
      rw [hev, Int.natAbs_mul]
      exact dvd_mul_right _ _
    have hdvd_gcd : (R.eval 4).natAbs ∣ Nat.gcd (P.eval 4).natAbs (Q.eval 4).natAbs :=
      Nat.dvd_gcd hdvd_P4 hdvd_Q4
    have hgcd_pos : 0 < Nat.gcd (P.eval 4).natAbs (Q.eval 4).natAbs :=
      Nat.pos_of_ne_zero fun h0 => hQ4 (Int.natAbs_eq_zero.mp ((Nat.gcd_eq_zero_iff.mp h0).2))
    exact lt_of_lt_of_le hR4_gt (Nat.le_of_dvd hgcd_pos hdvd_gcd)

/-! ## Proposition 1C: Explicit `Ω₀` Height-1 & Newman Pentanomial Witnesses -/

theorem cyclotomic_five_int :
    cyclotomic 5 ℤ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := Polynomial.cyclotomic_prime ℤ 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  rw [h]
  ring

theorem cyclotomic_ten_int :
    cyclotomic 10 ℤ = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  have hprod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (n := 10) (by norm_num) ℤ
  have hdiv : Nat.divisors 10 = {1, 2, 5, 10} := by decide
  rw [hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton] at hprod
  rw [Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, cyclotomic_five_int] at hprod
  have hfac : (X - 1) * ((X + 1) * ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1) *
      (X ^ 4 - X ^ 3 + X ^ 2 - X + 1))) = (X ^ 10 - 1 : Polynomial ℤ) := by ring
  have hne : (X - 1) * ((X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) ≠ (0 : Polynomial ℤ) := by
    intro h0
    have := congrArg (Polynomial.eval 2) h0
    norm_num at this
  apply mul_left_cancel₀ hne
  calc (X - 1) * ((X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) * cyclotomic 10 ℤ
      = (X - 1) * ((X + 1) * ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * cyclotomic 10 ℤ)) := by ring
    _ = X ^ 10 - 1 := hprod
    _ = (X - 1) * ((X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) *
          (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) := by rw [← hfac]; ring

theorem pentaDeg12A_eq :
    pentaDeg12A = cyclotomic 6 ℤ * lehmerPoly := by
  rw [Polynomial.cyclotomic_six]
  unfold pentaDeg12A lehmerPoly
  ring

theorem pentaDeg12B_eq :
    pentaDeg12B = cyclotomic 3 ℤ * lehmerPoly.comp (-X) := by
  rw [Polynomial.cyclotomic_three]
  unfold pentaDeg12B lehmerPoly
  simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.one_comp]
  ring

theorem pentaDeg14Neg_eq :
    pentaDeg14Neg = cyclotomic 10 ℤ * lehmerPoly := by
  rw [cyclotomic_ten_int]
  unfold pentaDeg14Neg lehmerPoly
  ring

theorem pentaNewmanDeg14_eq :
    pentaNewmanDeg14 = cyclotomic 5 ℤ * lehmerPoly.comp (-X) := by
  rw [cyclotomic_five_int]
  unfold pentaNewmanDeg14 lehmerPoly
  simp only [Polynomial.add_comp, Polynomial.sub_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.one_comp]
  ring

theorem pentaDeg12A_mahlerMeasure : mahlerMeasure pentaDeg12A = omega0 := by
  rw [pentaDeg12A_eq, mahlerMeasure_mul, mahlerMeasure_cyclotomic (by norm_num), one_mul, omega0]

theorem pentaDeg12B_mahlerMeasure : mahlerMeasure pentaDeg12B = omega0 := by
  rw [pentaDeg12B_eq, mahlerMeasure_mul, mahlerMeasure_cyclotomic (by norm_num), one_mul,
    mahlerMeasure_comp_neg_X, omega0]

theorem pentaDeg14Neg_mahlerMeasure : mahlerMeasure pentaDeg14Neg = omega0 := by
  rw [pentaDeg14Neg_eq, mahlerMeasure_mul, mahlerMeasure_cyclotomic (by norm_num), one_mul, omega0]

theorem pentaNewmanDeg14_mahlerMeasure : mahlerMeasure pentaNewmanDeg14 = omega0 := by
  rw [pentaNewmanDeg14_eq, mahlerMeasure_mul, mahlerMeasure_cyclotomic (by norm_num), one_mul,
    mahlerMeasure_comp_neg_X, omega0]

/-- Exact 5-term sparsity and Newman `{0, 1}` coefficient certification for `N_{14,5}(x)`. -/
theorem pentaNewmanDeg14_sparsity_and_newman :
    pentaNewmanDeg14.support = {0, 3, 7, 11, 14} ∧
    pentaNewmanDeg14.support.card = 5 ∧
    ∀ k : ℕ, pentaNewmanDeg14.coeff k = 0 ∨ pentaNewmanDeg14.coeff k = 1 := by
  have hcoeff : ∀ k : ℕ, pentaNewmanDeg14.coeff k =
      (if k = 14 then 1 else 0) + (if k = 11 then 1 else 0) + (if k = 7 then 1 else 0) +
      (if k = 3 then 1 else 0) + (if k = 0 then 1 else 0) := by
    intro k
    simp only [pentaNewmanDeg14, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hsupp : pentaNewmanDeg14.support = {0, 3, 7, 11, 14} := by
    ext k
    simp only [Polynomial.mem_support_iff, hcoeff, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  refine ⟨hsupp, by rw [hsupp]; decide, ?_⟩
  intro k
  rw [hcoeff k]
  split_ifs <;> omega

/-- Exact 5-term sparsity and height-1 `{-1, 0, 1}` certification for `P_{12,5}(x)`. -/
theorem pentaDeg12A_sparsity_and_height1 :
    pentaDeg12A.support = {0, 5, 6, 7, 12} ∧
    pentaDeg12A.support.card = 5 ∧
    ∀ k : ℕ, pentaDeg12A.coeff k = -1 ∨ pentaDeg12A.coeff k = 0 ∨ pentaDeg12A.coeff k = 1 := by
  have hcoeff : ∀ k : ℕ, pentaDeg12A.coeff k =
      (if k = 12 then 1 else 0) - (if k = 7 then 1 else 0) - (if k = 6 then 1 else 0) -
      (if k = 5 then 1 else 0) + (if k = 0 then 1 else 0) := by
    intro k
    simp only [pentaDeg12A, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hsupp : pentaDeg12A.support = {0, 5, 6, 7, 12} := by
    ext k
    simp only [Polynomial.mem_support_iff, hcoeff, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  refine ⟨hsupp, by rw [hsupp]; decide, ?_⟩
  intro k
  rw [hcoeff k]
  split_ifs <;> omega

/-- Exact 5-term sparsity and height-1 `{-1, 0, 1}` certification for `\tilde{P}_{12,5}(x)`. -/
theorem pentaDeg12B_sparsity_and_height1 :
    pentaDeg12B.support = {0, 5, 6, 7, 12} ∧
    pentaDeg12B.support.card = 5 ∧
    ∀ k : ℕ, pentaDeg12B.coeff k = -1 ∨ pentaDeg12B.coeff k = 0 ∨ pentaDeg12B.coeff k = 1 := by
  have hcoeff : ∀ k : ℕ, pentaDeg12B.coeff k =
      (if k = 12 then 1 else 0) + (if k = 7 then 1 else 0) - (if k = 6 then 1 else 0) +
      (if k = 5 then 1 else 0) + (if k = 0 then 1 else 0) := by
    intro k
    simp only [pentaDeg12B, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hsupp : pentaDeg12B.support = {0, 5, 6, 7, 12} := by
    ext k
    simp only [Polynomial.mem_support_iff, hcoeff, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  refine ⟨hsupp, by rw [hsupp]; decide, ?_⟩
  intro k
  rw [hcoeff k]
  split_ifs <;> omega

/-- Exact 5-term sparsity and height-1 `{-1, 0, 1}` certification for `N_{14,5}(-x)`. -/
theorem pentaDeg14Neg_sparsity_and_height1 :
    pentaDeg14Neg.support = {0, 3, 7, 11, 14} ∧
    pentaDeg14Neg.support.card = 5 ∧
    ∀ k : ℕ, pentaDeg14Neg.coeff k = -1 ∨ pentaDeg14Neg.coeff k = 0 ∨ pentaDeg14Neg.coeff k = 1 := by
  have hcoeff : ∀ k : ℕ, pentaDeg14Neg.coeff k =
      (if k = 14 then 1 else 0) - (if k = 11 then 1 else 0) - (if k = 7 then 1 else 0) -
      (if k = 3 then 1 else 0) + (if k = 0 then 1 else 0) := by
    intro k
    simp only [pentaDeg14Neg, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hsupp : pentaDeg14Neg.support = {0, 3, 7, 11, 14} := by
    ext k
    simp only [Polynomial.mem_support_iff, hcoeff, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> omega
  refine ⟨hsupp, by rw [hsupp]; decide, ?_⟩
  intro k
  rw [hcoeff k]
  split_ifs <;> omega

/-- **Proposition 1C (Named `k = 5` Pentanomial Witnesses Attaining `Ω₀`):**
The four named height-1 / Newman `{0, 1}` pentanomial cyclotomic multiples of
`L_{10}(±x)` at degrees `12` and `14` satisfy exact cyclotomic factorizations,
exact Mahler measure `Ω₀`, exact 5-term supports, and exact height-1 / Newman
coefficient bounds. -/
theorem prop1C_pentanomial_omega0_witnesses :
    (pentaDeg12A = cyclotomic 6 ℤ * lehmerPoly ∧
      mahlerMeasure pentaDeg12A = omega0 ∧
      pentaDeg12A.support = {0, 5, 6, 7, 12} ∧
      pentaDeg12A.support.card = 5 ∧
      ∀ k : ℕ, pentaDeg12A.coeff k = -1 ∨ pentaDeg12A.coeff k = 0 ∨ pentaDeg12A.coeff k = 1) ∧
    (pentaDeg12B = cyclotomic 3 ℤ * lehmerPoly.comp (-X) ∧
      mahlerMeasure pentaDeg12B = omega0 ∧
      pentaDeg12B.support = {0, 5, 6, 7, 12} ∧
      pentaDeg12B.support.card = 5 ∧
      ∀ k : ℕ, pentaDeg12B.coeff k = -1 ∨ pentaDeg12B.coeff k = 0 ∨ pentaDeg12B.coeff k = 1) ∧
    (pentaDeg14Neg = cyclotomic 10 ℤ * lehmerPoly ∧
      mahlerMeasure pentaDeg14Neg = omega0 ∧
      pentaDeg14Neg.support = {0, 3, 7, 11, 14} ∧
      pentaDeg14Neg.support.card = 5 ∧
      ∀ k : ℕ, pentaDeg14Neg.coeff k = -1 ∨ pentaDeg14Neg.coeff k = 0 ∨ pentaDeg14Neg.coeff k = 1) ∧
    (pentaNewmanDeg14 = cyclotomic 5 ℤ * lehmerPoly.comp (-X) ∧
      mahlerMeasure pentaNewmanDeg14 = omega0 ∧
      pentaNewmanDeg14.support = {0, 3, 7, 11, 14} ∧
      pentaNewmanDeg14.support.card = 5 ∧
      ∀ k : ℕ, pentaNewmanDeg14.coeff k = 0 ∨ pentaNewmanDeg14.coeff k = 1) :=
  ⟨⟨pentaDeg12A_eq, pentaDeg12A_mahlerMeasure, pentaDeg12A_sparsity_and_height1⟩,
   ⟨pentaDeg12B_eq, pentaDeg12B_mahlerMeasure, pentaDeg12B_sparsity_and_height1⟩,
   ⟨pentaDeg14Neg_eq, pentaDeg14Neg_mahlerMeasure, pentaDeg14Neg_sparsity_and_height1⟩,
   ⟨pentaNewmanDeg14_eq, pentaNewmanDeg14_mahlerMeasure, pentaNewmanDeg14_sparsity_and_newman⟩⟩

end LehmerMahler
