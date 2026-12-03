/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LehmerMahler.Basic
public import LehmerMahler.SparsityAndPrefilter

import Mathlib.Tactic

/-!
# LehmerMahler.Mod8SalemAndTwoBlock

Pure-kernel formalization of coupled mod-8 Salem congruences and all-degree two-block
reciprocal Mahler-measure lower bounds:
- **Theorem 2A (`trace_eval_two_sub_neg_two_mod_four`,
  `trace_eval_two_add_neg_two_sub_two_zero_mod_eight`, `salem_even_gross_mcmullen`,
  `salem_even_mod8_second_branch`, `salemPoly_mod8_dichotomy`):**
  Universal mod-4 and coupled mod-8 trace congruences for every `Q ∈ ℤ[t]`; for every
  normalized Salem trace `Q` of even degree `2s ≥ 2` (`IsNormalizedSalemTrace Q (2 * s)`),
  Gross–McMullen's `|Q(2) Q(-2)| ≥ 3` and the coupled mod-8 second branch forcing `4 ∣ Q(0)`,
  `|Q(0)| ≥ 4`, and `|Q(2) Q(-2) Q(0)^2| ≥ 64` when `(|Q(2)|, |Q(-2)|) = (2, 2)` and `Q(0) ≠ 0`,
  plus exact degree-8 sharpness witnesses attaining the bounds `3` and `64` on the two branches.
- **Theorem 2B (`twoBlockPoly_mahlerMeasure_lower_bound`,
  `twoBlockPoly_mahlerMeasure_ge_two`):**
  Unconditional all-degree AM-GM–Jensen lower bound
  `M((x^(2m-a) + ε)(x^a + ε) + c x^m) ≥ (|c| + √(c^2 - 16)) / 2 ≥ 2` for all
  `m > a ≥ 1`, `ε ∈ {±1}`, and `|c| ≥ 4`, plus exact `c = 2, 2m = 4` cyclotomic
  factorization certificates.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate Real
open Polynomial Complex MeasureTheory Real

namespace LehmerMahler

/-! ## Theorem 2A: Mod-4 & Coupled Mod-8 Trace Congruences for `d ≡ 0 (mod 4)` -/

/-- Universal mod-4 trace congruence (Gross–McMullen 2002):
for every integer polynomial `Q ∈ ℤ[t]`, `4 ∣ (Q(2) - Q(-2))`. -/
theorem trace_eval_two_sub_neg_two_mod_four (Q : Polynomial ℤ) :
    (4 : ℤ) ∣ Q.eval 2 - Q.eval (-2) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    have hEq : p.eval 2 + q.eval 2 - (p.eval (-2) + q.eval (-2)) =
        (p.eval 2 - p.eval (-2)) + (q.eval 2 - q.eval (-2)) := by ring
    rw [hEq]
    exact dvd_add hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have hfac : a * 2 ^ n - a * (-2) ^ n = a * (2 ^ n - (-2) ^ n) := by ring
    rw [hfac]
    apply dvd_mul_of_dvd_right
    rcases n with _ | _ | n
    · norm_num
    · norm_num
    · have h1 : (4 : ℤ) ∣ 2 ^ (n + 2) := ⟨2 ^ n, by ring⟩
      have h2 : (4 : ℤ) ∣ (-2 : ℤ) ^ (n + 2) := ⟨(-2 : ℤ) ^ n, by ring⟩
      exact dvd_sub h1 h2

/-- Universal coupled mod-8 trace congruence:
for every integer polynomial `Q ∈ ℤ[t]`, `8 ∣ (Q(2) + Q(-2) - 2 Q(0))`. -/
theorem trace_eval_two_add_neg_two_sub_two_zero_mod_eight (Q : Polynomial ℤ) :
    (8 : ℤ) ∣ Q.eval 2 + Q.eval (-2) - 2 * Q.eval 0 := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    have hEq : p.eval 2 + q.eval 2 + (p.eval (-2) + q.eval (-2)) - 2 * (p.eval 0 + q.eval 0) =
        (p.eval 2 + p.eval (-2) - 2 * p.eval 0) + (q.eval 2 + q.eval (-2) - 2 * q.eval 0) := by
      ring
    rw [hEq]
    exact dvd_add hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have hfac : a * 2 ^ n + a * (-2) ^ n - 2 * (a * 0 ^ n) =
        a * (2 ^ n + (-2) ^ n - 2 * 0 ^ n) := by ring
    rw [hfac]
    apply dvd_mul_of_dvd_right
    rcases n with _ | _ | _ | n
    · norm_num
    · norm_num
    · norm_num
    · simp only [zero_pow (by omega : n + 3 ≠ 0), mul_zero, sub_zero]
      have h1 : (8 : ℤ) ∣ 2 ^ (n + 3) := ⟨2 ^ n, by ring⟩
      have h2 : (8 : ℤ) ∣ (-2 : ℤ) ^ (n + 3) := ⟨-((-2 : ℤ) ^ n), by ring⟩
      exact dvd_add h1 h2

/-- Evaluation identities for even `m = 2s` (`d = 4s`): `P(1) = Q(2)`, `P(-1) = Q(-2)`,
`P(i) = (-1)^s Q(0)`, and `‖P(i)‖ = |Q(0)|`. -/
theorem recipFromTrace_even_evals (s : ℕ) (Q : Polynomial ℤ) (hQ : Q.natDegree ≤ 2 * s) :
    (recipFromTrace (2 * s) Q).eval 1 = Q.eval 2 ∧
    (recipFromTrace (2 * s) Q).eval (-1) = Q.eval (-2) ∧
    aeval Complex.I (recipFromTrace (2 * s) Q) = ((-1 : ℤ) ^ s * Q.eval 0 : ℤ) ∧
    ‖aeval Complex.I (recipFromTrace (2 * s) Q)‖ = |((Q.eval 0 : ℤ) : ℝ)| := by
  have h1 := recipFromTrace_eval_one (2 * s) Q hQ
  have h2 := recipFromTrace_eval_neg_one (2 * s) Q hQ
  have heven : (-1 : ℤ) ^ (2 * s) = 1 := by
    rw [pow_mul]
    norm_num
  rw [heven, one_mul] at h2
  have h3 := recipFromTrace_eval_I (2 * s) Q hQ
  have hI2 : (Complex.I : ℂ) ^ (2 * s) = ((-1 : ℤ) ^ s : ℂ) := by
    rw [pow_mul, Complex.I_sq]
    push_cast
    rfl
  rw [hI2] at h3
  have h3' : aeval Complex.I (recipFromTrace (2 * s) Q) =
      (((-1 : ℤ) ^ s * Q.eval 0 : ℤ) : ℂ) := by
    rw [h3]
    push_cast
    rfl
  have h4 : ‖aeval Complex.I (recipFromTrace (2 * s) Q)‖ = |((Q.eval 0 : ℤ) : ℝ)| := by
    rw [h3', Complex.norm_intCast]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact ⟨h1, h2, h3', h4⟩

/-- For a normalized Salem polynomial `P` of degree `2m`, its Mahler measure `M(P) = τ > 1`
satisfies `τ + τ⁻¹ = γ₁` for the unique trace root `γ₁ > 2`. -/
theorem salemPoly_mahlerMeasure_trace {P : Polynomial ℤ} {m : ℕ}
    (hP : IsNormalizedSalemPoly P m) {γ₁ : ℝ} {γs : Fin (m - 1) → ℝ}
    (hγ₁ : 2 < γ₁) (hγs : ∀ i : Fin (m - 1), -2 < γs i ∧ γs i < 2)
    (hfac : (tracePoly P).map (Int.castRingHom ℝ) =
      (X - C γ₁) * ∏ i : Fin (m - 1), (X - C (γs i))) :
    1 < mahlerMeasure P ∧ mahlerMeasure P + (mahlerMeasure P)⁻¹ = γ₁ := by
  obtain ⟨hmon, hrec, hdeg, hm2, htr⟩ := hP
  obtain ⟨τ, hτ_gt, hτ_sum, hτ_mm⟩ := mahlerMeasureC_quad_of_two_lt hγ₁
  have hm_eq : m = (m - 1) + 1 := by omega
  let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm_eq.symm
  let allγ : Fin m → ℝ := fun j => (Fin.cons (α := fun _ => ℝ) γ₁ γs) (e.symm j)
  have hQfac_fin : (tracePoly P).map (Int.castRingHom ℝ) = ∏ j : Fin m, (X - C (allγ j)) := by
    rw [hfac]
    have hprod : ∏ j : Fin m, (X - C (allγ j)) =
        ∏ j : Fin ((m - 1) + 1), (X - C ((Fin.cons (α := fun _ => ℝ) γ₁ γs) j)) := by
      refine Fintype.prod_equiv e.symm _ _ fun j => rfl
    rw [hprod, Fin.prod_univ_succ]
    simp
  have hQdeg_le : (tracePoly P).natDegree ≤ m := le_of_eq htr.2.1
  have hPfac := recipFromTrace_eq_prod_quad hQdeg_le hQfac_fin
  rw [recipFromTrace_tracePoly hrec hdeg] at hPfac
  have hPfac_split : P.map (Int.castRingHom ℂ) =
      (X ^ 2 - C (γ₁ : ℂ) * X + 1) * ∏ i : Fin (m - 1), (X ^ 2 - C (γs i : ℂ) * X + 1) := by
    rw [hPfac]
    have hprod : ∏ j : Fin m, (X ^ 2 - C (allγ j : ℂ) * X + 1) =
        ∏ j : Fin ((m - 1) + 1),
          (X ^ 2 - C (((Fin.cons (α := fun _ => ℝ) γ₁ γs) j : ℝ) : ℂ) * X + 1) := by
      refine Fintype.prod_equiv e.symm _ _ fun j => rfl
    rw [hprod, Fin.prod_univ_succ]
    simp
  have hMP : mahlerMeasure P = τ := by
    rw [mahlerMeasure_eq_mahlerMeasureC, hPfac_split, mahlerMeasureC_mul, hτ_mm]
    have hprod1 : ∀ s : Finset (Fin (m - 1)),
        mahlerMeasureC (∏ i ∈ s, (X ^ 2 - C (γs i : ℂ) * X + 1)) = 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, mahlerMeasureC_mul,
          mahlerMeasureC_quad_of_abs_lt_two (hγs a).1 (hγs a).2, ih, one_mul]
    rw [hprod1 Finset.univ, mul_one]
  rw [hMP]
  exact ⟨hτ_gt, hτ_sum⟩

/-- Sign constraints for a normalized Salem trace polynomial of even degree `m = 2s ≥ 2`:
`Q(2) ≤ -1` and `Q(-2) ≥ 1`. -/
theorem salem_even_Q_signs {Q : Polynomial ℤ} {s : ℕ}
    (hQ : IsNormalizedSalemTrace Q (2 * s)) :
    Q.eval 2 ≤ -1 ∧ 1 ≤ Q.eval (-2) := by
  obtain ⟨_, _, hm2, γ₁, γs, hγ₁, hγs, hfac⟩ := hQ
  have hevalR : ∀ u : ℤ, ((Q.eval u : ℤ) : ℝ) =
      ((u : ℝ) - γ₁) * ∏ i : Fin (2 * s - 1), ((u : ℝ) - γs i) := by
    intro u
    have h1 := congrArg (Polynomial.eval (u : ℝ)) hfac
    have hL : (Q.map (Int.castRingHom ℝ)).eval (u : ℝ) = ((Q.eval u : ℤ) : ℝ) := by
      rw [Polynomial.eval_map]
      have hhom := Polynomial.hom_eval₂ Q (RingHom.id ℤ) (Int.castRingHom ℝ) u
      exact hhom.symm
    rw [hL, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_prod] at h1
    simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using h1
  have hQ2_neg : ((Q.eval 2 : ℤ) : ℝ) < 0 := by
    rw [hevalR 2]
    have h1 : ((2 : ℤ) : ℝ) - γ₁ < 0 := by norm_num; linarith
    have h2 : 0 < ∏ i : Fin (2 * s - 1), (((2 : ℤ) : ℝ) - γs i) := by
      refine Finset.prod_pos fun i _ => ?_
      have := (hγs i).2
      norm_num; linarith
    exact mul_neg_of_neg_of_pos h1 h2
  have hQm2_pos : 0 < ((Q.eval (-2) : ℤ) : ℝ) := by
    rw [hevalR (-2)]
    have h1 : (((-2 : ℤ) : ℝ) - γ₁) < 0 := by norm_num; linarith
    have hprod_eq : ∏ i : Fin (2 * s - 1), (((-2 : ℤ) : ℝ) - γs i) =
        (-1 : ℝ) ^ (2 * s - 1) * ∏ i : Fin (2 * s - 1), (γs i + 2) := by
      have hcard : (-1 : ℝ) ^ (2 * s - 1) = ∏ _i : Fin (2 * s - 1), (-1 : ℝ) := by simp
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by norm_num; ring
    have hodd : Odd (2 * s - 1) := by
      refine ⟨s - 1, ?_⟩
      omega
    rw [hprod_eq, Odd.neg_one_pow hodd]
    have hpos_prod : 0 < ∏ i : Fin (2 * s - 1), (γs i + 2) := by
      refine Finset.prod_pos fun i _ => ?_
      have := (hγs i).1
      linarith
    nlinarith
  have h2Z : Q.eval 2 < 0 := by exact_mod_cast hQ2_neg
  have hm2Z : 0 < Q.eval (-2) := by exact_mod_cast hQm2_pos
  exact ⟨by omega, by omega⟩

/-- **Theorem 2A (Branch 1 — Gross–McMullen 2002 Mod-4 Exclusion at `d = 2m ≡ 0 (mod 4)`):**
For every normalized Salem trace polynomial `Q` of even degree `m = 2s ≥ 2`,
`|Q(2)| + |Q(-2)| ≥ 4` and `|Q(2) Q(-2)| ≥ 3`. -/
theorem salem_even_gross_mcmullen {Q : Polynomial ℤ} {s : ℕ}
    (hQ : IsNormalizedSalemTrace Q (2 * s)) :
    4 ≤ |Q.eval 2| + |Q.eval (-2)| ∧ 3 ≤ |Q.eval 2 * Q.eval (-2)| := by
  obtain ⟨hQ2, hQm2⟩ := salem_even_Q_signs hQ
  have hdvd4 := trace_eval_two_sub_neg_two_mod_four Q
  obtain ⟨k, hk⟩ := hdvd4
  have habs2 : |Q.eval 2| = -Q.eval 2 := abs_of_nonpos (by omega)
  have habsm2 : |Q.eval (-2)| = Q.eval (-2) := abs_of_nonneg (by omega)
  have hsum : |Q.eval 2| + |Q.eval (-2)| = -4 * k := by omega
  have hge4 : 4 ≤ |Q.eval 2| + |Q.eval (-2)| := by omega
  refine ⟨hge4, ?_⟩
  rw [abs_mul, habs2, habsm2]
  have ha : 1 ≤ -Q.eval 2 := by omega
  have hb : 1 ≤ Q.eval (-2) := by omega
  nlinarith

/-- **Theorem 2A (Branch 2 — Coupled Mod-8 Salem Second Branch, even degree `m = 2s ≥ 2`):**
For every normalized Salem trace polynomial `Q` of even degree `m = 2s ≥ 2`, whenever
`|Q(2)| = 2`, `|Q(-2)| = 2`, and `Q(0) ≠ 0`, necessarily:
- `Q(2) = -2` and `Q(-2) = 2`,
- `4 ∣ Q(0)` and `4 ≤ |Q(0)|`,
- `64 ≤ |Q(2) * Q(-2) * Q(0) ^ 2|`. -/
theorem salem_even_mod8_second_branch {Q : Polynomial ℤ} {s : ℕ}
    (hQ : IsNormalizedSalemTrace Q (2 * s))
    (hq2 : |Q.eval 2| = 2) (hqm2 : |Q.eval (-2)| = 2) (hq0 : Q.eval 0 ≠ 0) :
    Q.eval 2 = -2 ∧ Q.eval (-2) = 2 ∧
    (4 : ℤ) ∣ Q.eval 0 ∧ 4 ≤ |Q.eval 0| ∧
    64 ≤ |Q.eval 2 * Q.eval (-2) * Q.eval 0 ^ 2| := by
  obtain ⟨hQ2_le, hQm2_ge⟩ := salem_even_Q_signs hQ
  have hQ2_eq : Q.eval 2 = -2 := by
    have := abs_of_nonpos (by omega : Q.eval 2 ≤ 0)
    omega
  have hQm2_eq : Q.eval (-2) = 2 := by
    have := abs_of_nonneg (by omega : 0 ≤ Q.eval (-2))
    omega
  have hdvd8 := trace_eval_two_add_neg_two_sub_two_zero_mod_eight Q
  rw [hQ2_eq, hQm2_eq] at hdvd8
  obtain ⟨k, hk⟩ := hdvd8
  have hdvd4 : (4 : ℤ) ∣ Q.eval 0 := ⟨-k, by omega⟩
  have hq0_ge4 : 4 ≤ |Q.eval 0| := by
    obtain ⟨t, ht⟩ := hdvd4
    have htne : t ≠ 0 := fun h => hq0 (by rw [ht, h, mul_zero])
    have ht1 : 1 ≤ |t| := Int.one_le_abs htne
    rw [ht, abs_mul]
    have : |(4 : ℤ)| = 4 := by norm_num
    rw [this]
    omega
  refine ⟨hQ2_eq, hQm2_eq, hdvd4, hq0_ge4, ?_⟩
  rw [hQ2_eq, hQm2_eq]
  have hsq : 16 ≤ Q.eval 0 ^ 2 := by nlinarith [sq_abs (Q.eval 0)]
  rw [abs_mul, abs_mul]
  have h1 : |(-2 : ℤ)| = 2 := by norm_num
  have h2 : |(2 : ℤ)| = 2 := by norm_num
  have h3 : |Q.eval 0 ^ 2| = Q.eval 0 ^ 2 := abs_of_nonneg (sq_nonneg _)
  rw [h1, h2, h3]
  omega

/-- **Theorem 2A (Polynomial-Level Statement for `d = 4s` Normalized Salem Polynomials):**
Combines `P(1) = Q(2)`, `P(-1) = Q(-2)`, `‖P(i)‖ = |Q(0)|` with both branches unconditionally. -/
theorem salemPoly_mod8_dichotomy {P : Polynomial ℤ} {s : ℕ}
    (hP : IsNormalizedSalemPoly P (2 * s)) :
    P.eval 1 ≤ -1 ∧ 1 ≤ P.eval (-1) ∧
    4 ≤ |P.eval 1| + |P.eval (-1)| ∧
    3 ≤ |P.eval 1 * P.eval (-1)| ∧
    (|P.eval 1| = 2 → |P.eval (-1)| = 2 → aeval Complex.I P ≠ 0 →
      (4 : ℝ) ≤ ‖aeval Complex.I P‖ ∧
      (64 : ℝ) ≤ |((P.eval 1 : ℤ) : ℝ)| * |((P.eval (-1) : ℤ) : ℝ)| * ‖aeval Complex.I P‖ ^ 2) := by
  have hQ := hP.2.2.2.2
  have hev := recipFromTrace_even_evals s (tracePoly P) (le_of_eq hQ.2.1)
  rw [recipFromTrace_tracePoly hP.2.1 hP.2.2.1] at hev
  obtain ⟨h1, h2, h3, h4⟩ := hev
  obtain ⟨hsign1, hsign2⟩ := salem_even_Q_signs hQ
  obtain ⟨hsum, hprod⟩ := salem_even_gross_mcmullen hQ
  refine ⟨by rwa [h1], by rwa [h2], by rwa [h1, h2], by rwa [h1, h2], ?_⟩
  intro hp1 hpm1 hPi
  rw [h1] at hp1
  rw [h2] at hpm1
  have hq0ne : (tracePoly P).eval 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, Int.cast_zero] at h3
    exact hPi h3
  obtain ⟨hq2_eq, hqm2_eq, _, hq0_ge4, _⟩ := salem_even_mod8_second_branch hQ hp1 hpm1 hq0ne
  have h4R : (4 : ℝ) ≤ |(((tracePoly P).eval 0 : ℤ) : ℝ)| := by exact_mod_cast hq0_ge4
  rw [h4]
  refine ⟨h4R, ?_⟩
  have hp1R : |((P.eval 1 : ℤ) : ℝ)| = 2 := by rw [h1, hq2_eq]; norm_num
  have hpm1R : |((P.eval (-1) : ℤ) : ℝ)| = 2 := by rw [h2, hqm2_eq]; norm_num
  rw [hp1R, hpm1R]
  nlinarith

/-! ### Exact Degree-8 Sharpness Witnesses for Both Branches of Theorem 2A -/

private lemma degree4_salem_trace_of_sign_changes {Q : Polynomial ℤ}
    (hmon : Q.Monic) (hdeg : Q.natDegree = 4)
    {a₀ a₁ a₂ a₃ a₄ a₅ : ℝ}
    (hord : -2 ≤ a₀ ∧ a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ ≤ 2 ∧ 2 ≤ a₄ ∧ a₄ < a₅)
    (h0 : 0 < (Q.map (Int.castRingHom ℝ)).eval a₀)
    (h1 : (Q.map (Int.castRingHom ℝ)).eval a₁ < 0)
    (h2 : 0 < (Q.map (Int.castRingHom ℝ)).eval a₂)
    (h3 : (Q.map (Int.castRingHom ℝ)).eval a₃ < 0)
    (h4 : (Q.map (Int.castRingHom ℝ)).eval a₄ < 0)
    (h5 : 0 < (Q.map (Int.castRingHom ℝ)).eval a₅) :
    IsNormalizedSalemTrace Q 4 := by
  set Qℝ : Polynomial ℝ := Q.map (Int.castRingHom ℝ)
  have hcont : Continuous (fun t : ℝ => Qℝ.eval t) := Qℝ.continuous
  have find_root : ∀ u v : ℝ, u < v → (Qℝ.eval u < 0 ∧ 0 < Qℝ.eval v ∨ 0 < Qℝ.eval u ∧ Qℝ.eval v < 0) →
      ∃ r : ℝ, u < r ∧ r < v ∧ Qℝ.eval r = 0 := by
    intro u v huv hs
    rcases hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (le_of_lt huv) hcont.continuousOn
        ⟨le_of_lt hu, le_of_lt hv⟩
      exact ⟨r, lt_of_le_of_ne hr.1 (fun h => by rw [← h] at hfr; linarith),
        lt_of_le_of_ne hr.2 (fun h => by rw [h] at hfr; linarith), hfr⟩
    · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' (le_of_lt huv) hcont.continuousOn
        ⟨le_of_lt hv, le_of_lt hu⟩
      exact ⟨r, lt_of_le_of_ne hr.1 (fun h => by rw [← h] at hfr; linarith),
        lt_of_le_of_ne hr.2 (fun h => by rw [h] at hfr; linarith), hfr⟩
  obtain ⟨r₂, hr₂_lo, hr₂_hi, hr₂⟩ := find_root a₀ a₁ hord.2.1 (Or.inr ⟨h0, h1⟩)
  obtain ⟨r₃, hr₃_lo, hr₃_hi, hr₃⟩ := find_root a₁ a₂ hord.2.2.1 (Or.inl ⟨h1, h2⟩)
  obtain ⟨r₄, hr₄_lo, hr₄_hi, hr₄⟩ := find_root a₂ a₃ hord.2.2.2.1 (Or.inr ⟨h2, h3⟩)
  obtain ⟨r₁, hr₁_lo, hr₁_hi, hr₁⟩ := find_root a₄ a₅ hord.2.2.2.2.2.2 (Or.inl ⟨h4, h5⟩)
  let γs : Fin 3 → ℝ := ![r₂, r₃, r₄]
  have hγs_bd : ∀ i : Fin 3, -2 < γs i ∧ γs i < 2 := by
    intro i; fin_cases i <;> dsimp [γs] <;> constructor <;> linarith
  set Pfac : Polynomial ℝ := (X - C r₁) * ∏ i : Fin 3, (X - C (γs i))
  have hPfac_eq : Pfac = (X - C r₁) * ((X - C r₂) * (X - C r₃) * (X - C r₄)) := by
    simp only [Pfac, Fin.prod_univ_three, γs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  have hQmon : Qℝ.Monic := hmon.map (Int.castRingHom ℝ)
  have hQdeg : Qℝ.natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hPmon : Pfac.Monic := by
    rw [hPfac_eq]
    exact (Polynomial.monic_X_sub_C _).mul
      (((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).mul
        (Polynomial.monic_X_sub_C _))
  have hPdeg : Pfac.natDegree = 4 := by
    rw [hPfac_eq]
    have hne : ∀ x : ℝ, (X - C x : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero
    rw [Polynomial.natDegree_mul (hne _) (mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _)),
      Polynomial.natDegree_mul (mul_ne_zero (hne _) (hne _)) (hne _),
      Polynomial.natDegree_mul (hne _) (hne _)]
    simp
  have hcop : ∀ u v : ℝ, u ≠ v → IsCoprime (X - C u) (X - C v) := fun u v huv =>
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr huv))
  have hdvd : Pfac ∣ Qℝ := by
    have hd1 : X - C r₁ ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hr₁
    have hd2 : X - C r₂ ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hr₂
    have hd3 : X - C r₃ ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hr₃
    have hd4 : X - C r₄ ∣ Qℝ := Polynomial.dvd_iff_isRoot.mpr hr₄
    have h23 : (X - C r₂) * (X - C r₃) ∣ Qℝ :=
      (hcop r₂ r₃ (ne_of_lt (by linarith))).mul_dvd hd2 hd3
    have h234 : (X - C r₂) * (X - C r₃) * (X - C r₄) ∣ Qℝ :=
      ((hcop r₂ r₄ (ne_of_lt (by linarith))).mul_left (hcop r₃ r₄ (ne_of_lt (by linarith)))).mul_dvd
        h23 hd4
    rw [hPfac_eq]
    exact (((hcop r₁ r₂ (ne_of_gt (by linarith))).mul_right
      (hcop r₁ r₃ (ne_of_gt (by linarith)))).mul_right
      (hcop r₁ r₄ (ne_of_gt (by linarith)))).mul_dvd hd1 h234
  obtain ⟨R, hR⟩ := hdvd
  have hRne : R ≠ 0 := fun h0 => hQmon.ne_zero (by rw [hR, h0, mul_zero])
  have hRdeg : R.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul hPmon.ne_zero hRne, hQdeg, hPdeg] at this
    omega
  have hRmon : R.Monic := by
    have := congrArg Polynomial.leadingCoeff hR
    rw [Polynomial.leadingCoeff_mul, hPmon.leadingCoeff, hQmon.leadingCoeff, one_mul] at this
    exact this.symm
  have hRone : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hRmon hRdeg
  have hQeq : Qℝ = Pfac := by rw [hR, hRone, mul_one]
  exact ⟨hmon, hdeg, by norm_num, r₁, γs, by linarith, hγs_bd, hQeq⟩

/-- Sharpness witness for Branch 1 (`|Q(2) Q(-2)| = 3`) at `d = 8`. -/
theorem salemDeg8Branch1_sharp :
    IsNormalizedSalemPoly salemDeg8Branch1Poly 4 ∧
    tracePoly salemDeg8Branch1Poly = salemDeg8Branch1Trace ∧
    salemDeg8Branch1Trace.eval 2 = -1 ∧
    salemDeg8Branch1Trace.eval (-2) = 3 ∧
    salemDeg8Branch1Trace.eval 0 = 1 ∧
    |salemDeg8Branch1Trace.eval 2 * salemDeg8Branch1Trace.eval (-2)| = 3 := by
  have hdeg : salemDeg8Branch1Trace.natDegree = 4 := by
    unfold salemDeg8Branch1Trace; compute_degree!
  have hmon : salemDeg8Branch1Trace.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [salemDeg8Branch1Trace, Polynomial.coeff_X, Polynomial.coeff_one]
  have hrec_eq : recipFromTrace 4 salemDeg8Branch1Trace = salemDeg8Branch1Poly := by
    have h4 : recipFromTrace 4 salemDeg8Branch1Trace =
        C (salemDeg8Branch1Trace.coeff 0) * X ^ 4 * (X ^ 2 + 1) ^ 0 +
        C (salemDeg8Branch1Trace.coeff 1) * X ^ 3 * (X ^ 2 + 1) ^ 1 +
        C (salemDeg8Branch1Trace.coeff 2) * X ^ 2 * (X ^ 2 + 1) ^ 2 +
        C (salemDeg8Branch1Trace.coeff 3) * X ^ 1 * (X ^ 2 + 1) ^ 3 +
        C (salemDeg8Branch1Trace.coeff 4) * X ^ 0 * (X ^ 2 + 1) ^ 4 := by
      simp [recipFromTrace, Finset.sum_range_succ]
    have hc0 : salemDeg8Branch1Trace.coeff 0 = 1 := by simp [salemDeg8Branch1Trace]
    have hc1 : salemDeg8Branch1Trace.coeff 1 = -1 := by
      simp [salemDeg8Branch1Trace, Polynomial.coeff_one]
    have hc2 : salemDeg8Branch1Trace.coeff 2 = -4 := by
      simp [salemDeg8Branch1Trace, Polynomial.coeff_X, Polynomial.coeff_one]
    have hc3 : salemDeg8Branch1Trace.coeff 3 = 0 := by
      simp [salemDeg8Branch1Trace, Polynomial.coeff_X, Polynomial.coeff_one]
    have hc4 : salemDeg8Branch1Trace.coeff 4 = 1 := by
      simp [salemDeg8Branch1Trace, Polynomial.coeff_X, Polynomial.coeff_one]
    rw [h4, hc0, hc1, hc2, hc3, hc4]
    unfold salemDeg8Branch1Poly
    simp only [pow_zero, pow_one, map_zero, map_one, map_neg, map_ofNat]
    ring
  have htr_eq : tracePoly salemDeg8Branch1Poly = salemDeg8Branch1Trace :=
    tracePoly_eq_of_recipFromTrace hdeg hmon.ne_zero hrec_eq
  have htr_salem : IsNormalizedSalemTrace salemDeg8Branch1Trace 4 := by
    apply degree4_salem_trace_of_sign_changes hmon hdeg
      (a₀ := -2) (a₁ := -1) (a₂ := 0) (a₃ := 2) (a₄ := 2) (a₅ := 3)
      (by norm_num)
    · simp [salemDeg8Branch1Trace]; norm_num
    · simp [salemDeg8Branch1Trace]; norm_num
    · simp [salemDeg8Branch1Trace]
    · simp [salemDeg8Branch1Trace]; norm_num
    · simp [salemDeg8Branch1Trace]; norm_num
    · simp [salemDeg8Branch1Trace]; norm_num
  have hPmon : salemDeg8Branch1Poly.Monic := by
    rw [Polynomial.Monic, ← hrec_eq, recipFromTrace_leadingCoeff hdeg hmon.ne_zero, hmon.leadingCoeff]
  have hPrec : IsSelfRecip salemDeg8Branch1Poly := by
    rw [← hrec_eq]; exact recipFromTrace_isSelfRecip hdeg hmon.ne_zero
  have hPdeg : salemDeg8Branch1Poly.natDegree = 2 * 4 := by
    rw [← hrec_eq]; exact recipFromTrace_natDegree hdeg hmon.ne_zero
  have hval2 : salemDeg8Branch1Trace.eval 2 = -1 := by simp [salemDeg8Branch1Trace]
  have hvalm2 : salemDeg8Branch1Trace.eval (-2) = 3 := by simp [salemDeg8Branch1Trace]
  have hval0 : salemDeg8Branch1Trace.eval 0 = 1 := by simp [salemDeg8Branch1Trace]
  refine ⟨⟨hPmon, hPrec, hPdeg, by norm_num, by rw [htr_eq]; exact htr_salem⟩,
    htr_eq, hval2, hvalm2, hval0, ?_⟩
  rw [hval2, hvalm2]; norm_num

/-- Sharpness witness for Branch 2 (`(|Q(2)|, |Q(-2)|) = (2, 2) ∧ Q(0) ≠ 0 ⇒ |Q(0)| ≥ 4`,
attaining `|Q(0)| = 4` and product `64` at `d = 8`). -/
theorem salemDeg8Branch2_sharp :
    IsNormalizedSalemPoly salemDeg8Branch2Poly 4 ∧
    tracePoly salemDeg8Branch2Poly = salemDeg8Branch2Trace ∧
    salemDeg8Branch2Trace.eval 2 = -2 ∧
    salemDeg8Branch2Trace.eval (-2) = 2 ∧
    salemDeg8Branch2Trace.eval 0 = 4 ∧
    |salemDeg8Branch2Trace.eval 2 * salemDeg8Branch2Trace.eval (-2) *
      salemDeg8Branch2Trace.eval 0 ^ 2| = 64 := by
  have hdeg : salemDeg8Branch2Trace.natDegree = 4 := by
    unfold salemDeg8Branch2Trace; compute_degree!
  have hmon : salemDeg8Branch2Trace.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [salemDeg8Branch2Trace, Polynomial.coeff_X]
  have hrec_eq : recipFromTrace 4 salemDeg8Branch2Trace = salemDeg8Branch2Poly := by
    have h4 : recipFromTrace 4 salemDeg8Branch2Trace =
        C (salemDeg8Branch2Trace.coeff 0) * X ^ 4 * (X ^ 2 + 1) ^ 0 +
        C (salemDeg8Branch2Trace.coeff 1) * X ^ 3 * (X ^ 2 + 1) ^ 1 +
        C (salemDeg8Branch2Trace.coeff 2) * X ^ 2 * (X ^ 2 + 1) ^ 2 +
        C (salemDeg8Branch2Trace.coeff 3) * X ^ 1 * (X ^ 2 + 1) ^ 3 +
        C (salemDeg8Branch2Trace.coeff 4) * X ^ 0 * (X ^ 2 + 1) ^ 4 := by
      simp [recipFromTrace, Finset.sum_range_succ]
    have hc0 : salemDeg8Branch2Trace.coeff 0 = 4 := by simp [salemDeg8Branch2Trace]
    have hc1 : salemDeg8Branch2Trace.coeff 1 = -1 := by simp [salemDeg8Branch2Trace]
    have hc2 : salemDeg8Branch2Trace.coeff 2 = -5 := by
      simp [salemDeg8Branch2Trace, Polynomial.coeff_X]
    have hc3 : salemDeg8Branch2Trace.coeff 3 = 0 := by
      simp [salemDeg8Branch2Trace, Polynomial.coeff_X]
    have hc4 : salemDeg8Branch2Trace.coeff 4 = 1 := by
      simp [salemDeg8Branch2Trace, Polynomial.coeff_X]
    rw [h4, hc0, hc1, hc2, hc3, hc4]
    unfold salemDeg8Branch2Poly
    simp only [pow_zero, pow_one, map_zero, map_one, map_neg, map_ofNat]
    ring
  have htr_eq : tracePoly salemDeg8Branch2Poly = salemDeg8Branch2Trace :=
    tracePoly_eq_of_recipFromTrace hdeg hmon.ne_zero hrec_eq
  have htr_salem : IsNormalizedSalemTrace salemDeg8Branch2Trace 4 := by
    apply degree4_salem_trace_of_sign_changes hmon hdeg
      (a₀ := -2) (a₁ := -3 / 2) (a₂ := 0) (a₃ := 1) (a₄ := 2) (a₅ := 3)
      (by norm_num)
    · simp [salemDeg8Branch2Trace]; norm_num
    · simp [salemDeg8Branch2Trace]; norm_num
    · simp [salemDeg8Branch2Trace]
    · simp [salemDeg8Branch2Trace]; norm_num
    · simp [salemDeg8Branch2Trace]; norm_num
    · simp [salemDeg8Branch2Trace]; norm_num
  have hPmon : salemDeg8Branch2Poly.Monic := by
    rw [Polynomial.Monic, ← hrec_eq, recipFromTrace_leadingCoeff hdeg hmon.ne_zero, hmon.leadingCoeff]
  have hPrec : IsSelfRecip salemDeg8Branch2Poly := by
    rw [← hrec_eq]; exact recipFromTrace_isSelfRecip hdeg hmon.ne_zero
  have hPdeg : salemDeg8Branch2Poly.natDegree = 2 * 4 := by
    rw [← hrec_eq]; exact recipFromTrace_natDegree hdeg hmon.ne_zero
  have hval2 : salemDeg8Branch2Trace.eval 2 = -2 := by simp [salemDeg8Branch2Trace]
  have hvalm2 : salemDeg8Branch2Trace.eval (-2) = 2 := by simp [salemDeg8Branch2Trace]
  have hval0 : salemDeg8Branch2Trace.eval 0 = 4 := by simp [salemDeg8Branch2Trace]
  refine ⟨⟨hPmon, hPrec, hPdeg, by norm_num, by rw [htr_eq]; exact htr_salem⟩,
    htr_eq, hval2, hvalm2, hval0, ?_⟩
  rw [hval2, hvalm2, hval0]; norm_num

/-! ## Theorem 2B: All-Degree Two-Block Reciprocal Lower Bound (`|c| ≥ 4`) -/

/-- Exact Mahler measure of `A z^k + τ A⁻¹` (`A ≥ 1`, `τ ∈ {±1}`, `k ≥ 1`) equals `A`. -/
private lemma mahlerMeasureC_twoBlock_factor {k : ℕ} (hk : 1 ≤ k) {A τ : ℝ}
    (hA : 1 ≤ A) (hτ : τ = 1 ∨ τ = -1) :
    mahlerMeasureC (C (A : ℂ) * X ^ k + C ((τ * A⁻¹ : ℝ) : ℂ)) = A := by
  have hApos : 0 < A := by linarith
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hApos)
  set f : Polynomial ℂ := C (A : ℂ) * X + C ((τ * A⁻¹ : ℝ) : ℂ)
  have hf_ne : f ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℂ => p.coeff 1) h0
    simp [f, hAC] at this
  have hexp : Polynomial.expand ℂ k f = C (A : ℂ) * X ^ k + C ((τ * A⁻¹ : ℝ) : ℂ) := by
    simp [f, map_add, map_mul, Polynomial.expand_X]
  rw [← hexp, mahlerMeasureC_expand hf_ne hk]
  have hfac : f = C (A : ℂ) * (X - C (-((τ * A⁻¹ : ℝ) : ℂ) / (A : ℂ))) := by
    simp only [f]
    calc C (A : ℂ) * X + C ((τ * A⁻¹ : ℝ) : ℂ)
        = C (A : ℂ) * X - C ((A : ℂ) * (-((τ * A⁻¹ : ℝ) : ℂ) / (A : ℂ))) := by
            rw [mul_div_cancel₀ _ hAC, map_neg, sub_neg_eq_add]
      _ = C (A : ℂ) * (X - C (-((τ * A⁻¹ : ℝ) : ℂ) / (A : ℂ))) := by
            rw [map_mul]; ring
  rw [hfac, mahlerMeasureC_mul, mahlerMeasureC_C, mahlerMeasureC_X_sub_C]
  have hnormA : ‖(A : ℂ)‖ = A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
  have hnormRoot : ‖-((τ * A⁻¹ : ℝ) : ℂ) / (A : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_of_pos hApos]
    have hτ1 : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
    rw [hτ1, one_mul, div_le_one hApos]
    exact le_trans (inv_le_one_of_one_le₀ hA) hA
  rw [hnormA, max_eq_left hnormRoot, mul_one]

/-- Squared modulus identity on the unit circle for `A ≠ 0` and `τ ∈ {-1, 1}`:
`‖A e^{ikθ} + τ A⁻¹‖^2 = A^2 + (A⁻¹)^2 + 2 τ cos(k θ)`. -/
private lemma norm_sq_twoBlock_factor_circle (k : ℕ) {A τ : ℝ} (hA0 : A ≠ 0)
    (hτ : τ = 1 ∨ τ = -1) (θ : ℝ) :
    ‖(C (A : ℂ) * X ^ k + C ((τ * A⁻¹ : ℝ) : ℂ)).eval (circleMap 0 1 θ)‖ ^ 2 =
      A ^ 2 + (A⁻¹) ^ 2 + 2 * τ * Real.cos ((k : ℝ) * θ) := by
  have hpow : (circleMap 0 1 θ) ^ k = Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, hpow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((A : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) +
      ((τ * A⁻¹ : ℝ) : ℂ)).re = A * Real.cos ((k : ℝ) * θ) + τ * A⁻¹ := by
    rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
    ring
  have him : ((A : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) +
      ((τ * A⁻¹ : ℝ) : ℂ)).im = A * Real.sin ((k : ℝ) * θ) := by
    rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
    ring
  rw [hre, him]
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have htrig : Real.cos ((k : ℝ) * θ) ^ 2 + Real.sin ((k : ℝ) * θ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hAA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA0
  calc (A * Real.cos (↑k * θ) + τ * A⁻¹) * (A * Real.cos (↑k * θ) + τ * A⁻¹) +
        A * Real.sin (↑k * θ) * (A * Real.sin (↑k * θ))
      = A ^ 2 * (Real.cos (↑k * θ) ^ 2 + Real.sin (↑k * θ) ^ 2) +
          τ ^ 2 * (A⁻¹) ^ 2 + 2 * τ * (A * A⁻¹) * Real.cos (↑k * θ) := by ring
    _ = A ^ 2 + (A⁻¹) ^ 2 + 2 * τ * Real.cos (↑k * θ) := by rw [htrig, hτ2, hAA]; ring

/-- Modulus of `twoBlockPoly m a ε c` on the unit circle `e^{iθ}`. -/
private lemma twoBlockPoly_norm_on_circle {m a : ℕ} (ha : 1 ≤ a) (ham : a < m)
    {ε c : ℤ} (hε : ε = 1 ∨ ε = -1) (θ : ℝ) :
    ‖aeval (circleMap 0 1 θ) (twoBlockPoly m a ε c)‖ =
      |(c : ℝ) + 2 * Real.cos ((m : ℝ) * θ) + 2 * (ε : ℝ) * Real.cos (((m - a : ℕ) : ℝ) * θ)| := by
  set z : ℂ := circleMap 0 1 θ
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
  have hzm_norm : ‖z ^ m‖ = 1 := by rw [norm_pow, hz_norm, one_pow]
  have hexp : twoBlockPoly m a ε c =
      X ^ (2 * m) + C ε * X ^ (2 * m - a) + C c * X ^ m + C ε * X ^ a + 1 := by
    unfold twoBlockPoly
    have hε2 : C ε * C ε = (1 : Polynomial ℤ) := by
      rw [← map_mul]; rcases hε with rfl | rfl <;> norm_num
    have hpow : X ^ (2 * m - a) * (X : Polynomial ℤ) ^ a = X ^ (2 * m) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc (X ^ (2 * m - a) + C ε) * (X ^ a + C ε) + C c * X ^ m
        = X ^ (2 * m - a) * X ^ a + C ε * X ^ (2 * m - a) + C c * X ^ m +
            C ε * X ^ a + C ε * C ε := by ring
      _ = X ^ (2 * m) + C ε * X ^ (2 * m - a) + C c * X ^ m + C ε * X ^ a + 1 := by
            rw [hpow, hε2]
  have hpair : ∀ k : ℕ, z ^ k + (z ^ k)⁻¹ = ((2 * Real.cos ((k : ℝ) * θ) : ℝ) : ℂ) := by
    intro k
    have hk : z ^ k = Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      simp only [z, circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
      congr 1
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
    rw [hk, ← Complex.exp_neg]
    have hneg : -((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) = (((-((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hneg]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.ofReal_re]
      ring
    · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.ofReal_im]
      ring
  have hdiv : aeval z (twoBlockPoly m a ε c) * (z ^ m)⁻¹ =
      (((c : ℝ) + 2 * Real.cos ((m : ℝ) * θ) +
        2 * (ε : ℝ) * Real.cos (((m - a : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
    rw [hexp]
    simp only [map_add, map_mul, map_pow, map_one, aeval_X, map_intCast, eq_intCast]
    have hzm0 : z ^ m ≠ 0 := pow_ne_zero m hz0
    have h2m : z ^ (2 * m) * (z ^ m)⁻¹ = z ^ m := by
      rw [show 2 * m = m + m by omega, pow_add, mul_assoc, mul_inv_cancel₀ hzm0, mul_one]
    have h2ma : z ^ (2 * m - a) * (z ^ m)⁻¹ = z ^ (m - a) := by
      rw [show 2 * m - a = (m - a) + m by omega, pow_add, mul_assoc, mul_inv_cancel₀ hzm0, mul_one]
    have ha_inv : z ^ a * (z ^ m)⁻¹ = (z ^ (m - a))⁻¹ := by
      have hma0 : z ^ (m - a) ≠ 0 := pow_ne_zero _ hz0
      have hsplit : z ^ m = z ^ a * z ^ (m - a) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt ham)]
      rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero a hz0), one_mul]
    calc (z ^ (2 * m) + (ε : ℂ) * z ^ (2 * m - a) + (c : ℂ) * z ^ m +
            (ε : ℂ) * z ^ a + 1) * (z ^ m)⁻¹
        = (z ^ (2 * m) * (z ^ m)⁻¹ + (z ^ m)⁻¹) +
          (ε : ℂ) * (z ^ (2 * m - a) * (z ^ m)⁻¹ + z ^ a * (z ^ m)⁻¹) +
          (c : ℂ) * (z ^ m * (z ^ m)⁻¹) := by ring
      _ = (z ^ m + (z ^ m)⁻¹) + (ε : ℂ) * (z ^ (m - a) + (z ^ (m - a))⁻¹) + (c : ℂ) := by
          rw [h2m, h2ma, ha_inv, mul_inv_cancel₀ hzm0, mul_one]
      _ = ((2 * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) +
          (ε : ℂ) * ((2 * Real.cos (((m - a : ℕ) : ℝ) * θ) : ℝ) : ℂ) + (c : ℂ) := by
          rw [hpair m, hpair (m - a)]
      _ = (((c : ℝ) + 2 * Real.cos ((m : ℝ) * θ) +
            2 * (ε : ℝ) * Real.cos (((m - a : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
          push_cast; ring
  have hnorm_eq := congrArg norm hdiv
  rw [norm_mul, norm_inv, hzm_norm, inv_one, mul_one, Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
  exact hnorm_eq

/-- **Theorem 2B (Unconditional All-Degree Two-Block Reciprocal Lower Bound):**
For all integers `m > a ≥ 1`, `ε ∈ {±1}`, and `c ∈ ℤ` with `|c| ≥ 4`,
`M((x^{2m - a} + ε)(x^a + ε) + c x^m) ≥ (|c| + √(c^2 - 16)) / 2 ≥ 2`. -/
theorem twoBlockPoly_mahlerMeasure_lower_bound {m a : ℕ} (ha : 1 ≤ a) (ham : a < m)
    {ε c : ℤ} (hε : ε = 1 ∨ ε = -1) (hc : 4 ≤ |c|) :
    (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 16)) / 2 ≤ mahlerMeasure (twoBlockPoly m a ε c) := by
  set P : Polynomial ℤ := twoBlockPoly m a ε c
  have hPne : P ≠ 0 := by
    intro h0
    have hev := twoBlockPoly_norm_on_circle ha ham (c := c) hε 0
    have hL : ‖aeval (circleMap 0 1 0) P‖ = 0 := by simp [h0]
    rw [hL] at hev
    simp only [mul_zero, Real.cos_zero, mul_one] at hev
    have hcR : (4 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hc
    rcases hε with rfl | rfl
    · simp only [Int.cast_one, mul_one] at hev
      by_cases h4 : (c : ℝ) = -4
      · have hev_pi := twoBlockPoly_norm_on_circle ha ham (c := c) (Or.inl rfl) (π / (m : ℝ))
        have hLpi : ‖aeval (circleMap 0 1 (π / (m : ℝ))) (twoBlockPoly m a 1 c)‖ = 0 := by
          simpa [P] using congrArg (fun p : Polynomial ℤ => ‖aeval (circleMap 0 1 (π / (m : ℝ))) p‖) h0
        rw [hLpi] at hev_pi
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcos_m : Real.cos ((m : ℝ) * (π / (m : ℝ))) = -1 := by
          rw [mul_div_cancel₀ _ hmR, Real.cos_pi]
        rw [hcos_m, h4] at hev_pi
        have hcos_le : Real.cos (((m - a : ℕ) : ℝ) * (π / (m : ℝ))) ≤ 1 := Real.cos_le_one _
        have hlt : -4 + 2 * (-1 : ℝ) + 2 * (1 : ℝ) * Real.cos (((m - a : ℕ) : ℝ) * (π / (m : ℝ))) < 0 := by
          linarith
        have habs_pos : 0 < |-4 + 2 * (-1 : ℝ) + 2 * (1 : ℝ) * Real.cos (((m - a : ℕ) : ℝ) * (π / (m : ℝ)))| :=
          abs_pos.mpr (ne_of_lt hlt)
        simp only [Int.cast_one] at hev_pi
        linarith
      · have hne4 : (c : ℝ) + 2 + 2 ≠ 0 := fun h => h4 (by linarith)
        have hpos : 0 < |(c : ℝ) + 2 + 2| := abs_pos.mpr hne4
        linarith
    · have hc0 : (c : ℝ) ≠ 0 := by
        intro hz; rw [hz, abs_zero] at hcR; linarith
      have : |(c : ℝ) + 2 + 2 * ((-1 : ℤ) : ℝ)| = |(c : ℝ)| := by norm_num
      rw [this] at hev
      linarith
  have hcR : (4 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hc
  have hc_add4 : 0 ≤ |(c : ℝ)| + 4 := by linarith
  have hc_sub4 : 0 ≤ |(c : ℝ)| - 4 := by linarith
  have hc_sq16 : 0 ≤ (c : ℝ) ^ 2 - 16 := by nlinarith [sq_abs (c : ℝ)]
  set A : ℝ := (Real.sqrt (|(c : ℝ)| + 4) + Real.sqrt (|(c : ℝ)| - 4)) / (2 * Real.sqrt 2)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hA_ge1 : 1 ≤ A := by
    have hnum : 2 * Real.sqrt 2 ≤ Real.sqrt (|(c : ℝ)| + 4) + Real.sqrt (|(c : ℝ)| - 4) := by
      have h8 : 2 * Real.sqrt 2 ≤ Real.sqrt (|(c : ℝ)| + 4) := by
        have hsq8 : (2 * Real.sqrt 2) ^ 2 ≤ |(c : ℝ)| + 4 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
        exact (Real.le_sqrt (by positivity) hc_add4).mpr hsq8
      have hnn : 0 ≤ Real.sqrt (|(c : ℝ)| - 4) := Real.sqrt_nonneg _
      linarith
    exact (one_le_div (by positivity)).mpr hnum
  have hA_pos : 0 < A := by linarith
  have hAsq : A ^ 2 = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 16)) / 4 := by
    have hmul_sq : Real.sqrt (|(c : ℝ)| + 4) * Real.sqrt (|(c : ℝ)| - 4) =
        Real.sqrt ((c : ℝ) ^ 2 - 16) := by
      rw [← Real.sqrt_mul hc_add4]
      congr 1
      have : |(c : ℝ)| ^ 2 = (c : ℝ) ^ 2 := sq_abs _
      nlinarith
    have hden : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [A, div_pow, hden]
    have h1 : Real.sqrt (|(c : ℝ)| + 4) ^ 2 = |(c : ℝ)| + 4 := Real.sq_sqrt hc_add4
    have h2 : Real.sqrt (|(c : ℝ)| - 4) ^ 2 = |(c : ℝ)| - 4 := Real.sq_sqrt hc_sub4
    calc (Real.sqrt (|(c : ℝ)| + 4) + Real.sqrt (|(c : ℝ)| - 4)) ^ 2 / 8
        = (Real.sqrt (|(c : ℝ)| + 4) ^ 2 + Real.sqrt (|(c : ℝ)| - 4) ^ 2 +
            2 * (Real.sqrt (|(c : ℝ)| + 4) * Real.sqrt (|(c : ℝ)| - 4))) / 8 := by ring
      _ = (|(c : ℝ)| + 4 + (|(c : ℝ)| - 4) + 2 * Real.sqrt ((c : ℝ) ^ 2 - 16)) / 8 := by
            rw [h1, h2, hmul_sq]
      _ = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 16)) / 4 := by ring
  have hAinv_sq : (A⁻¹) ^ 2 = (|(c : ℝ)| - Real.sqrt ((c : ℝ) ^ 2 - 16)) / 4 := by
    have hprod : A ^ 2 * ((|(c : ℝ)| - Real.sqrt ((c : ℝ) ^ 2 - 16)) / 4) = 1 := by
      rw [hAsq]
      have hsq16 : Real.sqrt ((c : ℝ) ^ 2 - 16) ^ 2 = (c : ℝ) ^ 2 - 16 := Real.sq_sqrt hc_sq16
      have habs2 : |(c : ℝ)| ^ 2 = (c : ℝ) ^ 2 := sq_abs _
      nlinarith
    rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_right hprod).symm
  have hsum_sq : A ^ 2 + (A⁻¹) ^ 2 = |(c : ℝ)| / 2 := by
    rw [hAsq, hAinv_sq]; ring
  set σc : ℝ := if (0 : ℤ) ≤ c then 1 else -1
  have hσc : σc = 1 ∨ σc = -1 := by simp only [σc]; split_ifs <;> [left; right] <;> rfl
  have hσc_mul : σc * (c : ℝ) = |(c : ℝ)| := by
    simp only [σc]
    split_ifs with h
    · have hR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg hR, one_mul]
    · push Not at h
      have hR : (c : ℝ) < 0 := by exact_mod_cast h
      rw [abs_of_neg hR]; ring
  set τ₂ : ℝ := σc * (ε : ℝ)
  have hτ₂ : τ₂ = 1 ∨ τ₂ = -1 := by
    rcases hσc with h1 | h1 <;> rcases hε with h2 | h2 <;> simp [τ₂, h1, h2]
  set f₁ : Polynomial ℂ := C (A : ℂ) * X ^ m + C ((σc * A⁻¹ : ℝ) : ℂ)
  set f₂ : Polynomial ℂ := C (A : ℂ) * X ^ (m - a) + C ((τ₂ * A⁻¹ : ℝ) : ℂ)
  have hf₁_mm : mahlerMeasureC f₁ = A := mahlerMeasureC_twoBlock_factor (by omega) hA_ge1 hσc
  have hf₂_mm : mahlerMeasureC f₂ = A := mahlerMeasureC_twoBlock_factor (by omega) hA_ge1 hτ₂
  have hf₁_ne : f₁ ≠ 0 := by
    intro h0; have := hf₁_mm; rw [h0, mahlerMeasureC_zero] at this; linarith
  have hf₂_ne : f₂ ≠ 0 := by
    intro h0; have := hf₂_mm; rw [h0, mahlerMeasureC_zero] at this; linarith
  have hnorm_sum : ∀ θ : ℝ,
      ‖aeval (circleMap 0 1 θ) P‖ =
        ‖f₁.eval (circleMap 0 1 θ)‖ ^ 2 + ‖f₂.eval (circleMap 0 1 θ)‖ ^ 2 := by
    intro θ
    rw [twoBlockPoly_norm_on_circle ha ham (c := c) hε θ,
      norm_sq_twoBlock_factor_circle m (ne_of_gt hA_pos) hσc θ,
      norm_sq_twoBlock_factor_circle (m - a) (ne_of_gt hA_pos) hτ₂ θ,
      hsum_sq]
    have hσc_abs : |σc| = 1 := by rcases hσc with h | h <;> rw [h] <;> norm_num
    have hnn : 0 ≤ |(c : ℝ)| / 2 + 2 * σc * Real.cos ((m : ℝ) * θ) +
        (|(c : ℝ)| / 2 + 2 * τ₂ * Real.cos (((m - a : ℕ) : ℝ) * θ)) := by
      have h1 : -1 ≤ σc * Real.cos ((m : ℝ) * θ) := by
        rcases hσc with h | h <;> rw [h]
        · simpa using Real.neg_one_le_cos _
        · linarith [Real.cos_le_one ((m : ℝ) * θ)]
      have h2 : -1 ≤ τ₂ * Real.cos (((m - a : ℕ) : ℝ) * θ) := by
        rcases hτ₂ with h | h <;> rw [h]
        · simpa using Real.neg_one_le_cos _
        · linarith [Real.cos_le_one (((m - a : ℕ) : ℝ) * θ)]
      linarith
    calc |(c : ℝ) + 2 * Real.cos ((m : ℝ) * θ) +
            2 * (ε : ℝ) * Real.cos (((m - a : ℕ) : ℝ) * θ)|
        = |σc| * |(c : ℝ) + 2 * Real.cos ((m : ℝ) * θ) +
            2 * (ε : ℝ) * Real.cos (((m - a : ℕ) : ℝ) * θ)| := by rw [hσc_abs, one_mul]
      _ = |σc * ((c : ℝ) + 2 * Real.cos ((m : ℝ) * θ) +
            2 * (ε : ℝ) * Real.cos (((m - a : ℕ) : ℝ) * θ))| := (abs_mul _ _).symm
      _ = |(|(c : ℝ)| / 2 + 2 * σc * Real.cos ((m : ℝ) * θ) +
            (|(c : ℝ)| / 2 + 2 * τ₂ * Real.cos (((m - a : ℕ) : ℝ) * θ)))| := by
          congr 1
          simp only [τ₂]
          linear_combination hσc_mul
      _ = |(c : ℝ)| / 2 + 2 * σc * Real.cos ((m : ℝ) * θ) +
            (|(c : ℝ)| / 2 + 2 * τ₂ * Real.cos (((m - a : ℕ) : ℝ) * θ)) := abs_of_nonneg hnn
  -- Apply Jensen's formula + a.e. AM-GM: log ‖P‖ ≥ log 2 + log ‖f₁‖ + log ‖f₂‖
  have hlog_ge : Real.log (2 * A ^ 2) ≤ Real.log (mahlerMeasure P) := by
    rw [log_mahlerMeasure_eq_circleAverage hPne]
    have hj1 := log_mahlerMeasureC_eq_circleAverage hf₁_ne
    have hj2 := log_mahlerMeasureC_eq_circleAverage hf₂_ne
    rw [hf₁_mm] at hj1
    rw [hf₂_mm] at hj2
    have hlog2A2 : Real.log (2 * A ^ 2) =
        circleAverage (fun z : ℂ => Real.log 2 + Real.log ‖f₁.eval z‖ + Real.log ‖f₂.eval z‖) 0 1 := by
      have hint0 : CircleIntegrable (fun _ : ℂ => Real.log (2 : ℝ)) 0 1 := circleIntegrable_const _ 0 1
      have hint1 : CircleIntegrable (fun z : ℂ => Real.log ‖f₁.eval z‖) 0 1 :=
        ((AnalyticOnNhd.eval_polynomial f₁).mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
      have hint2 : CircleIntegrable (fun z : ℂ => Real.log ‖f₂.eval z‖) 0 1 :=
        ((AnalyticOnNhd.eval_polynomial f₂).mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
      have hsum1 : circleAverage ((fun _ : ℂ => Real.log (2 : ℝ)) + fun z : ℂ => Real.log ‖f₁.eval z‖) 0 1 =
          Real.log 2 + Real.log A := by
        rw [circleAverage_add hint0 hint1, circleAverage_const, ← hj1]
      have hsum2 : circleAverage (((fun _ : ℂ => Real.log (2 : ℝ)) + fun z : ℂ => Real.log ‖f₁.eval z‖) +
          fun z : ℂ => Real.log ‖f₂.eval z‖) 0 1 = Real.log 2 + Real.log A + Real.log A := by
        rw [circleAverage_add (hint0.add hint1) hint2, hsum1, ← hj2]
      calc Real.log (2 * A ^ 2)
          = Real.log 2 + Real.log (A ^ 2) := Real.log_mul (by norm_num) (ne_of_gt (pow_pos hA_pos 2))
        _ = Real.log 2 + (Real.log A + Real.log A) := by
            rw [sq, Real.log_mul (ne_of_gt hA_pos) (ne_of_gt hA_pos)]
        _ = Real.log 2 + Real.log A + Real.log A := by ring
        _ = circleAverage (fun z : ℂ => Real.log 2 + Real.log ‖f₁.eval z‖ + Real.log ‖f₂.eval z‖) 0 1 :=
            hsum2.symm
    rw [hlog2A2]
    simp only [Real.circleAverage_def, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hintL : IntervalIntegrable
        (fun θ : ℝ => Real.log 2 + Real.log ‖f₁.eval (circleMap 0 1 θ)‖ +
          Real.log ‖f₂.eval (circleMap 0 1 θ)‖) volume 0 (2 * π) := by
      have h0 : IntervalIntegrable (fun _ : ℝ => Real.log (2 : ℝ)) volume 0 (2 * π) :=
        intervalIntegrable_const
      have h1 : IntervalIntegrable (fun θ : ℝ => Real.log ‖f₁.eval (circleMap 0 1 θ)‖) volume 0 (2 * π) :=
        ((AnalyticOnNhd.eval_polynomial f₁).mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
      have h2 : IntervalIntegrable (fun θ : ℝ => Real.log ‖f₂.eval (circleMap 0 1 θ)‖) volume 0 (2 * π) :=
        ((AnalyticOnNhd.eval_polynomial f₂).mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
      exact (h0.add h1).add h2
    have hintR : IntervalIntegrable
        (fun θ : ℝ => Real.log ‖aeval (circleMap 0 1 θ) P‖) volume 0 (2 * π) := by
      have hmap : (fun θ : ℝ => Real.log ‖aeval (circleMap 0 1 θ) P‖) =
          (fun θ : ℝ => Real.log ‖(P.map (Int.castRingHom ℂ)).eval (circleMap 0 1 θ)‖) := by
        ext θ; simp [Polynomial.aeval_def, Polynomial.eval_map]
      rw [hmap]
      exact ((AnalyticOnNhd.eval_polynomial (P.map (Int.castRingHom ℂ))).mono
        (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
    refine intervalIntegral.integral_mono_ae (by positivity : (0 : ℝ) ≤ 2 * π) hintL hintR ?_
    have hnull : volume {θ : ℝ | f₁.IsRoot (circleMap 0 1 θ) ∨ f₂.IsRoot (circleMap 0 1 θ)} = 0 := by
      have hfin : ({z : ℂ | f₁.IsRoot z} ∪ {z : ℂ | f₂.IsRoot z}).Finite :=
        (Polynomial.finite_setOfPred_isRoot hf₁_ne).union (Polynomial.finite_setOfPred_isRoot hf₂_ne)
      exact (hfin.countable.preimage_circleMap 0 one_ne_zero).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with θ hθ
    simp only [Polynomial.IsRoot.def, not_or] at hθ
    have hn1 : 0 < ‖f₁.eval (circleMap 0 1 θ)‖ := norm_pos_iff.mpr hθ.1
    have hn2 : 0 < ‖f₂.eval (circleMap 0 1 θ)‖ := norm_pos_iff.mpr hθ.2
    rw [hnorm_sum θ]
    have hamgm : 2 * ‖f₁.eval (circleMap 0 1 θ)‖ * ‖f₂.eval (circleMap 0 1 θ)‖ ≤
        ‖f₁.eval (circleMap 0 1 θ)‖ ^ 2 + ‖f₂.eval (circleMap 0 1 θ)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖f₁.eval (circleMap 0 1 θ)‖ - ‖f₂.eval (circleMap 0 1 θ)‖)]
    have hlog_lhs : Real.log 2 + Real.log ‖f₁.eval (circleMap 0 1 θ)‖ +
        Real.log ‖f₂.eval (circleMap 0 1 θ)‖ =
        Real.log (2 * ‖f₁.eval (circleMap 0 1 θ)‖ * ‖f₂.eval (circleMap 0 1 θ)‖) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hn2),
        Real.log_mul (by norm_num) (ne_of_gt hn1)]
    rw [hlog_lhs]
    exact Real.log_le_log (by positivity) hamgm
  have h2A2 : 2 * A ^ 2 = (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 16)) / 2 := by
    rw [hAsq]; ring
  rw [h2A2] at hlog_ge
  have hpos_lhs : 0 < (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 16)) / 2 := by
    have : 0 ≤ Real.sqrt ((c : ℝ) ^ 2 - 16) := Real.sqrt_nonneg _
    linarith
  exact (Real.log_le_log_iff hpos_lhs (mahlerMeasure_pos hPne)).mp hlog_ge

/-- Corollary of Theorem 2B: `2 ≤ M(P_{m,a,c}^{(ε)})` for all `m > a ≥ 1`, `ε ∈ {±1}`, `|c| ≥ 4`. -/
theorem twoBlockPoly_mahlerMeasure_ge_two {m a : ℕ} (ha : 1 ≤ a) (ham : a < m)
    {ε c : ℤ} (hε : ε = 1 ∨ ε = -1) (hc : 4 ≤ |c|) :
    (2 : ℝ) ≤ mahlerMeasure (twoBlockPoly m a ε c) := by
  have h := twoBlockPoly_mahlerMeasure_lower_bound ha ham hε hc
  have hcR : (4 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast hc
  have hnn : 0 ≤ Real.sqrt ((c : ℝ) ^ 2 - 16) := Real.sqrt_nonneg _
  linarith

/-- Exact `c = 2, 2m = 4` cyclotomic factorizations in the two-block family:
`(x^3 - 1)(x - 1) + 2 x^2 = Φ_4 Φ_6` and `(x^3 + 1)(x + 1) + 2 x^2 = Φ_3 Φ_4`. -/
theorem twoBlockPoly_c2_deg4_cyclotomic :
    (twoBlockPoly 2 1 (-1) 2 = cyclotomic 4 ℤ * cyclotomic 6 ℤ ∧
      mahlerMeasure (twoBlockPoly 2 1 (-1) 2) = 1) ∧
    (twoBlockPoly 2 1 1 2 = cyclotomic 3 ℤ * cyclotomic 4 ℤ ∧
      mahlerMeasure (twoBlockPoly 2 1 1 2) = 1) := by
  constructor
  · have hfac : twoBlockPoly 2 1 (-1) 2 = cyclotomic 4 ℤ * cyclotomic 6 ℤ := by
      rw [cyclotomic_four_int, Polynomial.cyclotomic_six]
      unfold twoBlockPoly
      simp only [map_neg, map_one, map_ofNat]
      ring
    refine ⟨hfac, ?_⟩
    rw [hfac, mahlerMeasure_mul, mahlerMeasure_cyclotomic (by norm_num),
      mahlerMeasure_cyclotomic (by norm_num), one_mul]
  · have hfac : twoBlockPoly 2 1 1 2 = cyclotomic 3 ℤ * cyclotomic 4 ℤ := by
      rw [Polynomial.cyclotomic_three, cyclotomic_four_int]
      unfold twoBlockPoly
      simp only [map_one, map_ofNat]
      ring
    refine ⟨hfac, ?_⟩
    rw [hfac, mahlerMeasure_mul, mahlerMeasure_cyclotomic (by norm_num),
      mahlerMeasure_cyclotomic (by norm_num), one_mul]

end LehmerMahler
