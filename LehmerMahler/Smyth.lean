/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LehmerMahler.SmythKernel
public import LehmerMahler.SparsityAndPrefilter

import Mathlib.Tactic

/-!
# LehmerMahler.Smyth

Pure-kernel proof of Smyth's theorem (C. J. Smyth, *On the product of the conjugates
outside the unit circle of an algebraic integer*, Bull. London Math. Soc. 3 (1971),
169–175) in the form `SmythHypothesis` (`Challenge.lean`): every irreducible integer
polynomial `P` (`Irreducible P`) with `P(0) ≠ 0` that is not `± P*` has Mahler measure
at least `θ₀`, the real root of `X³ - X - 1`. Callers of `smyth_theorem : SmythHypothesis`
must supply the `Irreducible P` hypothesis, although the proof below does not use it.

Route (formal power series, no complex analysis):
* If the leading or the constant coefficient is not `±1`, then `M(P) ≥ 2 > θ₀`.
* Otherwise `G := s · P / P*` is an integer power series with `G(0) = 1`, and `G = 1`
  only when `P* = ± P`.
* A complex power series `h` is a *contraction* (`IsContr`) when multiplication by `h`
  does not increase any truncated coefficient energy `∑_{n < N} |[Xⁿ] (h q)|²`.
  Each Blaschke factor `(X - ᾱ)/(1 - α X)` with `|α| ≤ 1`, and each inverse factor with
  `|α| ≥ 1`, is a contraction: this is the finite telescoping identity `telescope`.
* Splitting the roots of `P` at the unit circle (`exists_factor`) gives contractions
  `f`, `g` with `G g = s f` and `|g(0)| · M(P) = 1`. Normalising by a unimodular
  constant and taking coefficientwise real parts (`exists_real_factor`) gives real
  contractions `F = G D` with `D(0) = 1 / M(P)`.
* The finite-dimensional kernel `Smyth.core` (module `SmythKernel`) yields
  `c³ + c² - 1 ≤ 0` for `c = D(0)`, that is `M³ - M - 1 ≥ 0`, hence `M ≥ θ₀`.

The five statements that the package proved from `SmythHypothesis` are restated
without that hypothesis at the end of the file.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace LehmerMahler

namespace Smyth

/-! ### Complex contractions -/

/-- A complex formal power series `h` is a *contraction* if multiplying by `h` does not
increase any truncated coefficient energy. -/
def IsContr (h : PowerSeries ℂ) : Prop :=
  ∀ (q : PowerSeries ℂ) (N : ℕ),
    ∑ n ∈ Finset.range N, Complex.normSq (PowerSeries.coeff n (h * q))
      ≤ ∑ n ∈ Finset.range N, Complex.normSq (PowerSeries.coeff n q)

theorem isContr_one : IsContr 1 := fun q N => le_of_eq (by rw [one_mul])

theorem IsContr.mul {h₁ h₂ : PowerSeries ℂ} (H₁ : IsContr h₁) (H₂ : IsContr h₂) :
    IsContr (h₁ * h₂) := by
  intro q N
  rw [mul_assoc]
  exact (H₁ (h₂ * q) N).trans (H₂ q N)

theorem isContr_C {a : ℂ} (ha : ‖a‖ ≤ 1) : IsContr (PowerSeries.C a) := by
  intro q N
  have ha' : Complex.normSq a ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha)
      (by linarith [norm_nonneg a] : (0 : ℝ) ≤ 1 + ‖a‖)]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [PowerSeries.coeff_C_mul, Complex.normSq_mul]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) ha'

/-! ### Coefficients of the two linear factors -/

theorem coeff_zero_num (α : ℂ) (w : PowerSeries ℂ) :
    PowerSeries.coeff 0 ((PowerSeries.X - PowerSeries.C (conj α)) * w)
      = -(conj α * PowerSeries.coeff 0 w) := by
  rw [sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul, zero_sub]

theorem coeff_succ_num (α : ℂ) (w : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((PowerSeries.X - PowerSeries.C (conj α)) * w)
      = PowerSeries.coeff n w - conj α * PowerSeries.coeff (n + 1) w := by
  rw [sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]

theorem coeff_zero_den (α : ℂ) (w : PowerSeries ℂ) :
    PowerSeries.coeff 0 ((1 - PowerSeries.C α * PowerSeries.X) * w)
      = PowerSeries.coeff 0 w := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]

theorem coeff_succ_den (α : ℂ) (w : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.C α * PowerSeries.X) * w)
      = PowerSeries.coeff (n + 1) w - α * PowerSeries.coeff n w := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul]

theorem constantCoeff_den (α : ℂ) :
    PowerSeries.constantCoeff (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ) = 1 := by
  rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero]

theorem constantCoeff_num (α : ℂ) :
    PowerSeries.constantCoeff (PowerSeries.X - PowerSeries.C (conj α) : PowerSeries ℂ)
      = -conj α := by
  rw [map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub]

/-! ### The telescoping identity -/

/-- The pointwise identity behind the telescoping sum. -/
theorem normSq_tele (α x y : ℂ) :
    Complex.normSq (x - conj α * y) + Complex.normSq y + Complex.normSq α * Complex.normSq x
      = Complex.normSq (y - α * x) + Complex.normSq α * Complex.normSq y
        + Complex.normSq x := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Truncated energies of `(X - ᾱ) w` and `(1 - α X) w` differ by an explicit boundary
term. No sign condition on `|α|` is needed. -/
theorem telescope (α : ℂ) (w : PowerSeries ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
        Complex.normSq
          (PowerSeries.coeff n ((PowerSeries.X - PowerSeries.C (conj α)) * w))
      + Complex.normSq (PowerSeries.coeff N w)
    = ∑ n ∈ Finset.range (N + 1),
        Complex.normSq
          (PowerSeries.coeff n ((1 - PowerSeries.C α * PowerSeries.X) * w))
      + Complex.normSq α * Complex.normSq (PowerSeries.coeff N w) := by
  induction N with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, coeff_zero_num, coeff_zero_den,
      Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_conj]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1), coeff_succ_num,
      coeff_succ_den]
    have h := normSq_tele α (PowerSeries.coeff N w) (PowerSeries.coeff (N + 1) w)
    linarith

/-! ### Blaschke factors are contractions -/

theorem isContr_blaschke {α : ℂ} (hα : ‖α‖ ≤ 1) :
    IsContr ((PowerSeries.X - PowerSeries.C (conj α))
      * (1 - PowerSeries.C α * PowerSeries.X)⁻¹) := by
  intro q N
  have hα' : Complex.normSq α ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hα)
      (by linarith [norm_nonneg α] : (0 : ℝ) ≤ 1 + ‖α‖)]
  have h0 : PowerSeries.constantCoeff
      (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
    rw [constantCoeff_den]
    exact one_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : PowerSeries ℂ,
      w = (1 - PowerSeries.C α * PowerSeries.X)⁻¹ * q := ⟨_, rfl⟩
  have hden : (1 - PowerSeries.C α * PowerSeries.X) * w = q := by
    rw [hw, ← mul_assoc, PowerSeries.mul_inv_cancel _ h0, one_mul]
  have hnum : (PowerSeries.X - PowerSeries.C (conj α))
      * (1 - PowerSeries.C α * PowerSeries.X)⁻¹ * q
      = (PowerSeries.X - PowerSeries.C (conj α)) * w := by
    rw [hw, mul_assoc]
  rw [hnum]
  rcases N with _ | M
  · simp
  · have ht := telescope α w M
    rw [hden] at ht
    have hb := mul_le_of_le_one_left (Complex.normSq_nonneg (PowerSeries.coeff M w)) hα'
    linarith

theorem isContr_blaschke_inv {α : ℂ} (hα : 1 ≤ ‖α‖) :
    IsContr ((1 - PowerSeries.C α * PowerSeries.X)
      * (PowerSeries.X - PowerSeries.C (conj α))⁻¹) := by
  intro q N
  have hα' : 1 ≤ Complex.normSq α := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hα)
      (by linarith [norm_nonneg α] : (0 : ℝ) ≤ ‖α‖ + 1)]
  have hne : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have h0 : PowerSeries.constantCoeff
      (PowerSeries.X - PowerSeries.C (conj α) : PowerSeries ℂ) ≠ 0 := by
    rw [constantCoeff_num, neg_ne_zero]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hne
  obtain ⟨w, hw⟩ : ∃ w : PowerSeries ℂ,
      w = (PowerSeries.X - PowerSeries.C (conj α))⁻¹ * q := ⟨_, rfl⟩
  have hnum : (PowerSeries.X - PowerSeries.C (conj α)) * w = q := by
    rw [hw, ← mul_assoc, PowerSeries.mul_inv_cancel _ h0, one_mul]
  have hden : (1 - PowerSeries.C α * PowerSeries.X)
      * (PowerSeries.X - PowerSeries.C (conj α))⁻¹ * q
      = (1 - PowerSeries.C α * PowerSeries.X) * w := by
    rw [hw, mul_assoc]
  rw [hden]
  rcases N with _ | M
  · simp
  · have ht := telescope α w M
    rw [hnum] at ht
    have hb := le_mul_of_one_le_left (Complex.normSq_nonneg (PowerSeries.coeff M w)) hα'
    linarith

/-! ### Splitting the roots at the unit circle -/

theorem factor_step_le {A : Type*} [CommRing A] {n d di N D f g : A} (hdi : di * d = 1)
    (hfg : N * g = f * D) : n * N * g = n * di * f * (d * D) := by
  calc n * N * g = n * (N * g) := by ring
    _ = n * (f * D) := by rw [hfg]
    _ = n * (di * d) * (f * D) := by rw [hdi, mul_one]
    _ = n * di * f * (d * D) := by ring

theorem factor_step_gt {A : Type*} [CommRing A] {n d ni N D f g : A} (hni : n * ni = 1)
    (hfg : N * g = f * D) : n * N * (d * ni * g) = f * (d * D) := by
  calc n * N * (d * ni * g) = (n * ni) * d * (N * g) := by ring
    _ = d * (f * D) := by rw [hni, one_mul, hfg]
    _ = f * (d * D) := by ring

/-- For any multiset of complex numbers `R` there are contractions `f`, `g` with
`∏ (X - ᾱ) · g = f · ∏ (1 - α X)` and `|g(0)| · ∏ max(1, |α|) = 1`. -/
theorem exists_factor (R : Multiset ℂ) :
    ∃ f g : PowerSeries ℂ, IsContr f ∧ IsContr g ∧
      (R.map fun α : ℂ => (PowerSeries.X - PowerSeries.C (conj α) : PowerSeries ℂ)).prod * g
        = f * (R.map fun α : ℂ =>
            (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ)).prod ∧
      ‖PowerSeries.constantCoeff g‖ * (R.map fun α : ℂ => max (1 : ℝ) ‖α‖).prod = 1 := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨1, 1, isContr_one, isContr_one, by simp, by simp⟩
  | cons α S ih =>
    obtain ⟨f, g, hf, hg, hfg, hc⟩ := ih
    simp only [Multiset.map_cons, Multiset.prod_cons]
    by_cases hα : ‖α‖ ≤ 1
    · have h0 : PowerSeries.constantCoeff
          (1 - PowerSeries.C α * PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
        rw [constantCoeff_den]
        exact one_ne_zero
      refine ⟨(PowerSeries.X - PowerSeries.C (conj α))
          * (1 - PowerSeries.C α * PowerSeries.X)⁻¹ * f,
        g, (isContr_blaschke hα).mul hf, hg, ?_, ?_⟩
      · exact factor_step_le (PowerSeries.inv_mul_cancel _ h0) hfg
      · rw [max_eq_left hα, one_mul]
        exact hc
    · have hα1 : 1 ≤ ‖α‖ := le_of_lt (not_le.mp hα)
      have hne : α ≠ 0 := by
        intro h
        rw [h, norm_zero] at hα1
        linarith
      have hne' : ‖α‖ ≠ 0 := by
        intro h
        rw [h] at hα1
        linarith
      have h0 : PowerSeries.constantCoeff
          (PowerSeries.X - PowerSeries.C (conj α) : PowerSeries ℂ) ≠ 0 := by
        rw [constantCoeff_num, neg_ne_zero]
        exact (map_ne_zero (starRingEnd ℂ)).mpr hne
      refine ⟨f, (1 - PowerSeries.C α * PowerSeries.X)
          * (PowerSeries.X - PowerSeries.C (conj α))⁻¹ * g,
        hf, (isContr_blaschke_inv hα1).mul hg, ?_, ?_⟩
      · exact factor_step_gt (PowerSeries.mul_inv_cancel _ h0) hfg
      · have hcc : PowerSeries.constantCoeff ((1 - PowerSeries.C α * PowerSeries.X)
            * (PowerSeries.X - PowerSeries.C (conj α))⁻¹ * g)
            = (-(conj α))⁻¹ * PowerSeries.constantCoeff g := by
          rw [map_mul, map_mul, PowerSeries.constantCoeff_inv, constantCoeff_den,
            constantCoeff_num, one_mul]
        rw [hcc, norm_mul, norm_inv, norm_neg, Complex.norm_conj, max_eq_right hα1]
        calc ‖α‖⁻¹ * ‖PowerSeries.constantCoeff g‖
              * (‖α‖ * (S.map fun α : ℂ => max (1 : ℝ) ‖α‖).prod)
            = (‖α‖⁻¹ * ‖α‖) * (‖PowerSeries.constantCoeff g‖
              * (S.map fun α : ℂ => max (1 : ℝ) ‖α‖).prod) := by ring
          _ = 1 := by rw [inv_mul_cancel₀ hne', one_mul, hc]

/-! ### Real parts -/

/-- Coefficientwise real part of a complex power series. -/
noncomputable def reSeries (h : PowerSeries ℂ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (PowerSeries.coeff n h).re

theorem coeff_reSeries (n : ℕ) (h : PowerSeries ℂ) :
    PowerSeries.coeff n (reSeries h) = (PowerSeries.coeff n h).re := by
  rw [reSeries, PowerSeries.coeff_mk]

theorem constantCoeff_reSeries (h : PowerSeries ℂ) :
    PowerSeries.constantCoeff (reSeries h) = (PowerSeries.constantCoeff h).re := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_reSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- The real part of a complex contraction is a real contraction. -/
theorem IsContr.re {h : PowerSeries ℂ} (hh : IsContr h) : IsContrR (reSeries h) := by
  intro q N
  have key : ∀ n, PowerSeries.coeff n (reSeries h * q)
      = (PowerSeries.coeff n (h * PowerSeries.map Complex.ofRealHom q)).re := by
    intro n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_reSeries, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe,
      Complex.re_mul_ofReal]
  have e2 : ∀ n, Complex.normSq (PowerSeries.coeff n (PowerSeries.map Complex.ofRealHom q))
      = (PowerSeries.coeff n q) ^ 2 := by
    intro n
    rw [PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, Complex.normSq_ofReal, sq]
  calc ∑ n ∈ Finset.range N, (PowerSeries.coeff n (reSeries h * q)) ^ 2
      ≤ ∑ n ∈ Finset.range N,
          Complex.normSq (PowerSeries.coeff n (h * PowerSeries.map Complex.ofRealHom q)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [key, Complex.normSq_apply]
        nlinarith [mul_self_nonneg
          (PowerSeries.coeff n (h * PowerSeries.map Complex.ofRealHom q)).im]
    _ ≤ ∑ n ∈ Finset.range N,
          Complex.normSq (PowerSeries.coeff n (PowerSeries.map Complex.ofRealHom q)) :=
        hh _ N
    _ = ∑ n ∈ Finset.range N, (PowerSeries.coeff n q) ^ 2 := by simp only [e2]

theorem reSeries_intMap_mul (G : PowerSeries ℤ) (g : PowerSeries ℂ) :
    reSeries (PowerSeries.map (Int.castRingHom ℂ) G * g)
      = PowerSeries.map (Int.castRingHom ℝ) G * reSeries g := by
  ext n
  rw [coeff_reSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [coeff_reSeries, PowerSeries.coeff_map, eq_intCast, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]

/-! ### Polynomial side -/

theorem reverse_X_sub_C (a : ℂ) :
    (Polynomial.X - Polynomial.C a : Polynomial ℂ).reverse
      = 1 - Polynomial.C a * Polynomial.X := by
  have hd : (Polynomial.X - Polynomial.C a : Polynomial ℂ).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C a
  ext i
  rcases i with _ | _ | i
  · simp [Polynomial.coeff_reverse, hd, Polynomial.coeff_one]
  · simp [Polynomial.coeff_reverse, hd, Polynomial.coeff_one]
  · have hgt : 1 < i + 2 := by omega
    rw [Polynomial.coeff_reverse, hd, Polynomial.revAt_eq_self_of_lt hgt]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]

theorem reverse_prod_X_sub_C (R : Multiset ℂ) :
    ((R.map fun a : ℂ => (Polynomial.X - Polynomial.C a : Polynomial ℂ)).prod).reverse
      = (R.map fun a : ℂ => (1 - Polynomial.C a * Polynomial.X : Polynomial ℂ)).prod := by
  induction R using Multiset.induction_on with
  | empty =>
    have h1 : (1 : Polynomial ℂ).reverse = 1 := by simpa using Polynomial.reverse_C (1 : ℂ)
    simp [h1]
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, ih,
      reverse_X_sub_C]

theorem coe_prod_num (R : Multiset ℂ) :
    (((R.map fun a : ℂ => (Polynomial.X - Polynomial.C (conj a) : Polynomial ℂ)).prod
        : Polynomial ℂ) : PowerSeries ℂ)
      = (R.map fun a : ℂ => (PowerSeries.X - PowerSeries.C (conj a) : PowerSeries ℂ)).prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_X, Polynomial.coe_C, ih]

theorem coe_prod_den (R : Multiset ℂ) :
    (((R.map fun a : ℂ => (1 - Polynomial.C a * Polynomial.X : Polynomial ℂ)).prod
        : Polynomial ℂ) : PowerSeries ℂ)
      = (R.map fun a : ℂ =>
          (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)).prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C, ih]

theorem two_le_abs_cast {z : ℤ} (hz : z ≠ 0) (h : ¬ (z = 1 ∨ z = -1)) :
    (2 : ℝ) ≤ |(z : ℝ)| := by
  have hz2 : (2 : ℤ) ≤ |z| := by
    by_contra hlt
    apply h
    have h1 : |z| < 2 := not_le.mp hlt
    rw [abs_lt] at h1
    omega
  exact_mod_cast hz2

/-! ### From the integer quotient to a real factorisation -/

/-- If `P` has leading coefficient `±1` and `G · P* = s · P` as integer power series with
`s = ±1`, then `G = F / D` with real contractions `F`, `D` and `D(0) · M(P) = 1`. -/
theorem exists_real_factor (P : Polynomial ℤ)
    (hlc : P.leadingCoeff = 1 ∨ P.leadingCoeff = -1)
    {G : PowerSeries ℤ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hGQ : G * ((P.reverse : Polynomial ℤ) : PowerSeries ℤ)
      = PowerSeries.C s * ((P : Polynomial ℤ) : PowerSeries ℤ)) :
    ∃ F D : PowerSeries ℝ, IsContrR F ∧ IsContrR D ∧
      F = PowerSeries.map (Int.castRingHom ℝ) G * D ∧
      0 < PowerSeries.constantCoeff D ∧
      PowerSeries.constantCoeff D * mahlerMeasure P = 1 := by
  obtain ⟨Pc, hPc⟩ : ∃ Pc : Polynomial ℂ, Pc = P.map (Int.castRingHom ℂ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = ((P.leadingCoeff : ℤ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨sc, hsc⟩ : ∃ sc : ℂ, sc = ((s : ℤ) : ℂ) := ⟨_, rfl⟩
  have hlcC : Pc.leadingCoeff = e := by
    rw [hPc, he,
      Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective P,
      eq_intCast]
  have hen : ‖e‖ = 1 := by
    rcases hlc with h | h <;> rw [he, h] <;> simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at hen
    exact zero_ne_one hen
  have hec : conj e = e := by
    rw [he]
    exact map_intCast (starRingEnd ℂ) _
  have hscn : ‖sc‖ = 1 := by
    rcases hs with h | h <;> rw [hsc, h] <;> simp
  -- factorisations of `Pc` and of its reverse
  have hfac : Pc = Polynomial.C e * (Pc.roots.map fun a : ℂ =>
      (Polynomial.X - Polynomial.C a : Polynomial ℂ)).prod := by
    have h := mahlerMeasureC_prod_linear Pc
    rw [hlcC] at h
    exact h
  have hmapconj : Pc.map (starRingEnd ℂ) = Pc := by
    rw [hPc, Polynomial.map_map,
      RingHom.ext_int ((starRingEnd ℂ).comp (Int.castRingHom ℂ)) (Int.castRingHom ℂ)]
  have hconj : Pc = Polynomial.C e * (Pc.roots.map fun a : ℂ =>
      (Polynomial.X - Polynomial.C (conj a) : Polynomial ℂ)).prod := by
    calc Pc = Pc.map (starRingEnd ℂ) := hmapconj.symm
      _ = (Polynomial.C e * (Pc.roots.map fun a : ℂ =>
            (Polynomial.X - Polynomial.C a : Polynomial ℂ)).prod).map (starRingEnd ℂ) :=
          congrArg (Polynomial.map (starRingEnd ℂ)) hfac
      _ = Polynomial.C e * (Pc.roots.map fun a : ℂ =>
            (Polynomial.X - Polynomial.C (conj a) : Polynomial ℂ)).prod := by
          rw [Polynomial.map_mul, Polynomial.map_C, hec, Polynomial.map_multiset_prod,
            Multiset.map_map]
          refine congrArg (fun m : Multiset (Polynomial ℂ) => Polynomial.C e * m.prod) ?_
          refine Multiset.map_congr rfl fun r _ => ?_
          simp [Function.comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hrev : Pc.reverse = Polynomial.C e * (Pc.roots.map fun a : ℂ =>
      (1 - Polynomial.C a * Polynomial.X : Polynomial ℂ)).prod := by
    have h := congrArg Polynomial.reverse hfac
    rw [Polynomial.reverse_mul_of_domain, Polynomial.reverse_C, reverse_prod_X_sub_C] at h
    exact h
  have hPcS : ((Pc : Polynomial ℂ) : PowerSeries ℂ) = PowerSeries.C e *
      (Pc.roots.map fun a : ℂ =>
        (PowerSeries.X - PowerSeries.C (conj a) : PowerSeries ℂ)).prod := by
    calc ((Pc : Polynomial ℂ) : PowerSeries ℂ)
        = ((Polynomial.C e * (Pc.roots.map fun a : ℂ =>
            (Polynomial.X - Polynomial.C (conj a) : Polynomial ℂ)).prod : Polynomial ℂ)
              : PowerSeries ℂ) :=
          congrArg (fun p : Polynomial ℂ => (p : PowerSeries ℂ)) hconj
      _ = _ := by rw [Polynomial.coe_mul, Polynomial.coe_C, coe_prod_num]
  have hPcRevS : ((Pc.reverse : Polynomial ℂ) : PowerSeries ℂ) = PowerSeries.C e *
      (Pc.roots.map fun a : ℂ =>
        (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)).prod := by
    rw [hrev, Polynomial.coe_mul, Polynomial.coe_C, coe_prod_den]
  -- the integer identity, read over `ℂ`
  have hGQc : PowerSeries.map (Int.castRingHom ℂ) G
        * ((Pc.reverse : Polynomial ℂ) : PowerSeries ℂ)
      = PowerSeries.C sc * ((Pc : Polynomial ℂ) : PowerSeries ℂ) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hGQ
    rw [map_mul, map_mul, PowerSeries.map_C, ← Polynomial.polynomial_map_coe,
      ← Polynomial.polynomial_map_coe, eq_intCast] at h
    have hr : (P.map (Int.castRingHom ℂ)).reverse = (P.reverse).map (Int.castRingHom ℂ) :=
      recipPoly_map_eq (Int.castRingHom ℂ) Int.cast_injective P
    rw [hPc, hr, hsc]
    exact h
  obtain ⟨f, g, hf, hg, hfg, hc⟩ := exists_factor Pc.roots
  have hrev0 : ((Pc.reverse : Polynomial ℂ) : PowerSeries ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg PowerSeries.constantCoeff h
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, hlcC, map_zero] at h1
    exact he0 h1
  have hkey : PowerSeries.map (Int.castRingHom ℂ) G * g = PowerSeries.C sc * f := by
    apply mul_right_cancel₀ hrev0
    calc PowerSeries.map (Int.castRingHom ℂ) G * g
            * ((Pc.reverse : Polynomial ℂ) : PowerSeries ℂ)
        = (PowerSeries.map (Int.castRingHom ℂ) G
            * ((Pc.reverse : Polynomial ℂ) : PowerSeries ℂ)) * g := by ring
      _ = PowerSeries.C sc * ((Pc : Polynomial ℂ) : PowerSeries ℂ) * g := by rw [hGQc]
      _ = PowerSeries.C sc * PowerSeries.C e
            * ((Pc.roots.map fun a : ℂ =>
              (PowerSeries.X - PowerSeries.C (conj a) : PowerSeries ℂ)).prod * g) := by
          rw [hPcS]
          ring
      _ = PowerSeries.C sc * PowerSeries.C e
            * (f * (Pc.roots.map fun a : ℂ =>
              (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)).prod) := by rw [hfg]
      _ = PowerSeries.C sc * f * ((Pc.reverse : Polynomial ℂ) : PowerSeries ℂ) := by
          rw [hPcRevS]
          ring
  -- the Mahler measure in terms of the complex roots
  have hM : mahlerMeasure P = (Pc.roots.map fun r : ℂ => max (1 : ℝ) ‖r‖).prod := by
    rw [mahlerMeasure_eq_mahlerMeasureC P, ← hPc, mahlerMeasureC, hlcC, hen, one_mul]
  obtain ⟨g0, hg0⟩ : ∃ g0 : ℂ, g0 = PowerSeries.constantCoeff g := ⟨_, rfl⟩
  rw [← hg0, ← hM] at hc
  have hg0ne : ‖g0‖ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hc
    exact zero_ne_one hc
  have hg0pos : 0 < ‖g0‖ := lt_of_le_of_ne (norm_nonneg g0) (Ne.symm hg0ne)
  -- normalise by a unimodular constant so that the constant term of `g` is real positive
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = conj g0 * ((‖g0‖⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_mul, Complex.norm_conj, Complex.norm_real, norm_inv, norm_norm,
      mul_inv_cancel₀ hg0ne]
  have hug : u * g0 = ((‖g0‖ : ℝ) : ℂ) := by
    have hne : ((‖g0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg0ne
    calc u * g0 = (conj g0 * g0) * ((‖g0‖⁻¹ : ℝ) : ℂ) := by rw [hu]; ring
      _ = ((‖g0‖ : ℝ) : ℂ) ^ 2 * ((‖g0‖ : ℝ) : ℂ)⁻¹ := by
          rw [Complex.conj_mul', Complex.ofReal_inv]
      _ = ((‖g0‖ : ℝ) : ℂ) := by rw [sq, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hg' : IsContr (PowerSeries.C u * g) := (isContr_C (le_of_eq hun)).mul hg
  have hf' : IsContr (PowerSeries.C (u * sc) * f) :=
    (isContr_C (le_of_eq (by rw [norm_mul, hun, hscn, one_mul]))).mul hf
  have hkey' : PowerSeries.map (Int.castRingHom ℂ) G * (PowerSeries.C u * g)
      = PowerSeries.C (u * sc) * f := by
    calc PowerSeries.map (Int.castRingHom ℂ) G * (PowerSeries.C u * g)
        = PowerSeries.C u * (PowerSeries.map (Int.castRingHom ℂ) G * g) := by ring
      _ = PowerSeries.C u * (PowerSeries.C sc * f) := by rw [hkey]
      _ = PowerSeries.C (u * sc) * f := by rw [map_mul, mul_assoc]
  have hD0 : PowerSeries.constantCoeff (reSeries (PowerSeries.C u * g)) = ‖g0‖ := by
    rw [constantCoeff_reSeries, map_mul, PowerSeries.constantCoeff_C, ← hg0, hug,
      Complex.ofReal_re]
  refine ⟨reSeries (PowerSeries.C (u * sc) * f), reSeries (PowerSeries.C u * g),
    hf'.re, hg'.re, ?_, ?_, ?_⟩
  · rw [← reSeries_intMap_mul, hkey']
  · rw [hD0]
    exact hg0pos
  · rw [hD0]
    exact hc

/-! ### The bound when both end coefficients are units -/

theorem bound_of_unit_ends {P : Polynomial ℤ}
    (hlc : P.leadingCoeff = 1 ∨ P.leadingCoeff = -1)
    (h0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1) (hns : ¬ IsSignedSelfRecip P) :
    theta0 ≤ mahlerMeasure P := by
  have hP : P ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at h0
    rcases h0 with h0 | h0 <;> omega
  obtain ⟨εu, hεu⟩ := Int.isUnit_iff.mpr hlc
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = P.leadingCoeff * P.coeff 0 := ⟨_, rfl⟩
  have hs' : s = 1 ∨ s = -1 := by
    rcases hlc with hl | hl <;> rcases h0 with hz | hz <;> rw [hs, hl, hz] <;> simp
  have hQ0 : PowerSeries.constantCoeff ((P.reverse : Polynomial ℤ) : PowerSeries ℤ)
      = ↑εu := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, hεu]
  obtain ⟨G, hG⟩ : ∃ G : PowerSeries ℤ,
      G = PowerSeries.C s * ((P : Polynomial ℤ) : PowerSeries ℤ)
        * PowerSeries.invOfUnit ((P.reverse : Polynomial ℤ) : PowerSeries ℤ) εu := ⟨_, rfl⟩
  have hGQ : G * ((P.reverse : Polynomial ℤ) : PowerSeries ℤ)
      = PowerSeries.C s * ((P : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [hG, mul_assoc, PowerSeries.invOfUnit_mul _ εu hQ0, mul_one]
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    have h := congrArg PowerSeries.constantCoeff hGQ
    rw [map_mul, map_mul, PowerSeries.constantCoeff_C, Polynomial.constantCoeff_coe,
      Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, hs] at h
    rcases hlc with hl | hl <;> rcases h0 with hz | hz <;> rw [hl, hz] at h <;> linarith
  have hG1 : G ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hGQ
    have h2 : P.reverse = Polynomial.C s * P := by
      apply Polynomial.coe_inj.mp
      rw [hGQ, Polynomial.coe_mul, Polynomial.coe_C]
    rcases hs' with h3 | h3
    · refine hns (Or.inl ?_)
      show P.reverse = P
      rw [h2, h3, map_one, one_mul]
    · refine hns (Or.inr ?_)
      show P.reverse = -P
      rw [h2, h3, map_neg, map_one, neg_one_mul]
  obtain ⟨F, D, hF, hD, hFGD, hc, hcM⟩ := exists_real_factor P hlc hs' hGQ
  have hcore := core hF hD hG0 hG1 hFGD hc
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = PowerSeries.constantCoeff D := ⟨_, rfl⟩
  rw [← hcdef] at hcore hcM
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = mahlerMeasure P := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    rw [hMdef]
    exact mahlerMeasure_ge_one hP
  rw [← hMdef] at hcM ⊢
  have hM3 : (0 : ℝ) ≤ M ^ 3 := pow_nonneg (by linarith) 3
  have h3 : M ^ 3 * (c ^ 3 + c ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM3 hcore
  have e3 : M ^ 3 * (c ^ 3 + c ^ 2 - 1) = (c * M) ^ 3 + (c * M) ^ 2 * M - M ^ 3 := by ring
  rw [e3, hcM] at h3
  obtain ⟨r, hlo, _, hr, hθ⟩ := plasticPoly_mahlerMeasure_bracket
  rw [hθ]
  by_contra hlt
  have hlt' : M < r := not_le.mp hlt
  have hr0 : (0 : ℝ) < r := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hq : (0 : ℝ) < r ^ 2 + r * M + M ^ 2 - 1 := by
    nlinarith [mul_pos hr0 hM0, sq_nonneg r, sq_nonneg (M - 1)]
  nlinarith [mul_pos (sub_pos.mpr hlt') hq]

end Smyth

/-! ### Smyth's theorem and the unconditional corollaries -/

/-- **Smyth's theorem** (Smyth 1971): the package hypothesis `SmythHypothesis` holds.
Irreducibility is not used. -/
theorem smyth_theorem : SmythHypothesis := by
  intro P _ h0 hns
  have hP : P ≠ 0 := fun h => h0 (by rw [h, Polynomial.coeff_zero])
  by_cases hlc : P.leadingCoeff = 1 ∨ P.leadingCoeff = -1
  · by_cases hc0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1
    · exact Smyth.bound_of_unit_ends hlc hc0 hns
    · have h2 := Smyth.two_le_abs_cast h0 hc0
      have h3 := mahlerMeasure_ge_constCoeff h0
      have h4 := theta0_lt_hi
      linarith
  · have h2 := Smyth.two_le_abs_cast (Polynomial.leadingCoeff_ne_zero.mpr hP) hlc
    have h3 := mahlerMeasure_ge_leadingCoeff P
    have h4 := theta0_lt_hi
    linarith

section Unconditional

open Polynomial

/-- `trinomial_mahlerMeasure_barrier` with `SmythHypothesis` discharged. -/
theorem trinomial_mahlerMeasure_barrier_unconditional
    {a d : ℕ} (ha : 0 < a) (had : a < d)
    {a_d c a_0 : ℤ} (had_ne : a_d ≠ 0) (hc : c ≠ 0) (ha0_ne : a_0 ≠ 0) :
    let P : Polynomial ℤ := C a_d * X ^ d + C c * X ^ a + C a_0
    mahlerMeasure P = 1 ∨ theta0 ≤ mahlerMeasure P :=
  trinomial_mahlerMeasure_barrier smyth_theorem ha had had_ne hc ha0_ne

/-- `quadrinomial_equal_inner_barrier` with `SmythHypothesis` discharged. -/
theorem quadrinomial_equal_inner_barrier_unconditional
    {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₁ σ η : ℤ} (hc₁ : c₁ ≠ 0) (hσ : σ * σ = 1) (hη : η * η = 1)
    (hnot : ¬ (a + b = d ∧ σ = η)) :
    let P : Polynomial ℤ := X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ
    1 < mahlerMeasure P ∧ theta0 ≤ mahlerMeasure P :=
  quadrinomial_equal_inner_barrier smyth_theorem ha hab hbd hc₁ hσ hη hnot

/-- `quadrinomial_height1_barrier` with `SmythHypothesis` discharged. -/
theorem quadrinomial_height1_barrier_unconditional
    {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₂ c₁ σ : ℤ} (hc₂ : c₂ * c₂ = 1) (hc₁ : c₁ * c₁ = 1) (hσ : σ * σ = 1) :
    let P : Polynomial ℤ := X ^ d + C c₂ * X ^ b + C c₁ * X ^ a + C σ
    mahlerMeasure P = 1 ∨ theta0 ≤ mahlerMeasure P :=
  quadrinomial_height1_barrier smyth_theorem ha hab hbd hc₂ hc₁ hσ

/-- `self_inversive_below_theta0` with `SmythHypothesis` discharged. -/
theorem self_inversive_below_theta0_unconditional
    {P : Polynomial ℤ} (hmon : P.Monic) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hP0 : P.coeff 0 = σ) (hMlt : mahlerMeasure P < theta0) :
    recipPoly P = C σ * P :=
  self_inversive_below_theta0 smyth_theorem hmon hσ hP0 hMlt

/-- `prefilter_gcd_sound` with `SmythHypothesis` discharged. -/
theorem prefilter_gcd_sound_unconditional
    {P : Polynomial ℤ} (hmon : P.Monic) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hP0 : P.coeff 0 = σ) (hMlt : mahlerMeasure P < theta0) :
    let Q : Polynomial ℤ := C σ * P - recipPoly P
    Q = 0 :=
  prefilter_gcd_sound smyth_theorem hmon hσ hP0 hMlt

end Unconditional

end LehmerMahler
