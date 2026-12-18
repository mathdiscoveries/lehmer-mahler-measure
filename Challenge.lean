/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.Compact

/-!
# Palomar Challenge: Lehmer Mahler Measure Sparsity Barriers, Mod-8 Salem Congruences, & Universal `d = 12` Continuous-LP Collapse

Standalone specification for the 65 compared theorems of `LehmerMahler` (`comparator.json`):
- 37 pure-term, tactic-free definitions matching `LehmerMahler` identically.
- All 65 compared theorems covering Lemma 1.1, Theorem 1A, Theorem 1B, Lemma 1.2,
  Proposition 1C witnesses, Theorem 2A, Theorem 2B, Theorem 3A, Theorem 3B (including
  the single-copy `N = 1` degree bounds at `B = 1, 2, 4, 6, 8`), Theorem 3C, Smyth's
  theorem (`smyth_theorem : SmythHypothesis`), and the five restatements of the
  `SmythHypothesis`-conditional theorems without that hypothesis,
  with `sorry` stubs only in theorem bodies.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped Polynomial BigOperators ComplexConjugate Real
open Polynomial Complex MeasureTheory Real

namespace LehmerMahler

/-! ## Public Definitions (Tactic-Free Pure Term Mode) -/

noncomputable def recipPoly (P : Polynomial ℤ) : Polynomial ℤ :=
  P.reverse

def IsSelfRecip (P : Polynomial ℤ) : Prop :=
  recipPoly P = P

def IsSignedSelfRecip (P : Polynomial ℤ) : Prop :=
  recipPoly P = P ∨ recipPoly P = -P

noncomputable def recipFromTrace (m : ℕ) (Q : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (m + 1), C (Q.coeff j) * X ^ (m - j) * (X ^ 2 + 1) ^ j

noncomputable def tracePolyAux : ℕ → Polynomial ℤ → Polynomial ℤ
  | 0, P => C (P.coeff 0)
  | m + 1, P =>
    let c := P.coeff (2 * (m + 1))
    C c * X ^ (m + 1) + tracePolyAux m ((P - C c * (X ^ 2 + 1) ^ (m + 1)).divX)

noncomputable def tracePoly (P : Polynomial ℤ) : Polynomial ℤ :=
  tracePolyAux (P.natDegree / 2) P

noncomputable def mahlerMeasureC (P : Polynomial ℂ) : ℝ :=
  ‖P.leadingCoeff‖ * (P.roots.map fun r : ℂ => max (1 : ℝ) ‖r‖).prod

noncomputable def mahlerMeasure (P : Polynomial ℤ) : ℝ :=
  |(P.leadingCoeff : ℝ)| * ((P.aroots ℂ).map fun r : ℂ => max (1 : ℝ) ‖r‖).prod

noncomputable def plasticPoly : Polynomial ℤ :=
  X ^ 3 - X - 1

noncomputable def theta0 : ℝ :=
  mahlerMeasure plasticPoly

noncomputable def lehmerPoly : Polynomial ℤ :=
  X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

noncomputable def lehmerTracePoly : Polynomial ℤ :=
  X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3

noncomputable def omega0 : ℝ :=
  mahlerMeasure lehmerPoly

def gammaSub : ℚ := 2026417 / 1000000

def gammaSup : ℚ := 2026418 / 1000000

def SmythHypothesis : Prop :=
  ∀ P : Polynomial ℤ, Irreducible P → P.coeff 0 ≠ 0 → ¬ IsSignedSelfRecip P →
    theta0 ≤ mahlerMeasure P

noncomputable def pentaDeg12A : Polynomial ℤ :=
  X ^ 12 - X ^ 7 - X ^ 6 - X ^ 5 + 1

noncomputable def pentaDeg12B : Polynomial ℤ :=
  X ^ 12 + X ^ 7 - X ^ 6 + X ^ 5 + 1

noncomputable def pentaDeg14Neg : Polynomial ℤ :=
  X ^ 14 - X ^ 11 - X ^ 7 - X ^ 3 + 1

noncomputable def pentaNewmanDeg14 : Polynomial ℤ :=
  X ^ 14 + X ^ 11 + X ^ 7 + X ^ 3 + 1

def IsNormalizedSalemTrace (Q : Polynomial ℤ) (m : ℕ) : Prop :=
  Q.Monic ∧ Q.natDegree = m ∧ 2 ≤ m ∧
    ∃ (γ₁ : ℝ) (γs : Fin (m - 1) → ℝ),
      2 < γ₁ ∧ (∀ i : Fin (m - 1), -2 < γs i ∧ γs i < 2) ∧
      Q.map (Int.castRingHom ℝ) = (X - C γ₁) * ∏ i : Fin (m - 1), (X - C (γs i))

def IsNormalizedSalemPoly (P : Polynomial ℤ) (m : ℕ) : Prop :=
  P.Monic ∧ IsSelfRecip P ∧ P.natDegree = 2 * m ∧ 2 ≤ m ∧
    IsNormalizedSalemTrace (tracePoly P) m

noncomputable def salemDeg8Branch1Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 5 - X ^ 4 - X ^ 3 + 1

noncomputable def salemDeg8Branch1Trace : Polynomial ℤ :=
  X ^ 4 - 4 * X ^ 2 - X + 1

noncomputable def salemDeg8Branch2Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 6 - X ^ 5 - X ^ 3 - X ^ 2 + 1

noncomputable def salemDeg8Branch2Trace : Polynomial ℤ :=
  X ^ 4 - 5 * X ^ 2 - X + 4

noncomputable def twoBlockPoly (m a : ℕ) (ε c : ℤ) : Polynomial ℤ :=
  (X ^ (2 * m - a) + C ε) * (X ^ a + C ε) + C c * X ^ m

noncomputable def cyclotomicTracePoly (n : ℕ) : Polynomial ℤ :=
  if n = 1 then X - 2
  else if n = 2 then X + 2
  else tracePoly (cyclotomic n ℤ)

def cyclotomicOrdersB8 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 30]

def universalD12CertNodes : List (ℤ × ℕ × ℕ) :=
  [ (-79, 40, 1),
    (-59, 30, 1),
    (-1887, 1000, 12),
    (-1469, 1000, 12),
    (-17, 15, 1),
    (-117, 200, 12),
    (-3, 20, 1),
    (-1, 120, 1),
    (1, 120, 1),
    (1, 30, 1),
    (7, 40, 1),
    (457, 500, 12),
    (167, 120, 1),
    (69, 40, 1),
    (109, 60, 1),
    (229, 120, 1) ]

def cyclotomicOrdersB2 : List ℕ :=
  [1, 2, 3, 4, 6]

def cyclotomicOrdersB4 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 8, 10, 12]

def cyclotomicOrdersB6 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18]

def singleCopyB2Deg16CertNodes : List (ℤ × ℕ × ℕ) :=
  [ (-59, 30, 1),
    (-29, 20, 1),
    (-17, 12, 1),
    (-2, 5, 1),
    (-29, 120, 1),
    (71, 60, 1),
    (169, 120, 1) ]

def singleCopyB4Deg20CertNodes : List (ℤ × ℕ × ℕ) :=
  [ (-59, 30, 1),
    (-217, 120, 1),
    (-29, 20, 1),
    (-149, 120, 1),
    (-2, 5, 1),
    (-29, 120, 1),
    (47, 60, 1),
    (71, 60, 1),
    (28, 15, 1) ]

def singleCopyB6Deg26CertNodes : List (ℤ × ℕ × ℕ) :=
  [ (-59, 30, 1),
    (-229, 120, 1),
    (-41, 24, 1),
    (-3, 2, 1),
    (-47, 40, 1),
    (-31, 40, 1),
    (-29, 120, 1),
    (47, 120, 1),
    (109, 120, 1),
    (73, 60, 1),
    (191, 120, 1),
    (39, 20, 1) ]

def singleCopyB8Deg50CertNodes : List (ℤ × ℕ × ℕ) :=
  [ (-119, 60, 1),
    (-59, 30, 1),
    (-233, 120, 2),
    (-101, 60, 1),
    (-63, 40, 1),
    (-6, 5, 1),
    (-139, 120, 1),
    (-53, 60, 1),
    (-4, 5, 1),
    (-3, 8, 1),
    (7, 40, 2),
    (11, 40, 1),
    (47, 60, 1),
    (49, 60, 1),
    (33, 40, 1),
    (73, 60, 1),
    (29, 20, 1),
    (199, 120, 1),
    (67, 40, 1),
    (53, 30, 1),
    (233, 120, 1),
    (59, 30, 1) ]

/-! ## Compared Theorems (65 Statements) -/

theorem log_mahlerMeasure_eq_circleAverage {P : Polynomial ℤ} (hP : P ≠ 0) :
    Real.log (mahlerMeasure P) = circleAverage (fun z : ℂ => Real.log ‖aeval z P‖) 0 1 := by
  sorry

theorem mahlerMeasureC_expand {P : Polynomial ℂ} (hP : P ≠ 0) {g : ℕ} (hg : 1 ≤ g) :
    mahlerMeasureC (Polynomial.expand ℂ g P) = mahlerMeasureC P := by
  sorry

theorem mahlerMeasure_expand {P : Polynomial ℤ} (hP : P ≠ 0) {g : ℕ} (hg : 1 ≤ g) :
    mahlerMeasure (Polynomial.expand ℤ g P) = mahlerMeasure P := by
  sorry

theorem recipPoly_eq_constCoeff_mul_of_mahler_eq_one
    {P : Polynomial ℤ} (hmon : P.Monic)
    (h0 : P.coeff 0 ≠ 0) (hm : mahlerMeasure P = 1) :
    recipPoly P = C (P.coeff 0) * P := by
  sorry

theorem plasticPoly_mahlerMeasure_bracket :
    ∃ r : ℝ,
      (1324717 : ℝ) / 1000000 < r ∧
      r < (1324718 : ℝ) / 1000000 ∧
      r ^ 3 - r - 1 = 0 ∧
      theta0 = r := by
  sorry

theorem lehmerTracePoly_eval_gammaSub :
    aeval gammaSub lehmerTracePoly = -(37717322096892811638008143 : ℚ) / 10 ^ 30 := by
  sorry

theorem lehmerTracePoly_roots_structure :
    ∃ (γ₁ : ℝ) (γs : Fin 4 → ℝ),
      (gammaSub : ℝ) < γ₁ ∧
      γ₁ < (gammaSup : ℝ) ∧
      (∀ i : Fin 4, -2 < γs i ∧ γs i < 2) ∧
      lehmerTracePoly.map (Int.castRingHom ℝ) =
        (X - C γ₁) * ∏ i : Fin 4, (X - C (γs i)) ∧
      1 < omega0 ∧
      omega0 + omega0⁻¹ = γ₁ := by
  sorry

theorem omega0_gt_lo : (1176280 : ℝ) / 1000000 < omega0 := by
  sorry

theorem omega0_lt_hi : omega0 < (1176281 : ℝ) / 1000000 := by
  sorry

theorem omega0_lt_six_fifths : omega0 < (6 : ℝ) / 5 := by
  sorry

theorem six_fifths_lt_theta0 : (6 : ℝ) / 5 < theta0 := by
  sorry

theorem mahlerMeasure_monomial_barrier {c : ℤ} (hc : c ≠ 0) :
    mahlerMeasure (C c) = 1 ∨ (2 : ℝ) ≤ mahlerMeasure (C c) := by
  sorry

theorem mahlerMeasure_binomial_barrier {d : ℕ} (hd : 1 ≤ d) {c₁ c₀ : ℤ}
    (hc₁ : c₁ ≠ 0) (hc₀ : c₀ ≠ 0) :
    mahlerMeasure (C c₁ * X ^ d + C c₀) = 1 ∨ (2 : ℝ) ≤ mahlerMeasure (C c₁ * X ^ d + C c₀) := by
  sorry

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
  sorry

theorem trinomial_mahlerMeasure_barrier (hS : SmythHypothesis)
    {a d : ℕ} (ha : 0 < a) (had : a < d)
    {a_d c a_0 : ℤ} (had_ne : a_d ≠ 0) (hc : c ≠ 0) (ha0_ne : a_0 ≠ 0) :
    let P : Polynomial ℤ := C a_d * X ^ d + C c * X ^ a + C a_0
    mahlerMeasure P = 1 ∨ theta0 ≤ mahlerMeasure P := by
  sorry

theorem newmanTrinomial_deg5_mahlerMeasure :
    X ^ 5 + X ^ 4 + (1 : Polynomial ℤ) = cyclotomic 3 ℤ * (X ^ 3 - X + 1) ∧
    mahlerMeasure (X ^ 5 + X ^ 4 + 1) = theta0 := by
  sorry

theorem quadrinomial_diff_factorization {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    (c₁ : ℤ) {σ η : ℤ} (hσ : σ * σ = 1) (hη : η * η = 1) :
    let P : Polynomial ℤ := X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ
    C σ * P - recipPoly P =
      C c₁ * (C σ * X ^ a - C η * X ^ (d - b)) * (C η * X ^ (b - a) + 1) := by
  sorry

theorem quadrinomial_diff_eq_zero_iff {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₁ σ η : ℤ} (hc₁ : c₁ ≠ 0) (hσ : σ * σ = 1) (hη : η * η = 1) :
    let P : Polynomial ℤ := X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ
    C σ * P = recipPoly P ↔ a + b = d ∧ σ = η := by
  sorry

theorem quadrinomial_height1_selfRecip_factor {a b d : ℕ} (ha : 0 < a) (hab : a < b) (_hbd : b < d)
    {c₁ σ : ℤ} (hc₁ : c₁ * c₁ = 1) (hσ : σ * σ = 1) (habd : a + b = d) :
    let P : Polynomial ℤ := X ^ d + C (σ * c₁) * X ^ b + C c₁ * X ^ a + C σ
    P = (X ^ (d - a) + C c₁) * (X ^ a + C (σ * c₁)) ∧ mahlerMeasure P = 1 := by
  sorry

theorem quadrinomial_equal_inner_barrier (hS : SmythHypothesis)
    {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₁ σ η : ℤ} (hc₁ : c₁ ≠ 0) (hσ : σ * σ = 1) (hη : η * η = 1)
    (hnot : ¬ (a + b = d ∧ σ = η)) :
    let P : Polynomial ℤ := X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ
    1 < mahlerMeasure P ∧ theta0 ≤ mahlerMeasure P := by
  sorry

theorem quadrinomial_height1_barrier (hS : SmythHypothesis)
    {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₂ c₁ σ : ℤ} (hc₂ : c₂ * c₂ = 1) (hc₁ : c₁ * c₁ = 1) (hσ : σ * σ = 1) :
    let P : Polynomial ℤ := X ^ d + C c₂ * X ^ b + C c₁ * X ^ a + C σ
    mahlerMeasure P = 1 ∨ theta0 ≤ mahlerMeasure P := by
  sorry

theorem quadrinomial_theta0_witnesses :
    (X ^ 4 - X ^ 2 - X + (1 : Polynomial ℤ) = cyclotomic 1 ℤ * (X ^ 3 + X ^ 2 - 1) ∧
      mahlerMeasure (X ^ 4 - X ^ 2 - X + 1) = theta0) ∧
    (X ^ 6 + X ^ 5 + X ^ 3 + (1 : Polynomial ℤ) =
        cyclotomic 2 ℤ * cyclotomic 4 ℤ * (X ^ 3 - X + 1) ∧
      mahlerMeasure (X ^ 6 + X ^ 5 + X ^ 3 + 1) = theta0) := by
  sorry

theorem self_inversive_below_theta0 (hS : SmythHypothesis)
    {P : Polynomial ℤ} (hmon : P.Monic) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hP0 : P.coeff 0 = σ) (hMlt : mahlerMeasure P < theta0) :
    recipPoly P = C σ * P := by
  sorry

theorem height1_pentanomial_selfRecip_canonical {a b c d : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    {c₁ c₂ c₃ σ : ℤ} (hc₁ : c₁ * c₁ = 1) (hc₂ : c₂ * c₂ = 1) (hc₃ : c₃ * c₃ = 1)
    (hσ : σ * σ = 1)
    (hrec : recipPoly (X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ) =
      C σ * (X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ)) :
    d = 2 * b ∧ σ = 1 ∧ c = 2 * b - a ∧ c₃ = c₁ ∧
      X ^ d + C c₃ * X ^ c + C c₂ * X ^ b + C c₁ * X ^ a + C σ =
        (X ^ (2 * b - a) + C c₁) * (X ^ a + C c₁) + C c₂ * X ^ b := by
  sorry

theorem prefilter_eval_four_lower_bound {R : Polynomial ℤ} {r : ℕ}
    (hrec : IsSelfRecip R) (hmon : R.Monic) (hdeg : R.natDegree = 2 * r) (hr : 2 ≤ r)
    (hMlt : mahlerMeasure R < (1324718 : ℝ) / 1000000) :
    (47089 : ℝ) / 625 < |((R.eval 4 : ℤ) : ℝ)| ∧ 75 < (R.eval 4).natAbs := by
  sorry

/-- **Lemma 1.2 (Part 2c — Exact Self-Inversiveness Form of the `x = 4` Pre-Filter):**
Under `SmythHypothesis`, for every monic `P ∈ ℤ[X]` with `P(0) = σ ∈ {±1}` and `M(P) < θ₀`,
setting `Q := C σ * P - recipPoly P`, we have `Q = 0` (equivalently `C σ * P = recipPoly P`).
In particular `Q.eval 4 = 0`, so the base-4 GCD pre-filter test is a weaker check implied
directly by `Q = 0`. -/
theorem prefilter_gcd_sound (hS : SmythHypothesis)
    {P : Polynomial ℤ} (hmon : P.Monic) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hP0 : P.coeff 0 = σ) (hMlt : mahlerMeasure P < theta0) :
    let Q : Polynomial ℤ := C σ * P - recipPoly P
    Q = 0 := by
  sorry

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
      ∀ k : ℕ, pentaNewmanDeg14.coeff k = 0 ∨ pentaNewmanDeg14.coeff k = 1) := by
  sorry

theorem trace_eval_two_sub_neg_two_mod_four (Q : Polynomial ℤ) :
    (4 : ℤ) ∣ Q.eval 2 - Q.eval (-2) := by
  sorry

theorem trace_eval_two_add_neg_two_sub_two_zero_mod_eight (Q : Polynomial ℤ) :
    (8 : ℤ) ∣ Q.eval 2 + Q.eval (-2) - 2 * Q.eval 0 := by
  sorry

theorem salem_even_gross_mcmullen {Q : Polynomial ℤ} {s : ℕ}
    (hQ : IsNormalizedSalemTrace Q (2 * s)) :
    4 ≤ |Q.eval 2| + |Q.eval (-2)| ∧ 3 ≤ |Q.eval 2 * Q.eval (-2)| := by
  sorry

theorem salem_even_mod8_second_branch {Q : Polynomial ℤ} {s : ℕ}
    (hQ : IsNormalizedSalemTrace Q (2 * s))
    (hq2 : |Q.eval 2| = 2) (hqm2 : |Q.eval (-2)| = 2) (hq0 : Q.eval 0 ≠ 0) :
    Q.eval 2 = -2 ∧ Q.eval (-2) = 2 ∧
    (4 : ℤ) ∣ Q.eval 0 ∧ 4 ≤ |Q.eval 0| ∧
    64 ≤ |Q.eval 2 * Q.eval (-2) * Q.eval 0 ^ 2| := by
  sorry

theorem salemPoly_mod8_dichotomy {P : Polynomial ℤ} {s : ℕ}
    (hP : IsNormalizedSalemPoly P (2 * s)) :
    P.eval 1 ≤ -1 ∧ 1 ≤ P.eval (-1) ∧
    4 ≤ |P.eval 1| + |P.eval (-1)| ∧
    3 ≤ |P.eval 1 * P.eval (-1)| ∧
    (|P.eval 1| = 2 → |P.eval (-1)| = 2 → aeval Complex.I P ≠ 0 →
      (4 : ℝ) ≤ ‖aeval Complex.I P‖ ∧
      (64 : ℝ) ≤ |((P.eval 1 : ℤ) : ℝ)| * |((P.eval (-1) : ℤ) : ℝ)| * ‖aeval Complex.I P‖ ^ 2) := by
  sorry

theorem salemDeg8Branch1_sharp :
    IsNormalizedSalemPoly salemDeg8Branch1Poly 4 ∧
    tracePoly salemDeg8Branch1Poly = salemDeg8Branch1Trace ∧
    salemDeg8Branch1Trace.eval 2 = -1 ∧
    salemDeg8Branch1Trace.eval (-2) = 3 ∧
    salemDeg8Branch1Trace.eval 0 = 1 ∧
    |salemDeg8Branch1Trace.eval 2 * salemDeg8Branch1Trace.eval (-2)| = 3 := by
  sorry

theorem salemDeg8Branch2_sharp :
    IsNormalizedSalemPoly salemDeg8Branch2Poly 4 ∧
    tracePoly salemDeg8Branch2Poly = salemDeg8Branch2Trace ∧
    salemDeg8Branch2Trace.eval 2 = -2 ∧
    salemDeg8Branch2Trace.eval (-2) = 2 ∧
    salemDeg8Branch2Trace.eval 0 = 4 ∧
    |salemDeg8Branch2Trace.eval 2 * salemDeg8Branch2Trace.eval (-2) *
      salemDeg8Branch2Trace.eval 0 ^ 2| = 64 := by
  sorry

theorem twoBlockPoly_mahlerMeasure_lower_bound {m a : ℕ} (ha : 1 ≤ a) (ham : a < m)
    {ε c : ℤ} (hε : ε = 1 ∨ ε = -1) (hc : 4 ≤ |c|) :
    (|(c : ℝ)| + Real.sqrt ((c : ℝ) ^ 2 - 16)) / 2 ≤ mahlerMeasure (twoBlockPoly m a ε c) := by
  sorry

theorem twoBlockPoly_mahlerMeasure_ge_two {m a : ℕ} (ha : 1 ≤ a) (ham : a < m)
    {ε c : ℤ} (hε : ε = 1 ∨ ε = -1) (hc : 4 ≤ |c|) :
    (2 : ℝ) ≤ mahlerMeasure (twoBlockPoly m a ε c) := by
  sorry

theorem twoBlockPoly_c2_deg4_cyclotomic :
    (twoBlockPoly 2 1 (-1) 2 = cyclotomic 4 ℤ * cyclotomic 6 ℤ ∧
      mahlerMeasure (twoBlockPoly 2 1 (-1) 2) = 1) ∧
    (twoBlockPoly 2 1 1 2 = cyclotomic 3 ℤ * cyclotomic 4 ℤ ∧
      mahlerMeasure (twoBlockPoly 2 1 1 2) = 1) := by
  sorry

theorem arcsine_jensen_eq_log_mahlerMeasure {Ψ : Polynomial ℤ} (hΨ : Ψ ≠ 0) :
    (1 / π) * ∫ θ in (0 : ℝ)..π, Real.log |aeval (2 * Real.cos θ) Ψ| =
      Real.log (mahlerMeasure (recipFromTrace Ψ.natDegree Ψ)) := by
  sorry

theorem arcsine_jensen_nonneg {Ψ : Polynomial ℤ} (hΨ : Ψ ≠ 0) :
    0 ≤ (1 / π) * ∫ θ in (0 : ℝ)..π, Real.log |aeval (2 * Real.cos θ) Ψ| := by
  sorry

theorem theta_excision_duality {J : ℕ} (hJ : 1 ≤ J) (Ψs : Fin J → Polynomial ℤ)
    (hdeg : ∀ j : Fin J, 1 ≤ (Ψs j).natDegree) :
    ∃ (δ κ : ℝ) (E : Set ℝ),
      0 < δ ∧ 0 < κ ∧ IsCompact E ∧ MeasurableSet E ∧
      E ⊆ Set.Icc δ (π - δ) ∧
      0 < (volume E).toReal ∧
      (∀ θ ∈ E, ∀ j : Fin J, aeval (2 * Real.cos θ) (Ψs j) ≠ 0) ∧
      (∀ j : Fin J, κ ≤ (1 / (volume E).toReal) * ∫ θ in E, Real.log |aeval (2 * Real.cos θ) (Ψs j)|) := by
  sorry

theorem finite_resultant_cone_pos_sup {J : ℕ} (hJ : 1 ≤ J) (Ψs : Fin J → Polynomial ℤ)
    (hdeg : ∀ j : Fin J, 1 ≤ (Ψs j).natDegree) :
    ∃ κ > 0, ∀ c : Fin J → ℝ, (∀ j, 0 ≤ c j) → 0 < ∑ j : Fin J, c j →
      ∃ u ∈ Set.Ioo (-2 : ℝ) 2,
        (∀ j, aeval u (Ψs j) ≠ 0) ∧
        κ * (∑ j : Fin J, c j) ≤ ∑ j : Fin J, c j * Real.log |aeval u (Ψs j)| := by
  sorry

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
  sorry

theorem lehmerTracePoly_irreducible_rat :
    Irreducible (lehmerTracePoly.map (Int.castRingHom ℚ)) := by
  sorry

theorem cyclotomicTracePoly_lehmer_resultant_ge_one {γ₁ : ℝ} {γs : Fin 4 → ℝ}
    (hγ₁ : 2 < γ₁)
    (hfac : lehmerTracePoly.map (Int.castRingHom ℝ) =
      (X - C γ₁) * ∏ i : Fin 4, (X - C (γs i)))
    {n : ℕ} (hn : 1 ≤ n) :
    (∀ i : Fin 4, aeval (γs i) (cyclotomicTracePoly n) ≠ 0) ∧
    (1 : ℝ) ≤ |aeval γ₁ (cyclotomicTracePoly n)| *
      ∏ i : Fin 4, |aeval (γs i) (cyclotomicTracePoly n)| := by
  sorry

theorem universal_d12_continuous_lp_collapse_all_B (S : Finset ℕ) (hSne : S.Nonempty)
    (hSpos : ∀ n ∈ S, 1 ≤ n) :
    ∃ (γ : ℚ) (N K : ℕ) (u : Fin K → ℚ) (p : Fin K → ℕ),
      (2 : ℝ) < (γ : ℝ) ∧ (γ : ℝ) < omega0 + omega0⁻¹ ∧
      1 ≤ N ∧ (∀ k : Fin K, -2 < u k ∧ u k < 2) ∧ (∀ k : Fin K, 1 ≤ p k) ∧
      (∑ k : Fin K, p k = 5 * N) ∧
      ∀ n ∈ S,
        (1 : ℝ) ≤ |aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ N *
          ∏ k : Fin K, |aeval (u k : ℝ) (cyclotomicTracePoly n)| ^ (p k) := by
  sorry

theorem universal_d12_lp_bound_all_B (S : Finset ℕ) (hSne : S.Nonempty)
    (hSpos : ∀ n ∈ S, 1 ≤ n) :
    ∃ γ : ℚ, (2 : ℝ) < (γ : ℝ) ∧ (γ : ℝ) < omega0 + omega0⁻¹ ∧
      ∀ (w : ℕ → ℝ) (M : ℝ), (∀ n ∈ S, 0 ≤ w n) → 0 ≤ M →
        (∀ u ∈ Set.Icc (-2 : ℝ) 2, ∏ n ∈ S, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M) →
        (1 : ℝ) ≤ (∏ n ∈ S, |aeval (γ : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 5 := by
  sorry

theorem mem_cyclotomicOrdersB8_iff (n : ℕ) :
    (1 ≤ n ∧ Nat.totient n ≤ 8) ↔ n ∈ cyclotomicOrdersB8 := by
  sorry

theorem universalD12Cert_weights_and_domain :
    universalD12CertNodes.length = 16 ∧
    (universalD12CertNodes.map fun t => t.2.2).sum = 60 ∧
    ∀ t ∈ universalD12CertNodes,
      0 < t.2.1 ∧ 1 ≤ t.2.2 ∧ -2 * (t.2.1 : ℤ) < t.1 ∧ t.1 < 2 * (t.2.1 : ℤ) := by
  sorry

theorem universalD12Cert_sound_B8 {n : ℕ} (hn1 : 1 ≤ n) (hphi : Nat.totient n ≤ 8) :
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ 12 *
      (universalD12CertNodes.map fun t =>
        |aeval ((t.1 : ℝ) / (t.2.1 : ℝ)) (cyclotomicTracePoly n)| ^ t.2.2).prod := by
  sorry

theorem universalD12Cert_lp_collapse_B8 (w : ℕ → ℝ) (M : ℝ)
    (hw : ∀ n ∈ cyclotomicOrdersB8.toFinset, 0 ≤ w n) (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.Icc (-2 : ℝ) 2,
      ∏ n ∈ cyclotomicOrdersB8.toFinset, |aeval u (cyclotomicTracePoly n)| ^ w n ≤ M) :
    (1 : ℝ) ≤ (∏ n ∈ cyclotomicOrdersB8.toFinset,
      |aeval (gammaSub : ℝ) (cyclotomicTracePoly n)| ^ w n) * M ^ 5 := by
  sorry

theorem singleCopyB1Deg8_cert :
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly 1)| *
      |aeval ((-41 : ℝ) / 30) (cyclotomicTracePoly 1)| ^ 3 ∧
    (1 : ℝ) ≤ |aeval (gammaSub : ℝ) (cyclotomicTracePoly 2)| *
      |aeval ((-41 : ℝ) / 30) (cyclotomicTracePoly 2)| ^ 3 := by
  sorry

theorem singleCopyB1Deg8_lp_collapse {w₁ w₂ M : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (_hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.Icc (-2 : ℝ) 2, |u - 2| ^ w₁ * |u + 2| ^ w₂ ≤ M) :
    (1 : ℝ) ≤ |(gammaSub : ℝ) - 2| ^ w₁ * |(gammaSub : ℝ) + 2| ^ w₂ * M ^ 3 := by
  sorry

theorem sos_deg8_poly_identity :
    (27 : Polynomial ℤ) - (2 - X) ^ 3 * (2 + X) = (X + 1) ^ 2 * ((X - 3) ^ 2 + 2) := by
  sorry

theorem deg8_salem_mahlerMeasure_gt_six_fifths {P : Polynomial ℤ}
    (hP : IsNormalizedSalemPoly P 4) :
    (6 : ℝ) / 5 < mahlerMeasure P ∧ omega0 < mahlerMeasure P := by
  sorry

theorem deg8_barrier_crossing {P : Polynomial ℤ}
    (hcase :
      2 ≤ |P.leadingCoeff| ∨
      IsNormalizedSalemPoly P 4 ∨
      IsNormalizedSalemPoly (-P) 4 ∨
      IsNormalizedSalemPoly (P.comp (-X)) 4 ∨
      IsNormalizedSalemPoly ((-P).comp (-X)) 4) :
    (6 : ℝ) / 5 < mahlerMeasure P ∧ omega0 < mahlerMeasure P := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ## Smyth's Theorem and the Hypothesis-Free Restatements (6 Statements) -/

/-- **Smyth's theorem** (Smyth 1971): every irreducible `P ∈ ℤ[X]` with `P(0) ≠ 0` that is
neither `P*` nor `-P*` has `θ₀ ≤ M(P)`. -/
theorem smyth_theorem : SmythHypothesis := by
  sorry

/-- `trinomial_mahlerMeasure_barrier` without the hypothesis `SmythHypothesis`. -/
theorem trinomial_mahlerMeasure_barrier_unconditional
    {a d : ℕ} (ha : 0 < a) (had : a < d)
    {a_d c a_0 : ℤ} (had_ne : a_d ≠ 0) (hc : c ≠ 0) (ha0_ne : a_0 ≠ 0) :
    let P : Polynomial ℤ := C a_d * X ^ d + C c * X ^ a + C a_0
    mahlerMeasure P = 1 ∨ theta0 ≤ mahlerMeasure P := by
  sorry

/-- `quadrinomial_equal_inner_barrier` without the hypothesis `SmythHypothesis`. -/
theorem quadrinomial_equal_inner_barrier_unconditional
    {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₁ σ η : ℤ} (hc₁ : c₁ ≠ 0) (hσ : σ * σ = 1) (hη : η * η = 1)
    (hnot : ¬ (a + b = d ∧ σ = η)) :
    let P : Polynomial ℤ := X ^ d + C (η * c₁) * X ^ b + C c₁ * X ^ a + C σ
    1 < mahlerMeasure P ∧ theta0 ≤ mahlerMeasure P := by
  sorry

/-- `quadrinomial_height1_barrier` without the hypothesis `SmythHypothesis`. -/
theorem quadrinomial_height1_barrier_unconditional
    {a b d : ℕ} (ha : 0 < a) (hab : a < b) (hbd : b < d)
    {c₂ c₁ σ : ℤ} (hc₂ : c₂ * c₂ = 1) (hc₁ : c₁ * c₁ = 1) (hσ : σ * σ = 1) :
    let P : Polynomial ℤ := X ^ d + C c₂ * X ^ b + C c₁ * X ^ a + C σ
    mahlerMeasure P = 1 ∨ theta0 ≤ mahlerMeasure P := by
  sorry

/-- `self_inversive_below_theta0` without the hypothesis `SmythHypothesis`. -/
theorem self_inversive_below_theta0_unconditional
    {P : Polynomial ℤ} (hmon : P.Monic) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hP0 : P.coeff 0 = σ) (hMlt : mahlerMeasure P < theta0) :
    recipPoly P = C σ * P := by
  sorry

/-- `prefilter_gcd_sound` without the hypothesis `SmythHypothesis`. -/
theorem prefilter_gcd_sound_unconditional
    {P : Polynomial ℤ} (hmon : P.Monic) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hP0 : P.coeff 0 = σ) (hMlt : mahlerMeasure P < theta0) :
    let Q : Polynomial ℤ := C σ * P - recipPoly P
    Q = 0 := by
  sorry

end LehmerMahler
