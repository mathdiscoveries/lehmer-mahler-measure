/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LehmerMahler.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic

/-!
# LehmerMahler.SmythKernel

Real-variable kernel of the proof of Smyth's theorem (C. J. Smyth, *On the product of the
conjugates outside the unit circle of an algebraic integer*, Bull. London Math. Soc. 3 (1971),
169-175).

A real power series `h` is *contractive* (`Smyth.IsContrR`) when multiplication by `h` does not
increase any truncated sum of squares of coefficients. For such `h`, every finite section of the
lower-triangular Toeplitz matrix of its coefficients is a Euclidean contraction
(`Smyth.Compress`). The main statement here is `Smyth.core`: if `F = G * D` with `F`, `D`
contractive, `G` an integer power series with `G(0) = 1` and `G ≠ 1`, and `c = D(0) > 0`, then
`c ^ 3 + c ^ 2 - 1 ≤ 0`.

Everything in this file is finite-dimensional: finite sums, formal power series and polynomial
identities over `ℝ`. No analysis is used.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped BigOperators

namespace LehmerMahler

namespace Smyth

/-! ## Real arithmetic -/

/-- The `2 × 2` section `[[c, 0], [h, c]]` being a contraction forces `c ≤ 1` and
`h ^ 2 ≤ (1 - c ^ 2) ^ 2`. -/
theorem k1 {c h : ℝ} (hc : 0 < c)
    (H : ∀ x0 x1 : ℝ, (c * x0) ^ 2 + (h * x0 + c * x1) ^ 2 ≤ x0 ^ 2 + x1 ^ 2) :
    c ≤ 1 ∧ h ^ 2 ≤ (1 - c ^ 2) ^ 2 := by
  have h1 := H 1 0
  have hc1 : c ^ 2 + h ^ 2 ≤ 1 := by linarith [h1]
  have hu : 0 ≤ 1 - c ^ 2 := by linarith [sq_nonneg h]
  have hcle : c ≤ 1 := by nlinarith [sq_nonneg h]
  refine ⟨hcle, ?_⟩
  rcases hu.eq_or_lt with hu0 | hupos
  · have h0 : h ^ 2 ≤ 0 := by linarith
    linarith [sq_nonneg (1 - c ^ 2)]
  · have h2 := H (1 - c ^ 2) (c * h)
    have h3 : 0 ≤ (1 - c ^ 2) * ((1 - c ^ 2) ^ 2 - h ^ 2) := by linarith [h2]
    by_contra hcon
    have hlt : (1 - c ^ 2) ^ 2 < h ^ 2 := lt_of_not_ge hcon
    have h4 : 0 < (1 - c ^ 2) * (h ^ 2 - (1 - c ^ 2) ^ 2) := mul_pos hupos (sub_pos.mpr hlt)
    linarith

/-- Schur-type bound for the `3 × 3` section `[[c, 0, 0], [p, c, 0], [q, p, c]]`: with
`u = 1 - c ^ 2`, the quantity `q * u + c * p ^ 2` is bounded in absolute value by
`u ^ 2 - p ^ 2`. -/
theorem schur3 {c p q u : ℝ} (hu : u = 1 - c ^ 2) (hupos : 0 < u) (hp : p ^ 2 ≤ u ^ 2)
    (H : ∀ x0 x1 x2 : ℝ,
      (c * x0) ^ 2 + (p * x0 + c * x1) ^ 2 + (q * x0 + p * x1 + c * x2) ^ 2
        ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2) :
    -(u ^ 2 - p ^ 2) ≤ q * u + c * p ^ 2 ∧ q * u + c * p ^ 2 ≤ u ^ 2 - p ^ 2 := by
  have gen : ∀ ξ η : ℝ,
      0 ≤ u ^ 2 * (u ^ 2 - p ^ 2) * ξ ^ 2 + u ^ 4 * η ^ 2
        - ((q * u + c * p ^ 2) * ξ + p * u * η) ^ 2 := by
    intro ξ η
    have h := H (u ^ 2 * ξ) (u ^ 2 * η + u * c * p * ξ)
      (u * c * q * ξ + u * c * p * η + c ^ 2 * p ^ 2 * ξ)
    have hid : (u ^ 2 * ξ) ^ 2 + (u ^ 2 * η + u * c * p * ξ) ^ 2
        + (u * c * q * ξ + u * c * p * η + c ^ 2 * p ^ 2 * ξ) ^ 2
        - ((c * (u ^ 2 * ξ)) ^ 2 + (p * (u ^ 2 * ξ) + c * (u ^ 2 * η + u * c * p * ξ)) ^ 2
          + (q * (u ^ 2 * ξ) + p * (u ^ 2 * η + u * c * p * ξ)
            + c * (u * c * q * ξ + u * c * p * η + c ^ 2 * p ^ 2 * ξ)) ^ 2)
        = u * (u ^ 2 * (u ^ 2 - p ^ 2) * ξ ^ 2 + u ^ 4 * η ^ 2
          - ((q * u + c * p ^ 2) * ξ + p * u * η) ^ 2) := by
      subst hu
      ring
    have h5 : 0 ≤ u * (u ^ 2 * (u ^ 2 - p ^ 2) * ξ ^ 2 + u ^ 4 * η ^ 2
        - ((q * u + c * p ^ 2) * ξ + p * u * η) ^ 2) := by
      rw [← hid]
      linarith
    exact nonneg_of_mul_nonneg_right h5 hupos
  have hV0 : 0 ≤ u ^ 2 - p ^ 2 := by linarith
  have hsq : (q * u + c * p ^ 2) ^ 2 ≤ (u ^ 2 - p ^ 2) ^ 2 := by
    rcases hV0.eq_or_lt with hV | hV
    · have h := gen 1 0
      rw [← hV] at h ⊢
      nlinarith [h]
    · have h := gen (u * (u ^ 2 - p ^ 2)) ((q * u + c * p ^ 2) * p)
      have hid : u ^ 2 * (u ^ 2 - p ^ 2) * (u * (u ^ 2 - p ^ 2)) ^ 2
          + u ^ 4 * ((q * u + c * p ^ 2) * p) ^ 2
          - ((q * u + c * p ^ 2) * (u * (u ^ 2 - p ^ 2)) + p * u * ((q * u + c * p ^ 2) * p)) ^ 2
          = u ^ 4 * (u ^ 2 - p ^ 2) * ((u ^ 2 - p ^ 2) ^ 2 - (q * u + c * p ^ 2) ^ 2) := by
        ring
      rw [hid] at h
      have hpos : 0 < u ^ 4 * (u ^ 2 - p ^ 2) := mul_pos (pow_pos hupos 4) hV
      have := nonneg_of_mul_nonneg_right h hpos
      linarith
  exact abs_le_of_sq_le_sq' hsq hV0

/-- Final arithmetic of the case where the second nonzero coefficient sits at index `2k`. -/
theorem caseA_fin {c t : ℝ} (hc : 0 < c) (hδ : 0 ≤ t - c + (1 - c ^ 2))
    (H : t * (1 - c ^ 2) + (1 + c) * t ^ 2 + (1 - c) * (t - c) ^ 2 - 2 * (1 - c ^ 2) ^ 2 ≤ 0) :
    c ^ 3 + c ^ 2 - 1 ≤ 0 := by
  have hid : t * (1 - c ^ 2) + (1 + c) * t ^ 2 + (1 - c) * (t - c) ^ 2 - 2 * (1 - c ^ 2) ^ 2
      = (1 + c) * (c ^ 3 + c ^ 2 - 1) + (t - c + (1 - c ^ 2)) * (5 * c - 3) * (c + 1)
        + 2 * (t - c + (1 - c ^ 2)) ^ 2 := by
    ring
  rw [hid] at H
  by_contra hcon
  have hpos : 0 < c ^ 3 + c ^ 2 - 1 := lt_of_not_ge hcon
  have hc35 : 3 / 5 < c := by
    by_contra h35
    have hle : c ≤ 3 / 5 := le_of_not_gt h35
    have h2 : c ^ 2 ≤ 9 / 25 := by nlinarith
    have h3 : c ^ 3 ≤ 27 / 125 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg c)]
    linarith
  have t1 : 0 < (1 + c) * (c ^ 3 + c ^ 2 - 1) := mul_pos (by linarith) hpos
  have t2 : 0 ≤ (t - c + (1 - c ^ 2)) * (5 * c - 3) * (c + 1) :=
    mul_nonneg (mul_nonneg hδ (by linarith)) (by linarith)
  have t3 : 0 ≤ 2 * (t - c + (1 - c ^ 2)) ^ 2 := by positivity
  linarith

/-- Arithmetic of the case where the second nonzero coefficient of `G` sits at index `2k`
(or `G` has no nonzero coefficient strictly between `k` and `2k`). -/
theorem caseA_arith {c p q a b : ℝ} (hc : 0 < c) (hupos : 0 < 1 - c ^ 2)
    (ha : a = 1 ∨ a = -1) (hb : 1 ≤ b ∨ b ≤ 0)
    (hp : -(1 - c ^ 2) ≤ p ∧ p ≤ 1 - c ^ 2)
    (hpF : -(1 - c ^ 2) ≤ p + a * c ∧ p + a * c ≤ 1 - c ^ 2)
    (hD : -((1 - c ^ 2) ^ 2 - p ^ 2) ≤ q * (1 - c ^ 2) + c * p ^ 2 ∧
      q * (1 - c ^ 2) + c * p ^ 2 ≤ (1 - c ^ 2) ^ 2 - p ^ 2)
    (hF : -((1 - c ^ 2) ^ 2 - (p + a * c) ^ 2)
        ≤ (q + a * p + b * c) * (1 - c ^ 2) + c * (p + a * c) ^ 2 ∧
      (q + a * p + b * c) * (1 - c ^ 2) + c * (p + a * c) ^ 2
        ≤ (1 - c ^ 2) ^ 2 - (p + a * c) ^ 2) :
    c ^ 3 + c ^ 2 - 1 ≤ 0 := by
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hpF1, hpF2⟩ := hpF
  obtain ⟨hD1, hD2⟩ := hD
  obtain ⟨hF1, hF2⟩ := hF
  have hcu : 0 ≤ c * (1 - c ^ 2) := mul_nonneg hc.le hupos.le
  rcases ha with rfl | rfl
  · rcases hb with hb | hb
    · refine caseA_fin (t := p + c) hc (by linarith) ?_
      have hbb := mul_nonneg hcu (sub_nonneg.mpr hb)
      linarith
    · refine caseA_fin (t := -p) hc (by linarith) ?_
      have hbb := mul_nonneg hcu (neg_nonneg.mpr hb)
      linarith
  · rcases hb with hb | hb
    · refine caseA_fin (t := c - p) hc (by linarith) ?_
      have hbb := mul_nonneg hcu (sub_nonneg.mpr hb)
      linarith
    · refine caseA_fin (t := p) hc (by linarith) ?_
      have hbb := mul_nonneg hcu (neg_nonneg.mpr hb)
      linarith

/-- Two coefficients at the same index differing by `a * c`, both of size at most `u`, bound
`|a| * c` by `2 * u`. -/
theorem a_step {c p a u N : ℝ} (hc : 0 < c) (hu0 : 0 ≤ u) (hp : p ^ 2 ≤ u ^ 2)
    (hpF : (p + a * c) ^ 2 ≤ u ^ 2) (ha : N ≤ a ∨ a ≤ -N) : N * c ≤ 2 * u := by
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' hp hu0
  obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' hpF hu0
  rcases ha with ha | ha
  · have := mul_nonneg (sub_nonneg.mpr ha) hc.le
    linarith
  · have := mul_nonneg (sub_nonneg.mpr ha) hc.le
    linarith

/-- If `2 c ≤ 2 (1 - c ^ 2)` then `c ^ 3 + c ^ 2 - 1 ≤ 0`. -/
theorem fin_a2 {c : ℝ} (hc : 0 < c) (h : 2 * c ≤ 2 * (1 - c ^ 2)) : c ^ 3 + c ^ 2 - 1 ≤ 0 := by
  have h1 : 0 ≤ c * (1 - c ^ 2 - c) := mul_nonneg hc.le (by linarith)
  nlinarith [sq_nonneg c]

/-- Three coefficients of size at most `u` bound `|b| * c` by `3 * u`. -/
theorem b_step {c e q a b u N : ℝ} (hc : 0 < c) (hu0 : 0 ≤ u) (ha : a = 1 ∨ a = -1)
    (he : e ^ 2 ≤ u ^ 2) (hq : q ^ 2 ≤ u ^ 2) (hqF : (q + a * e + b * c) ^ 2 ≤ u ^ 2)
    (hb : N ≤ b ∨ b ≤ -N) : N * c ≤ 3 * u := by
  obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' he hu0
  obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' hq hu0
  obtain ⟨h5, h6⟩ := abs_le_of_sq_le_sq' hqF hu0
  rcases ha with rfl | rfl <;> rcases hb with hb | hb
  · have := mul_nonneg (sub_nonneg.mpr hb) hc.le
    linarith
  · have := mul_nonneg (sub_nonneg.mpr hb) hc.le
    linarith
  · have := mul_nonneg (sub_nonneg.mpr hb) hc.le
    linarith
  · have := mul_nonneg (sub_nonneg.mpr hb) hc.le
    linarith

/-- If `2 c ≤ 3 (1 - c ^ 2)` then `c ^ 3 + c ^ 2 - 1 ≤ 0`. -/
theorem fin_b2 {c : ℝ} (hc : 0 < c) (h : 2 * c ≤ 3 * (1 - c ^ 2)) : c ^ 3 + c ^ 2 - 1 ≤ 0 := by
  have h67 : c ≤ 6 / 7 := by
    by_contra hcon
    have hlt : 6 / 7 < c := lt_of_not_ge hcon
    nlinarith [mul_pos (sub_pos.mpr hlt) hc]
  have h1 : 0 ≤ (c / 3 + 1 / 9) * (3 - 2 * c - 3 * c ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- Arithmetic of the case where `G` has a coefficient `b = ±1` at an index `k + m` strictly
between `k` and `2k`: two explicit test vectors for the `4 × 4` sections give
`1025 c ^ 2 ≤ 584`. -/
theorem caseB_arith {c e r p q a b : ℝ} (hc : 0 < c) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (HD : ∀ x0 x1 x2 x3 : ℝ,
      (c * x0) ^ 2 + (e * x0 + c * x1) ^ 2 + (p * x0 + r * x1 + c * x2) ^ 2
        + (q * x0 + p * x1 + e * x2 + c * x3) ^ 2 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2)
    (HF : ∀ x0 x1 x2 x3 : ℝ,
      (c * x0) ^ 2 + (e * x0 + c * x1) ^ 2 + ((p + a * c) * x0 + r * x1 + c * x2) ^ 2
        + ((q + a * e + b * c) * x0 + (p + a * c) * x1 + e * x2 + c * x3) ^ 2
        ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) :
    c ^ 3 + c ^ 2 - 1 ≤ 0 := by
  have h1 := HF 3 (8 * a * b) (-(3 * a)) (8 * b)
  have h2 := HD 3 (8 * a * b) (3 * a) (-(8 * b))
  have s1 := sq_nonneg (3 * e + a * b * c)
  have s2 := sq_nonneg ((3 * p + 8 * a * b * r) + (3 * p + 8 * a * b * r + 3 * a * c))
  have s3 := sq_nonneg ((3 * q + 8 * a * b * p + 19 * b * c)
    + (3 * q + 8 * a * b * p + 3 * a * e - 8 * b * c))
  have key : 1025 * c ^ 2 ≤ 584 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith
  have hc441 : c ≤ 441 / 584 := by
    by_contra hcon
    have hlt : 441 / 584 < c := lt_of_not_ge hcon
    nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : (0 : ℝ) < c + 441 / 584)]
  have h3 : 0 ≤ c * (584 / 1025 - c ^ 2) := mul_nonneg hc.le (by linarith)
  linarith

/-- A nonzero integer has absolute value at least `1` (as a real number). -/
theorem int_cast_ge_one_or_le {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ (z : ℝ) ∨ (z : ℝ) ≤ -1 := by
  rcases lt_or_gt_of_ne hz with h | h
  · right
    have h' : z ≤ -1 := by omega
    exact_mod_cast h'
  · left
    have h' : 1 ≤ z := by omega
    exact_mod_cast h'

/-- A nonzero integer of absolute value less than `2` is `±1` (as a real number). -/
theorem int_cast_pm_one {z : ℤ} (hz : z ≠ 0) (h2 : ¬ ((2 : ℝ) ≤ (z : ℝ) ∨ (z : ℝ) ≤ -2)) :
    (z : ℝ) = 1 ∨ (z : ℝ) = -1 := by
  have h1 : z < 2 := by
    by_contra h
    have h' : 2 ≤ z := not_lt.mp h
    exact h2 (Or.inl (by exact_mod_cast h'))
  have h3 : -2 < z := by
    by_contra h
    have h' : z ≤ -2 := not_lt.mp h
    exact h2 (Or.inr (by exact_mod_cast h'))
  have h4 : z = 1 ∨ z = -1 := by omega
  rcases h4 with h | h
  · left
    simp [h]
  · right
    simp [h]

/-- An integer is at least `1` or at most `0` (as a real number). -/
theorem int_cast_ge_one_or_nonpos (z : ℤ) : (1 : ℝ) ≤ (z : ℝ) ∨ (z : ℝ) ≤ 0 := by
  rcases le_or_gt z 0 with h | h
  · right
    exact_mod_cast h
  · left
    have h' : 1 ≤ z := by omega
    exact_mod_cast h'

/-! ## Finite sections of the Toeplitz matrix -/

/-- `Compress d`: every finite section (rows and columns indexed by a finite set `S ⊆ ℕ`) of the
lower-triangular Toeplitz matrix `(d (n - i))_{i ≤ n}` is a contraction for the Euclidean
norm. -/
def Compress (d : ℕ → ℝ) : Prop :=
  ∀ (S : Finset ℕ) (x : ℕ → ℝ),
    ∑ n ∈ S, (∑ i ∈ S, if i ≤ n then d (n - i) * x i else 0) ^ 2 ≤ ∑ i ∈ S, x i ^ 2

/-- The `2 × 2` section at indices `0 < n`. -/
theorem Compress.two {d : ℕ → ℝ} (hd : Compress d) {n : ℕ} (hn : 0 < n) (x0 x1 : ℝ) :
    (d 0 * x0) ^ 2 + (d n * x0 + d 0 * x1) ^ 2 ≤ x0 ^ 2 + x1 ^ 2 := by
  have hn0 : n ≠ 0 := hn.ne'
  have key := hd {0, n} (fun i => if i = 0 then x0 else x1)
  simp only [Finset.sum_pair hn.ne] at key
  simp [hn0] at key
  linarith

/-- The `3 × 3` section at indices `0 < k < k + k`. -/
theorem Compress.three {d : ℕ → ℝ} (hd : Compress d) {k : ℕ} (hk : 0 < k) (x0 x1 x2 : ℝ) :
    (d 0 * x0) ^ 2 + (d k * x0 + d 0 * x1) ^ 2
      + (d (k + k) * x0 + d k * x1 + d 0 * x2) ^ 2 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
  have hk0 : k ≠ 0 := hk.ne'
  have e1 : (0 : ℕ) ∉ ({k, k + k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have e2 : k ≠ k + k := by omega
  have key := hd {0, k, k + k} (fun i => if i = 0 then x0 else if i = k then x1 else x2)
  simp only [Finset.sum_insert e1, Finset.sum_pair e2] at key
  simp [hk0] at key
  linarith

/-- The `4 × 4` section at indices `0 < m < k < k + m`. -/
theorem Compress.four {d : ℕ → ℝ} (hd : Compress d) {m k : ℕ} (hm : 0 < m) (hmk : m < k)
    (x0 x1 x2 x3 : ℝ) :
    (d 0 * x0) ^ 2 + (d m * x0 + d 0 * x1) ^ 2
      + (d k * x0 + d (k - m) * x1 + d 0 * x2) ^ 2
      + (d (k + m) * x0 + d k * x1 + d m * x2 + d 0 * x3) ^ 2
      ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  have hm0 : m ≠ 0 := hm.ne'
  have hk0 : k ≠ 0 := by omega
  have hkm : k ≠ m := by omega
  have hmk' : ¬ k ≤ m := by omega
  have e1 : (0 : ℕ) ∉ ({m, k, k + m} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have e2 : m ∉ ({k, k + m} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have e3 : k ≠ k + m := by omega
  have key := hd {0, m, k, k + m}
    (fun i => if i = 0 then x0 else if i = m then x1 else if i = k then x2 else x3)
  simp only [Finset.sum_insert e1, Finset.sum_insert e2, Finset.sum_pair e3] at key
  simp [hm0, hk0, hkm, hmk', hmk.le] at key
  linarith

/-- A sum over `range (n + 1)` of a function vanishing off a finite set `T` of indices `≤ n`. -/
theorem sum_range_support {n : ℕ} (T : Finset ℕ) {F : ℕ → ℝ} (hT : ∀ i ∈ T, i ≤ n)
    (hF : ∀ i, i ≤ n → i ∉ T → F i = 0) :
    ∑ i ∈ Finset.range (n + 1), F i = ∑ i ∈ T, F i :=
  (Finset.sum_subset (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hT i hi)))
    (fun i hi hiT => hF i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hiT)).symm

/-! ## The core inequality for sequences -/

/-- Core inequality, sequence form. If `f = g * d` (Cauchy product) with `g` integer-valued,
`g 0 = 1`, `g` not the unit sequence, both `f` and `d` compressing, and `c = d 0 > 0`, then
`c ^ 3 + c ^ 2 - 1 ≤ 0`. -/
theorem core_seq {f d : ℕ → ℝ} {g : ℕ → ℤ} (hf : Compress f) (hd : Compress d)
    (hg0 : g 0 = 1) (hg : ∃ n, 0 < n ∧ g n ≠ 0)
    (hconv : ∀ n, f n = ∑ i ∈ Finset.range (n + 1), (g i : ℝ) * d (n - i))
    (hc : 0 < d 0) : d 0 ^ 3 + d 0 ^ 2 - 1 ≤ 0 := by
  -- the least index `k ≥ 1` with `g k ≠ 0`
  obtain ⟨k, hk0, hgk, hkmin⟩ : ∃ k, 0 < k ∧ g k ≠ 0 ∧ ∀ n, 0 < n → n < k → g n = 0 := by
    refine ⟨Nat.find hg, (Nat.find_spec hg).1, (Nat.find_spec hg).2, fun n hn hnk => ?_⟩
    by_contra hne
    exact Nat.find_min hg hnk ⟨hn, hne⟩
  -- values of `f` at the indices `0`, `n < k`, `k`
  have hf0 : f 0 = d 0 := by
    rw [hconv]
    simp [hg0]
  have hflow : ∀ n, 0 < n → n < k → f n = d n := by
    intro n hn hnk
    rw [hconv, sum_range_support {0}, Finset.sum_singleton]
    · simp [hg0]
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      omega
    · intro i hi hiT
      simp only [Finset.mem_singleton] at hiT
      simp only [hkmin i (by omega) (by omega), Int.cast_zero, zero_mul]
  have hfk : f k = d k + (g k : ℝ) * d 0 := by
    rw [hconv, sum_range_support {0, k}, Finset.sum_pair hk0.ne]
    · simp [hg0]
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    · intro i hi hiT
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiT
      simp only [hkmin i (by omega) (by omega), Int.cast_zero, zero_mul]
  -- `2 × 2` sections at index `k`
  have hD2 := k1 hc (fun x0 x1 => hd.two hk0 x0 x1)
  have hF2' : ∀ x0 x1 : ℝ,
      (d 0 * x0) ^ 2 + ((d k + (g k : ℝ) * d 0) * x0 + d 0 * x1) ^ 2 ≤ x0 ^ 2 + x1 ^ 2 := by
    intro x0 x1
    have h := hf.two hk0 x0 x1
    rwa [hf0, hfk] at h
  have hF2 := k1 hc hF2'
  have hu0 : 0 ≤ 1 - d 0 ^ 2 := by nlinarith [hD2.1]
  have ha1 := int_cast_ge_one_or_le hgk
  have hc2u : 1 * d 0 ≤ 2 * (1 - d 0 ^ 2) := a_step hc hu0 hD2.2 hF2.2 ha1
  have hc1 : d 0 < 1 := by
    by_contra h
    have h1 : 1 ≤ d 0 := not_lt.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hc.le]
  have hupos : 0 < 1 - d 0 ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hc1) hc]
  -- `|g k| ≥ 2`
  by_cases ha2 : (2 : ℝ) ≤ (g k : ℝ) ∨ (g k : ℝ) ≤ -2
  · exact fin_a2 hc (a_step hc hu0 hD2.2 hF2.2 ha2)
  have ha := int_cast_pm_one hgk ha2
  by_cases hB : ∃ l, k < l ∧ l < k + k ∧ g l ≠ 0
  · -- Case B: a nonzero coefficient strictly between `k` and `2k`
    obtain ⟨l, ⟨hkl, hl2k, hgl⟩, hlmin⟩ :
        ∃ l, (k < l ∧ l < k + k ∧ g l ≠ 0) ∧ ∀ n, n < l → ¬ (k < n ∧ n < k + k ∧ g n ≠ 0) :=
      ⟨Nat.find hB, Nat.find_spec hB, fun n hn => Nat.find_min hB hn⟩
    obtain ⟨m, rfl⟩ : ∃ m, l = k + m := ⟨l - k, by omega⟩
    have hm0 : 0 < m := by omega
    have hmk : m < k := by omega
    have hmid : ∀ n, k < n → n < k + m → g n = 0 := by
      intro n h1 h2
      by_contra hne
      exact hlmin n h2 ⟨h1, by omega, hne⟩
    have hfl : f (k + m) = d (k + m) + (g k : ℝ) * d m + (g (k + m) : ℝ) * d 0 := by
      have e1 : (0 : ℕ) ∉ ({k, k + m} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have e2 : k ≠ k + m := by omega
      rw [hconv, sum_range_support {0, k, k + m}, Finset.sum_insert e1, Finset.sum_pair e2]
      · simp only [hg0, Int.cast_one, one_mul, Nat.sub_zero, Nat.add_sub_cancel_left,
          Nat.sub_self]
        ring
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        omega
      · intro i hi hiT
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiT
        have hgi : g i = 0 := by
          rcases lt_or_gt_of_ne hiT.2.1 with h | h
          · exact hkmin i (by omega) h
          · exact hmid i h (by omega)
        simp only [hgi, Int.cast_zero, zero_mul]
    have HD : ∀ x0 x1 x2 x3 : ℝ,
        (d 0 * x0) ^ 2 + (d m * x0 + d 0 * x1) ^ 2
          + (d k * x0 + d (k - m) * x1 + d 0 * x2) ^ 2
          + (d (k + m) * x0 + d k * x1 + d m * x2 + d 0 * x3) ^ 2
          ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 :=
      fun x0 x1 x2 x3 => hd.four hm0 hmk x0 x1 x2 x3
    have HF : ∀ x0 x1 x2 x3 : ℝ,
        (d 0 * x0) ^ 2 + (d m * x0 + d 0 * x1) ^ 2
          + ((d k + (g k : ℝ) * d 0) * x0 + d (k - m) * x1 + d 0 * x2) ^ 2
          + ((d (k + m) + (g k : ℝ) * d m + (g (k + m) : ℝ) * d 0) * x0
            + (d k + (g k : ℝ) * d 0) * x1 + d m * x2 + d 0 * x3) ^ 2
          ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
      intro x0 x1 x2 x3
      have h := hf.four hm0 hmk x0 x1 x2 x3
      rwa [hf0, hflow m hm0 hmk, hflow (k - m) (by omega) (by omega), hfk, hfl] at h
    by_cases hb2 : (2 : ℝ) ≤ (g (k + m) : ℝ) ∨ (g (k + m) : ℝ) ≤ -2
    · -- `|g (k + m)| ≥ 2`
      have hDl := k1 hc (fun x0 x1 => hd.two (n := k + m) (by omega) x0 x1)
      have hDm := k1 hc (fun x0 x1 => hd.two hm0 x0 x1)
      have hFl' : ∀ x0 x1 : ℝ,
          (d 0 * x0) ^ 2
            + ((d (k + m) + (g k : ℝ) * d m + (g (k + m) : ℝ) * d 0) * x0 + d 0 * x1) ^ 2
            ≤ x0 ^ 2 + x1 ^ 2 := by
        intro x0 x1
        have h := hf.two (n := k + m) (by omega) x0 x1
        rwa [hf0, hfl] at h
      have hFl := k1 hc hFl'
      exact fin_b2 hc (b_step hc hu0 ha hDm.2 hDl.2 hFl.2 hb2)
    · exact caseB_arith hc ha (int_cast_pm_one hgl hb2) HD HF
  · -- Case A: no nonzero coefficient strictly between `k` and `2k`
    have hmid : ∀ n, k < n → n < k + k → g n = 0 := by
      intro n h1 h2
      by_contra hne
      exact hB ⟨n, h1, h2, hne⟩
    have hf2k : f (k + k) = d (k + k) + (g k : ℝ) * d k + (g (k + k) : ℝ) * d 0 := by
      have e1 : (0 : ℕ) ∉ ({k, k + k} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have e2 : k ≠ k + k := by omega
      rw [hconv, sum_range_support {0, k, k + k}, Finset.sum_insert e1, Finset.sum_pair e2]
      · simp only [hg0, Int.cast_one, one_mul, Nat.sub_zero, Nat.add_sub_cancel_left,
          Nat.sub_self]
        ring
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        omega
      · intro i hi hiT
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiT
        have hgi : g i = 0 := by
          rcases lt_or_gt_of_ne hiT.2.1 with h | h
          · exact hkmin i (by omega) h
          · exact hmid i h (by omega)
        simp only [hgi, Int.cast_zero, zero_mul]
    have HD3 : ∀ x0 x1 x2 : ℝ,
        (d 0 * x0) ^ 2 + (d k * x0 + d 0 * x1) ^ 2
          + (d (k + k) * x0 + d k * x1 + d 0 * x2) ^ 2 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 :=
      fun x0 x1 x2 => hd.three hk0 x0 x1 x2
    have HF3 : ∀ x0 x1 x2 : ℝ,
        (d 0 * x0) ^ 2 + ((d k + (g k : ℝ) * d 0) * x0 + d 0 * x1) ^ 2
          + ((d (k + k) + (g k : ℝ) * d k + (g (k + k) : ℝ) * d 0) * x0
            + (d k + (g k : ℝ) * d 0) * x1 + d 0 * x2) ^ 2 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
      intro x0 x1 x2
      have h := hf.three hk0 x0 x1 x2
      rwa [hf0, hfk, hf2k] at h
    have hSD := schur3 (u := 1 - d 0 ^ 2) rfl hupos hD2.2 HD3
    have hSF := schur3 (u := 1 - d 0 ^ 2) rfl hupos hF2.2 HF3
    exact caseA_arith (c := d 0) (p := d k) (q := d (k + k)) (a := (g k : ℝ))
      (b := (g (k + k) : ℝ)) hc hupos ha (int_cast_ge_one_or_nonpos _)
      (abs_le_of_sq_le_sq' hD2.2 hu0) (abs_le_of_sq_le_sq' hF2.2 hu0) hSD hSF

/-! ## Contractive real power series -/

/-- A real power series `h` is *contractive* if multiplication by `h` does not increase any
truncated sum of squares of coefficients. -/
def IsContrR (h : PowerSeries ℝ) : Prop :=
  ∀ (q : PowerSeries ℝ) (N : ℕ),
    ∑ n ∈ Finset.range N, (PowerSeries.coeff n (h * q)) ^ 2
      ≤ ∑ n ∈ Finset.range N, (PowerSeries.coeff n q) ^ 2

/-- The coefficient sequence of a contractive real power series is compressing. -/
theorem IsContrR.compress {h : PowerSeries ℝ} (hh : IsContrR h) :
    Compress fun n => PowerSeries.coeff n h := by
  intro S x
  show ∑ n ∈ S, (∑ i ∈ S, if i ≤ n then PowerSeries.coeff (n - i) h * x i else 0) ^ 2
    ≤ ∑ i ∈ S, x i ^ 2
  obtain ⟨q, hq⟩ : ∃ q : PowerSeries ℝ, q = PowerSeries.mk fun i => if i ∈ S then x i else 0 :=
    ⟨_, rfl⟩
  have key : ∀ n, PowerSeries.coeff n (h * q)
      = ∑ i ∈ S, if i ≤ n then PowerSeries.coeff (n - i) h * x i else 0 := by
    intro n
    have e : ∀ i, (if i ≤ n then PowerSeries.coeff (n - i) h * x i else 0)
        = if i ∈ Finset.range n.succ then x i * PowerSeries.coeff (n - i) h else 0 := by
      intro i
      by_cases hi : i ≤ n
      · rw [ite_eq_left hi, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)), mul_comm]
      · rw [ite_eq_right hi,
          ite_eq_right (fun hmem => hi (Nat.le_of_lt_succ (Finset.mem_range.mp hmem)))]
    rw [mul_comm h q, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a q * PowerSeries.coeff b h) n]
    simp only [hq, PowerSeries.coeff_mk, ite_mul, zero_mul, e]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_comm]
  have hsub : S ⊆ Finset.range (S.sup id + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have e2 : ∀ n, (PowerSeries.coeff n q) ^ 2 = if n ∈ S then x n ^ 2 else 0 := by
    intro n
    rw [hq, PowerSeries.coeff_mk]
    split_ifs <;> simp
  calc ∑ n ∈ S, (∑ i ∈ S, if i ≤ n then PowerSeries.coeff (n - i) h * x i else 0) ^ 2
      = ∑ n ∈ S, (PowerSeries.coeff n (h * q)) ^ 2 := by simp only [key]
    _ ≤ ∑ n ∈ Finset.range (S.sup id + 1), (PowerSeries.coeff n (h * q)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ ∑ n ∈ Finset.range (S.sup id + 1), (PowerSeries.coeff n q) ^ 2 := hh q _
    _ = ∑ i ∈ S, x i ^ 2 := by
        simp only [e2]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]

/-- **Core inequality.** If `F = G * D` with `F`, `D` contractive real power series, `G` an
integer power series with constant coefficient `1` and `G ≠ 1`, and `c = D(0) > 0`, then
`c ^ 3 + c ^ 2 - 1 ≤ 0`. -/
theorem core {F D : PowerSeries ℝ} {G : PowerSeries ℤ} (hF : IsContrR F) (hD : IsContrR D)
    (hG0 : PowerSeries.constantCoeff G = 1) (hG1 : G ≠ 1)
    (hFGD : F = PowerSeries.map (Int.castRingHom ℝ) G * D)
    (hc : 0 < PowerSeries.constantCoeff D) :
    PowerSeries.constantCoeff D ^ 3 + PowerSeries.constantCoeff D ^ 2 - 1 ≤ 0 := by
  have hg0 : PowerSeries.coeff 0 G = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
  have hg : ∃ n, 0 < n ∧ PowerSeries.coeff n G ≠ 0 := by
    by_contra hcon
    apply hG1
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hg0, PowerSeries.coeff_one, ite_eq_left rfl]
    · have h0 : PowerSeries.coeff n G = 0 := by
        by_contra hne
        exact hcon ⟨n, hn, hne⟩
      rw [h0, PowerSeries.coeff_one, ite_eq_right hn.ne']
  have hconv : ∀ n, PowerSeries.coeff n F
      = ∑ i ∈ Finset.range (n + 1),
        ((PowerSeries.coeff i G : ℤ) : ℝ) * PowerSeries.coeff (n - i) D := by
    intro n
    rw [hFGD, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (PowerSeries.map (Int.castRingHom ℝ) G)
          * PowerSeries.coeff b D) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_map, eq_intCast]
  have hc' : 0 < PowerSeries.coeff 0 D := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hc
  have h := core_seq (f := fun n => PowerSeries.coeff n F) (d := fun n => PowerSeries.coeff n D)
    (g := fun n => PowerSeries.coeff n G) hF.compress hD.compress hg0 hg hconv hc'
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  exact h

end Smyth

end LehmerMahler
